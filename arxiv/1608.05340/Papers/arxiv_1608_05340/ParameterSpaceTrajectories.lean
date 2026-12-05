module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Nazarenko, Yu. A. Kulinich,
   "Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two", arXiv:1608.05340,
   https://arxiv.org/abs/1608.05340. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_1608_05340.AsymptoticGrowth
public import Papers.arxiv_1608_05340.BoostTrajectory
public import Papers.arxiv_1608_05340.CanonicalSymplectic
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.DiscreteSeriesQuantization
public import Papers.arxiv_1608_05340.ErrataCounterexamples
public import Papers.arxiv_1608_05340.GlobalActionAngle
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import Papers.arxiv_1608_05340.RelativisticKinematics
public import Papers.arxiv_1608_05340.SU11Canonicality
public import Papers.arxiv_1608_05340.WeilPetersson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Parameter-Space Boost Trajectories, Involutive Symmetries, and Fig. 4 Asymptotics

Smooth parameter-space Lorentz boost flow `(a(τ), α(τ))` on `offAxisCasimirOpen C`, global
symplectic invariance, `ℤ₂` sheet-reflection and pants-duality equivariance, asymptotic limits
`(1 / √2, π / 4)` (`τ → +∞`) and `(1, π / 4)` (`τ → -∞`), `C = 0` Fig. 4 witnesses, and the
classical-vs-quantum Weil--Petersson area gap for Nazarenko & Kulinich (`arXiv:1608.05340v1`),
under standard Lean axioms.

## Main declarations

* Boost flow & invariance: `boostActionAngle_mem`, `boostParamTraj`, `JForm_boostParamTraj`,
  `PhiForm_boostParamTraj`, `boostParamTraj_zero`, `boostParamTraj_add`, `boostParamTraj_bounceTau`,
  `toHyperboloid_boostParamTraj`, `boostHamiltonian_boostParamTraj`, `sheetSign_boostParamTraj`,
  `contMDiff_boostParamTraj_time`, `boostSymplFlow`, `mpullback_boostSymplFlow_darboux`,
  `mpullback_boostSymplFlow_wpTwoForm`.
* Involutive equivariance: `sheetReflectionCasimirOpen`, `dualCasimirOpen`,
  `boostParamTraj_sheetReflection`, `boostParamTraj_dual`.
* Asymptotics, Fig. 4 & area gap: `tendsto_perimVal_boostParamTraj_atTop`,
  `tendsto_perimVal_boostParamTraj_atBot`, `tendsto_tanhPerim_boostParamTraj_atTop`,
  `tendsto_tanhPerim_boostParamTraj_atBot`, `tendsto_QVar_boostParamTraj_atTop`,
  `tendsto_QPlus_sub_QVar_boostParamTraj_atBot`, `tendsto_boostParamTraj_atTop`,
  `tendsto_boostParamTraj_atBot`, `posSheetCasimirZero`, `negSheetCasimirZero`,
  `negSheetCasimirZero_eq_sheetReflection`, `fig4_paired_trajectories_summary`,
  `classical_vs_quantum_area_gap`.

## Source correspondence

* `RieSurfKin.tex:577-613` (eq. (40) & Fig. 4): parameter-space boost trajectories, `τ → ±∞`
  limits `(a_min, π/4) = (1/√2, π/4)` and `(a_max, π/4) = (1, π/4)`, sheet preservation `ε = ±1`,
  and composition with the perimeter-conserving `ℤ₂` transition diffeomorphism.
* `RieSurfKin.tex:615-631` (eq. (41)): classical minimum `A_WP(P_reg) = 0` versus the `j = 1/2`
  discrete-series Weil--Petersson area spectrum `4π(n + 1/2) ≥ 2π`.

## Formalization notes

None beyond the upstream Erratum 3 and Erratum 4 repairs imported from `CanonicalSymplectic`,
`RelativisticKinematics`, and `BoostTrajectory`.
-/

public section
noncomputable section
namespace Papers.arxiv_1608_05340

open Complex Filter Real Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Smooth Boost Flow `(a(τ), α(τ))` in `offAxisCasimirOpen C` -/

private lemma casimir_lt_JForm_sq {C : ℝ} (x : offAxisCasimirOpen C) :
    C < JForm (offAxisCasimirIncl C x) ^ 2 := by
  simpa [JForm_apply, offAxisCasimirIncl_coe] using (mem_offAxisCasimirOpen_iff.mp x.2).2
private lemma casimir_tildeAlpha_ne_zero {C : ℝ} (x : offAxisCasimirOpen C) :
    tildeAlpha x.1.2 ≠ 0 :=
  (mem_admissibleOffAxisOpens_iff.mp (mem_offAxisCasimirOpen_iff.mp x.2).1).2
private lemma casimir_sheetSign_eq {C : ℝ} (x : offAxisCasimirOpen C) :
    sheetSign x.1.2 = 1 ∨ sheetSign x.1.2 = -1 :=
  (lt_or_gt_of_ne (casimir_tildeAlpha_ne_zero x)).elim
    (fun h ↦ Or.inr (sheetSign_of_neg h)) (fun h ↦ Or.inl (sheetSign_of_pos h))
private lemma casimir_sheetSign_mul_sin_pos {C : ℝ} (x : offAxisCasimirOpen C) :
    0 < sheetSign x.1.2 * Real.sin (PhiForm (offAxisCasimirIncl C x)) := by
  simpa [offAxisCasimirIncl_coe, mul_comm] using
    sin_PhiForm_mul_sheetSign_pos (offAxisCasimirIncl C x)
private def casimir_admissibleParam {C : ℝ} (x : offAxisCasimirOpen C) : AdmissibleParam :=
  ⟨x.1.1, x.1.2, (mem_admissibleOffAxisOpens_iff.mp (mem_offAxisCasimirOpen_iff.mp x.2).1).1⟩
private lemma casimir_TReg_lt {C : ℝ} (x : offAxisCasimirOpen C) :
    TReg < tanhPerim (perimVal x.1.1 x.1.2) :=
  (TReg_lt_tanhPerim_iff (casimir_admissibleParam x)).mpr <| Or.inr fun h ↦
    casimir_tildeAlpha_ne_zero x
      (by rw [show x.1.2 = alphaReg from h, alphaReg_def, tildeAlpha_pi_div_four])

/-- Action--angle boost image `(J(τ), Φ(τ))` lies in `offAxisActionAngleOpen`. -/
theorem boostActionAngle_mem {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (boostJ C (JForm (offAxisCasimirIncl C x₀)) (PhiForm (offAxisCasimirIncl C x₀)) τ,
      boostPhiCorr (sheetSign x₀.1.2) C (JForm (offAxisCasimirIncl C x₀))
        (PhiForm (offAxisCasimirIncl C x₀)) τ) ∈ offAxisActionAngleOpen := by
  have hsin := sin_PhiForm_ne_zero (offAxisCasimirIncl C x₀)
  obtain ⟨hIoo, hprod⟩ :=
    boostPhiCorr_mem_Ioo (casimir_sheetSign_eq x₀) hC (casimir_lt_JForm_sq x₀) hsin τ
  refine mem_offAxisActionAngleOpen_iff.mpr
    ⟨boostJ_pos hC (casimir_lt_JForm_sq x₀) (JForm_pos_offAxis _) hsin τ, hIoo, fun h0 ↦ ?_⟩
  dsimp at h0; rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod

private def boostActionAngle {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    offAxisActionAngleOpen := ⟨_, boostActionAngle_mem hC x₀ τ⟩
private lemma boostParamTraj_mem_casimir {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (actionAngleDiffeomorph.symm (boostActionAngle hC x₀ τ) : ℝ × ℝ) ∈ offAxisCasimirOpen C := by
  let y := actionAngleDiffeomorph.symm (boostActionAngle hC x₀ τ)
  have hy : toActionAngleOffAxis y = boostActionAngle hC x₀ τ := by
    rw [← actionAngleDiffeomorph_apply]; exact actionAngleDiffeomorph.apply_symm_apply _
  refine mem_offAxisCasimirOpen_iff.mpr ⟨y.2, ?_⟩
  rw [← JForm_apply y, show JForm y = boostJ C (JForm (offAxisCasimirIncl C x₀))
      (PhiForm (offAxisCasimirIncl C x₀)) τ by
    simpa [toActionAngleOffAxis_coe, boostActionAngle] using congrArg (·.1.1) hy]
  exact C_lt_boostJ_sq hC (casimir_lt_JForm_sq x₀) (sin_PhiForm_ne_zero _) τ

/-- Smooth parameter-space Lorentz boost trajectory `(a(τ), α(τ))` in `offAxisCasimirOpen C`
(`RieSurfKin.tex:577-613`, Fig. 4). -/
def boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    offAxisCasimirOpen C :=
  ⟨(actionAngleDiffeomorph.symm (boostActionAngle hC x₀ τ) : ℝ × ℝ),
    boostParamTraj_mem_casimir hC x₀ τ⟩
theorem boostParamTraj_def (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (boostParamTraj C hC x₀ τ : ℝ × ℝ) = (actionAngleDiffeomorph.symm
      ⟨(boostJ C (JForm (offAxisCasimirIncl C x₀)) (PhiForm (offAxisCasimirIncl C x₀)) τ,
        boostPhiCorr (sheetSign x₀.1.2) C (JForm (offAxisCasimirIncl C x₀))
          (PhiForm (offAxisCasimirIncl C x₀)) τ),
        boostActionAngle_mem hC x₀ τ⟩ : ℝ × ℝ) := by rfl

private lemma toActionAngle_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C)
    (τ : ℝ) : toActionAngleOffAxis (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)) =
      boostActionAngle hC x₀ τ := by
  rw [show offAxisCasimirIncl C (boostParamTraj C hC x₀ τ) =
      actionAngleDiffeomorph.symm (boostActionAngle hC x₀ τ) from
    Subtype.ext (by rw [offAxisCasimirIncl_coe]; rfl), ← actionAngleDiffeomorph_apply]
  exact actionAngleDiffeomorph.apply_symm_apply _

theorem JForm_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    JForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)) =
      boostJ C (JForm (offAxisCasimirIncl C x₀)) (PhiForm (offAxisCasimirIncl C x₀)) τ := by
  simpa [toActionAngleOffAxis_coe, boostActionAngle] using
    congrArg (·.1.1) (toActionAngle_boostParamTraj C hC x₀ τ)
theorem PhiForm_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    PhiForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)) =
      boostPhiCorr (sheetSign x₀.1.2) C (JForm (offAxisCasimirIncl C x₀))
        (PhiForm (offAxisCasimirIncl C x₀)) τ := by
  simpa [toActionAngleOffAxis_coe, boostActionAngle] using
    congrArg (·.1.2) (toActionAngle_boostParamTraj C hC x₀ τ)

private lemma casimir_eq_offAxis_of_J_Phi {C : ℝ} {x : offAxisCasimirOpen C}
    {y : admissibleOffAxisOpens} (hJ : JForm (offAxisCasimirIncl C x) = JForm y)
    (hPhi : PhiForm (offAxisCasimirIncl C x) = PhiForm y) : (x : ℝ × ℝ) = (y : ℝ × ℝ) := by
  have h : offAxisCasimirIncl C x = y := toActionAngleOffAxis_injective (Subtype.ext (by
    rw [toActionAngleOffAxis_coe, toActionAngleOffAxis_coe]; exact Prod.ext hJ hPhi))
  simpa [offAxisCasimirIncl_coe] using congrArg Subtype.val h
private lemma eq_of_JForm_PhiForm {C : ℝ} {x y : offAxisCasimirOpen C}
    (hJ : JForm (offAxisCasimirIncl C x) = JForm (offAxisCasimirIncl C y))
    (hPhi : PhiForm (offAxisCasimirIncl C x) = PhiForm (offAxisCasimirIncl C y)) : x = y :=
  Subtype.ext <| by simpa [offAxisCasimirIncl_coe] using casimir_eq_offAxis_of_J_Phi hJ hPhi

@[simp] theorem boostParamTraj_zero (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    boostParamTraj C hC x₀ 0 = x₀ :=
  eq_of_JForm_PhiForm (by rw [JForm_boostParamTraj, boostJ_zero]) <| by
    rw [PhiForm_boostParamTraj]; exact boostPhiCorr_zero (casimir_sheetSign_eq x₀)
      (casimir_lt_JForm_sq x₀) (PhiForm_mem_Ioo_neg_pi_pi _) (casimir_sheetSign_mul_sin_pos x₀)

/-- Intertwining of the parameter-space boost trajectory with the `SU(1,1)` hyperboloid action. -/
theorem toHyperboloid_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    toHyperboloid C (boostParamTraj C hC x₀ τ) =
      su11HyperboloidMap C hC (boostSU11 τ) (toHyperboloid C x₀) := by
  apply Subtype.ext; set J₀ := JForm (offAxisCasimirIncl C x₀)
  set Φ₀ := PhiForm (offAxisCasimirIncl C x₀)
  have hS : Real.sqrt (boostJ C J₀ Φ₀ τ ^ 2 - C) ≠ 0 := (Real.sqrt_pos.mpr
    (sub_pos.mpr (C_lt_boostJ_sq hC (casimir_lt_JForm_sq x₀) (sin_PhiForm_ne_zero _) τ))).ne'
  have hJ := JForm_boostParamTraj C hC x₀ τ; have hP := PhiForm_boostParamTraj C hC x₀ τ
  simp only [JForm_apply, PhiForm_apply, offAxisCasimirIncl_coe] at hJ hP
  rw [toHyperboloid_coe, toHyperboloidCoord_def, su11HyperboloidMap_boostSU11 hC x₀ τ, hJ, hP,
    show actionJ (perimVal x₀.1.1 x₀.1.2) = J₀ by simp [J₀, JForm_apply, offAxisCasimirIncl_coe],
    show anglePhi x₀.1.1 x₀.1.2 = Φ₀ by simp [Φ₀, PhiForm_apply, offAxisCasimirIncl_coe],
    cos_boostPhiCorr (casimir_sheetSign_eq x₀) hC (casimir_lt_JForm_sq x₀)
      (sin_PhiForm_ne_zero _) τ, sin_boostPhiCorr (casimir_sheetSign_eq x₀) hC
      (casimir_lt_JForm_sq x₀) (casimir_sheetSign_mul_sin_pos x₀) τ,
    mul_div_cancel₀ _ hS, mul_div_cancel₀ _ hS]

/-- Conservation of the boost Hamiltonian along `boostParamTraj` (`RieSurfKin.tex`, eq. (40)). -/
theorem boostHamiltonian_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    boostHamiltonian C (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)) =
      boostHamiltonian C (offAxisCasimirIncl C x₀) := by
  rw [boostHamiltonian_def, boostHamiltonian_def, JForm_boostParamTraj, PhiForm_boostParamTraj]
  exact boostHamiltonian_conserved (casimir_sheetSign_eq x₀) hC (casimir_lt_JForm_sq x₀)
    (casimir_sheetSign_mul_sin_pos x₀) τ

/-- Sheet-sign invariance along a boost trajectory (`RieSurfKin.tex:607-609`). -/
theorem sheetSign_boostParamTraj (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    sheetSign (boostParamTraj C hC x₀ τ).1.2 = sheetSign x₀.1.2 := by
  let x₁ := boostParamTraj C hC x₀ τ
  have hprod : 0 < Real.sin (PhiForm (offAxisCasimirIncl C x₁)) *
      Real.sin (PhiForm (offAxisCasimirIncl C x₀)) := by
    rw [PhiForm_boostParamTraj, sin_boostPhiCorr (casimir_sheetSign_eq x₀) hC
      (casimir_lt_JForm_sq x₀) (casimir_sheetSign_mul_sin_pos x₀) τ, div_mul_eq_mul_div,
      mul_assoc, ← sq]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr (casimir_lt_JForm_sq x₀)))
      (sq_pos_of_ne_zero (sin_PhiForm_ne_zero _))) (Real.sqrt_pos.mpr (sub_pos.mpr
      (C_lt_boostJ_sq hC (casimir_lt_JForm_sq x₀) (sin_PhiForm_ne_zero _) τ)))
  have h1 := casimir_sheetSign_mul_sin_pos x₁; have h0 := casimir_sheetSign_mul_sin_pos x₀
  change sheetSign x₁.1.2 = sheetSign x₀.1.2
  rcases casimir_sheetSign_eq x₀ with hs0 | hs0 <;>
    rcases casimir_sheetSign_eq x₁ with hs1 | hs1 <;>
    first | exact hs1.trans hs0.symm | (rw [hs0] at h0; rw [hs1] at h1; nlinarith)

/-- One-parameter flow property `boostParamTraj C hC x₀ (τ₁ + τ₂) = ...`. -/
theorem boostParamTraj_add (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ₁ τ₂ : ℝ) :
    boostParamTraj C hC x₀ (τ₁ + τ₂) = boostParamTraj C hC (boostParamTraj C hC x₀ τ₁) τ₂ := by
  let x₁ := boostParamTraj C hC x₀ τ₁
  set J₀ := JForm (offAxisCasimirIncl C x₀); set Φ₀ := PhiForm (offAxisCasimirIncl C x₀)
  set J₁ := JForm (offAxisCasimirIncl C x₁); set Φ₁ := PhiForm (offAxisCasimirIncl C x₁)
  have hJ₁ : J₁ = boostJ C J₀ Φ₀ τ₁ := JForm_boostParamTraj C hC x₀ τ₁
  have hΦ₁ : Φ₁ = boostPhiCorr (sheetSign x₀.1.2) C J₀ Φ₀ τ₁ := PhiForm_boostParamTraj C hC x₀ τ₁
  have hcos : Real.sqrt (J₁ ^ 2 - C) * Real.cos Φ₁ = boostX C J₀ Φ₀ τ₁ := by
    rw [hJ₁, hΦ₁, cos_boostPhiCorr (casimir_sheetSign_eq x₀) hC (casimir_lt_JForm_sq x₀)
      (sin_PhiForm_ne_zero _) τ₁, mul_div_cancel₀ _ (by rw [← hJ₁]; exact
      (Real.sqrt_pos.mpr (sub_pos.mpr (casimir_lt_JForm_sq x₁))).ne')]
  have hJ_add : boostJ C J₀ Φ₀ (τ₁ + τ₂) = boostJ C J₁ Φ₁ τ₂ := by
    rw [boostJ_def, boostJ_def, mul_right_comm _ (Real.sinh τ₂) _, hcos, hJ₁, boostJ_def,
      boostX_def, Real.cosh_add, Real.sinh_add]; ring
  have hX_add : boostX C J₀ Φ₀ (τ₁ + τ₂) = boostX C J₁ Φ₁ τ₂ := by
    rw [boostX_def, boostX_def, mul_right_comm _ (Real.cosh τ₂) _, hcos, hJ₁, boostJ_def,
      boostX_def, Real.sinh_add, Real.cosh_add]; ring
  refine eq_of_JForm_PhiForm (by rw [JForm_boostParamTraj, JForm_boostParamTraj, hJ_add]) ?_
  rw [PhiForm_boostParamTraj, PhiForm_boostParamTraj, boostPhiCorr_def, boostPhiCorr_def,
    sheetSign_boostParamTraj, hJ_add, hX_add]

/-- Bounce-point evaluation of `boostParamTraj` at `τ_b` (`RieSurfKin.tex`, eq. (39)). -/
theorem boostParamTraj_bounceTau (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    let J₀ := JForm (offAxisCasimirIncl C x₀); let Φ₀ := PhiForm (offAxisCasimirIncl C x₀)
    JForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ (bounceTau C J₀ Φ₀))) = bounceJ C J₀ Φ₀ ∧
      PhiForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ (bounceTau C J₀ Φ₀))) =
        sheetSign x₀.1.2 * Real.pi / 2 := by
  intro J₀ Φ₀; have hsin := sin_PhiForm_ne_zero (offAxisCasimirIncl C x₀)
  have hlt := casimir_lt_JForm_sq x₀; have hJp := JForm_pos_offAxis (offAxisCasimirIncl C x₀)
  exact ⟨by rw [JForm_boostParamTraj, boostJ_bounceTau hC hlt hJp hsin],
    by rw [PhiForm_boostParamTraj, boostPhiCorr_bounceTau hC hlt hJp hsin, bouncePhi_def]⟩

private lemma contDiffAt_boostCoord {ε C J₀ Φ₀ τ₀ : ℝ} (hC : 0 ≤ C) (hC_lt : C < J₀ ^ 2)
    (hsin : Real.sin Φ₀ ≠ 0) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      (boostJ C q.1 q.2.1 q.2.2, boostPhiCorr ε C q.1 q.2.1 q.2.2)) (J₀, Φ₀, τ₀) := by
  have hJ₀_sq := sub_pos.mpr hC_lt; have hJC := sub_pos.mpr (C_lt_boostJ_sq hC hC_lt hsin τ₀)
  have hJ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ boostJ C q.1 q.2.1 q.2.2) (J₀, Φ₀, τ₀) := by
    simp_rw [boostJ_def]; fun_prop (disch := positivity)
  have hX : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ boostX C q.1 q.2.1 q.2.2) (J₀, Φ₀, τ₀) := by
    simp_rw [boostX_def]; fun_prop (disch := positivity)
  have hbd := abs_lt.mp (abs_boostX_div_sqrt_lt_one hC hC_lt hsin τ₀)
  have harc := (Real.contDiffAt_arccos hbd.1.ne' hbd.2.ne).comp (J₀, Φ₀, τ₀) (by
    fun_prop (disch := positivity) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      boostX C q.1 q.2.1 q.2.2 / Real.sqrt (boostJ C q.1 q.2.1 q.2.2 ^ 2 - C)) (J₀, Φ₀, τ₀))
  exact hJ.prodMk (by simp_rw [boostPhiCorr_def]; exact contDiffAt_const.mul harc)

/-- Smoothness of the boost trajectory `τ ↦ boostParamTraj C hC x₀ τ` in time `τ`. -/
theorem contMDiff_boostParamTraj_time (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (boostParamTraj C hC x₀) := by
  rw [← ContMDiff.subtypeVal_comp_iff, show Subtype.val ∘ boostParamTraj C hC x₀ =
      (Subtype.val ∘ actionAngleDiffeomorph.symm) ∘ boostActionAngle hC x₀ from
    funext (boostParamTraj_def C hC x₀)]
  refine (contMDiff_subtype_val.comp actionAngleDiffeomorph.symm.contMDiff).comp ?_
  rw [← ContMDiff.subtypeVal_comp_iff]; intro τ₀
  have hcd := (contDiffAt_boostCoord (ε := sheetSign x₀.1.2) hC (casimir_lt_JForm_sq x₀)
    (sin_PhiForm_ne_zero (offAxisCasimirIncl C x₀)) (τ₀ := τ₀)).comp τ₀
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  exact contMDiffAt_iff_contDiffAt.mpr hcd

private lemma contMDiff_boostParamTraj_space (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ boostParamTraj C hC x τ) := by
  rw [← ContMDiff.subtypeVal_comp_iff, show Subtype.val ∘ (fun x ↦ boostParamTraj C hC x τ) =
      (Subtype.val ∘ actionAngleDiffeomorph.symm) ∘ fun x ↦ boostActionAngle hC x τ from
    funext fun x ↦ boostParamTraj_def C hC x τ]
  refine (contMDiff_subtype_val.comp actionAngleDiffeomorph.symm.contMDiff).comp ?_
  rw [← ContMDiff.subtypeVal_comp_iff]
  let g : offAxisCasimirOpen C → ℝ × ℝ := Subtype.val ∘ toActionAngleOffAxis ∘ offAxisCasimirIncl C
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g := contMDiff_subtype_val.comp
    (contMDiff_toActionAngleOffAxis.comp (contMDiff_offAxisCasimirIncl C))
  intro x₀; let ε := sheetSign x₀.1.2
  have hF : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ (boostJ C z.1 z.2 τ, boostPhiCorr ε C z.1 z.2 τ)) (g x₀) := by
    rw [show g x₀ = (JForm (offAxisCasimirIncl C x₀), PhiForm (offAxisCasimirIncl C x₀)) by
      simp [g, toActionAngleOffAxis_coe]]
    exact (contDiffAt_boostCoord (ε := ε) hC (casimir_lt_JForm_sq x₀)
      (sin_PhiForm_ne_zero _) (τ₀ := τ)).comp
      (JForm (offAxisCasimirIncl C x₀), PhiForm (offAxisCasimirIncl C x₀))
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have ht : Continuous (fun x : offAxisCasimirOpen C ↦ tildeAlpha x.1.2) := by
    simp_rw [tildeAlpha_def]
    exact (continuous_snd.comp continuous_subtype_val).sub continuous_const
  refine ((contMDiffAt_iff_contDiffAt.mpr hF).comp x₀ (hg x₀)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne (casimir_tildeAlpha_ne_zero x₀) with h | h
  · filter_upwards [(isOpen_lt ht continuous_const).mem_nhds h] with x hx
    simp [g, boostActionAngle, toActionAngleOffAxis_coe, ε, sheetSign_of_neg hx,
      sheetSign_of_neg h]
  · filter_upwards [(isOpen_lt continuous_const ht).mem_nhds h] with x hx
    simp [g, boostActionAngle, toActionAngleOffAxis_coe, ε, sheetSign_of_pos hx,
      sheetSign_of_pos h]

/-- Global smooth symplectic boost flow diffeomorphism on `offAxisCasimirOpen C`. -/
def boostSymplFlow (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) :
    offAxisCasimirOpen C ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ offAxisCasimirOpen C where
  toFun x := boostParamTraj C hC x τ; invFun x := boostParamTraj C hC x (-τ)
  left_inv x := by dsimp; rw [← boostParamTraj_add, add_neg_cancel, boostParamTraj_zero]
  right_inv x := by dsimp; rw [← boostParamTraj_add, neg_add_cancel, boostParamTraj_zero]
  contMDiff_toFun := contMDiff_boostParamTraj_space C hC τ
  contMDiff_invFun := contMDiff_boostParamTraj_space C hC (-τ)
@[simp] theorem boostSymplFlow_apply (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) (x : offAxisCasimirOpen C) :
    boostSymplFlow C hC τ x = boostParamTraj C hC x τ := by rfl
@[simp] theorem boostSymplFlow_symm_apply (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) (x : offAxisCasimirOpen C) :
    (boostSymplFlow C hC τ).symm x = boostParamTraj C hC x (-τ) := by rfl

/-- Symplectic invariance of the Darboux 2-form along the global parameter-space boost flow. -/
theorem mpullback_boostSymplFlow_darboux (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) :
    TauCeti.SmoothForm.mpullback (boostSymplFlow C hC τ) (boostSymplFlow C hC τ).contMDiff
        (TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
          darbouxTwoFormOffAxis) =
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
        darbouxTwoFormOffAxis := by
  have hcomp : toHyperboloid C ∘ boostSymplFlow C hC τ =
      su11HyperboloidMap C hC (boostSU11 τ) ∘ toHyperboloid C :=
    funext fun x ↦ toHyperboloid_boostParamTraj C hC x τ
  have hcongr {f g : offAxisCasimirOpen C → hyperboloidOpen C} (hfg : f = g)
      (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
      (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g) :
      TauCeti.SmoothForm.mpullback f hf (hyperboloidAreaForm C) =
        TauCeti.SmoothForm.mpullback g hg (hyperboloidAreaForm C) := by subst hfg; rfl
  rw [← mpullback_toHyperboloid_hyperboloidAreaForm C, TauCeti.SmoothForm.mpullback_mpullback,
    hcongr hcomp _ ((contMDiff_su11HyperboloidMap C hC (boostSU11 τ)).comp
      (contMDiff_toHyperboloid C)), ← TauCeti.SmoothForm.mpullback_mpullback (toHyperboloid C)
      (su11HyperboloidMap C hC (boostSU11 τ)) (contMDiff_toHyperboloid C)
      (contMDiff_su11HyperboloidMap C hC (boostSU11 τ)),
    mpullback_su11HyperboloidMap_hyperboloidAreaForm C hC (boostSU11 τ)]

/-- Symplectic invariance of the Weil--Petersson 2-form along the global boost flow. -/
theorem mpullback_boostSymplFlow_wpTwoForm (C : ℝ) (hC : 0 ≤ C) (τ : ℝ) :
    TauCeti.SmoothForm.mpullback (boostSymplFlow C hC τ) (boostSymplFlow C hC τ).contMDiff
        (TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
          wpTwoFormOffAxis) =
      TauCeti.SmoothForm.mpullback (offAxisCasimirIncl C) (contMDiff_offAxisCasimirIncl C)
        wpTwoFormOffAxis := by
  rw [wpTwoFormOffAxis_eq_neg_two_smul_darboux, map_smul, map_smul,
    mpullback_boostSymplFlow_darboux C hC τ]

/-! ### 2. Symmetry Equivariance under Involutions (`RieSurfKin.tex:607-613`, Fig. 4) -/

/-- Sheet reflection `(a, α) ↦ (a, π / 2 - α)` lifted to `offAxisCasimirOpen C`. -/
def sheetReflectionCasimirOpen (C : ℝ) (x : offAxisCasimirOpen C) : offAxisCasimirOpen C :=
  ⟨(sheetReflectionOffAxisDiffeomorph (offAxisCasimirIncl C x) : ℝ × ℝ),
    mem_offAxisCasimirOpen_iff.mpr ⟨(sheetReflectionOffAxisDiffeomorph _).2, by
      rw [← JForm_apply (sheetReflectionOffAxisDiffeomorph _), JForm_sheetReflectionOffAxis]
      exact casimir_lt_JForm_sq x⟩⟩
@[simp] theorem sheetReflectionCasimirOpen_coe (C : ℝ) (x : offAxisCasimirOpen C) :
    (sheetReflectionCasimirOpen C x : ℝ × ℝ) = (x.1.1, Real.pi / 2 - x.1.2) := by
  simp [sheetReflectionCasimirOpen, offAxisCasimirIncl_coe]
private lemma offAxisCasimirIncl_sheetReflection (C : ℝ) (x : offAxisCasimirOpen C) :
    offAxisCasimirIncl C (sheetReflectionCasimirOpen C x) =
      sheetReflectionOffAxisDiffeomorph (offAxisCasimirIncl C x) :=
  Subtype.ext (by simp [offAxisCasimirIncl_coe])

/-- Pants-duality involution `(a, α) ↦ (b(a, α), π / 2 - α)` lifted to `offAxisCasimirOpen C`. -/
def dualCasimirOpen (C : ℝ) (x : offAxisCasimirOpen C) : offAxisCasimirOpen C :=
  ⟨(dualOffAxisDiffeomorph (offAxisCasimirIncl C x) : ℝ × ℝ),
    mem_offAxisCasimirOpen_iff.mpr ⟨(dualOffAxisDiffeomorph _).2, by
      rw [← JForm_apply (dualOffAxisDiffeomorph _), JForm_dualOffAxis]
      exact casimir_lt_JForm_sq x⟩⟩
@[simp] theorem dualCasimirOpen_coe (C : ℝ) (x : offAxisCasimirOpen C) :
    (dualCasimirOpen C x : ℝ × ℝ) = (bParam x.1.1 x.1.2, Real.pi / 2 - x.1.2) := by
  simp [dualCasimirOpen, offAxisCasimirIncl_coe]
private lemma offAxisCasimirIncl_dual (C : ℝ) (x : offAxisCasimirOpen C) :
    offAxisCasimirIncl C (dualCasimirOpen C x) = dualOffAxisDiffeomorph (offAxisCasimirIncl C x) :=
  Subtype.ext (by simp [offAxisCasimirIncl_coe])

/-- Equivariance of `boostParamTraj` under the `ℤ₂` sheet reflection `(a, α) ↦ (a, π / 2 - α)`. -/
theorem boostParamTraj_sheetReflection (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (boostParamTraj C hC (sheetReflectionCasimirOpen C x₀) τ : ℝ × ℝ) =
      (sheetReflectionOffAxisDiffeomorph
        (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)) : ℝ × ℝ) := by
  have hε : sheetSign (sheetReflectionCasimirOpen C x₀).1.2 = -sheetSign x₀.1.2 := by
    simpa [← offAxisCasimirIncl_sheetReflection, offAxisCasimirIncl_coe] using
      sheetSign_sheetReflectionOffAxis (offAxisCasimirIncl C x₀)
  refine casimir_eq_offAxis_of_J_Phi (by rw [JForm_boostParamTraj, JForm_sheetReflectionOffAxis,
    JForm_boostParamTraj, offAxisCasimirIncl_sheetReflection, JForm_sheetReflectionOffAxis,
    PhiForm_sheetReflectionOffAxis, boostJ_def, boostJ_def, Real.cos_neg]) ?_
  rw [PhiForm_boostParamTraj, PhiForm_sheetReflectionOffAxis, PhiForm_boostParamTraj,
    boostPhiCorr_def, boostPhiCorr_def, offAxisCasimirIncl_sheetReflection,
    JForm_sheetReflectionOffAxis, PhiForm_sheetReflectionOffAxis, hε,
    boostJ_def, boostJ_def, boostX_def, boostX_def, Real.cos_neg]; ring

/-- Time-reversal equivariance of `boostParamTraj` under duality (`RieSurfKin.tex:609-613`). -/
theorem boostParamTraj_dual (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) (τ : ℝ) :
    (boostParamTraj C hC (dualCasimirOpen C x₀) τ : ℝ × ℝ) =
      (dualOffAxisDiffeomorph
        (offAxisCasimirIncl C (boostParamTraj C hC x₀ (-τ))) : ℝ × ℝ) := by
  set J₀ := JForm (offAxisCasimirIncl C x₀); set Φ₀ := PhiForm (offAxisCasimirIncl C x₀)
  have hε : sheetSign (dualCasimirOpen C x₀).1.2 = -sheetSign x₀.1.2 := by
    simpa [← offAxisCasimirIncl_dual, offAxisCasimirIncl_coe] using
      sheetSign_dualOffAxis (offAxisCasimirIncl C x₀)
  have hcos : Real.cos (Φ₀ - sheetSign x₀.1.2 * Real.pi) = -Real.cos Φ₀ := by
    rcases casimir_sheetSign_eq x₀ with h | h <;> simp [h, Real.cos_sub_pi, Real.cos_add_pi]
  have hJ_eq : boostJ C J₀ (Φ₀ - sheetSign x₀.1.2 * Real.pi) τ = boostJ C J₀ Φ₀ (-τ) := by
    rw [boostJ_def, boostJ_def, hcos, Real.cosh_neg, Real.sinh_neg]; ring
  have hX_eq : boostX C J₀ (Φ₀ - sheetSign x₀.1.2 * Real.pi) τ = -boostX C J₀ Φ₀ (-τ) := by
    rw [boostX_def, boostX_def, hcos, Real.cosh_neg, Real.sinh_neg]; ring
  refine casimir_eq_offAxis_of_J_Phi (by rw [JForm_boostParamTraj, JForm_dualOffAxis,
    JForm_boostParamTraj, offAxisCasimirIncl_dual, JForm_dualOffAxis, PhiForm_dualOffAxis,
    offAxisCasimirIncl_coe, hJ_eq]) ?_
  rw [PhiForm_boostParamTraj, PhiForm_dualOffAxis, PhiForm_boostParamTraj, offAxisCasimirIncl_coe,
    sheetSign_boostParamTraj, boostPhiCorr_def, boostPhiCorr_def, offAxisCasimirIncl_dual,
    JForm_dualOffAxis, PhiForm_dualOffAxis, offAxisCasimirIncl_coe, hε, hJ_eq, hX_eq,
    neg_div, Real.arccos_neg]; ring

/-! ### 3. Asymptotic Parameter-Space Limits (`RieSurfKin.tex:604-606`, Fig. 4) -/

private lemma tendsto_perimVal_boostParamTraj {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C)
    {F : Filter ℝ} (hJ : Tendsto (boostJ C (JForm (offAxisCasimirIncl C x₀))
      (PhiForm (offAxisCasimirIncl C x₀))) F atTop) :
    Tendsto (fun τ ↦ perimVal (boostParamTraj C hC x₀ τ).1.1
      (boostParamTraj C hC x₀ τ).1.2) F atTop := by
  let P := fun τ ↦ perimVal (boostParamTraj C hC x₀ τ).1.1 (boostParamTraj C hC x₀ τ).1.2
  have hJa : Tendsto (fun τ ↦ actionJ (P τ)) F atTop := hJ.congr fun τ ↦ by
    simpa [JForm_apply, offAxisCasimirIncl_coe] using (JForm_boostParamTraj C hC x₀ τ).symm
  obtain ⟨C₄, hC₄, C₅, hJ_le⟩ := exists_actionJ_le_quadratic
  rw [tendsto_atTop] at hJa ⊢; intro b
  filter_upwards [hJa (C₄ * (max b 0) ^ 2 + C₅ + 1)] with τ hτ
  have hP : PReg ≤ P τ := perimVal_ge_PReg (casimir_admissibleParam (boostParamTraj C hC x₀ τ))
  have hsq : (max b 0) ^ 2 < P τ ^ 2 :=
    lt_of_mul_lt_mul_left (by linarith [hτ.trans (hJ_le _ hP)]) hC₄.le
  exact (le_max_left b 0).trans (by nlinarith [PReg_pos, hP, le_max_right b 0])

/-- Divergence `P(τ) → +∞` as `τ → +∞`. -/
theorem tendsto_perimVal_boostParamTraj_atTop (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ perimVal (boostParamTraj C hC x₀ τ).1.1 (boostParamTraj C hC x₀ τ).1.2)
      atTop atTop :=
  tendsto_perimVal_boostParamTraj hC x₀ (tendsto_boostJ_atTop hC (casimir_lt_JForm_sq x₀)
    (JForm_pos_offAxis _) (sin_PhiForm_ne_zero _))

/-- Divergence `P(τ) → +∞` as `τ → -∞`. -/
theorem tendsto_perimVal_boostParamTraj_atBot (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ perimVal (boostParamTraj C hC x₀ τ).1.1 (boostParamTraj C hC x₀ τ).1.2)
      atBot atTop :=
  tendsto_perimVal_boostParamTraj hC x₀ (tendsto_boostJ_atBot hC (casimir_lt_JForm_sq x₀)
    (JForm_pos_offAxis _) (sin_PhiForm_ne_zero _))

private lemma tendsto_tanhPerim_of_atTop {P : ℝ → ℝ} {F : Filter ℝ} (hP : Tendsto P F atTop) :
    Tendsto (fun τ ↦ tanhPerim (P τ)) F (𝓝[<] 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa only [Function.comp_def, tanhPerim_def] using
      Real.tendsto_tanh_atTop.comp (hP.atTop_div_const (by norm_num)))
    (Eventually.of_forall fun τ ↦ tanhPerim_lt_one_of_real (P τ))

/-- Boundary convergence `T(τ) = tanh(P(τ) / 16) → 1⁻` as `τ → +∞`. -/
theorem tendsto_tanhPerim_boostParamTraj_atTop (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ tanhPerim (perimVal (boostParamTraj C hC x₀ τ).1.1
      (boostParamTraj C hC x₀ τ).1.2)) atTop (𝓝[<] 1) :=
  tendsto_tanhPerim_of_atTop (tendsto_perimVal_boostParamTraj_atTop C hC x₀)

/-- Boundary convergence `T(τ) = tanh(P(τ) / 16) → 1⁻` as `τ → -∞`. -/
theorem tendsto_tanhPerim_boostParamTraj_atBot (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ tanhPerim (perimVal (boostParamTraj C hC x₀ τ).1.1
      (boostParamTraj C hC x₀ τ).1.2)) atBot (𝓝[<] 1) :=
  tendsto_tanhPerim_of_atTop (tendsto_perimVal_boostParamTraj_atBot C hC x₀)

private lemma QVar_eq_abs_PhiForm_mul_QPlus {C : ℝ} (x : offAxisCasimirOpen C) :
    QVar (x.1.1 ^ 2) (tanhPerim (perimVal x.1.1 x.1.2)) =
      (|PhiForm (offAxisCasimirIncl C x)| / Real.pi) *
        QPlus (tanhPerim (perimVal x.1.1 x.1.2)) := by
  have hQp := QPlus_pos (casimir_TReg_lt x) (tanhPerim_lt_one_of_real _)
  have hQ_nn : 0 ≤ QVar (x.1.1 ^ 2) (tanhPerim (perimVal x.1.1 x.1.2)) :=
    (QVar_mem_Icc (casimir_TReg_lt x) (tanhPerim_lt_one_of_real _)
      (a_sq_mem_Icc_xMinus_xPlus (casimir_admissibleParam x))).1
  have hε : |sheetSign x.1.2| = 1 := by rcases casimir_sheetSign_eq x with h | h <;> simp [h]
  rw [PhiForm_apply, offAxisCasimirIncl_coe, anglePhi_def, abs_div, abs_mul, abs_mul,
    abs_of_pos Real.pi_pos, hε, mul_one, abs_of_nonneg hQ_nn, abs_of_pos hQp]
  field_simp [Real.pi_ne_zero, hQp.ne']
private lemma sin_abs_eq_abs_sin {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.sin |x| = |Real.sin x| := by
  rcases le_or_gt 0 x with h | h <;> [rw [abs_of_nonneg h, abs_of_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi h hx.2)]; rw [abs_of_neg h,
    abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le hx.1), Real.sin_neg]]
private lemma tendsto_ratio_squeeze {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C)
    {F : Filter ℝ} {r : ℝ → ℝ} (hP : Tendsto (fun τ ↦ perimVal (boostParamTraj C hC x₀ τ).1.1
      (boostParamTraj C hC x₀ τ).1.2) F atTop) (hr_nn : ∀ τ, 0 ≤ r τ)
    (hr_tend : Tendsto r F (𝓝 0))
    (hr_sin : ∀ τ, Real.sin (r τ) =
      |Real.sin (PhiForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ)))|) :
    Tendsto (fun τ ↦ (r τ / Real.pi) * QPlus (tanhPerim (perimVal
      (boostParamTraj C hC x₀ τ).1.1 (boostParamTraj C hC x₀ τ).1.2))) F (𝓝 0) := by
  let x := boostParamTraj C hC x₀; let P := fun τ ↦ perimVal (x τ).1.1 (x τ).1.2
  let J := fun τ ↦ actionJ (P τ); let H₀ := boostHamiltonian C (offAxisCasimirIncl C x₀)
  have hQ_div : Tendsto (fun τ ↦ QPlus (tanhPerim (P τ)) / J τ) F (𝓝 0) :=
    tendsto_QPlus_div_actionJ_atTop.comp hP
  have hJ_top : Tendsto J F atTop := tendsto_actionJ_atTop.comp hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := |H₀|)).mul hQ_div)
    (Eventually.of_forall fun τ ↦ mul_nonneg (div_nonneg (hr_nn τ) Real.pi_pos.le)
      (QPlus_pos (casimir_TReg_lt (x τ)) (tanhPerim_lt_one_of_real _)).le) ?_
  filter_upwards [hr_tend.eventually (eventually_le_nhds (b := Real.pi / 2) (by positivity)),
    hJ_top.eventually (eventually_ge_atTop (2 * Real.sqrt C + 1))] with τ hτ hJbd
  have hJp : 0 < J τ := by
    simpa [J, P, JForm_apply, offAxisCasimirIncl_coe] using
      JForm_pos_offAxis (offAxisCasimirIncl C (x τ))
  have hS : 0 < Real.sqrt (J τ ^ 2 - C) := Real.sqrt_pos.mpr <| sub_pos.mpr <| by
    simpa [J, P, JForm_apply, offAxisCasimirIncl_coe] using casimir_lt_JForm_sq (x τ)
  have hJ_le_S : J τ / 2 ≤ Real.sqrt (J τ ^ 2 - C) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C])
  have ha : Real.sqrt (J τ ^ 2 - C) * |Real.sin (PhiForm (offAxisCasimirIncl C (x τ)))| = |H₀| := by
    rw [← abs_of_pos hS, ← abs_mul]
    simpa [H₀, J, P, boostHamiltonian_def] using
      congrArg abs (boostHamiltonian_boostParamTraj C hC x₀ τ)
  have hbd : (r τ / Real.pi) * J τ ≤ |H₀| := by
    have h1 := Real.mul_le_sin (hr_nn τ) hτ
    calc (r τ / Real.pi) * J τ = ((2 / Real.pi) * r τ) * (J τ / 2) := by ring
      _ ≤ Real.sin (r τ) * Real.sqrt (J τ ^ 2 - C) := mul_le_mul h1 hJ_le_S
        (div_nonneg hJp.le zero_le_two) ((mul_nonneg (by positivity) (hr_nn τ)).trans h1)
      _ = |H₀| := by rw [hr_sin τ, mul_comm, ha]
  rw [show |H₀| * (QPlus (tanhPerim (P τ)) / J τ) = (|H₀| / J τ) * QPlus (tanhPerim (P τ)) by ring]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hJp).mpr hbd)
    (QPlus_pos (casimir_TReg_lt (x τ)) (tanhPerim_lt_one_of_real _)).le

/-- Vanishing canonical position `Q(a(τ)², T(τ)) → 0` as `τ → +∞`. -/
theorem tendsto_QVar_boostParamTraj_atTop (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ QVar ((boostParamTraj C hC x₀ τ).1.1 ^ 2)
      (tanhPerim (perimVal (boostParamTraj C hC x₀ τ).1.1
        (boostParamTraj C hC x₀ τ).1.2))) atTop (𝓝 0) := by
  simp_rw [QVar_eq_abs_PhiForm_mul_QPlus (boostParamTraj C hC x₀ _)]
  refine tendsto_ratio_squeeze hC x₀ (tendsto_perimVal_boostParamTraj_atTop C hC x₀)
    (fun _ ↦ abs_nonneg _) (by
      simp_rw [PhiForm_boostParamTraj]
      simpa only [abs_zero] using (tendsto_boostPhiCorr_atTop hC (casimir_lt_JForm_sq x₀)
        (JForm_pos_offAxis _) (sin_PhiForm_ne_zero _)).abs)
    fun _ ↦ sin_abs_eq_abs_sin ⟨(PhiForm_mem_Ioo_neg_pi_pi _).1.le,
      (PhiForm_mem_Ioo_neg_pi_pi _).2.le⟩

/-- Vanishing position deficit `Q_+(T(τ)) - Q(a(τ)², T(τ)) → 0` as `τ → -∞`. -/
theorem tendsto_QPlus_sub_QVar_boostParamTraj_atBot (C : ℝ) (hC : 0 ≤ C)
    (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ QPlus (tanhPerim (perimVal (boostParamTraj C hC x₀ τ).1.1
        (boostParamTraj C hC x₀ τ).1.2)) -
      QVar ((boostParamTraj C hC x₀ τ).1.1 ^ 2) (tanhPerim (perimVal
        (boostParamTraj C hC x₀ τ).1.1 (boostParamTraj C hC x₀ τ).1.2))) atBot (𝓝 0) := by
  simp_rw [QVar_eq_abs_PhiForm_mul_QPlus (boostParamTraj C hC x₀ _),
    show ∀ a b : ℝ, b - (a / Real.pi) * b = ((Real.pi - a) / Real.pi) * b from
      fun a b ↦ by field_simp [Real.pi_ne_zero]]
  have hPhi_abs : Tendsto (fun τ ↦ |PhiForm (offAxisCasimirIncl C (boostParamTraj C hC x₀ τ))|)
      atBot (𝓝 Real.pi) := by
    simp_rw [PhiForm_boostParamTraj]
    rw [show Real.pi = |sheetSign x₀.1.2 * Real.pi| by
      rcases casimir_sheetSign_eq x₀ with h | h <;> simp [h, abs_of_pos Real.pi_pos]]
    exact (tendsto_boostPhiCorr_atBot hC (casimir_lt_JForm_sq x₀)
      (JForm_pos_offAxis _) (sin_PhiForm_ne_zero _)).abs
  refine tendsto_ratio_squeeze hC x₀ (tendsto_perimVal_boostParamTraj_atBot C hC x₀)
    (fun _ ↦ sub_nonneg.mpr (abs_le.mpr
      ⟨(PhiForm_mem_Ioo_neg_pi_pi _).1.le, (PhiForm_mem_Ioo_neg_pi_pi _).2.le⟩))
    (by simpa only [sub_self] using (tendsto_const_nhds (x := Real.pi)).sub hPhi_abs)
    fun _ ↦ by rw [Real.sin_pi_sub, sin_abs_eq_abs_sin
      ⟨(PhiForm_mem_Ioo_neg_pi_pi _).1.le, (PhiForm_mem_Ioo_neg_pi_pi _).2.le⟩]

private lemma two_fifths_mul_sub_le_QVarTrig_on {T a b : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hab : a ≤ b) : (2 / 5 : ℝ) * (b - a) ≤ QVarTrig b T - QVarTrig a T := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ QVarTrig t T)
    (deriv (fun t ↦ QVarTrig t T)) hlt
    (fun t _ ↦ (hasDerivAt_QVarTrig hT0 hT1 t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_QVarTrig hT0 hT1 t).differentiableAt.hasDerivAt)
  have hgt := two_fifths_lt_deriv_QVarTrig hT0 hT1 c
  rw [hc, lt_div_iff₀ (sub_pos.mpr hlt)] at hgt; exact hgt.le
private lemma casimir_ellipticAmp_bounds {C : ℝ} (x : offAxisCasimirOpen C) :
    let T := tanhPerim (perimVal x.1.1 x.1.2); let φ := ellipticAmp (x.1.1 ^ 2) T
    (0 ≤ φ ∧ φ ≤ (5 / 2 : ℝ) * QVar (x.1.1 ^ 2) T ∧ x.1.1 ^ 2 - xMinus T ≤ Real.sin φ ^ 2) ∧
      (0 ≤ Real.pi / 2 - φ ∧ Real.pi / 2 - φ ≤ (5 / 2 : ℝ) * (QPlus T - QVar (x.1.1 ^ 2) T) ∧
        xPlus T - x.1.1 ^ 2 ≤ Real.sin (Real.pi / 2 - φ) ^ 2) := by
  intro T φ; have hx : x.1.1 ^ 2 ∈ Set.Icc (xMinus T) (xPlus T) :=
    a_sq_mem_Icc_xMinus_xPlus (casimir_admissibleParam x)
  have hT := casimir_TReg_lt x; have hT1 := tanhPerim_lt_one_of_real (perimVal x.1.1 x.1.2)
  have hd : 0 < xPlus T - xMinus T := sub_pos.mpr (xMinus_lt_xPlus hT)
  set u := (x.1.1 ^ 2 - xMinus T) / (xPlus T - xMinus T)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hsin : Real.sin φ ^ 2 = u := by
    rw [show φ = Real.arcsin (Real.sqrt u) from ellipticAmp_def _ _,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg u])
        (Real.sqrt_le_one.mpr ((div_le_one hd).mpr (by linarith [hx.2]))), Real.sq_sqrt hu0]
  have hcos : Real.cos φ ^ 2 = (xPlus T - x.1.1 ^ 2) / (xPlus T - xMinus T) := by
    have hsc := Real.sin_sq_add_cos_sq φ; rw [hsin] at hsc; dsimp [u] at hsc
    field_simp [hd.ne'] at hsc ⊢; linarith
  have hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 2 := by
    dsimp [φ]; rw [ellipticAmp_def]
    exact ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩
  have hq0 := two_fifths_mul_sub_le_QVarTrig_on hT.le hT1 hφ.1
  have hq1 := two_fifths_mul_sub_le_QVarTrig_on hT.le hT1 hφ.2
  rw [QVarTrig_zero, sub_zero, sub_zero, QVarTrig_def, ← QVar_def] at hq0
  rw [← QPlus_eq_QVarTrig hT, QVarTrig_def, ← QVar_def] at hq1
  have hxpm : xPlus T - xMinus T ≤ 1 := by
    linarith [half_lt_xMinus hT.le hT1, xPlus_lt_one hT.le hT1]
  refine ⟨⟨hφ.1, by linarith, ?_⟩, ⟨sub_nonneg.mpr hφ.2, by linarith, ?_⟩⟩
  · rw [show x.1.1 ^ 2 - xMinus T = (xPlus T - xMinus T) * Real.sin φ ^ 2 by
      rw [hsin]; dsimp [u]; field_simp [hd.ne']]
    exact mul_le_of_le_one_left (sq_nonneg _) hxpm
  · rw [show xPlus T - x.1.1 ^ 2 = (xPlus T - xMinus T) * Real.sin (Real.pi / 2 - φ) ^ 2 by
      rw [Real.sin_pi_div_two_sub, hcos]; field_simp [hd.ne']]
    exact mul_le_of_le_one_left (sq_nonneg _) hxpm
private lemma tendsto_zero_of_elliptic {F : Filter ℝ} {δ ε d : ℝ → ℝ}
    (hε : Tendsto ε F (𝓝 0)) (hδ0 : ∀ τ, 0 ≤ δ τ) (hδ_le : ∀ τ, δ τ ≤ (5 / 2 : ℝ) * ε τ)
    (hd0 : ∀ τ, 0 ≤ d τ) (hd_le : ∀ τ, d τ ≤ Real.sin (δ τ) ^ 2) : Tendsto d F (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [Function.comp_def] using ((Real.continuous_sin.tendsto 0).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hε.const_mul (5 / 2 : ℝ)) hδ0 hδ_le)).pow 2) hd0 hd_le
private lemma casimir_arctan_tan {C : ℝ} (x : offAxisCasimirOpen C) :
    Real.arctan (Real.tan (tildeAlpha x.1.2)) = tildeAlpha x.1.2 := by
  have hm := mem_admissibleSet_iff.mp
    (mem_admissibleOffAxisOpens_iff.mp (mem_offAxisCasimirOpen_iff.mp x.2).1).1
  exact Real.arctan_tan (by linarith [hm.1, Real.pi_pos]) (by linarith [hm.2.1, Real.pi_pos])
private lemma tendsto_boostParamTraj_of_bounds {C : ℝ} (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C)
    {F : Filter ℝ} {L : ℝ} (hL : 0 ≤ L) {ε_Q : ℝ → ℝ} (hQ : Tendsto ε_Q F (𝓝 0))
    (htan_bd : ∀ τ, |Real.tan (tildeAlpha (boostParamTraj C hC x₀ τ).1.2)| ≤ 4 * ε_Q τ)
    (ha_sq : Tendsto (fun τ ↦ (boostParamTraj C hC x₀ τ).1.1 ^ 2) F (𝓝 (L ^ 2))) :
    Tendsto (fun τ ↦ (boostParamTraj C hC x₀ τ : ℝ × ℝ)) F (𝓝 (L, Real.pi / 4)) := by
  let x := boostParamTraj C hC x₀
  have htan : Tendsto (fun τ ↦ Real.tan (tildeAlpha (x τ).1.2)) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa only [mul_zero] using hQ.const_mul 4)
        (fun _ ↦ abs_nonneg _) htan_bd
  have htilde : Tendsto (fun τ ↦ tildeAlpha (x τ).1.2) F (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero] using
      ((Real.continuous_arctan.tendsto 0).comp htan).congr fun τ ↦ casimir_arctan_tan (x τ)
  have hα : Tendsto (fun τ ↦ (x τ).1.2) F (𝓝 (Real.pi / 4)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := Real.pi / 4)).add htilde).congr
      fun τ ↦ by rw [tildeAlpha_def]; ring
  have ha : Tendsto (fun τ ↦ (x τ).1.1) F (𝓝 L) := by
    have h0 : ∀ τ, 0 ≤ (x τ).1.1 := fun τ ↦ (casimir_admissibleParam (x τ)).a_pos.le
    simpa only [Function.comp_def, Real.sqrt_sq hL] using
      ((Real.continuous_sqrt.tendsto (L ^ 2)).comp ha_sq).congr fun τ ↦ Real.sqrt_sq (h0 τ)
  exact ha.prodMk_nhds hα

/-- Asymptotic limit `(a(τ), α(τ)) → (1 / √2, π / 4)` as `τ → +∞` (`RieSurfKin.tex:604-606`). -/
theorem tendsto_boostParamTraj_atTop (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ (boostParamTraj C hC x₀ τ : ℝ × ℝ)) atTop
      (𝓝 ((Real.sqrt 2)⁻¹, Real.pi / 4)) := by
  let x := boostParamTraj C hC x₀; let T := fun τ ↦ tanhPerim (perimVal (x τ).1.1 (x τ).1.2)
  have hQ := tendsto_QVar_boostParamTraj_atTop C hC x₀
  have hdiff : Tendsto (fun τ ↦ (x τ).1.1 ^ 2 - xMinus (T τ)) atTop (𝓝 0) :=
    tendsto_zero_of_elliptic hQ (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).1.1)
      (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).1.2.1)
      (fun τ ↦ sub_nonneg.mpr (xMinus_le_a_sq (casimir_admissibleParam (x τ))))
      (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).1.2.2)
  refine tendsto_boostParamTraj_of_bounds hC x₀ (inv_nonneg.mpr (Real.sqrt_nonneg 2)) hQ
    (fun τ ↦ by have h := abs_tan_le_four_mul_QVar (casimir_admissibleParam (x τ))
                rwa [AdmissibleParam.αt_def] at h) ?_
  rw [inv_pow, Real.sq_sqrt (by norm_num), ← one_div]
  simpa only [Function.comp_def, add_zero] using ((tendsto_xMinus_nhdsWithin_one.comp
    (tendsto_tanhPerim_boostParamTraj_atTop C hC x₀)).add hdiff).congr fun τ ↦ by dsimp [T]; ring

/-- Asymptotic limit `(a(τ), α(τ)) → (1, π / 4)` as `τ → -∞` (`RieSurfKin.tex:604-606`). -/
theorem tendsto_boostParamTraj_atBot (C : ℝ) (hC : 0 ≤ C) (x₀ : offAxisCasimirOpen C) :
    Tendsto (fun τ ↦ (boostParamTraj C hC x₀ τ : ℝ × ℝ)) atBot (𝓝 (1, Real.pi / 4)) := by
  let x := boostParamTraj C hC x₀; let T := fun τ ↦ tanhPerim (perimVal (x τ).1.1 (x τ).1.2)
  have hQ := tendsto_QPlus_sub_QVar_boostParamTraj_atBot C hC x₀
  have hdiff : Tendsto (fun τ ↦ xPlus (T τ) - (x τ).1.1 ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_elliptic hQ (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).2.1)
      (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).2.2.1)
      (fun τ ↦ sub_nonneg.mpr (a_sq_le_xPlus (casimir_admissibleParam (x τ))))
      (fun τ ↦ (casimir_ellipticAmp_bounds (x τ)).2.2.2)
  refine tendsto_boostParamTraj_of_bounds hC x₀ zero_le_one hQ
    (fun τ ↦ by have h := abs_tan_le_four_mul_QPlus_sub_QVar (casimir_admissibleParam (x τ))
                rwa [AdmissibleParam.αt_def] at h) ?_
  rw [one_pow]
  simpa only [Function.comp_def, sub_zero] using ((tendsto_xPlus_nhdsWithin_one.comp
    (tendsto_tanhPerim_boostParamTraj_atBot C hC x₀)).sub hdiff).congr fun τ ↦ by dsimp [T]; ring

/-! ### 4. Concrete `C = 0` Fig. 4 Witnesses and Classical-vs-Quantum Area Gap -/

/-- Positive-sheet Fig. 4 witness `(4 / 5, π / 3)` lifted to `offAxisCasimirOpen 0`. -/
def posSheetCasimirZero : offAxisCasimirOpen 0 :=
  ⟨posSheetOffAxis.1, mem_offAxisCasimirOpen_zero posSheetOffAxis⟩
@[simp] theorem posSheetCasimirZero_coe : (posSheetCasimirZero : ℝ × ℝ) = (4 / 5, Real.pi / 3) := by
  simp [posSheetCasimirZero]

/-- Negative-sheet Fig. 4 witness `(4 / 5, π / 6)` lifted to `offAxisCasimirOpen 0`. -/
def negSheetCasimirZero : offAxisCasimirOpen 0 :=
  ⟨negSheetOffAxis.1, mem_offAxisCasimirOpen_zero negSheetOffAxis⟩
@[simp] theorem negSheetCasimirZero_coe : (negSheetCasimirZero : ℝ × ℝ) = (4 / 5, Real.pi / 6) := by
  simp [negSheetCasimirZero]

/-- The `C = 0` negative-sheet witness `(4/5, π/6)` is the sheet reflection of `(4/5, π/3)`. -/
theorem negSheetCasimirZero_eq_sheetReflection :
    negSheetCasimirZero = sheetReflectionCasimirOpen 0 posSheetCasimirZero :=
  Subtype.ext (by simp [Prod.ext_iff]; ring)

/-- Fig. 4 synthesis at `C = 0` (`RieSurfKin.tex:582-613`): mirrored `ε = ±1` trajectories at
`(4/5, π/3)` and `(4/5, π/6)` share `J`, `a`, `P`, bounce data, and limits `(1/√2, π/4)`,
`(1, π/4)`. -/
theorem fig4_paired_trajectories_summary :
    sheetSign posSheetCasimirZero.1.2 = 1 ∧ sheetSign negSheetCasimirZero.1.2 = -1 ∧
      (∀ τ : ℝ, (boostParamTraj 0 le_rfl negSheetCasimirZero τ : ℝ × ℝ) =
        (sheetReflectionOffAxisDiffeomorph (offAxisCasimirIncl 0
          (boostParamTraj 0 le_rfl posSheetCasimirZero τ)) : ℝ × ℝ)) ∧
      (∀ τ : ℝ, JForm (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl negSheetCasimirZero τ)) =
        JForm (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl posSheetCasimirZero τ))) ∧
      (∀ τ : ℝ, (boostParamTraj 0 le_rfl negSheetCasimirZero τ).1.1 =
        (boostParamTraj 0 le_rfl posSheetCasimirZero τ).1.1) ∧
      (∀ τ : ℝ, perimVal (boostParamTraj 0 le_rfl negSheetCasimirZero τ).1.1
          (boostParamTraj 0 le_rfl negSheetCasimirZero τ).1.2 = perimVal
          (boostParamTraj 0 le_rfl posSheetCasimirZero τ).1.1
          (boostParamTraj 0 le_rfl posSheetCasimirZero τ).1.2) ∧
      (∀ τ : ℝ, PhiForm (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl negSheetCasimirZero τ)) =
        -PhiForm (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl posSheetCasimirZero τ))) ∧
      (boostHamiltonian 0 (offAxisCasimirIncl 0 negSheetCasimirZero) =
        -boostHamiltonian 0 (offAxisCasimirIncl 0 posSheetCasimirZero)) ∧
      bounceTau 0 (JForm (offAxisCasimirIncl 0 negSheetCasimirZero))
        (PhiForm (offAxisCasimirIncl 0 negSheetCasimirZero)) = bounceTau 0
        (JForm (offAxisCasimirIncl 0 posSheetCasimirZero))
        (PhiForm (offAxisCasimirIncl 0 posSheetCasimirZero)) ∧
      bounceJ 0 (JForm (offAxisCasimirIncl 0 negSheetCasimirZero))
        (PhiForm (offAxisCasimirIncl 0 negSheetCasimirZero)) = bounceJ 0
        (JForm (offAxisCasimirIncl 0 posSheetCasimirZero))
        (PhiForm (offAxisCasimirIncl 0 posSheetCasimirZero)) ∧
      Tendsto (fun τ ↦ (boostParamTraj 0 le_rfl posSheetCasimirZero τ : ℝ × ℝ)) atTop
        (𝓝 ((Real.sqrt 2)⁻¹, Real.pi / 4)) ∧
      Tendsto (fun τ ↦ (boostParamTraj 0 le_rfl negSheetCasimirZero τ : ℝ × ℝ)) atTop
        (𝓝 ((Real.sqrt 2)⁻¹, Real.pi / 4)) ∧
      Tendsto (fun τ ↦ (boostParamTraj 0 le_rfl posSheetCasimirZero τ : ℝ × ℝ)) atBot
        (𝓝 (1, Real.pi / 4)) ∧
      Tendsto (fun τ ↦ (boostParamTraj 0 le_rfl negSheetCasimirZero τ : ℝ × ℝ)) atBot
        (𝓝 (1, Real.pi / 4)) := by
  have hincl : offAxisCasimirIncl 0 negSheetCasimirZero =
      sheetReflectionOffAxisDiffeomorph (offAxisCasimirIncl 0 posSheetCasimirZero) := by
    rw [negSheetCasimirZero_eq_sheetReflection, offAxisCasimirIncl_sheetReflection]
  have htraj (τ : ℝ) : (boostParamTraj 0 le_rfl negSheetCasimirZero τ : ℝ × ℝ) =
      (sheetReflectionOffAxisDiffeomorph (offAxisCasimirIncl 0
        (boostParamTraj 0 le_rfl posSheetCasimirZero τ)) : ℝ × ℝ) := by
    rw [negSheetCasimirZero_eq_sheetReflection, boostParamTraj_sheetReflection]
  have hincl_t (τ : ℝ) : offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl negSheetCasimirZero τ) =
      sheetReflectionOffAxisDiffeomorph
        (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl posSheetCasimirZero τ)) :=
    Subtype.ext (by rw [offAxisCasimirIncl_coe, htraj τ])
  refine ⟨by rw [show posSheetCasimirZero.1.2 = posSheetParam.α by simp, sheetSign_posSheetParam],
    by rw [show negSheetCasimirZero.1.2 = negSheetParam.α by simp, sheetSign_negSheetParam],
    htraj, fun τ ↦ by rw [hincl_t τ, JForm_sheetReflectionOffAxis],
    fun τ ↦ by simpa [offAxisCasimirIncl_coe] using congrArg Prod.fst (htraj τ),
    fun τ ↦ by have h := perimVal_sheetReflectionOffAxis
                 (offAxisCasimirIncl 0 (boostParamTraj 0 le_rfl posSheetCasimirZero τ))
               rwa [← hincl_t τ, offAxisCasimirIncl_coe, offAxisCasimirIncl_coe] at h,
    fun τ ↦ by rw [hincl_t τ, PhiForm_sheetReflectionOffAxis],
    by rw [hincl, boostHamiltonian_sheetReflectionOffAxis],
    by rw [bounceTau_def, bounceTau_def, hincl, JForm_sheetReflectionOffAxis,
      PhiForm_sheetReflectionOffAxis, Real.cos_neg],
    by rw [bounceJ_def, bounceJ_def, hincl, JForm_sheetReflectionOffAxis,
      PhiForm_sheetReflectionOffAxis, Real.sin_neg, Real.cos_neg]; ring_nf,
    tendsto_boostParamTraj_atTop _ _ _, tendsto_boostParamTraj_atTop _ _ _,
    tendsto_boostParamTraj_atBot _ _ _, tendsto_boostParamTraj_atBot _ _ _⟩

/-- Classical-vs-quantum Weil--Petersson area gap (`RieSurfKin.tex:615-631`, eq. (41)):
at `P_reg`, `A_WP(P_reg) = 0` and `J(P_reg) = 0`, below the `j = 1 / 2` spectrum `≥ 2π`. -/
theorem classical_vs_quantum_area_gap :
    areaWP PReg = 0 ∧ areaWP PReg < 2 * Real.pi ∧
      (∀ n : ℕ, areaWP PReg < 4 * Real.pi * ((n : ℝ) + 1 / 2)) ∧
      (∀ v : ketFiniteSpan, ‖(v : DiscreteSeriesHilbert)‖ = 1 → 2 * Real.pi ≤
        (⟪(v : DiscreteSeriesHilbert), (areaWPOp (1 / 2) v : DiscreteSeriesHilbert)⟫_ℂ).re) ∧
      actionJ PReg = 0 ∧ actionJ PReg < 1 / 2 :=
  ⟨areaWP_PReg, areaWPOp_half_min_gt_classical, areaWPOp_half_eigenvalue_gt_classical,
    fun v hv ↦ by simpa [hv] using areaWPOp_half_spectral_lower_bound v,
    actionJ_PReg, actionJ_half_min_gt_classical⟩

end Papers.arxiv_1608_05340
end
