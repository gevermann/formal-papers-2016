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
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.FarYukawaKernelHelpers
import Papers.arxiv_1610_09062.WholeSpaceResolvent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Yukawa Green Operator `greenPotential` (`𝔾`) and Distributional Representation

Green potential `greenPotential` (`𝔾`) for `-Δ + 1` on `ℝ^N` (`N ≥ 3`), including integrability,
distributional fundamental-solution identities, global and local `C¹` and `C^{2,α}` elliptic
regularity, Liouville uniqueness, and distributional representation `u = 𝔾[f] + k Γ₀`, supporting
Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in
sublinear case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsGreenIntegrableAt`, `greenPotential`, `greenPotential_def`, `greenPotential_eq_yukawaConv`,
  `greenPotential_nonneg`, `greenPotential_mono`, `greenPotential_add`, `greenPotential_sub`,
  `greenPotential_const_mul`.
* `isGreenIntegrableAt_of_bdd`, `abs_greenPotential_le_of_bdd`,
  `greenPotential_integrable_of_integrable`, `isGreenIntegrableAt_of_locallyIntegrable_bdd_far`.
* `greenPotential_neg_laplacian_add`, `integral_greenPotential_mul_neg_laplacian_add_of_split`,
  `integral_greenPotential_mul_neg_laplacian_add`, `integral_greenKernel_mul_neg_laplacian_add`.
* `contDiff_one_greenPotential_of_bdd`, `contDiff_two_of_greenPotential_holder`,
  `contDiffOn_one_greenPotential_of_locallyBdd`, `contDiffOn_two_greenPotential_of_locallyHolder`.
* `ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero`,
  `ae_eq_zero_of_integrable_of_integral_mul_neg_laplacian_add_eq_zero`,
  `ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eq. (1.5), Proof of Theorem 1.2): `greenPotential`,
  `ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional`.
* Section 3.2 (Eq. (3.10), Proof of Theorem 1.3):
  `integral_greenPotential_mul_neg_laplacian_add`,
  `contDiffOn_one_greenPotential_of_locallyBdd`, `contDiffOn_two_greenPotential_of_locallyHolder`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Gradient InnerProductSpace Laplacian
  MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal NNReal RealInnerProductSpace

section GreenPotential

private lemma farYukawaKernel_eq_yukawaKernel_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {lam δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : δ ≤ ‖z‖) : farYukawaKernel lam δ z = yukawaKernel lam z := by
  rw [farYukawaKernel_def, radialCutoff_eq_zero_of_norm_ge hδ hz, sub_zero, one_mul]

/-! ### 2. Green Potential `greenPotential` (`𝔾`), Regularity, and Whole-Space Uniqueness -/

/-- Pointwise integrability of the Green potential `𝔾[f](x) = ∫ y, Γ₀(x - y) f(y) dy`. -/
def IsGreenIntegrableAt {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ greenKernel (x - y) * f y) volume

theorem isGreenIntegrableAt_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsGreenIntegrableAt f x ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ greenKernel (x - y) * f y) volume := by
  unfold IsGreenIntegrableAt; rfl

/-- Green potential operator `𝔾[f](x) = ∫ y, Γ₀(x - y) f(y) dy` for `-Δ + 1` on `ℝ^N`. -/
def greenPotential {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin N), greenKernel (x - y) * f y

theorem greenPotential_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    greenPotential f x = ∫ y : EuclideanSpace ℝ (Fin N), greenKernel (x - y) * f y := by
  unfold greenPotential; rfl

theorem greenPotential_eq_yukawaConv {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    greenPotential f x = yukawaConv 1 f x := by
  simp only [greenPotential_def, yukawaConv_def, smul_eq_mul, greenKernel_def]

theorem isGreenIntegrableAt_iff_sub {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsGreenIntegrableAt f x ↔
      Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦ greenKernel z * f (x - z)) volume := by
  rw [isGreenIntegrableAt_iff]
  exact ⟨fun h ↦ by simpa [sub_sub_cancel] using h.comp_sub_left x,
    fun h ↦ by simpa [sub_sub_cancel] using h.comp_sub_left x⟩

theorem greenPotential_eq_sub {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    greenPotential f x = ∫ z : EuclideanSpace ℝ (Fin N), greenKernel z * f (x - z) := by
  rw [greenPotential_def]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : EuclideanSpace ℝ (Fin N) ↦ greenKernel (x - z) * f z)
      volume x).symm

@[simp] theorem isGreenIntegrableAt_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    IsGreenIntegrableAt (0 : EuclideanSpace ℝ (Fin N) → ℝ) x := by simp [isGreenIntegrableAt_iff]

@[simp] theorem greenPotential_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    greenPotential (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by simp [greenPotential_def]

theorem isGreenIntegrableAt_congr_ae {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (h : f₁ =ᵐ[volume] f₂) (hf₁ : IsGreenIntegrableAt f₁ x) :
    IsGreenIntegrableAt f₂ x := by
  rw [isGreenIntegrableAt_iff] at hf₁ ⊢; exact hf₁.congr (h.mono fun _ hy ↦ by simp [hy])

theorem greenPotential_congr_ae {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (h : f₁ =ᵐ[volume] f₂) :
    greenPotential f₁ x = greenPotential f₂ x := by
  simp_rw [greenPotential_def]; exact integral_congr_ae (h.mono fun _ hy ↦ by simp [hy])

theorem greenPotential_nonneg_of_ae {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ∀ᵐ y ∂volume, 0 ≤ f y) : 0 ≤ greenPotential f x := by
  rw [greenPotential_def]
  exact integral_nonneg_of_ae (hf.mono fun _ hy ↦ mul_nonneg (greenKernel_nonneg _) hy)

theorem greenPotential_nonneg {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ∀ y, 0 ≤ f y) : 0 ≤ greenPotential f x :=
  greenPotential_nonneg_of_ae (ae_of_all _ hf)

theorem isGreenIntegrableAt_of_nonneg_le_ae {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁_meas : AEStronglyMeasurable f₁ volume)
    (hf₁_nn : ∀ᵐ y ∂volume, 0 ≤ f₁ y) (hle : ∀ᵐ y ∂volume, f₁ y ≤ f₂ y)
    (hf₂ : IsGreenIntegrableAt f₂ x) : IsGreenIntegrableAt f₁ x := by
  rw [isGreenIntegrableAt_iff] at hf₂ ⊢
  refine hf₂.mono' ((measurable_greenKernel.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf₁_meas) ?_
  filter_upwards [hf₁_nn, hle] with y hy0 hy
  rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg _) hy0)]
  exact mul_le_mul_of_nonneg_left hy (greenKernel_nonneg _)

theorem greenPotential_mono_of_integrable {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁ : IsGreenIntegrableAt f₁ x)
    (hf₂ : IsGreenIntegrableAt f₂ x) (hle : ∀ᵐ y ∂volume, f₁ y ≤ f₂ y) :
    greenPotential f₁ x ≤ greenPotential f₂ x := by
  rw [isGreenIntegrableAt_iff] at hf₁ hf₂; simp_rw [greenPotential_def]
  exact integral_mono_ae hf₁ hf₂
    (hle.mono fun _ hy ↦ mul_le_mul_of_nonneg_left hy (greenKernel_nonneg _))

theorem greenPotential_mono {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁_meas : AEStronglyMeasurable f₁ volume)
    (hf₁_nn : ∀ᵐ y ∂volume, 0 ≤ f₁ y) (hle : ∀ᵐ y ∂volume, f₁ y ≤ f₂ y)
    (hf₂ : IsGreenIntegrableAt f₂ x) : greenPotential f₁ x ≤ greenPotential f₂ x :=
  greenPotential_mono_of_integrable (isGreenIntegrableAt_of_nonneg_le_ae hf₁_meas hf₁_nn hle hf₂)
    hf₂ hle

theorem isGreenIntegrableAt_add {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁ : IsGreenIntegrableAt f₁ x)
    (hf₂ : IsGreenIntegrableAt f₂ x) : IsGreenIntegrableAt (f₁ + f₂) x := by
  rw [isGreenIntegrableAt_iff] at hf₁ hf₂ ⊢
  exact (hf₁.add hf₂).congr (ae_of_all _ fun y ↦ by simp only [Pi.add_apply, mul_add])

theorem greenPotential_add {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁ : IsGreenIntegrableAt f₁ x)
    (hf₂ : IsGreenIntegrableAt f₂ x) :
    greenPotential (f₁ + f₂) x = greenPotential f₁ x + greenPotential f₂ x := by
  rw [isGreenIntegrableAt_iff] at hf₁ hf₂; simp_rw [greenPotential_def, Pi.add_apply, mul_add]
  exact integral_add hf₁ hf₂

theorem isGreenIntegrableAt_const_mul {N : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : IsGreenIntegrableAt f x) :
    IsGreenIntegrableAt (fun y ↦ c * f y) x := by
  rw [isGreenIntegrableAt_iff] at hf ⊢; simpa only [mul_left_comm] using hf.const_mul c

theorem greenPotential_const_mul {N : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    greenPotential (fun y ↦ c * f y) x = c * greenPotential f x := by
  simp_rw [greenPotential_def, mul_left_comm]; exact integral_const_mul c _

theorem isGreenIntegrableAt_neg {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : IsGreenIntegrableAt f x) : IsGreenIntegrableAt (-f) x := by
  rw [isGreenIntegrableAt_iff] at hf ⊢; exact hf.neg.congr (ae_of_all _ fun y ↦ by simp)

theorem isGreenIntegrableAt_sub {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁ : IsGreenIntegrableAt f₁ x)
    (hf₂ : IsGreenIntegrableAt f₂ x) : IsGreenIntegrableAt (f₁ - f₂) x := by
  simpa only [sub_eq_add_neg] using isGreenIntegrableAt_add hf₁ (isGreenIntegrableAt_neg hf₂)

theorem greenPotential_sub {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf₁ : IsGreenIntegrableAt f₁ x)
    (hf₂ : IsGreenIntegrableAt f₂ x) :
    greenPotential (f₁ - f₂) x = greenPotential f₁ x - greenPotential f₂ x := by
  rw [isGreenIntegrableAt_iff] at hf₁ hf₂; simp_rw [greenPotential_def, Pi.sub_apply, mul_sub]
  exact integral_sub hf₁ hf₂

theorem isGreenIntegrableAt_of_bdd {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ᵐ y ∂volume, |f y| ≤ M)
    (x : EuclideanSpace ℝ (Fin N)) : IsGreenIntegrableAt f x := by
  rw [isGreenIntegrableAt_iff]
  have hk := integrable_greenKernel.comp_sub_left x
  refine (hk.mul_const M).mono' (hk.aestronglyMeasurable.mul hf_meas) ?_
  filter_upwards [hM] with y hy
  rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (greenKernel_nonneg _)

theorem abs_greenPotential_le_of_bdd {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂volume, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin N)) : |greenPotential f x| ≤ M := by
  rw [greenPotential_eq_yukawaConv]
  have hM' : ∀ᵐ y ∂volume, ‖f y‖ ≤ M := hM.mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy
  simpa using norm_yukawaConv_le (E := EuclideanSpace ℝ (Fin N)) one_pos hM' x

private lemma integrable_mul_of_loc {N : ℕ} {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrable u volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ u x * ψ x) volume :=
  (hu.integrable_smul_right_of_hasCompactSupport hψ hψc).congr
    (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])

theorem greenPotential_integrable_of_integrable {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f volume) :
    (∀ᵐ x ∂volume, IsGreenIntegrableAt f x) ∧ Integrable (greenPotential f) volume ∧
    (∫ x, |greenPotential f x| ≤ ∫ y, |f y|) ∧ (∫ x, greenPotential f x = ∫ y, f y) := by
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      greenKernel (p.1 - p.2) * f p.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        greenKernel (p.1 - p.2) * f p.2) (volume.prod volume) :=
      (measurable_greenKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin N),
        (∫⁻ x : EuclideanSpace ℝ (Fin N), ‖greenKernel (x - y) * f y‖ₑ) =
          ‖f y‖ₑ * ∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ := fun y ↦ by
      simp_rw [eNorm_mul, mul_comm (‖greenKernel _‖ₑ) (‖f y‖ₑ)]
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      congr 1; exact lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel z‖ₑ) y
    simp_rw [hinner]; rw [lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hf.2 (integrable_greenKernel (N := N)).2
  have hae : ∀ᵐ x ∂volume, IsGreenIntegrableAt f x := by
    filter_upwards [hprod.prod_right_ae] with x hx; rwa [isGreenIntegrableAt_iff]
  have hint_pot : Integrable (greenPotential f) volume := by
    simpa only [funext (greenPotential_def f)] using hprod.integral_prod_left
  have hint_eq : ∫ x, greenPotential f x = ∫ y, f y := by
    calc ∫ x, greenPotential f x = ∫ x, ∫ y, greenKernel (x - y) * f y :=
          integral_congr_ae (ae_of_all _ fun x ↦ greenPotential_def f x)
      _ = ∫ y, ∫ x, greenKernel (x - y) * f y := integral_integral_swap hprod
      _ = ∫ y, f y := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [integral_mul_const, integral_sub_right_eq_self (greenKernel (N := N)) y,
            integral_greenKernel, one_mul])
  have habs_le : ∫ x, |greenPotential f x| ≤ ∫ y, |f y| := by
    calc ∫ x, |greenPotential f x| ≤ ∫ x, ∫ y, greenKernel (x - y) * |f y| := by
          refine integral_mono_ae hint_pot.abs (hprod.norm.integral_prod_left.congr
            (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _),
                Real.norm_eq_abs]))) ?_
          filter_upwards [hae] with x _
          calc |greenPotential f x| = ‖∫ y, greenKernel (x - y) * f y‖ := by
                rw [greenPotential_def, Real.norm_eq_abs]
            _ ≤ ∫ y, ‖greenKernel (x - y) * f y‖ := norm_integral_le_integral_norm _
            _ = ∫ y, greenKernel (x - y) * |f y| := integral_congr_ae (ae_of_all _ fun y ↦ by
                dsimp only; rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _),
                  Real.norm_eq_abs])
      _ = ∫ y, |f y| := by
          have hprod_abs : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              greenKernel (p.1 - p.2) * |f p.2|) (volume.prod volume) :=
            hprod.norm.congr (ae_of_all _ fun p ↦ by
              dsimp only; rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _),
                Real.norm_eq_abs])
          rw [integral_integral_swap hprod_abs]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [integral_mul_const,
              integral_sub_right_eq_self (greenKernel (N := N)) y, integral_greenKernel, one_mul])
  exact ⟨hae, hint_pot, habs_le, hint_eq⟩

private lemma exists_split_integrable_bdd_of_bdd_far {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M) :
    ∃ (f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ) (M : ℝ),
      (∀ y, f y = f₁ y + f₂ y) ∧ Integrable f₁ volume ∧
      AEStronglyMeasurable f₂ volume ∧ (∀ᵐ y ∂volume, |f₂ y| ≤ M) := by
  obtain ⟨R, M, hM⟩ := hf_far
  let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (max R 1)
  refine ⟨B.indicator f, Bᶜ.indicator f, max M 0, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy],
    (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 (max R 1))).integrable_indicator
      measurableSet_closedBall,
    hf_loc.aestronglyMeasurable.indicator measurableSet_closedBall.compl, ?_⟩
  filter_upwards [hM] with y hy
  by_cases hyB : y ∈ B
  · simp [hyB]
  · rw [indicator_of_mem (Set.mem_compl hyB)]
    exact (hy ((le_max_left R 1).trans (by
      simpa [B, mem_closedBall_zero_iff, not_le] using hyB : max R 1 < ‖y‖).le)).trans
      (le_max_left _ _)

theorem greenPotential_neg_laplacian_add {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin N)) : greenPotential (fun y ↦ -Δ φ y + φ y) x = φ x := by
  rw [greenPotential_def]; exact greenPotential_neg_laplacian_add_aux hφ hφc x

theorem contDiff_one_greenPotential_of_bdd {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ᵐ y ∂volume, |f y| ≤ M) :
    ContDiff ℝ 1 (greenPotential f) := by
  rw [show greenPotential f = yukawaConv 1 f from funext (greenPotential_eq_yukawaConv f)]
  have hM' : ∀ᵐ y ∂volume, ‖f y‖ ≤ M := hM.mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy
  obtain ⟨_, _, hY1⟩ := exists_hasFDerivAt_yukawaConv (E := EuclideanSpace ℝ (Fin N))
  obtain ⟨hfd, _, _⟩ := hY1 one_pos hf_meas hM'
  obtain ⟨C, hC_pos, hY2⟩ := exists_norm_fderiv_yukawaConv_sub_le (E := EuclideanSpace ℝ (Fin N))
  have hM0 : 0 ≤ M := by obtain ⟨y, hy⟩ := hM'.exists; exact (norm_nonneg _).trans hy
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hfd x).differentiableAt, Metric.continuous_iff.mpr fun x ε hε ↦ ?_⟩
  let K : ℝ := C * 1 ^ (-1 / 2 : ℝ) * M + 1
  have hK : 0 < K := by positivity
  refine ⟨(ε / K) ^ 2, by positivity, fun y hy ↦ ?_⟩
  have hhol := hY2 one_pos hf_meas hM' y x
  have hpow : ‖y - x‖ ^ (1 / 2 : ℝ) < ε / K := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by positivity)).mpr (by simpa [dist_eq_norm] using hy)
  calc dist (fderiv ℝ (yukawaConv 1 f) y) (fderiv ℝ (yukawaConv 1 f) x)
      = ‖fderiv ℝ (yukawaConv 1 f) y - fderiv ℝ (yukawaConv 1 f) x‖ := dist_eq_norm _ _
    _ ≤ (C * 1 ^ (-1 / 2 : ℝ) * M) * ‖y - x‖ ^ (1 / 2 : ℝ) := hhol
    _ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hpow hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma integral_greenPotential_mul_eq_of_prod {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hprod : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      greenKernel (p.1 - p.2) * f p.2 * (-Δ φ p.1 + φ p.1)) (volume.prod volume)) :
    ∫ x : EuclideanSpace ℝ (Fin N), greenPotential f x * (-Δ φ x + φ x) =
      ∫ y : EuclideanSpace ℝ (Fin N), f y * φ y := by
  calc ∫ x, greenPotential f x * (-Δ φ x + φ x)
      = ∫ x, ∫ y, greenKernel (x - y) * f y * (-Δ φ x + φ x) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [greenPotential_def, ← integral_mul_const])
    _ = ∫ y, ∫ x, greenKernel (x - y) * f y * (-Δ φ x + φ x) := integral_integral_swap hprod
    _ = ∫ y, f y * ∫ x, greenKernel (y - x) * (-Δ φ x + φ x) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; simp_rw [mul_comm (greenKernel _) (f y), mul_assoc, integral_const_mul,
            greenKernel_sub_comm _ y])
    _ = ∫ y, f y * φ y := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [greenPotential_neg_laplacian_add_aux hφ hφc y])

theorem integral_greenPotential_mul_neg_laplacian_add_of_split {N : ℕ}
    {f f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hf_eq : ∀ y, f y = f₁ y + f₂ y) (hf₁ : Integrable f₁ volume)
    (hf₂_meas : AEStronglyMeasurable f₂ volume) (hf₂_bdd : ∀ᵐ y ∂volume, |f₂ y| ≤ M)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin N), greenPotential f x * (-Δ φ x + φ x) =
      ∫ y : EuclideanSpace ℝ (Fin N), f y * φ y := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -Δ φ x + φ x
  have hg_cont : Continuous g := hφ.continuous_laplacian.neg.add hφ.continuous
  have hg_supp : HasCompactSupport g := hφc.laplacian.neg.add hφc
  obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hk_meas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      greenKernel (p.1 - p.2)) (volume.prod volume) :=
    (measurable_greenKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hprod1 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      greenKernel (p.1 - p.2) * f₁ p.2 * g p.1) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        greenKernel (p.1 - p.2) * f₁ p.2 * g p.1) (volume.prod volume) :=
      (hk_meas.mul (hf₁.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
        (hg_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
    refine (lintegral_mono (g := fun y ↦ ‖f₁ y‖ₑ * ENNReal.ofReal C *
      ∫⁻ z, ‖greenKernel (N := N) z‖ₑ) fun y ↦ ?_).trans_lt ?_
    · refine (lintegral_mono (g := fun x ↦
        (‖f₁ y‖ₑ * ENNReal.ofReal C) * ‖greenKernel (N := N) (x - y)‖ₑ) fun x ↦ ?_).trans_eq ?_
      · rw [eNorm_mul, eNorm_mul]
        calc ‖greenKernel (x - y)‖ₑ * ‖f₁ y‖ₑ * ‖g x‖ₑ =
              ‖f₁ y‖ₑ * ‖g x‖ₑ * ‖greenKernel (x - y)‖ₑ := by ring
          _ ≤ ‖f₁ y‖ₑ * ENNReal.ofReal C * ‖greenKernel (x - y)‖ₑ := by
              gcongr; rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hC x)
      · rw [lintegral_const_mul' (‖f₁ y‖ₑ * ENNReal.ofReal C) (fun x ↦ ‖greenKernel (x - y)‖ₑ)
          (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
        congr 1; exact lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel (N := N) z‖ₑ) y
    · simp_rw [mul_assoc, lintegral_mul_const'' _ hf₁.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top hf₁.2
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrable_greenKernel (N := N)).2)
  have hprod2 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      greenKernel (p.1 - p.2) * f₂ p.2 * g p.1) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        greenKernel (p.1 - p.2) * f₂ p.2 * g p.1) (volume.prod volume) :=
      (hk_meas.mul (hf₂_meas.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
        (hg_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    refine (lintegral_mono (g := fun x ↦ ‖g x‖ₑ * ENNReal.ofReal M *
      ∫⁻ z, ‖greenKernel (N := N) z‖ₑ) fun x ↦ ?_).trans_lt ?_
    · refine (lintegral_mono_ae (g := fun y ↦
        (‖g x‖ₑ * ENNReal.ofReal M) * ‖greenKernel (N := N) (x - y)‖ₑ)
        (hf₂_bdd.mono fun y hy ↦ ?_)).trans_eq ?_
      · rw [eNorm_mul, eNorm_mul]
        calc ‖greenKernel (x - y)‖ₑ * ‖f₂ y‖ₑ * ‖g x‖ₑ =
              ‖g x‖ₑ * ‖f₂ y‖ₑ * ‖greenKernel (x - y)‖ₑ := by ring
          _ ≤ ‖g x‖ₑ * ENNReal.ofReal M * ‖greenKernel (x - y)‖ₑ := by
              gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hy
      · rw [lintegral_const_mul' (‖g x‖ₑ * ENNReal.ofReal M) (fun y ↦ ‖greenKernel (x - y)‖ₑ)
          (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
        congr 1; exact lintegral_sub_left_eq_self (fun z ↦ ‖greenKernel (N := N) z‖ₑ) x
    · simp_rw [mul_assoc, lintegral_mul_const'' _ hg_cont.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top (hg_cont.integrable_of_hasCompactSupport hg_supp).2
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrable_greenKernel (N := N)).2)
  obtain ⟨hae1, hint1, _, _⟩ := greenPotential_integrable_of_integrable hf₁
  have hae2 : ∀ x, IsGreenIntegrableAt f₂ x := isGreenIntegrableAt_of_bdd hf₂_meas hf₂_bdd
  have hgf1 : Integrable (fun x ↦ greenPotential f₁ x * g x) volume :=
    integrable_mul_of_loc hint1.locallyIntegrable hg_cont hg_supp
  have hgf2 : Integrable (fun x ↦ greenPotential f₂ x * g x) volume :=
    integrable_mul_of_loc
      (contDiff_one_greenPotential_of_bdd hf₂_meas hf₂_bdd).continuous.locallyIntegrable
      hg_cont hg_supp
  have hf1φ : Integrable (fun y ↦ f₁ y * φ y) volume :=
    integrable_mul_of_loc hf₁.locallyIntegrable hφ.continuous hφc
  have hf2φ : Integrable (fun y ↦ f₂ y * φ y) volume :=
    ((hφ.continuous.integrable_of_hasCompactSupport hφc).norm.const_mul (max M 0)).mono'
      (hf₂_meas.mul hφ.continuous.aestronglyMeasurable) (hf₂_bdd.mono fun y hy ↦ by
        rw [norm_mul]
        have hy_le : ‖f₂ y‖ ≤ M := by simpa [Real.norm_eq_abs] using hy
        exact mul_le_mul_of_nonneg_right (hy_le.trans (le_max_left _ _)) (norm_nonneg _))
  have hpot_ae : (fun x ↦ greenPotential f x * g x) =ᵐ[volume]
      fun x ↦ greenPotential f₁ x * g x + greenPotential f₂ x * g x :=
    hae1.mono fun x hx1 ↦ by
      dsimp only
      rw [show f = f₁ + f₂ from funext hf_eq, greenPotential_add hx1 (hae2 x), add_mul]
  rw [integral_congr_ae hpot_ae, integral_add hgf1 hgf2,
    show (fun y ↦ f y * φ y) = fun y ↦ f₁ y * φ y + f₂ y * φ y from
      funext fun y ↦ by rw [hf_eq y, add_mul],
    integral_add hf1φ hf2φ, integral_greenPotential_mul_eq_of_prod hφ hφc hprod1,
    integral_greenPotential_mul_eq_of_prod hφ hφc hprod2]

theorem integral_greenPotential_mul_neg_laplacian_add {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin N), greenPotential f x * (-Δ φ x + φ x) =
      ∫ y : EuclideanSpace ℝ (Fin N), f y * φ y := by
  obtain ⟨f₁, f₂, M, hf_eq, hf₁, hf₂_meas, hf₂_bdd⟩ :=
    exists_split_integrable_bdd_of_bdd_far hf_loc hf_far
  exact integral_greenPotential_mul_neg_laplacian_add_of_split hf_eq hf₁ hf₂_meas hf₂_bdd hφ hφc

theorem isGreenIntegrableAt_of_locallyIntegrable_bdd_far {N : ℕ} (hN : 3 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    (hf_bdd_U : ∀ x ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ᵐ y ∂volume.restrict (ball x r), |f y| ≤ C)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) : IsGreenIntegrableAt f x := by
  obtain ⟨R, M, hM⟩ := hf_far; obtain ⟨r, hr, C, hC⟩ := hf_bdd_U x hx
  let R₀ : ℝ := max R (‖x‖ + r); let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R₀
  have hk := integrable_greenKernel.comp_sub_left x
  have h_in : IntegrableOn (fun y ↦ greenKernel (x - y) * f y) (ball x r) volume := by
    refine (hk.integrableOn.mul_const C).mono' (hk.aestronglyMeasurable.restrict.mul
      hf_loc.aestronglyMeasurable.restrict) (hC.mono fun y hy ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hy (greenKernel_nonneg _)
  have h_mid : IntegrableOn (fun y ↦ greenKernel (x - y) * f y) (B \ ball x r) volume := by
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    refine (((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).mono_set
      Set.sdiff_subset).norm.const_mul (newtonianConst N * r ^ (2 - (N : ℝ)))).mono'
      (hk.aestronglyMeasurable.restrict.mul hf_loc.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball)] with y hy
    have hK_bd : greenKernel (x - y) ≤ newtonianConst N * r ^ (2 - (N : ℝ)) :=
      (greenKernel_le_newtonianKernel hN (x - y)).trans (by
        rw [newtonianKernel_eq_newtonianConst_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (by
          have h1 := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at h1; exact h1)
          (by linarith)) (newtonianConst_pos hN).le)
    rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
  have h_far : IntegrableOn (fun y ↦ greenKernel (x - y) * f y) Bᶜ volume := by
    refine (hk.integrableOn.mul_const (max M 0)).mono'
      (hk.aestronglyMeasurable.restrict.mul hf_loc.aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' measurableSet_closedBall.compl]
    filter_upwards [hM] with y hy hyB
    have hyB' : R₀ < ‖y‖ := by simpa [B, mem_closedBall_zero_iff, not_le] using hyB
    rw [norm_mul, Real.norm_of_nonneg (greenKernel_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hy ((le_max_left R _).trans hyB'.le)).trans (le_max_left M 0))
      (greenKernel_nonneg _)
  have hunion : (ball x r ∪ (B \ ball x r)) ∪ Bᶜ = univ := by
    ext y; by_cases hyB : y ∈ B <;> by_cases hyb : y ∈ ball x r <;> simp [hyB, hyb]
  rw [isGreenIntegrableAt_iff, ← integrableOn_univ, ← hunion]; exact (h_in.union h_mid).union h_far

theorem contDiff_two_of_greenPotential_holder {N : ℕ} (_hN : 3 ≤ N) {α : ℝ≥0}
    (hα₀ : 0 < α) (_hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : ℝ≥0} (hH : HolderWith H α f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    ContDiff ℝ 2 (greenPotential f) ∧
    ∀ x : EuclideanSpace ℝ (Fin N), -Δ (greenPotential f) x + greenPotential f x = f x := by
  rw [show greenPotential f = yukawaConv 1 f from funext (greenPotential_eq_yukawaConv f)]
  exact contDiff_two_yukawaConv_of_holderWith hα₀ hH hM

private lemma integrable_yukawa_abs_of_ball_zero {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    (hf_zero : ∀ y ∈ ball x₀ r, f y = 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      yukawaKernel (1 / 4) (x₀ - y) * |f y|) volume := by
  obtain ⟨R, M, hM⟩ := hf_far
  let R₀ : ℝ := max R (‖x₀‖ + r); let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R₀
  have hyuk := (integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin N))
    (lam := (1 / 4 : ℝ)) (by norm_num)).comp_sub_left x₀
  have h_ball : IntegrableOn (fun y ↦ yukawaKernel (1 / 4) (x₀ - y) * |f y|)
      (ball x₀ r) volume :=
    (integrableOn_zero (μ := volume) (s := ball x₀ r)).congr_fun
      (fun y hy ↦ by simp [hf_zero y hy]) measurableSet_ball
  have h_mid : IntegrableOn (fun y ↦ yukawaKernel (1 / 4) (x₀ - y) * |f y|)
      (B \ ball x₀ r) volume := by
    have hfar_c : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
        farYukawaKernel (1 / 4 : ℝ) (r / 2) (x₀ - y)) :=
      (contDiff_farYukawaKernel (E := EuclideanSpace ℝ (Fin N)) (lam := (1 / 4 : ℝ))
        (by norm_num) (half_pos hr)).continuous.comp (continuous_const.sub continuous_id)
    obtain ⟨C₀, hC₀⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀).exists_bound_of_continuousOn
        hfar_c.continuousOn
    refine (((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).mono_set
      Set.sdiff_subset).norm.const_mul C₀).mono'
      (hyuk.aestronglyMeasurable.restrict.mul hf_loc.aestronglyMeasurable.norm.restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball)] with y hy
    have hy_ge : r / 2 ≤ ‖x₀ - y‖ := by
      have h1 := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at h1; linarith
    have hky : yukawaKernel (1 / 4) (x₀ - y) ≤ C₀ := by
      rw [← farYukawaKernel_eq_yukawaKernel_of_norm_ge (half_pos hr) hy_ge]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₀ y hy.1)
    rw [norm_mul, Real.norm_of_nonneg (yukawaKernel_nonneg _ _), Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg hky le_rfl (yukawaKernel_nonneg _ _) (abs_nonneg _)
  have h_far : IntegrableOn (fun y ↦ yukawaKernel (1 / 4) (x₀ - y) * |f y|) Bᶜ volume := by
    refine (hyuk.integrableOn.mul_const (max M 0)).mono'
      (hyuk.aestronglyMeasurable.restrict.mul hf_loc.aestronglyMeasurable.norm.restrict) ?_
    rw [ae_restrict_iff' measurableSet_closedBall.compl]
    filter_upwards [hM] with y hy hyB
    have hyB' : R₀ < ‖y‖ := by simpa [B, mem_closedBall_zero_iff, not_le] using hyB
    rw [norm_mul, Real.norm_of_nonneg (yukawaKernel_nonneg _ _), Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left ((hy ((le_max_left R _).trans hyB'.le)).trans (le_max_left M 0))
      (yukawaKernel_nonneg _ _)
  have hunion : (ball x₀ r ∪ (B \ ball x₀ r)) ∪ Bᶜ = univ := by
    ext y; by_cases hyB : y ∈ B <;> by_cases hyb : y ∈ ball x₀ r <;> simp [hyB, hyb]
  rw [← integrableOn_univ, ← hunion]; exact (h_ball.union h_mid).union h_far

private def farK (N : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ := farYukawaKernel 1 δ x
private def farG (N : ℕ) (δ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ := farK N δ (x - y) * f y
private def farD₁ (N : ℕ) (δ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  f y • fderiv ℝ (farK N δ) (x - y)
private def farD₂ (N : ℕ) (δ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
  f y • fderiv ℝ (fderiv ℝ (farK N δ)) (x - y)

private lemma far_greenPotential_hasFDeriv1 {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : ρ ≤ δ / 8)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hyuk_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      yukawaKernel (1 / 4) (x₀ - y) * |f y|) volume) :
    (∀ x ∈ ball x₀ ρ, Integrable (farG N δ f x) volume) ∧
    (∀ x ∈ ball x₀ ρ, HasFDerivAt (fun z ↦ ∫ y, farG N δ f z y) (∫ y, farD₁ N δ f x y) x) := by
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (farK N δ) := contDiff_farYukawaKernel one_pos hδ
  have hK_cd2 : ContDiff ℝ 2 (farK N δ) := hK_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  obtain ⟨C0, _, hC0⟩ :=
    exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := EuclideanSpace ℝ (Fin N)) 0
  obtain ⟨C1, _, hC1⟩ :=
    exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := EuclideanSpace ℝ (Fin N)) 1
  have hx_norm : ∀ x ∈ ball x₀ ρ, ‖x - x₀‖ ≤ δ / 8 := fun x hx ↦
    (mem_ball_iff_norm.mp hx).le.trans hρ
  have hbd0 : ∀ x ∈ ball x₀ ρ, ∀ y, |farK N δ (x - y)| ≤ C0 * yukawaKernel (1 / 4) (x₀ - y) :=
    fun x hx y ↦ by
    have h := hC0 one_pos hδ (z := x₀ - y) (w := x - x₀) (hx_norm x hx)
    rwa [show (x₀ - y) + (x - x₀) = x - y by abel, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs, pow_zero, mul_one] at h
  have hbd1 : ∀ x ∈ ball x₀ ρ, ∀ y,
      ‖farD₁ N δ f x y‖ ≤ C1 * δ⁻¹ * yukawaKernel (1 / 4) (x₀ - y) * |f y| :=
    fun x hx y ↦ by
      have h := hC1 one_pos hδ (z := x₀ - y) (w := x - x₀) (hx_norm x hx)
      rw [show (x₀ - y) + (x - x₀) = x - y by abel, pow_one, norm_iteratedFDeriv_one] at h
      rw [farD₁, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hG_meas : ∀ x, AEStronglyMeasurable (farG N δ f x) volume := fun x ↦
    ((hK_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hf_loc.aestronglyMeasurable
  have hD₁_meas : ∀ x, AEStronglyMeasurable (farD₁ N δ f x) volume := fun x ↦
    hf_loc.aestronglyMeasurable.smul
      (((hK_cd2.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hG_int : ∀ x ∈ ball x₀ ρ, Integrable (farG N δ f x) volume := fun x hx ↦
    (hyuk_int.const_mul C0).mono' (hG_meas x) (ae_of_all _ fun y ↦ by
      rw [farG, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hbd0 x hx y) (abs_nonneg _)).trans_eq (by ring))
  refine ⟨hG_int, fun x hx ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hx)
    (Eventually.of_forall hG_meas) (hG_int x hx) (hD₁_meas x) (ae_of_all _ fun y z hz ↦ hbd1 z hz y)
    ((hyuk_int.const_mul (C1 * δ⁻¹)).congr (ae_of_all _ fun _ ↦ by ring))
    (ae_of_all _ fun y z _ ↦ by
      have hk1 := (((hK_cd.differentiable (by simp)) (z - y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)).const_smul (f y)
      rw [show (fun z ↦ farG N δ f z y) = f y • (farK N δ ∘ fun x ↦ x - y) from
        funext fun _ ↦ mul_comm _ _]
      exact hk1.congr_fderiv (by simp [farD₁, ContinuousLinearMap.comp_id]))⟩

private lemma far_greenPotential_hasFDeriv2 {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : ρ ≤ δ / 8)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hyuk_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      yukawaKernel (1 / 4) (x₀ - y) * |f y|) volume) :
    (∀ x ∈ ball x₀ ρ, Integrable (farD₂ N δ f x) volume) ∧
    (∀ x ∈ ball x₀ ρ, HasFDerivAt (fun z ↦ ∫ y, farD₁ N δ f z y) (∫ y, farD₂ N δ f x y) x) ∧
    ContinuousOn (fun x ↦ ∫ y, farD₂ N δ f x y) (ball x₀ ρ) := by
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (farK N δ) := contDiff_farYukawaKernel one_pos hδ
  have hK_cd2 : ContDiff ℝ 2 (farK N δ) := hK_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hK_cd1 : ContDiff ℝ 1 (fderiv ℝ (farK N δ)) := hK_cd2.fderiv_right (by norm_num)
  obtain ⟨C1, _, hC1⟩ :=
    exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := EuclideanSpace ℝ (Fin N)) 1
  obtain ⟨C2, _, hC2⟩ :=
    exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := EuclideanSpace ℝ (Fin N)) 2
  have hx_norm : ∀ x ∈ ball x₀ ρ, ‖x - x₀‖ ≤ δ / 8 := fun x hx ↦
    (mem_ball_iff_norm.mp hx).le.trans hρ
  have hbd1 : ∀ x ∈ ball x₀ ρ, ∀ y,
      ‖farD₁ N δ f x y‖ ≤ C1 * δ⁻¹ * yukawaKernel (1 / 4) (x₀ - y) * |f y| :=
    fun x hx y ↦ by
      have h := hC1 one_pos hδ (z := x₀ - y) (w := x - x₀) (hx_norm x hx)
      rw [show (x₀ - y) + (x - x₀) = x - y by abel, pow_one, norm_iteratedFDeriv_one] at h
      rw [farD₁, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hbd2 : ∀ x ∈ ball x₀ ρ, ∀ y,
      ‖farD₂ N δ f x y‖ ≤ C2 * δ⁻¹ ^ 2 * yukawaKernel (1 / 4) (x₀ - y) * |f y| :=
    fun x hx y ↦ by
      have h := hC2 one_pos hδ (z := x₀ - y) (w := x - x₀) (hx_norm x hx)
      rw [show (x₀ - y) + (x - x₀) = x - y by abel,
        ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
      rw [farD₂, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hD₁_meas : ∀ x, AEStronglyMeasurable (farD₁ N δ f x) volume := fun x ↦
    hf_loc.aestronglyMeasurable.smul
      (((hK_cd2.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hD₂_meas : ∀ x, AEStronglyMeasurable (farD₂ N δ f x) volume := fun x ↦
    hf_loc.aestronglyMeasurable.smul ((hK_cd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hD₁_int : ∀ x ∈ ball x₀ ρ, Integrable (farD₁ N δ f x) volume :=
    fun x hx ↦ (hyuk_int.const_mul (C1 * δ⁻¹)).mono' (hD₁_meas x)
      (ae_of_all _ fun y ↦ (hbd1 x hx y).trans_eq (by ring))
  have hD₂_int : ∀ x ∈ ball x₀ ρ, Integrable (farD₂ N δ f x) volume :=
    fun x hx ↦ (hyuk_int.const_mul (C2 * δ⁻¹ ^ 2)).mono' (hD₂_meas x)
      (ae_of_all _ fun y ↦ (hbd2 x hx y).trans_eq (by ring))
  have hD₂_pt : ∀ y, Continuous (fun x ↦ farD₂ N δ f x y) := fun y ↦ by
    dsimp only [farD₂]
    exact (continuous_const (y := f y)).smul ((hK_cd1.continuous_fderiv one_ne_zero).comp
      (continuous_id.sub continuous_const))
  refine ⟨hD₂_int, fun x hx ↦
      hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hx)
      (Eventually.of_forall hD₁_meas) (hD₁_int x hx) (hD₂_meas x)
      (ae_of_all _ fun y z hz ↦ hbd2 z hz y)
      ((hyuk_int.const_mul (C2 * δ⁻¹ ^ 2)).congr
        (ae_of_all _ fun _ ↦ by ring))
      (ae_of_all _ fun y z _ ↦ by
        have hk2 := (((hK_cd1.differentiable one_ne_zero) (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)).const_smul (f y)
        exact hk2.congr_fderiv (by simp [farD₂, ContinuousLinearMap.comp_id])),
    continuousOn_of_dominated
      (bound := fun y ↦ C2 * δ⁻¹ ^ 2 * yukawaKernel (1 / 4) (x₀ - y) * |f y|)
      (fun x _ ↦ hD₂_meas x) (fun x hx ↦ ae_of_all _ fun y ↦ hbd2 x hx y)
      ((hyuk_int.const_mul (C2 * δ⁻¹ ^ 2)).congr
        (ae_of_all _ fun _ ↦ by ring))
      (ae_of_all _ fun y ↦ (hD₂_pt y).continuousOn)⟩

private lemma contDiffOn_far_greenPotential {N : ℕ} (_ : 3 ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    (hf_zero : ∀ y ∈ ball x₀ r, f y = 0) :
    ContDiffOn ℝ 2 (greenPotential f) (ball x₀ (r / 32)) ∧
    ∀ x ∈ ball x₀ (r / 32), -Δ (greenPotential f) x + greenPotential f x = 0 := by
  let δ : ℝ := r / 4; have hδ : 0 < δ := by positivity
  let ρ : ℝ := r / 32; have hρ : ρ ≤ δ / 8 := by dsimp [δ, ρ]; linarith
  have hyuk_int := integrable_yukawa_abs_of_ball_zero hr hf_loc hf_far hf_zero
  obtain ⟨hG_int, hf_diff1⟩ := far_greenPotential_hasFDeriv1 hδ hρ hf_loc hyuk_int
  obtain ⟨hD₂_int, hf_diff2, hD₂_cont⟩ := far_greenPotential_hasFDeriv2 hδ hρ hf_loc hyuk_int
  have hI_cd1 : ContDiffOn ℝ 1 (fun z ↦ ∫ y, farD₁ N δ f z y) (ball x₀ ρ) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx ↦ (hf_diff2 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp),
      contDiffOn_zero.mpr (hD₂_cont.congr fun x hx ↦ (hf_diff2 x hx).fderiv)⟩
  have hI_cd2 : ContDiffOn ℝ 2 (fun z ↦ ∫ y, farG N δ f z y) (ball x₀ ρ) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx ↦ (hf_diff1 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp),
      hI_cd1.congr fun x hx ↦ (hf_diff1 x hx).fderiv⟩
  have hG_eq : ∀ x ∈ ball x₀ ρ, ∀ y, greenKernel (x - y) * f y = farG N δ f x y := fun x hx y ↦ by
    by_cases hy : y ∈ ball x₀ r
    · simp [farG, hf_zero y hy]
    · have hy_ge : r ≤ ‖x₀ - y‖ := by rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hy; exact hy
      have hx_lt : ‖x - x₀‖ < ρ := mem_ball_iff_norm.mp hx
      have hxy_ge : δ ≤ ‖x - y‖ := by
        have htri := norm_add_le (x₀ - x) (x - y)
        rw [show (x₀ - x) + (x - y) = x₀ - y by abel, norm_sub_rev x₀ x] at htri
        dsimp [δ, ρ] at hx_lt ⊢; linarith
      simp only [farG, farK, greenKernel_def, farYukawaKernel_eq_yukawaKernel_of_norm_ge hδ hxy_ge]
  have hcongr_on : EqOn (greenPotential f) (fun z ↦ ∫ y, farG N δ f z y) (ball x₀ ρ) :=
    fun x hx ↦ by
      rw [greenPotential_def]; exact integral_congr_ae (ae_of_all _ fun y ↦ hG_eq x hx y)
  refine ⟨hI_cd2.congr hcongr_on, fun x hx ↦ ?_⟩
  have hev : greenPotential f =ᶠ[𝓝 x] fun z ↦ ∫ y, farG N δ f z y :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hcongr_on
  have hΔeq : Δ (greenPotential f) x = Δ (fun z ↦ ∫ y, farG N δ f z y) x :=
    (laplacian_congr_nhds hev).eq_of_nhds
  have hfderiv2 : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ y, farG N δ f z y)) x = ∫ y, farD₂ N δ f x y := by
    have hfd1_ev : fderiv ℝ (fun z ↦ ∫ y, farG N δ f z y) =ᶠ[𝓝 x] fun z ↦ ∫ y, farD₁ N δ f z y :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun z hz ↦ (hf_diff1 z hz).fderiv
    rw [hfd1_ev.fderiv_eq, (hf_diff2 x hx).fderiv]
  rw [hΔeq, hcongr_on hx, laplacian_eq_sum_single, hfderiv2]
  have hlin_eval : ∀ i : Fin N,
      (∫ y, farD₂ N δ f x y) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∫ y, farD₂ N δ f x y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i ↦
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1))).integral_comp_comm (hD₂_int x hx)).symm
  have hint_comp : ∀ i : Fin N,
      Integrable (fun y ↦ farD₂ N δ f x y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        volume := fun i ↦ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1))).integrable_comp (hD₂_int x hx)
  simp_rw [hlin_eval]
  have hneg_int : Integrable (fun y ↦ -∑ i : Fin N,
      farD₂ N δ f x y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i).neg
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_comp i, ← integral_neg,
    ← integral_add hneg_int (hG_int x hx)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  change (-∑ i : Fin N, farD₂ N δ f x y (EuclideanSpace.single i 1)
    (EuclideanSpace.single i 1)) + farG N δ f x y = 0
  by_cases hy : y ∈ ball x₀ r
  · simp [farG, farD₂, hf_zero y hy]
  · have hy_ge : r ≤ ‖x₀ - y‖ := by rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hy; exact hy
    have hK_ev : (fun z ↦ farK N δ (z - y)) =ᶠ[𝓝 x] (fun z ↦ greenKernel (z - y)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hz_lt : ‖z - x₀‖ < ρ := mem_ball_iff_norm.mp hz
      have hzy_ge : δ ≤ ‖z - y‖ := by
        have htri := norm_add_le (x₀ - z) (z - y)
        rw [show (x₀ - z) + (z - y) = x₀ - y by abel, norm_sub_rev x₀ z] at htri
        dsimp [δ, ρ] at hz_lt ⊢; linarith
      simp [farK, greenKernel_def, farYukawaKernel_eq_yukawaKernel_of_norm_ge hδ hzy_ge]
    have hxy_ne : x - y ≠ 0 := by
      have hx_lt : ‖x - x₀‖ < ρ := mem_ball_iff_norm.mp hx
      have htri := norm_add_le (x₀ - x) (x - y)
      rw [show (x₀ - x) + (x - y) = x₀ - y by abel, norm_sub_rev x₀ x] at htri
      exact norm_pos_iff.mp (by dsimp [ρ] at hx_lt; linarith)
    have hΔK : Δ (farK N δ) (x - y) = farK N δ (x - y) := by
      have h1 := (laplacian_congr_nhds hK_ev).eq_of_nhds
      rw [show (fun z ↦ farK N δ (z - y)) = (fun z ↦ farK N δ (z + -y)) from rfl,
        congrFun (laplacian_comp_add_right (farK N δ) (-y)) x,
        show (fun z ↦ greenKernel (z - y)) = (fun z ↦ greenKernel (z + -y)) from rfl,
        congrFun (laplacian_comp_add_right (greenKernel (N := N)) (-y)) x] at h1
      rw [← sub_eq_add_neg] at h1; rw [h1, laplacian_greenKernel hxy_ne]
      exact (hK_ev.self_of_nhds).symm
    have hsum_eq : ∑ i : Fin N, fderiv ℝ (fderiv ℝ (farK N δ)) (x - y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = Δ (farK N δ) (x - y) := by
      rw [laplacian_eq_sum_single]
    simp only [farD₂, farG, smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_eq, hΔK]; ring

private lemma exists_local_split_greenPotential {N : ℕ} (hN : 3 ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    {C : ℝ} (hC : ∀ᵐ y ∂volume.restrict (ball x₀ r₀), |f y| ≤ C) :
    let b : ContDiffBump x₀ := ⟨r, r₀, hr, hrr₀⟩
    let f_near : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ b y * f y
    let f_far : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (1 - b y) * f y
    AEStronglyMeasurable f_near volume ∧ (∀ᵐ y ∂volume, |f_near y| ≤ max C 0) ∧
    ContDiffOn ℝ 2 (greenPotential f_far) (ball x₀ (r / 32)) ∧
    (∀ x ∈ ball x₀ (r / 32), -Δ (greenPotential f_far) x + greenPotential f_far x = 0) ∧
    EqOn (greenPotential f) (fun x ↦ greenPotential f_near x + greenPotential f_far x)
      (ball x₀ (r / 32)) := by
  let b : ContDiffBump x₀ := ⟨r, r₀, hr, hrr₀⟩
  let f_near : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ b y * f y
  let f_far : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (1 - b y) * f y
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hmeas : AEStronglyMeasurable f_near volume :=
    hb_cd.continuous.aestronglyMeasurable.mul hf_loc.aestronglyMeasurable
  have hbdd : ∀ᵐ y ∂volume, |f_near y| ≤ max C 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hC] with y hy
    by_cases hyb : y ∈ ball x₀ r₀
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      exact ((mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (hy hyb)).trans (le_max_left C 0)
    · have hby : b y = 0 := by rw [← Function.notMem_support, b.support_eq]; exact hyb
      simp [f_near, hby]
  have hf_far_loc : LocallyIntegrable f_far volume :=
    hf_loc.continuous_mul (continuous_const.sub hb_cd.continuous)
  have hf_far_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f_far y| ≤ M := by
    obtain ⟨R, M, hM⟩ := hf_far
    refine ⟨R, max M 0, hM.mono fun y hy hR ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr b.le_one)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 b.nonneg)).trans (hy hR)).trans
      (le_max_left M 0)
  have hf_far_zero : ∀ y ∈ ball x₀ r, f_far y = 0 := fun y hy ↦ by
    simp [f_far, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  obtain ⟨hfar_cd, hfar_pde⟩ :=
    contDiffOn_far_greenPotential hN hr hf_far_loc hf_far_far hf_far_zero
  refine ⟨hmeas, hbdd, hfar_cd, hfar_pde, fun x hx ↦ ?_⟩
  have h_far_int : IsGreenIntegrableAt f_far x :=
    isGreenIntegrableAt_of_locallyIntegrable_bdd_far hN hf_far_loc hf_far_far
      (U := ball x₀ (r / 32)) (fun z hz ↦ ⟨r / 2, by positivity, 0,
        ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
          have hyr : y ∈ ball x₀ r := mem_ball.mpr (by
            have h1 := mem_ball.mp hy; have h2 := mem_ball.mp hz; linarith [dist_triangle y z x₀])
          simp [hf_far_zero y hyr]⟩) hx
  have hsplit : f = f_near + f_far := funext fun y ↦ by dsimp [f_near, f_far]; ring
  simpa only [← hsplit] using greenPotential_add (isGreenIntegrableAt_of_bdd hmeas hbdd x) h_far_int

theorem contDiffOn_one_greenPotential_of_locallyBdd {N : ℕ} (hN : 3 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (_ : IsOpen U)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    (hf_bdd : ∀ x₀ ∈ U, ∃ r > 0, ∃ C : ℝ, ball x₀ r ⊆ U ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |f y| ≤ C) :
    ContDiffOn ℝ 1 (greenPotential f) U := fun x₀ hx₀ ↦ by
  obtain ⟨r₀, hr₀, C, _, hC⟩ := hf_bdd x₀ hx₀
  obtain ⟨hmeas, hbdd, hfar_cd, _, heq⟩ :=
    exists_local_split_greenPotential hN (half_pos hr₀) (half_lt_self hr₀) hf_loc hf_far hC
  have hsum := (contDiff_one_greenPotential_of_bdd hmeas hbdd).contDiffAt.add
    ((hfar_cd.of_le (by simp)).contDiffAt (ball_mem_nhds x₀ (by positivity)))
  exact (hsum.congr_of_eventuallyEq
    (Filter.mem_of_superset (ball_mem_nhds x₀ (by positivity)) heq)).contDiffWithinAt

theorem contDiffOn_two_greenPotential_of_locallyHolder {N : ℕ} (hN : 3 ≤ N) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {U : Set (EuclideanSpace ℝ (Fin N))} (_ : IsOpen U)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    (hf_hol : ∀ x₀ ∈ U, ∃ r > 0, ∃ H : ℝ≥0, ball x₀ r ⊆ U ∧ HolderOnWith H α f (ball x₀ r)) :
    ContDiffOn ℝ 2 (greenPotential f) U ∧
    ∀ x ∈ U, -Δ (greenPotential f) x + greenPotential f x = f x := by
  have hloc : ∀ x₀ ∈ U, ∃ r > 0, ContDiffOn ℝ 2 (greenPotential f) (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, -Δ (greenPotential f) x + greenPotential f x = f x := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, H, _, hH⟩ := hf_hol x₀ hx₀
    let r : ℝ := r₀ / 4; have hr : 0 < r := by positivity
    let r₁ : ℝ := r₀ / 2; have hrr₁ : r < r₁ := by dsimp [r, r₁]; linarith
    let r₂ : ℝ := 3 / 4 * r₀
    obtain ⟨Cf, hCf⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn
      ((hH.continuousOn hα₀).mono (closedBall_subset_ball (by dsimp [r₂]; linarith)))
    have hCf_nn : 0 ≤ Cf :=
      (norm_nonneg (f x₀)).trans (hCf x₀ (mem_closedBall_self (by positivity)))
    have hC_ae : ∀ᵐ y ∂volume.restrict (ball x₀ r₁), |f y| ≤ Cf :=
      ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
        simpa [Real.norm_eq_abs] using hCf y (closedBall_subset_closedBall
          (by dsimp [r₁, r₂]; linarith) (ball_subset_closedBall hy))
    obtain ⟨_, _, hfar_cd, hfar_pde, heq⟩ :=
      exists_local_split_greenPotential hN hr hrr₁ hf_loc hf_far hC_ae
    let b : ContDiffBump x₀ := ⟨r, r₁, hr, hrr₁⟩
    let f_near : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ b y * f y
    have hnear_bd : ∀ y, |f_near y| ≤ Cf := fun y ↦ by
      by_cases hy : y ∈ closedBall x₀ r₁
      · rw [abs_mul, abs_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (by
          simpa [Real.norm_eq_abs] using hCf y (closedBall_subset_closedBall
            (by dsimp [r₁, r₂]; linarith) hy))
      · have hby : b y = 0 := by
          rw [← Function.notMem_support, b.support_eq]; exact fun h ↦ hy (ball_subset_closedBall h)
        simp [f_near, hby, hCf_nn]
    obtain ⟨Lb, hLb_nn, hLb⟩ :
        ∃ Lb ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N), |b x - b y| ≤ Lb * ‖x - y‖ := by
      have hb1 : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin N) → ℝ) :=
        b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
      obtain ⟨L, hL⟩ := (hb1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
        (b.hasCompactSupport.fderiv (𝕜 := ℝ))
      refine ⟨max L 0, le_max_right _ _, fun x y ↦ ?_⟩
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hb1.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
        (fun z _ ↦ (hL z).trans (le_max_left _ _)) (mem_univ y) (mem_univ x)
    have hnear_hol : ∃ H' : ℝ≥0, HolderWith H' α f_near := by
      have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr hα₁.le
      let C_cut : ℝ := (2 * r₂) ^ (1 - (α : ℝ)) * Lb * Cf + (2 * Cf) * r ^ (-(α : ℝ))
      let H' : ℝ≥0 := ⟨max ((H : ℝ) + C_cut) 0, le_max_right _ _⟩
      refine ⟨H', fun x y ↦ ?_⟩
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg H')]
      apply ENNReal.ofReal_le_ofReal
      have h_far_pair : ∀ u v : EuclideanSpace ℝ (Fin N),
          u ∉ closedBall x₀ r₂ → v ∈ closedBall x₀ r₂ →
          |f_near u - f_near v| ≤ (H' : ℝ) * ‖u - v‖ ^ (α : ℝ) := fun u v hu2 _ ↦ by
        have hbu : b u = 0 := by
          rw [← Function.notMem_support, b.support_eq]; intro hu1; apply hu2
          exact closedBall_subset_closedBall (by dsimp [b, r₁, r₂]; linarith)
            (ball_subset_closedBall hu1)
        by_cases hv1 : v ∈ closedBall x₀ r₁
        · have hdist : r ≤ ‖u - v‖ := by
            have hu_gt : r₂ < ‖u - x₀‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hu2
            have hv_le : ‖v - x₀‖ ≤ r₁ := mem_closedBall.mp hv1
            have htri := norm_add_le (u - v) (v - x₀)
            rw [show (u - v) + (v - x₀) = u - x₀ by abel] at htri
            dsimp [r, r₁, r₂] at hu_gt hv_le ⊢; linarith
          have hpow : 1 ≤ r ^ (-(α : ℝ)) * ‖u - v‖ ^ (α : ℝ) := by
            have : 1 ≤ r⁻¹ * ‖u - v‖ := by rw [one_le_inv_mul₀ hr]; exact hdist
            calc (1 : ℝ) ≤ (r⁻¹ * ‖u - v‖) ^ (α : ℝ) := Real.one_le_rpow this hα₀.le
              _ = r ^ (-(α : ℝ)) * ‖u - v‖ ^ (α : ℝ) := by
                  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _), Real.inv_rpow hr.le,
                    ← Real.rpow_neg hr.le]
          calc |f_near u - f_near v| ≤ 2 * Cf := by
                simpa [f_near, hbu] using (hnear_bd v).trans (by linarith)
            _ ≤ (2 * Cf) * (r ^ (-(α : ℝ)) * ‖u - v‖ ^ (α : ℝ)) :=
                le_mul_of_one_le_right (by positivity) hpow
            _ ≤ ((H : ℝ) + C_cut) * ‖u - v‖ ^ (α : ℝ) := by
                have hle : 2 * Cf * r ^ (-(α : ℝ)) ≤ (H : ℝ) + C_cut := by
                  dsimp [C_cut]
                  linarith [show 0 ≤ (H : ℝ) + (2 * r₂) ^ (1 - (α : ℝ)) * Lb * Cf by positivity]
                nlinarith [Real.rpow_nonneg (norm_nonneg (u - v)) (α : ℝ)]
            _ ≤ (H' : ℝ) * ‖u - v‖ ^ (α : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
        · have hbv : b v = 0 := by
            rw [← Function.notMem_support, b.support_eq]
            exact fun h ↦ hv1 (ball_subset_closedBall h)
          simp only [f_near, hbu, hbv, zero_mul, sub_self, abs_zero]
          exact mul_nonneg (NNReal.coe_nonneg H') (Real.rpow_nonneg (norm_nonneg _) _)
      by_cases hx2 : x ∈ closedBall x₀ r₂ <;> by_cases hy2 : y ∈ closedBall x₀ r₂
      · have hx0 : x ∈ ball x₀ r₀ := closedBall_subset_ball (by dsimp [r₂]; linarith) hx2
        have hy0 : y ∈ ball x₀ r₀ := closedBall_subset_ball (by dsimp [r₂]; linarith) hy2
        have hf_diff : |f x - f y| ≤ (H : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
          simpa [Real.dist_eq, dist_eq_norm] using hH.dist_le hx0 hy0
        have hxy_diam : ‖x - y‖ ≤ 2 * r₂ := by
          have := dist_triangle x x₀ y; rw [dist_comm x₀ y] at this
          have h1 := mem_closedBall.mp hx2; have h2 := mem_closedBall.mp hy2
          rw [dist_eq_norm] at this; linarith
        have hpow_le : ‖x - y‖ ≤ (2 * r₂) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
          rcases eq_or_ne ‖x - y‖ 0 with h0 | h0
          · rw [h0]
            exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg le_rfl _)
          have hpos : 0 < ‖x - y‖ := (norm_nonneg _).lt_of_ne' h0
          calc ‖x - y‖ = ‖x - y‖ ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
                rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            _ ≤ (2 * r₂) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hxy_diam h1α)
                  (Real.rpow_nonneg hpos.le _)
        have hfy : |f y| ≤ Cf := by
          simpa [Real.norm_eq_abs] using hCf y hy2
        calc |f_near x - f_near y|
            = |b x * (f x - f y) + (b x - b y) * f y| := by dsimp [f_near]; ring_nf
          _ ≤ |b x| * |f x - f y| + |b x - b y| * |f y| := by
              simpa [abs_mul] using abs_add_le (b x * (f x - f y)) ((b x - b y) * f y)
          _ ≤ 1 * ((H : ℝ) * ‖x - y‖ ^ (α : ℝ)) + (Lb * ‖x - y‖) * Cf :=
              add_le_add (mul_le_mul (by rw [abs_of_nonneg b.nonneg]; exact b.le_one) hf_diff
                (abs_nonneg _) zero_le_one)
                (mul_le_mul (hLb x y) hfy (abs_nonneg _) (mul_nonneg hLb_nn (norm_nonneg _)))
          _ ≤ ((H : ℝ) + C_cut) * ‖x - y‖ ^ (α : ℝ) := by
              have h_r1 : Lb * ‖x - y‖ * Cf ≤
                  ((2 * r₂) ^ (1 - (α : ℝ)) * Lb * Cf) * ‖x - y‖ ^ (α : ℝ) := by
                calc Lb * ‖x - y‖ * Cf = (Lb * Cf) * ‖x - y‖ := by ring
                  _ ≤ (Lb * Cf) * ((2 * r₂) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ)) :=
                      mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hLb_nn hCf_nn)
                  _ = _ := by ring
              have h_r2 : 0 ≤ (2 * Cf * r ^ (-(α : ℝ))) * ‖x - y‖ ^ (α : ℝ) := by positivity
              linarith
          _ ≤ (H' : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [abs_sub_comm, norm_sub_rev x y]; exact h_far_pair y x hy2 hx2
      · exact h_far_pair x y hx2 hy2
      · have hbx : b x = 0 := by
          rw [← Function.notMem_support, b.support_eq]
          exact fun h ↦ hx2 (closedBall_subset_closedBall (by dsimp [b, r₁, r₂]; linarith)
            (ball_subset_closedBall h))
        have hby : b y = 0 := by
          rw [← Function.notMem_support, b.support_eq]
          exact fun h ↦ hy2 (closedBall_subset_closedBall (by dsimp [b, r₁, r₂]; linarith)
            (ball_subset_closedBall h))
        simp only [f_near, hbx, hby, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (NNReal.coe_nonneg H') (Real.rpow_nonneg (norm_nonneg _) _)
    obtain ⟨H', hH'⟩ := hnear_hol
    obtain ⟨hnear_cd, hnear_pde⟩ := contDiff_two_of_greenPotential_holder hN hα₀ hα₁ hH' hnear_bd
    refine ⟨r / 32, by positivity, (hnear_cd.contDiffOn.add hfar_cd).congr fun _ hx ↦ by
      simpa only [f_near, b] using heq hx, fun x hx ↦ ?_⟩
    have hev : greenPotential f =ᶠ[𝓝 x]
        fun z ↦ greenPotential f_near z + greenPotential (fun y ↦ (1 - b y) * f y) z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) heq
    have hΔ := (laplacian_congr_nhds hev).eq_of_nhds
    have hadd : Δ (fun z ↦ greenPotential f_near z + greenPotential _ z) x =
        Δ (greenPotential f_near) x + Δ (greenPotential _) x :=
      (hnear_cd.contDiffAt (x := x)).laplacian_add (hfar_cd.contDiffAt (isOpen_ball.mem_nhds hx))
    have hbx : b x = 1 := b.one_of_mem_closedBall (mem_closedBall.mpr (by
      have := mem_ball.mp hx; dsimp [b]; linarith))
    rw [heq hx, hΔ, hadd]; have hp1 := hnear_pde x; have hp2 := hfar_pde x hx
    simp only [f_near, hbx, one_mul] at hp1; linarith
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, hcd, _⟩ := hloc x hx
    exact (hcd.contDiffAt (ball_mem_nhds x hr)).contDiffWithinAt
  · obtain ⟨r, hr, _, hpde⟩ := hloc x hx; exact hpde x (mem_ball_self hr)

private lemma ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero_aux {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_loc : LocallyIntegrable w volume)
    (hw_far : (∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |w y| ≤ M) ∨
      Integrable w volume)
    (hw_dist : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), w x * (-Δ ξ x + ξ x) = 0) :
    w =ᵐ[volume] 0 := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun n ↦
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  have hconv_zero : ∀ n : ℕ,
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) = 0 := fun n ↦ by
    let ψ := (φ n).normed volume
    have hψ_cd : ContDiff ℝ ∞ ψ := (φ n).contDiff_normed
    have hψ_supp : HasCompactSupport ψ := (φ n).hasCompactSupport_normed
    have hψ_nn : ∀ z, 0 ≤ ψ z := (φ n).nonneg_normed
    have hψ_int : ∫ z, ψ z = 1 := (φ n).integral_normed
    have hψ_neg : ∀ z, ψ (-z) = ψ z := (φ n).normed_neg
    let wn := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
    have hwn_cd : ContDiff ℝ ∞ wn := hψ_supp.contDiff_convolution_left _ hψ_cd hw_loc
    have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
        ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
    have hwn_eq_flip : wn = w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ := funext fun x ↦ by
      rw [show wn = ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w from rfl,
        ← convolution_flip, hflip]
    have hwn_pde : ∀ x : EuclideanSpace ℝ (Fin N), -Δ wn x + wn x = 0 := fun x ↦ by
      have hΔ : Δ wn = w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ ψ := by
        rw [hwn_eq_flip]
        exact HasCompactSupport.laplacian_convolution_right _ hψ_supp hw_loc
          (hψ_cd.of_le (by simp))
      let ξ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ (x - y)
      have hξ_eq : ξ = fun y ↦ ψ (y - x) := funext fun y ↦ by
        dsimp [ξ]; rw [← hψ_neg (x - y), neg_sub]
      have hξ_cd : ContDiff ℝ ∞ ξ := hψ_cd.comp (contDiff_const.sub contDiff_id)
      have hξ_supp : HasCompactSupport ξ := by
        rw [hξ_eq]; exact hψ_supp.comp_homeomorph (Homeomorph.subRight x)
      have hΔξ : ∀ y, Δ ξ y = Δ ψ (x - y) := fun y ↦ by
        rw [hξ_eq]
        have h1 := congrFun (laplacian_comp_add_right ψ (-x)) y
        let e_neg : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
          { toFun := fun z ↦ -z, invFun := fun z ↦ -z, map_add' := neg_add,
            map_smul' := fun c z ↦ (smul_neg c z).symm,
            left_inv := neg_neg, right_inv := neg_neg, norm_map' := norm_neg }
        have hΔneg : Δ ψ (-(x - y)) = Δ ψ (x - y) := by
          have h2 := congrFun (laplacian_comp_linearIsometryEquiv_right e_neg ψ) (x - y)
          have hcomp_e : ψ ∘ e_neg = ψ := funext hψ_neg
          rw [hcomp_e] at h2; exact h2.symm
        rw [show y + -x = -(x - y) by abel] at h1; simpa [sub_eq_add_neg] using h1.trans hΔneg
      have hint1 := integrable_mul_of_loc hw_loc (hξ_cd.of_le (by simp)).continuous_laplacian.neg
        hξ_supp.laplacian.neg
      have hint2 := integrable_mul_of_loc hw_loc hξ_cd.continuous hξ_supp
      have hcalc : -Δ wn x + wn x = ∫ y, w y * (-Δ ξ y + ξ y) := by
        rw [hΔ, hwn_eq_flip]
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        calc -(∫ y, w y * Δ ψ (x - y)) + ∫ y, w y * ψ (x - y)
            = (∫ y, w y * (-Δ ξ y)) + ∫ y, w y * ξ y := by
              rw [← integral_neg]; congr 1
              exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hΔξ y, mul_neg])
          _ = ∫ y, (w y * (-Δ ξ y) + w y * ξ y) := (integral_add hint1 hint2).symm
          _ = ∫ y, w y * (-Δ ξ y + ξ y) := integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [hcalc]; exact hw_dist ξ hξ_cd hξ_supp
    have hwn_bdd : Bornology.IsBounded (range wn) := by
      obtain ⟨Cψ, hCψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_supp
      have hCψ_nn : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
      rcases hw_far with ⟨R, M, hM_far⟩ | hw_int
      · let rOut : ℝ := (φ n).rOut
        have hK_int := hw_loc.integrableOn_isCompact (isCompact_closedBall 0 (R + 2 * rOut))
        have hint_w_nn : 0 ≤ ∫ y in closedBall 0 (R + 2 * rOut), |w y| :=
          setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
        let B : ℝ := max M 0 + Cψ * ∫ y in closedBall 0 (R + 2 * rOut), |w y|
        refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [hwn_eq_flip, convolution_def, Real.norm_eq_abs]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        by_cases hx : R + rOut < ‖x‖
        · have hint_w : Integrable (fun y ↦ w y * ψ (x - y)) volume :=
            hψ_supp.convolutionExists_right
              (ContinuousLinearMap.lsmul ℝ ℝ) hw_loc hψ_cd.continuous x
          calc |∫ y, w y * ψ (x - y)| ≤ ∫ y, |w y * ψ (x - y)| := abs_integral_le_integral_abs
            _ ≤ ∫ y, max M 0 * ψ (x - y) := by
                refine integral_mono_ae hint_w.abs
                  (((hψ_cd.continuous.integrable_of_hasCompactSupport
                  hψ_supp).comp_sub_left x).const_mul (max M 0)) (hM_far.mono fun y hy ↦ ?_)
                by_cases hxy : x - y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) rOut
                · have hyR : R ≤ ‖y‖ := by
                    have hlt : ‖x - y‖ < rOut := mem_ball_zero_iff.mp hxy
                    have htri := norm_add_le (x - y) y; simp only [sub_add_cancel] at htri; linarith
                  dsimp only; rw [abs_mul, abs_of_nonneg (hψ_nn _)]
                  exact mul_le_mul_of_nonneg_right ((hy hyR).trans (le_max_left _ _)) (hψ_nn _)
                · have h0 : ψ (x - y) = 0 := by
                    rw [← Function.notMem_support, (φ n).support_normed_eq]; exact hxy
                  simp [h0]
            _ = max M 0 := by
                rw [integral_const_mul, integral_sub_left_eq_self ψ volume x, hψ_int, mul_one]
            _ ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (mul_nonneg hCψ_nn hint_w_nn)
        · have hx_le : ‖x‖ ≤ R + rOut := not_lt.mp hx
          have hsupp_in : ∀ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2 * rOut) →
              w y * ψ (x - y) = 0 := fun y hy ↦ by
            have hy_gt : R + 2 * rOut < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy
            have hxy_ge : rOut ≤ ‖x - y‖ := by
              have htri := norm_add_le (y - x) x
              rw [sub_add_cancel, norm_sub_rev y x] at htri; linarith
            have h0 : ψ (x - y) = 0 := by
              rw [← Function.notMem_support, (φ n).support_normed_eq, mem_ball_zero_iff,
                not_lt]
              exact hxy_ge
            simp [h0]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_in]
          calc |∫ y in closedBall 0 (R + 2 * rOut), w y * ψ (x - y)|
              ≤ ∫ y in closedBall 0 (R + 2 * rOut), |w y * ψ (x - y)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y in closedBall 0 (R + 2 * rOut), Cψ * |w y| :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (hK_int.norm.const_mul Cψ)
                  (ae_of_all _ fun y ↦ by
                    dsimp only; rw [abs_mul, mul_comm |w y|]
                    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCψ (x - y))
                      (abs_nonneg _))
            _ = Cψ * ∫ y in closedBall 0 (R + 2 * rOut), |w y| :=
                integral_const_mul _ _
            _ ≤ B := by dsimp [B]; linarith [le_max_right M 0]
      · refine isBounded_iff_forall_norm_le.mpr ⟨Cψ * ∫ y, |w y|, ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [hwn_eq_flip, convolution_def, Real.norm_eq_abs]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        calc |∫ y, w y * ψ (x - y)| ≤ ∫ y, |w y * ψ (x - y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y, Cψ * |w y| := integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hw_int.abs.const_mul Cψ) (ae_of_all _ fun y ↦ by
                dsimp only; rw [abs_mul, mul_comm |w y|]
                exact mul_le_mul_of_nonneg_right
                  (by simpa [Real.norm_eq_abs] using hCψ (x - y)) (abs_nonneg _))
          _ = Cψ * ∫ y, |w y| := integral_const_mul _ _
    have hOp : ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)),
        ∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ g y 0 - 1 * g y = Δ g y - g y := fun g y ↦ by
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, map_zero, add_zero, laplacian_eq_sum_single]
    exact eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd
      (a := fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) (b := fun _ ↦ 0) (γ := fun _ ↦ 1)
      (γ₀ := 1) (β := 0) (T := N) zero_lt_one
      (fun _ ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
        exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ le_rfl) (hwn_cd.of_le (by simp))
      contDiff_const (by simpa using hwn_bdd)
      fun x ↦ by
        rw [hOp wn x, hOp 0 x]
        simp only [Pi.zero_apply, show (0 : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ ↦ 0 from rfl,
          laplacian_const, sub_zero]
        linarith [hwn_pde x]
  have hphi_zero : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (φ n).rOut) = fun n : ℕ ↦ 2 / ((n : ℝ) + 1) from rfl]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hball_ae : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict (closedBall 0 (m : ℝ)), w x = 0 := fun m ↦ by
    have ht := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hphi_zero hw_loc
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (m : ℝ))
    have hconst : (fun n : ℕ ↦ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) m,
        ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ) =
        fun _ ↦ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) m, ‖w x‖ₑ := funext fun n ↦
      lintegral_congr fun x ↦ by
        rw [hconv_zero n, Pi.zero_apply, zero_sub, eNorm_neg]
    rw [hconst] at ht
    have hzero : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) m, ‖w x‖ₑ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds ht
    rw [lintegral_eq_zero_iff' hw_loc.aestronglyMeasurable.eNorm.restrict] at hzero
    filter_upwards [hzero] with x hx
    simpa using hx
  have hae_all : ∀ᵐ x ∂volume, ∀ m : ℕ, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (m : ℝ) →
      w x = 0 :=
    ae_all_iff.mpr fun m ↦ (ae_restrict_iff' measurableSet_closedBall).mp (hball_ae m)
  filter_upwards [hae_all] with x hx
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖; exact hx m (mem_closedBall_zero_iff.mpr hm)

theorem ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero {N : ℕ} (_hN : 1 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_loc : LocallyIntegrable w volume)
    (hw_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |w y| ≤ M)
    (hw_dist : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), w x * (-Δ ξ x + ξ x) = 0) :
    w =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero_aux hw_loc (Or.inl hw_far) hw_dist

theorem ae_eq_zero_of_integrable_of_integral_mul_neg_laplacian_add_eq_zero {N : ℕ} (_hN : 1 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_int : Integrable w volume)
    (hw_dist : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), w x * (-Δ ξ x + ξ x) = 0) :
    w =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero_aux
    hw_int.locallyIntegrable (Or.inr hw_int) hw_dist

theorem integral_greenKernel_mul_neg_laplacian_add {N : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) :
    ∫ x : EuclideanSpace ℝ (Fin N), greenKernel x * (-Δ ξ x + ξ x) = ξ 0 := by
  have h := greenPotential_neg_laplacian_add hξ hξc 0
  rw [greenPotential_def] at h; simpa only [zero_sub, greenKernel_neg] using h

theorem ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hf_loc : LocallyIntegrable f volume)
    (hu_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |u y| ≤ M)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M)
    {k : ℝ}
    (hdist : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) = k * ξ 0) :
    u =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin N) ↦ greenPotential f x + k * greenKernel x := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - (greenPotential f x + k * greenKernel x)
  suffices hw : w =ᵐ[volume] 0 from hw.mono fun x hx ↦ sub_eq_zero.mp hx
  obtain ⟨Rf, Mf, hMf⟩ := hf_far; obtain ⟨Ru, Mu, hMu⟩ := hu_far
  let r₁ : ℝ := max Rf 1; let B : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 r₁
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := B.indicator f
  let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := Bᶜ.indicator f
  have hf_eq : ∀ y, f y = f₁ y + f₂ y := fun y ↦ by by_cases hy : y ∈ B <;> simp [f₁, f₂, hy]
  have hf₁ : Integrable f₁ volume :=
    (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 r₁)).integrable_indicator
      measurableSet_closedBall
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    hf_loc.aestronglyMeasurable.indicator measurableSet_closedBall.compl
  have hf₂_bdd : ∀ᵐ y ∂volume, |f₂ y| ≤ max Mf 0 := by
    filter_upwards [hMf] with y hy
    by_cases hyB : y ∈ B
    · simp [f₂, hyB]
    · rw [show f₂ y = f y by simp [f₂, hyB]]
      exact (hy ((le_max_left Rf 1).trans (by
        simpa [B, mem_closedBall_zero_iff, not_le] using hyB : r₁ < ‖y‖).le)).trans
        (le_max_left _ _)
  obtain ⟨hae1, hint1, _, _⟩ := greenPotential_integrable_of_integrable hf₁
  have hae2 : ∀ x, IsGreenIntegrableAt f₂ x := isGreenIntegrableAt_of_bdd hf₂_meas hf₂_bdd
  have hpot_ae : greenPotential f =ᵐ[volume] fun x ↦ greenPotential f₁ x + greenPotential f₂ x :=
    hae1.mono fun x hx1 ↦ by
      rw [show f = f₁ + f₂ from funext hf_eq,
        greenPotential_add hx1 (hae2 x)]
  have hpot_loc : LocallyIntegrable (greenPotential f) volume :=
    (hint1.locallyIntegrable.add
      (contDiff_one_greenPotential_of_bdd hf₂_meas hf₂_bdd).continuous.locallyIntegrable).congr
      hpot_ae.symm
  have hw_loc : LocallyIntegrable w volume :=
    hu_loc.sub (hpot_loc.add ((integrable_greenKernel (N := N)).const_mul k).locallyIntegrable)
  have hw_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |w y| ≤ M := by
    let R₀ : ℝ := max (r₁ + 1) (max Ru 1)
    have hK_bd : ∀ z : EuclideanSpace ℝ (Fin N), 1 ≤ ‖z‖ → greenKernel z ≤ newtonianConst N :=
      fun z hz ↦ (greenKernel_le_newtonianKernel hN z).trans (by
        rw [newtonianKernel_eq_newtonianConst_mul]
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        exact mul_le_of_le_one_right (newtonianConst_pos hN).le
          (Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)))
    let M₁ : ℝ := newtonianConst N * ∫ z, |f₁ z|
    let Mtot : ℝ := max Mu 0 + M₁ + max Mf 0 + |k| * newtonianConst N
    refine ⟨R₀, Mtot, ?_⟩
    filter_upwards [hMu, hae1] with x hx_u hx1 hxR
    have hx_ge1 : 1 ≤ ‖x‖ :=
      (le_max_right Ru 1).trans ((le_max_right (r₁ + 1) (max Ru 1)).trans hxR)
    have hx_ge_r1 : r₁ + 1 ≤ ‖x‖ := (le_max_left (r₁ + 1) (max Ru 1)).trans hxR
    have hf1_pt : |greenPotential f₁ x| ≤ M₁ := by
      rw [isGreenIntegrableAt_iff] at hx1
      have hbound : ∀ z : EuclideanSpace ℝ (Fin N), |greenKernel (x - z) * f₁ z| ≤
          newtonianConst N * |f₁ z| := fun z ↦ by
        by_cases hz : z ∈ B
        · have hz_le : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
          have hxz : 1 ≤ ‖x - z‖ := by
            have := norm_add_le (x - z) z; simp only [sub_add_cancel] at this; linarith
          rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hK_bd (x - z) hxz) (abs_nonneg _)
        · simp [f₁, hz]
      calc |greenPotential f₁ x| ≤ ∫ z, |greenKernel (x - z) * f₁ z| := by
            rw [greenPotential_def]; exact abs_integral_le_integral_abs
        _ ≤ ∫ z, newtonianConst N * |f₁ z| := integral_mono hx1.abs (hf₁.abs.const_mul _) hbound
        _ = M₁ := integral_const_mul _ _
    have hu_bd : |u x| ≤ max Mu 0 :=
      (hx_u ((le_max_left Ru 1).trans ((le_max_right (r₁ + 1) (max Ru 1)).trans hxR))).trans
        (le_max_left _ _)
    have hf2_pt : |greenPotential f₂ x| ≤ max Mf 0 := abs_greenPotential_le_of_bdd hf₂_bdd x
    have hk_pt : |k * greenKernel x| ≤ |k| * newtonianConst N := by
      rw [abs_mul, abs_of_nonneg (greenKernel_nonneg x)]
      exact mul_le_mul_of_nonneg_left (hK_bd x hx_ge1) (abs_nonneg k)
    have hadd_x : greenPotential f x = greenPotential f₁ x + greenPotential f₂ x := by
      rw [show f = f₁ + f₂ from funext hf_eq,
        greenPotential_add hx1 (hae2 x)]
    calc |w x| = |u x - (greenPotential f₁ x + greenPotential f₂ x + k * greenKernel x)| := by
          simp only [w, hadd_x]
      _ ≤ |u x| + |greenPotential f₁ x| + |greenPotential f₂ x| + |k * greenKernel x| := by
          have := abs_sub (u x) (greenPotential f₁ x + greenPotential f₂ x + k * greenKernel x)
          have := abs_add_le (greenPotential f₁ x + greenPotential f₂ x) (k * greenKernel x)
          have := abs_add_le (greenPotential f₁ x) (greenPotential f₂ x); linarith
      _ ≤ Mtot := by dsimp [Mtot]; linarith
  refine ae_eq_zero_of_integral_mul_neg_laplacian_add_eq_zero (by omega)
    hw_loc hw_far fun ξ hξ hξc ↦ ?_
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -Δ ξ x + ξ x
  have hξ2 : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
  have hg_cont : Continuous g := hξ2.continuous_laplacian.neg.add hξ.continuous
  have hg_supp : HasCompactSupport g := hξc.laplacian.neg.add hξc
  have hint_u := integrable_mul_of_loc hu_loc hg_cont hg_supp
  have hint_pot := integrable_mul_of_loc hpot_loc hg_cont hg_supp
  have hint_ker := integrable_mul_of_loc
    ((integrable_greenKernel (N := N)).const_mul k).locallyIntegrable
    hg_cont hg_supp
  have h1 : ∫ x, u x * g x = (∫ x, f x * ξ x) + k * ξ 0 := by
    have hint_u1 := integrable_mul_of_loc hu_loc hξ2.continuous_laplacian.neg hξc.laplacian.neg
    have hint_u2 := integrable_mul_of_loc hu_loc hξ.continuous hξc
    have hint_fξ := integrable_mul_of_loc hf_loc hξ.continuous hξc
    have hs1 : ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) =
        ((∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x) - ∫ x, f x * ξ x :=
      (integral_sub (hint_u1.add hint_u2) hint_fξ).trans
        (by congr 1; exact integral_add hint_u1 hint_u2)
    calc ∫ x, u x * g x = ∫ x, (u x * (-Δ ξ x) + u x * ξ x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [g]; ring)
      _ = (∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x := integral_add hint_u1 hint_u2
      _ = (∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x)) + ∫ x, f x * ξ x := by linarith
      _ = (∫ x, f x * ξ x) + k * ξ 0 := by linarith [hdist ξ hξ hξc]
  have h2 :=
    integral_greenPotential_mul_neg_laplacian_add_of_split hf_eq hf₁ hf₂_meas hf₂_bdd hξ2 hξc
  have h3 : ∫ x, (k * greenKernel x) * g x = k * ξ 0 := by
    rw [show (fun x ↦ (k * greenKernel x) * g x) = fun x ↦ k * (greenKernel x * g x) from
      funext fun x ↦ by ring,
      integral_const_mul, integral_greenKernel_mul_neg_laplacian_add hξ2 hξc]
  calc ∫ x, w x * g x
      = ∫ x, (u x * g x - (greenPotential f x * g x + (k * greenKernel x) * g x)) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [w]; ring)
    _ = (∫ x, u x * g x) - ∫ x, (greenPotential f x * g x + (k * greenKernel x) * g x) :=
        integral_sub hint_u (hint_pot.add hint_ker)
    _ = (∫ x, u x * g x) -
          ((∫ x, greenPotential f x * g x) + ∫ x, (k * greenKernel x) * g x) := by
        rw [integral_add hint_pot hint_ker]
    _ = 0 := by rw [h1, h2, h3]; ring

end GreenPotential

end Papers.arxiv_1610_09062
