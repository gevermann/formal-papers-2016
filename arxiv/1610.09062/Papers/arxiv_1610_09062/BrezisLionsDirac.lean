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
public import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.WholeSpaceResolvent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Distributional Point-Support Representation for Punctured Helmholtz Equations

First stage of the Brezis–Lions singularity analysis: if `u ∈ C²(ℝ^N \ {0}) ∩ L¹_loc(ℝ^N)`
and `f ∈ L¹_loc(ℝ^N)` satisfy `-Δ u + u = f` classically on `ℝ^N \ {0}` (`N ≥ 3`), then the
distribution `T(ξ) = ∫ (u (-Δ ξ + ξ) - f ξ)` is supported at `{0}` and has order at most `1`, so
`T(ξ) = c₀ ξ(0) + ∑_{i=1}^N b_i ∂_{x_i} ξ(0)` for unique constants `c₀, b₁, ..., b_N ∈ ℝ`.

## Main declarations

* `exists_dirac_dipole_of_punctured_sol`: distributional representation `c₀ δ₀ - ∑ i b_i ∂_i δ₀`
  for `-Δ u + u = f` on `ℝ^N \ {0}`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Theorem 3.1, Brezis–Lions representation):
  `exists_dirac_dipole_of_punctured_sol`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Gradient InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

section DiracDipole

private lemma ae_ne_zero_dirac {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_iff.mpr
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, by omega⟩) h⟩
  rw [ae_iff, show {a : EuclideanSpace ℝ (Fin N) | ¬a ≠ 0} = {0} by ext a; simp]
  exact measure_singleton 0

private lemma integrable_mul_of_loc_dirac {N : ℕ} {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrable u volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ u x * ψ x) volume :=
  (hu.integrable_smul_right_of_hasCompactSupport hψ hψc).congr
    (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])

private lemma taylor_rem_derivs_zero {N : ℕ}
    {ξ ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_one : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ < 1 → ζ =ᶠ[𝓝 y] fun _ ↦ 1) :
    let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
    let ψ₁ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i x ↦ x.ofLp i * ζ x
    let ψ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun i j x ↦ x.ofLp i * x.ofLp j * ζ x
    let P₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ξ 0 * ζ x
    let P₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * ψ₁ i x
    let P₂ : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * ψ₂ i j x
    let ξtilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ξ x - (P₀ x + P₁ x + P₂ x)
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ P₁ ∧ ContDiff ℝ ∞ P₂ ∧
      HasCompactSupport P₀ ∧ HasCompactSupport P₁ ∧ HasCompactSupport P₂ ∧
      ContDiff ℝ ∞ ξtilde ∧ HasCompactSupport ξtilde ∧
      ξtilde 0 = 0 ∧ fderiv ℝ ξtilde 0 = 0 ∧ fderiv ℝ (fderiv ℝ ξtilde) 0 = 0 := by
  intro e ψ₁ ψ₂ P₀ P₁ P₂ ξtilde
  have hcoord_cd : ∀ i : Fin N, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).contDiff
  have hψ₁_cd : ∀ i, ContDiff ℝ ∞ (ψ₁ i) := fun i ↦ (hcoord_cd i).mul hζ_cd
  have hψ₁_supp : ∀ i, HasCompactSupport (ψ₁ i) := fun i ↦ hζ_supp.mul_left
  have hψ₂_cd : ∀ i j, ContDiff ℝ ∞ (ψ₂ i j) :=
    fun i j ↦ ((hcoord_cd i).mul (hcoord_cd j)).mul hζ_cd
  have hψ₂_supp : ∀ i j, HasCompactSupport (ψ₂ i j) := fun i j ↦ hζ_supp.mul_left
  have hP₀_cd : ContDiff ℝ ∞ P₀ := contDiff_const.mul hζ_cd
  have hP₁_cd : ContDiff ℝ ∞ P₁ :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hψ₁_cd i)
  have hP₂_cd : ContDiff ℝ ∞ P₂ :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul (hψ₂_cd i j))
  have hP₀_supp : HasCompactSupport P₀ := hζ_supp.mul_left
  have hP₁_supp : HasCompactSupport P₁ := by
    have h : P₁ = ∑ i : Fin N, fun x ↦ fderiv ℝ ξ 0 (e i) * ψ₁ i x := by
      ext x; simp [P₁, Finset.sum_apply]
    rw [h]; exact HasCompactSupport.finset_sum fun i _ ↦ (hψ₁_supp i).mul_left
  have hP₂_supp : HasCompactSupport P₂ := by
    have h : P₂ = fun x ↦ (1 / 2 : ℝ) *
        (∑ i : Fin N, ∑ j : Fin N, fun y ↦ fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * ψ₂ i j y) x := by
      ext x; simp [P₂, Finset.sum_apply]
    rw [h]
    exact (HasCompactSupport.finset_sum fun i _ ↦ HasCompactSupport.finset_sum fun j _ ↦
      (hψ₂_supp i j).mul_left).mul_left
  have hξt_cd : ContDiff ℝ ∞ ξtilde := hξ.sub ((hP₀_cd.add hP₁_cd).add hP₂_cd)
  have hξt_supp : HasCompactSupport ξtilde :=
    HasCompactSupport.add hξc (HasCompactSupport.neg
      (HasCompactSupport.add (HasCompactSupport.add hP₀_supp hP₁_supp) hP₂_supp))
  have h0 : ξtilde 0 = 0 := by
    simp [ξtilde, P₀, P₁, P₂, ψ₁, ψ₂, (hζ_one 0 (by simp)).eq_of_nhds]
  have h1 : fderiv ℝ ξtilde 0 = 0 := by
    ext k
    have hev : (fun x ↦ P₀ x + P₁ x + P₂ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))]
        fun x ↦ ξ 0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * x.ofLp i +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j) :=
      (hζ_one 0 (by simp)).mono fun y hy ↦ by simp [P₀, P₁, P₂, ψ₁, ψ₂, hy]
    have hfd_P : fderiv ℝ (fun x ↦ P₀ x + P₁ x + P₂ x) 0 = fderiv ℝ ξ 0 := by
      rw [hev.fderiv_eq]
      ext v
      have hlin : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ ξ 0 +
          ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * x.ofLp i) 0 =
          ∑ i : Fin N, fderiv ℝ ξ 0 (e i) • (EuclideanSpace.proj i : _ →L[ℝ] ℝ) := by
        have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ξ 0 +
            ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * x.ofLp i)
            (0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) •
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) 0 :=
          (hasFDerivAt_const _ _).add (HasFDerivAt.fun_sum fun i _ ↦
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.const_mul
              (fderiv ℝ ξ 0 (e i)))
        simpa only [zero_add] using hd.fderiv
      have hquad : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j)) 0 = 0 := by
        have hd_ij : ∀ i j, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
            x.ofLp i * x.ofLp j) 0 0 := fun i j ↦ by
          have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
            (x := (0 : EuclideanSpace ℝ (Fin N)))).fun_mul
            ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
              (x := (0 : EuclideanSpace ℝ (Fin N))))
          simpa using h1
        have hd_inner : ∀ i : Fin N, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
            ∑ j : Fin N, fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j)) 0 0 :=
          fun i ↦ by
            simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦
              (hd_ij i j).const_mul (fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j))
        have hd_s : ∀ s : Finset (Fin N), HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
            ∑ i ∈ s, ∑ j : Fin N,
              fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j)) 0 0 := fun s ↦ by
          induction s using Finset.induction_on with
          | empty =>
            exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : EuclideanSpace ℝ (Fin N))
          | insert a s ha ih =>
            have hsum : (fun x : EuclideanSpace ℝ (Fin N) ↦
                ∑ i ∈ insert a s, ∑ j : Fin N,
                  fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j)) =
                (fun x ↦ ∑ j : Fin N,
                  fderiv ℝ (fderiv ℝ ξ) 0 (e a) (e j) * (x.ofLp a * x.ofLp j)) +
                (fun x ↦ ∑ i ∈ s, ∑ j : Fin N,
                  fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (x.ofLp i * x.ofLp j)) := by
              ext x; simp [Finset.sum_insert ha]
            rw [hsum]
            have h := (hd_inner a).add ih
            rwa [zero_add] at h
        have hd_outer := hd_s Finset.univ
        have hd := hd_outer.const_mul (1 / 2 : ℝ)
        rw [smul_zero] at hd
        exact hd.fderiv
      rw [fderiv_fun_add ((contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul
          (hcoord_cd i))).differentiable (by simp) 0)
          ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
            contDiff_const.mul ((hcoord_cd i).mul (hcoord_cd j)))).differentiable (by simp) 0),
        hlin, hquad, add_zero]
      simp only [sum_apply, smul_apply, smul_eq_mul,
        EuclideanSpace.proj, PiLp.proj_apply]
      have hbasis : v = ∑ i : Fin N, v.ofLp i • e i := by
        ext k; simp [e, Finset.sum_apply, EuclideanSpace.single,
          PiLp.ofLp_single, Pi.single_apply]
      conv_rhs => rw [hbasis, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hsub_fd : fderiv ℝ ξtilde 0 =
        fderiv ℝ ξ 0 - fderiv ℝ (fun x ↦ P₀ x + P₁ x + P₂ x) 0 :=
      fderiv_sub (hξ.differentiable (by simp) 0)
        (((hP₀_cd.add hP₁_cd).add hP₂_cd).differentiable (by simp) 0)
    rw [hsub_fd, hfd_P, sub_self]
  have h2 : fderiv ℝ (fderiv ℝ ξtilde) 0 = 0 := by
    let a₂ : Fin N → Fin N → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j)
    let p_i : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    have hfd_ev : fderiv ℝ (fun x ↦ P₀ x + P₁ x + P₂ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))]
        fun y ↦ (0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) • p_i i) +
          (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a₂ i j •
            (p_i i y • p_i j + p_i j y • p_i i) := by
      filter_upwards [ball_mem_nhds 0 zero_lt_one] with y hy
      have hloc : (fun x ↦ P₀ x + P₁ x + P₂ x) =ᶠ[𝓝 y]
          fun x ↦ ξ 0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * x.ofLp i +
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              a₂ i j * (x.ofLp i * x.ofLp j) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz ↦ by
          have := hζ_one z (mem_ball_zero_iff.mp hz)
          simp only [Set.mem_ofPred_eq, P₀, P₁, P₂, ψ₁, ψ₂, a₂, this.eq_of_nhds, mul_one]
      rw [hloc.fderiv_eq]
      have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
          ξ 0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * x.ofLp i)
          (0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) • p_i i) y :=
        (hasFDerivAt_const (ξ 0) y).fun_add (HasFDerivAt.fun_sum fun i _ ↦
          ((p_i i).hasFDerivAt (x := y)).const_mul (fderiv ℝ ξ 0 (e i)))
      have hd2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, a₂ i j * (x.ofLp i * x.ofLp j))
          ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a₂ i j •
            (p_i i y • p_i j + p_i j y • p_i i)) y :=
        (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
          (((p_i i).hasFDerivAt (x := y)).fun_mul
            ((p_i j).hasFDerivAt (x := y))).const_mul (a₂ i j)).const_mul (1 / 2 : ℝ)
      exact (hd1.fun_add hd2).fderiv
    let L_ij := fun i j : Fin N ↦
      ContinuousLinearMap.smulRight (p_i i) (p_i j) +
      ContinuousLinearMap.smulRight (p_i j) (p_i i)
    have hd_poly : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
        (0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) • p_i i) +
          (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a₂ i j •
            (p_i i y • p_i j + p_i j y • p_i i))
        ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a₂ i j • L_ij i j) 0 := by
      have hd_sum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
          ∑ i : Fin N, ∑ j : Fin N, a₂ i j • (p_i i y • p_i j + p_i j y • p_i i))
          (∑ i : Fin N, ∑ j : Fin N, a₂ i j • L_ij i j) 0 :=
        HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
          ((((p_i i).hasFDerivAt (x := 0)).smul_const (p_i j)).add
            (((p_i j).hasFDerivAt (x := 0)).smul_const (p_i i))).const_smul (a₂ i j)
      have h := (hasFDerivAt_const (0 + ∑ i : Fin N, fderiv ℝ ξ 0 (e i) • p_i i)
        (0 : EuclideanSpace ℝ (Fin N))).fun_add (hd_sum.const_smul (1 / 2 : ℝ))
      simpa only [zero_add, Pi.smul_apply] using h
    have hfd2_P :
        fderiv ℝ (fderiv ℝ (fun x ↦ P₀ x + P₁ x + P₂ x)) 0 = fderiv ℝ (fderiv ℝ ξ) 0 := by
      rw [hfd_ev.fderiv_eq, hd_poly.fderiv]
      ext v w
      have hv : v = ∑ a : Fin N, v.ofLp a • e a := by
        ext k; simp [e, Finset.sum_apply, EuclideanSpace.single,
          PiLp.ofLp_single, Pi.single_apply]
      have hw : w = ∑ b' : Fin N, w.ofLp b' • e b' := by
        ext k; simp [e, Finset.sum_apply, EuclideanSpace.single,
          PiLp.ofLp_single, Pi.single_apply]
      simp only [smul_apply, sum_apply, add_apply, L_ij, ContinuousLinearMap.smulRight_apply,
        p_i, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, a₂]
      have hsym : ∀ i j, fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) =
          fderiv ℝ (fderiv ℝ ξ) 0 (e j) (e i) :=
        fun i j ↦ (hξ.contDiffAt.isSymmSndFDerivAt (by simp)) (e i) (e j)
      conv_rhs => rw [hv, hw]; simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum]
      have hLHS_simp : (∑ i : Fin N, ∑ j : Fin N,
          (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) *
            (v.ofLp i * w.ofLp j + v.ofLp j * w.ofLp i))) =
          ∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (v.ofLp i * w.ofLp j) := by
        have h1 : (∑ i : Fin N, ∑ j : Fin N,
            (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) *
              (v.ofLp i * w.ofLp j + v.ofLp j * w.ofLp i))) =
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) *
                (v.ofLp i * w.ofLp j + v.ofLp j * w.ofLp i) := by
          simp only [Finset.mul_sum]
        rw [h1]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hswap : (∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (v.ofLp j * w.ofLp i)) =
            ∑ i : Fin N, ∑ j : Fin N,
              fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * (v.ofLp i * w.ofLp j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsym i j]
        rw [hswap]; ring
      rw [hLHS_simp]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub_fd : fderiv ℝ ξtilde =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))]
        fun x ↦ fderiv ℝ ξ x - fderiv ℝ (fun z ↦ P₀ z + P₁ z + P₂ z) x :=
      Filter.Eventually.of_forall fun x ↦ fderiv_sub (hξ.differentiable (by simp) x)
        (((hP₀_cd.add hP₁_cd).add hP₂_cd).differentiable (by simp) x)
    have hξ2 : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
    have hdiff_ξ : DifferentiableAt ℝ (fderiv ℝ ξ) 0 :=
      (hξ2.fderiv_right (by norm_num)).differentiable one_ne_zero 0
    have hdiff_P : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ P₀ z + P₁ z + P₂ z)) 0 :=
      hfd_ev.differentiableAt_iff.mpr hd_poly.differentiableAt
    rw [hsub_fd.fderiv_eq, fderiv_fun_sub hdiff_ξ hdiff_P, hfd2_P, sub_self]
  exact ⟨hP₀_cd, hP₁_cd, hP₂_cd, hP₀_supp, hP₁_supp, hP₂_supp,
    hξt_cd, hξt_supp, h0, h1, h2⟩

private def diracDistr {N : ℕ} (u f : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x)

private lemma diracDistr_double_sum_eq_zero {N : ℕ}
    (T : (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (hT_lin : ∀ a b : ℝ, ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ξ₁ → HasCompactSupport ξ₁ → ContDiff ℝ ∞ ξ₂ → HasCompactSupport ξ₂ →
      T (fun x ↦ a * ξ₁ x + b * ξ₂ x) = a * T ξ₁ + b * T ξ₂)
    {ψ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ₂_cd : ∀ i j, ContDiff ℝ ∞ (ψ₂ i j))
    (hψ₂_supp : ∀ i j, HasCompactSupport (ψ₂ i j))
    (hT_ψ₂ : ∀ i j, T (ψ₂ i j) = 0)
    (a₂ : Fin N → Fin N → ℝ)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ) :
    T (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x) = 0 := by
  have hT_finset : ∀ (s : Finset (Fin N)) (c : Fin N → ℝ)
      (g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ i ∈ s, ContDiff ℝ ∞ (g i)) → (∀ i ∈ s, HasCompactSupport (g i)) →
      T (fun x ↦ ∑ i ∈ s, c i * g i x) = ∑ i ∈ s, c i * T (g i) := by
    intro s c g hg_cd hg_supp
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) =
          fun x ↦ (0 : ℝ) * ζ x + (0 : ℝ) * ζ x := funext fun _ ↦ by ring
      have := hT_lin 0 0 ζ ζ hζ_cd hζ_supp hζ_cd hζ_supp
      simpa only [Finset.sum_empty] using (congrArg T h0).trans (by linarith)
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1' := hT_lin (c a) 1 (g a) (fun x ↦ ∑ i ∈ s, c i * g i x)
        (hg_cd a (Finset.mem_insert_self a s)) (hg_supp a (Finset.mem_insert_self a s))
        (ContDiff.sum fun i hi ↦ contDiff_const.mul (hg_cd i (Finset.mem_insert_of_mem hi)))
        (by
          have hfun : (fun x ↦ ∑ i ∈ s, c i * g i x) = ∑ i ∈ s, fun x ↦ c i * g i x := by
            ext x; simp [Finset.sum_apply]
          rw [hfun]; exact HasCompactSupport.finset_sum fun i hi ↦
            (hg_supp i (Finset.mem_insert_of_mem hi)).mul_left)
      simp only [one_mul] at h1'
      rw [h1', ih (fun i hi ↦ hg_cd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg_supp i (Finset.mem_insert_of_mem hi))]
  have hsum_i : ∀ i : Fin N,
      T (fun x ↦ ∑ j ∈ (Finset.univ : Finset (Fin N)), a₂ i j * ψ₂ i j x) = 0 := fun i ↦ by
    rw [hT_finset Finset.univ (a₂ i) (ψ₂ i) (fun j _ ↦ hψ₂_cd i j) (fun j _ ↦ hψ₂_supp i j)]
    simp [hT_ψ₂]
  have hsum_all : T (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)),
      (1 : ℝ) * (∑ j : Fin N, a₂ i j * ψ₂ i j x)) = 0 := by
    rw [hT_finset Finset.univ (fun _ ↦ (1 : ℝ))
      (fun i x ↦ ∑ j : Fin N, a₂ i j * ψ₂ i j x)
      (fun i _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul (hψ₂_cd i j))
      (fun i _ ↦ by
        have hfun : (fun x ↦ ∑ j : Fin N, a₂ i j * ψ₂ i j x) =
            ∑ j : Fin N, fun x ↦ a₂ i j * ψ₂ i j x := by ext x; simp [Finset.sum_apply]
        rw [hfun]; exact HasCompactSupport.finset_sum fun j _ ↦ (hψ₂_supp i j).mul_left)]
    simp [hsum_i]
  have h1_eq : (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)),
      (1 : ℝ) * (∑ j : Fin N, a₂ i j * ψ₂ i j x)) =
      (fun x ↦ ∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x) := funext fun _ ↦ by simp
  rw [h1_eq] at hsum_all
  have hfull := hT_lin (1 / 2 : ℝ) 0
    (fun x ↦ ∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x) ζ
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul (hψ₂_cd i j))
    (by
      have hfun : (fun x ↦ ∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x) =
          ∑ i : Fin N, ∑ j : Fin N, fun x ↦ a₂ i j * ψ₂ i j x := by
        ext x; simp [Finset.sum_apply]
      rw [hfun]; exact HasCompactSupport.finset_sum fun i _ ↦
        HasCompactSupport.finset_sum fun j _ ↦ (hψ₂_supp i j).mul_left)
    hζ_cd hζ_supp
  have hP₂_eq : (fun x ↦ (1 / 2 : ℝ) *
      (∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x) + 0 * ζ x) =
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, a₂ i j * ψ₂ i j x :=
    funext fun _ ↦ by ring
  rw [hP₂_eq, hsum_all] at hfull
  linarith

private lemma diracDistr_single_sum_eq {N : ℕ}
    (T : (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (hT_lin : ∀ a b : ℝ, ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ξ₁ → HasCompactSupport ξ₁ → ContDiff ℝ ∞ ξ₂ → HasCompactSupport ξ₂ →
      T (fun x ↦ a * ξ₁ x + b * ξ₂ x) = a * T ξ₁ + b * T ξ₂)
    {ψ₁ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ₁_cd : ∀ i, ContDiff ℝ ∞ (ψ₁ i))
    (hψ₁_supp : ∀ i, HasCompactSupport (ψ₁ i))
    (a₁ : Fin N → ℝ)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ) :
    T (fun x ↦ ∑ i : Fin N, a₁ i * ψ₁ i x) = ∑ i : Fin N, T (ψ₁ i) * a₁ i := by
  have hT_finset : ∀ (s : Finset (Fin N)),
      T (fun x ↦ ∑ i ∈ s, a₁ i * ψ₁ i x) = ∑ i ∈ s, T (ψ₁ i) * a₁ i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 : (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) =
          fun x ↦ (0 : ℝ) * ζ x + (0 : ℝ) * ζ x := funext fun _ ↦ by ring
      have := hT_lin 0 0 ζ ζ hζ_cd hζ_supp hζ_cd hζ_supp
      simpa only [Finset.sum_empty] using (congrArg T h0).trans (by linarith)
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1' := hT_lin (a₁ a) 1 (ψ₁ a) (fun x ↦ ∑ i ∈ s, a₁ i * ψ₁ i x)
        (hψ₁_cd a) (hψ₁_supp a)
        (ContDiff.sum fun i _ ↦ contDiff_const.mul (hψ₁_cd i))
        (by
          have hfun : (fun x ↦ ∑ i ∈ s, a₁ i * ψ₁ i x) = ∑ i ∈ s, fun x ↦ a₁ i * ψ₁ i x := by
            ext x; simp [Finset.sum_apply]
          rw [hfun]; exact HasCompactSupport.finset_sum fun i _ ↦ (hψ₁_supp i).mul_left)
      simp only [one_mul] at h1'
      rw [h1', ih, mul_comm (a₁ a)]
  exact hT_finset Finset.univ

/-- First stage of the Brezis–Lions representation: any distribution supported at `{0}` arising
from `-Δ u + u = f` on `ℝ^N \ {0}` with `u, f ∈ L¹_loc(ℝ^N)` (`N ≥ 3`) is a linear combination
`c₀ δ₀ - ∑ i b_i ∂_i δ₀` of the Dirac mass and first-order partial derivatives at `0`. -/
theorem exists_dirac_dipole_of_punctured_sol {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ)) (hu_loc : LocallyIntegrable u volume)
    (hf_loc : LocallyIntegrable f volume) (h_pde : ∀ x ≠ 0, -Δ u x + u x = f x) :
    ∃ (c₀ : ℝ) (b : Fin N → ℝ),
      ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
        ∫ x : EuclideanSpace ℝ (Fin N), (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) =
          c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (EuclideanSpace.single i 1) := by
  let T : (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ := diracDistr u f
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  have hT_int : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      Integrable (fun x ↦ u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) volume := fun ξ hξ hξc ↦
    ((integrable_mul_of_loc_dirac hu_loc (hξ.of_le (by simp)).continuous_laplacian.neg
      hξc.laplacian.neg).add (integrable_mul_of_loc_dirac hu_loc hξ.continuous hξc)).sub
      (integrable_mul_of_loc_dirac hf_loc hξ.continuous hξc)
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
    dsimp [T, diracDistr]
    rw [show (∫ x, (u x * (-Δ (fun y ↦ a * ξ₁ y + b * ξ₂ y) x) +
          u x * (a * ξ₁ x + b * ξ₂ x) - f x * (a * ξ₁ x + b * ξ₂ x))) =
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
    have hI1 := integrable_mul_of_loc_dirac hu_loc (hξ.of_le (by simp)).continuous_laplacian.neg
      hξc.laplacian.neg
    have hI2 := integrable_mul_of_loc_dirac hu_loc hξ.continuous hξc
    have hI3 := integrable_mul_of_loc_dirac hf_loc hξ.continuous hξc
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
    dsimp [T, diracDistr]
    have hsplit_u : ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f x * ξ x) =
        ((∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x) - ∫ x, f x * ξ x :=
      (integral_sub (hI1.add hI2) hI3).trans (by congr 1; exact integral_add hI1 hI2)
    rw [hsplit_u,
      show ∫ x, u x * (-Δ ξ x) = -(∫ x, Δ ξ x * u x) by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring),
      hgreen, hf_eq, hadd_f]; ring
  obtain ⟨Ccut, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℝ (Fin N))
  have hCcut0 : 0 ≤ Ccut := by
    obtain ⟨χ, -, -, -, -, hD, -, -⟩ := hcut 1 zero_lt_one
    simpa using (norm_nonneg (fderiv ℝ χ 0)).trans (hD 0)
  have hT_vanish2 : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ξ 0 = 0 → fderiv ℝ ξ 0 = 0 → fderiv ℝ (fderiv ℝ ξ) 0 = 0 → T ξ = 0 := by
    intro ξ hξ hξc h0 h1 h2
    obtain ⟨C₃, hC₃⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
        ((hξ.of_le (by simp : (3 : WithTop ℕ∞) ≤ _)).continuous_iteratedFDeriv').continuousOn
    have hC₃_nn : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0 (mem_closedBall_self zero_le_one))
    have hbd2 : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖fderiv ℝ (fderiv ℝ ξ) x‖ ≤ C₃ * r := fun r hr hr1 x hx ↦ by
      have hlip : ‖fderiv ℝ (fderiv ℝ ξ) x - fderiv ℝ (fderiv ℝ ξ) 0‖ ≤ C₃ * ‖x - 0‖ := by
        simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) r)
            |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
              (f := fderiv ℝ (fderiv ℝ ξ)) (C := C₃)
              (fun z _ ↦ (((((hξ.of_le (by simp : (3 : WithTop ℕ∞) ≤ _)).fderiv_right
                (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
                one_ne_zero z) |>.hasFDerivAt).hasFDerivWithinAt)
              (fun z hz ↦ by
                rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
                  norm_iteratedFDeriv_fderiv]
                exact hC₃ z (closedBall_subset_closedBall hr1 hz))
              (mem_closedBall_self hr.le) hx
      rw [h2, sub_zero, sub_zero] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC₃_nn)
    have hbd1 : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖fderiv ℝ ξ x‖ ≤ C₃ * r ^ 2 := fun r hr hr1 x hx ↦ by
      have hlip :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) r)
          |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := fderiv ℝ ξ) (C := C₃ * r)
            (fun z _ ↦ (((hξ.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).fderiv_right
              (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
            (fun z hz ↦ hbd2 r hr hr1 z hz) (mem_closedBall_self hr.le) hx
      rw [h1, sub_zero, sub_zero] at hlip
      exact hlip.trans (by
        calc (C₃ * r) * ‖x‖ ≤ (C₃ * r) * r := mul_le_mul_of_nonneg_left
              (mem_closedBall_zero_iff.mp hx) (mul_nonneg hC₃_nn hr.le)
          _ = C₃ * r ^ 2 := by ring)
    have hbd0 : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        |ξ x| ≤ C₃ * r ^ 3 := fun r hr hr1 x hx ↦ by
      have hlip :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) r)
          |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := ξ) (C := C₃ * r ^ 2)
            (fun z _ ↦ (hξ.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
            (fun z hz ↦ hbd1 r hr hr1 z hz) (mem_closedBall_self hr.le) hx
      rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hlip
      exact hlip.trans (by
        calc (C₃ * r ^ 2) * ‖x‖ ≤ (C₃ * r ^ 2) * r := mul_le_mul_of_nonneg_left
              (mem_closedBall_zero_iff.mp hx) (by positivity)
          _ = C₃ * r ^ 3 := by ring)
    have hΔbd : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        |Δ ξ x| ≤ (N : ℝ) * C₃ * r := fun r hr hr1 x hx ↦ by
      rw [laplacian_eq_sum_single]
      calc |∑ i : Fin N, fderiv ℝ (fderiv ℝ ξ) x (e i) (e i)|
          ≤ ∑ i : Fin N, |fderiv ℝ (fderiv ℝ ξ) x (e i) (e i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (C₃ * r) := Finset.sum_le_sum fun i _ ↦ by
            have hei : ‖e i‖ ≤ 1 := by dsimp [e]; rw [PiLp.norm_single 2 _, norm_one]
            calc |fderiv ℝ (fderiv ℝ ξ) x (e i) (e i)|
                = ‖fderiv ℝ (fderiv ℝ ξ) x (e i) (e i)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (fderiv ℝ ξ) x (e i)‖ * ‖e i‖ :=
                  (fderiv ℝ (fderiv ℝ ξ) x (e i)).le_opNorm _
              _ ≤ (‖fderiv ℝ (fderiv ℝ ξ) x‖ * ‖e i‖) * ‖e i‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ξ) x).le_opNorm _)
                    (norm_nonneg _)
              _ ≤ ((C₃ * r) * 1) * 1 :=
                  mul_le_mul (mul_le_mul (hbd2 r hr hr1 x hx) hei (norm_nonneg _) (by positivity))
                    hei (norm_nonneg _) (by positivity)
              _ = C₃ * r := by ring
        _ = (N : ℝ) * C₃ * r := by simp; ring
    let Iu : ℝ := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, |u x|
    let If : ℝ := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, |f x|
    have hIu_nn : 0 ≤ Iu := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
    have hIf_nn : 0 ≤ If := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
    have hK_bd : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        |T ξ| ≤ ((2 * (N : ℝ) * C₃ + 8 * Ccut * C₃ + 8 * Ccut * C₃ + 8 * C₃) * Iu +
          8 * C₃ * If) * ε := fun ε hε hε2 ↦ by
      obtain ⟨χ, hχ_cd, hχ_supp, hχ_one, hχ_zero, hχ_grad, hχ_lap, hχ_range⟩ := hcut ε hε
      have hsub : T ξ = T (fun x ↦ χ x * ξ x) := by
        have hdiff : T (fun x ↦ (1 - χ x) * ξ x) = 0 := by
          refine hT_away _ ((contDiff_const.sub hχ_cd).mul hξ) hξc.mul_left fun z hz ↦ ?_
          by_contra h0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h0; subst h0
          have hev : (fun x ↦ (1 - χ x) * ξ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] 0 :=
            (hχ_one 0 (by simpa using hε)).mono fun y hy ↦ by dsimp only at hy ⊢; simp [hy]
          exact absurd hz (notMem_tsupport_iff_eventuallyEq.mpr hev)
        have hsum : (fun x ↦ (1 : ℝ) * (χ x * ξ x) + 1 * ((1 - χ x) * ξ x)) = ξ :=
          funext fun x ↦ by ring
        have hlin := hT_lin 1 1 (fun x ↦ χ x * ξ x) (fun x ↦ (1 - χ x) * ξ x)
          (hχ_cd.mul hξ) hξc.mul_left ((contDiff_const.sub hχ_cd).mul hξ) hξc.mul_left
        rw [hsum, one_mul, one_mul, hdiff, add_zero] at hlin; exact hlin
      rw [hsub]
      let g := fun x ↦ χ x * ξ x
      have hsupp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ε) →
          u x * (-Δ g x) + u x * g x - f x * g x = 0 := fun x hx ↦ by
        have hx_gt : 2 * ε < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
        have hev : g =ᶠ[𝓝 x] 0 := (hχ_zero x hx_gt).mono fun y hy ↦ by simp [g, hy]
        have hΔ0 : Δ g x = 0 := by
          rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_eq_sum_single]; simp
        have hg0 : g x = 0 := hev.eq_of_nhds
        simp [hg0, hΔ0]
      dsimp [T, diracDistr]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      let B₀ : ℝ := (2 * (N : ℝ) * C₃ + 8 * Ccut * C₃ + 8 * Ccut * C₃ + 8 * C₃) * ε
      have hpt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ε),
          |u x * (-Δ g x) + u x * g x - f x * g x| ≤ B₀ * |u x| + (8 * C₃ * ε) * |f x| :=
        fun x hx ↦ by
          have hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
            closedBall_subset_closedBall (by linarith) hx
          have h2ε1 : 2 * ε ≤ 1 := by linarith
          have hg_bd : |g x| ≤ 8 * C₃ * ε ^ 3 := by
            rw [abs_mul, abs_of_nonneg (hχ_range x).1]
            calc χ x * |ξ x| ≤ 1 * (C₃ * (2 * ε) ^ 3) :=
                  mul_le_mul (hχ_range x).2 (hbd0 (2 * ε) (by positivity) h2ε1 x hx)
                    (abs_nonneg _) zero_le_one
              _ = 8 * C₃ * ε ^ 3 := by ring
          have hg_bd1 : |g x| ≤ 8 * C₃ * ε := by
            have hε2 : ε ^ 2 ≤ 1 := by nlinarith
            have hεsq : ε ^ 3 ≤ ε := by
              calc ε ^ 3 = ε ^ 2 * ε := by ring
                _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε2 hε.le
                _ = ε := one_mul _
            exact hg_bd.trans (by nlinarith)
          have hleib := ((hχ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt
            (x := x)).laplacian_fun_mul ((hξ.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt)
          have hgrad : |⟪∇ χ x, ∇ ξ x⟫_ℝ| ≤ (Ccut / ε) * (C₃ * (2 * ε) ^ 2) := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
            exact mul_le_mul (hχ_grad x) (hbd1 (2 * ε) (by positivity) h2ε1 x hx)
              (norm_nonneg _) (by positivity)
          have hΔg : |Δ g x| ≤ (2 * (N : ℝ) * C₃ + 8 * Ccut * C₃ + 8 * Ccut * C₃) * ε := by
            rw [show Δ g x = χ x * Δ ξ x + 2 * ⟪∇ χ x, ∇ ξ x⟫_ℝ + Δ χ x * ξ x by
              dsimp [g]; rw [hleib, mul_comm (ξ x) (Δ χ x)]]
            have h1 : |χ x * Δ ξ x| ≤ (N : ℝ) * C₃ * (2 * ε) := by
              rw [abs_mul, abs_of_nonneg (hχ_range x).1]
              exact (mul_le_mul (hχ_range x).2 (hΔbd (2 * ε) (by positivity) h2ε1 x hx)
                (abs_nonneg _) zero_le_one).trans_eq (by ring)
            have h2' : |2 * ⟪∇ χ x, ∇ ξ x⟫_ℝ| ≤ 8 * Ccut * C₃ * ε := by
              rw [abs_mul, abs_of_pos zero_lt_two]
              calc 2 * |⟪∇ χ x, ∇ ξ x⟫_ℝ| ≤ 2 * ((Ccut / ε) * (C₃ * (2 * ε) ^ 2)) := by gcongr
                _ = 8 * Ccut * C₃ * ε := by field_simp [hε.ne']; ring
            have h3' : |Δ χ x * ξ x| ≤ 8 * Ccut * C₃ * ε := by
              rw [abs_mul]
              calc |Δ χ x| * |ξ x| ≤ (Ccut / ε ^ 2) * (C₃ * (2 * ε) ^ 3) :=
                    mul_le_mul (by simpa [Real.norm_eq_abs] using hχ_lap x)
                      (hbd0 (2 * ε) (by positivity) h2ε1 x hx) (abs_nonneg _) (by positivity)
                _ = 8 * Ccut * C₃ * ε := by field_simp [hε.ne']; ring
            have := abs_add_le (χ x * Δ ξ x + 2 * ⟪∇ χ x, ∇ ξ x⟫_ℝ) (Δ χ x * ξ x)
            have := abs_add_le (χ x * Δ ξ x) (2 * ⟪∇ χ x, ∇ ξ x⟫_ℝ); linarith
          have := abs_sub (u x * (-Δ g x) + u x * g x) (f x * g x)
          have := abs_add_le (u x * (-Δ g x)) (u x * g x)
          rw [abs_mul, abs_mul, abs_mul, abs_neg] at *
          nlinarith [abs_nonneg (u x), abs_nonneg (f x)]
      have hint_dom : IntegrableOn (fun x ↦ B₀ * |u x| + (8 * C₃ * ε) * |f x|)
          (closedBall 0 (2 * ε)) volume :=
        (((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * ε))).norm.const_mul B₀).add
          (((hf_loc.integrableOn_isCompact
            (isCompact_closedBall 0 (2 * ε))).norm.const_mul (8 * C₃ * ε))))
      have hint_lhs : IntegrableOn (fun x ↦ u x * (-Δ g x) + u x * g x - f x * g x)
          (closedBall 0 (2 * ε)) volume :=
        (hT_int g (hχ_cd.mul hξ) hξc.mul_left).integrableOn
      calc |∫ x in closedBall 0 (2 * ε), (u x * (-Δ g x) + u x * g x - f x * g x)|
          ≤ ∫ x in closedBall 0 (2 * ε), |u x * (-Δ g x) + u x * g x - f x * g x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in closedBall 0 (2 * ε), (B₀ * |u x| + (8 * C₃ * ε) * |f x|) :=
            setIntegral_mono_on hint_lhs.abs hint_dom measurableSet_closedBall hpt
        _ = (B₀ * ∫ x in closedBall 0 (2 * ε), |u x|) +
              (8 * C₃ * ε) * ∫ x in closedBall 0 (2 * ε), |f x| := by
            have hiu : IntegrableOn (fun x ↦ B₀ * |u x|) (closedBall 0 (2 * ε)) volume :=
              (hu_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * ε))).norm.const_mul B₀
            have hif : IntegrableOn (fun x ↦ (8 * C₃ * ε) * |f x|)
                (closedBall 0 (2 * ε)) volume :=
              (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * ε))).norm.const_mul
                (8 * C₃ * ε)
            rw [integral_add hiu hif, integral_const_mul, integral_const_mul]
        _ ≤ B₀ * Iu + (8 * C₃ * ε) * If := by
            have hmono_u : ∫ x in closedBall 0 (2 * ε), |u x| ≤ Iu :=
              setIntegral_mono_set (hu_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
                (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Eventually.of_forall (closedBall_subset_closedBall (by linarith)))
            have hmono_f : ∫ x in closedBall 0 (2 * ε), |f x| ≤ If :=
              setIntegral_mono_set (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
                (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Eventually.of_forall (closedBall_subset_closedBall (by linarith)))
            exact add_le_add (mul_le_mul_of_nonneg_left hmono_u (by positivity))
              (mul_le_mul_of_nonneg_left hmono_f (by positivity))
        _ = _ := by dsimp [B₀]; ring
    by_contra hne
    let Mtot := (2 * (N : ℝ) * C₃ + 8 * Ccut * C₃ + 8 * Ccut * C₃ + 8 * C₃) * Iu + 8 * C₃ * If
    have hMtot : 0 ≤ Mtot := by positivity
    let ε := min (1 / 2) (|T ξ| / (2 * (Mtot + 1)))
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by positivity))
    have hle := hK_bd ε hε (min_le_left _ _)
    have h1 : Mtot * ε ≤ |T ξ| / 2 := by
      have hε2 : ε ≤ |T ξ| / (2 * (Mtot + 1)) := min_le_right _ _
      calc Mtot * ε ≤ Mtot * (|T ξ| / (2 * (Mtot + 1))) := mul_le_mul_of_nonneg_left hε2 hMtot
        _ ≤ (Mtot + 1) * (|T ξ| / (2 * (Mtot + 1))) := by gcongr; linarith
        _ = |T ξ| / 2 := by field_simp [(by linarith : Mtot + 1 ≠ 0)]
    linarith [abs_pos.mpr hne]
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_one, _, _, _, _⟩ := hcut 1 zero_lt_one
  let ψ₁ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i x ↦ x.ofLp i * ζ x
  let ψ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i j x ↦ x.ofLp i * x.ofLp j * ζ x
  have hcoord_cd : ∀ i : Fin N, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i :
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
  have hψ₁_cd : ∀ i, ContDiff ℝ ∞ (ψ₁ i) := fun i ↦ (hcoord_cd i).mul hζ_cd
  have hψ₁_supp : ∀ i, HasCompactSupport (ψ₁ i) := fun i ↦ hζ_supp.mul_left
  have hψ₂_cd : ∀ i j, ContDiff ℝ ∞ (ψ₂ i j) :=
    fun i j ↦ ((hcoord_cd i).mul (hcoord_cd j)).mul hζ_cd
  have hψ₂_supp : ∀ i j, HasCompactSupport (ψ₂ i j) := fun i j ↦ hζ_supp.mul_left
  have hT_ψ₂ : ∀ i j : Fin N, T (ψ₂ i j) = 0 := fun i j ↦ by
    have ht_zero : Tendsto (fun n : ℕ ↦
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4))).indicator
            (fun x ↦ |u x| + |f x|) x) atTop (𝓝 0) := by
      have hint1 : IntegrableOn (fun x ↦ |u x| + |f x|) (closedBall 0 1) volume :=
        (hu_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm.add
          (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
      rw [← integral_zero (EuclideanSpace ℝ (Fin N)) ℝ (μ := volume.restrict (closedBall 0 1))]
      refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ |u x| + |f x|)
        (fun n ↦ hint1.aestronglyMeasurable.indicator measurableSet_closedBall)
        hint1 (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
            add_nonneg (abs_nonneg _) (abs_nonneg _)) x)]
        by_cases hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4))
        · simp [hxB]
        · simp [hxB, add_nonneg]
      · filter_upwards [ae_restrict_of_ae (ae_ne_zero_dirac hN)] with x hx
        have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / ‖x‖)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
        have hnot : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4)) := by
          rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀ (by positivity)]
          have : (2 : ℝ) / ‖x‖ < (n : ℝ) + 4 :=
            lt_of_lt_of_le hn₀ (by exact_mod_cast le_trans hn (by omega))
          calc 2 = ‖x‖ * (2 / ‖x‖) := by field_simp [hx0.ne']
            _ < ‖x‖ * ((n : ℝ) + 4) := mul_lt_mul_of_pos_left this hx0
        simp [hnot]
    let B₂ : ℝ := 2 + 8 * Ccut + 4 * Ccut + 1
    have hB₂_nn : 0 ≤ B₂ := by positivity
    have hbd_n : ∀ n : ℕ, |T (ψ₂ i j)| ≤ B₂ *
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4))).indicator
            (fun x ↦ |u x| + |f x|) x := fun n ↦ by
      let ε : ℝ := 1 / ((n : ℝ) + 4)
      have hε : 0 < ε := by dsimp [ε]; positivity
      have h2ε1 : 2 * ε ≤ 1 := by dsimp [ε]; rw [mul_one_div, div_le_one (by positivity)]; linarith
      obtain ⟨χ, hχ_cd, hχ_supp, hχ_one, hχ_zero, hχ_grad, hχ_lap, hχ_range⟩ := hcut ε hε
      let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ x.ofLp i * x.ofLp j * χ x
      have hθ_cd : ContDiff ℝ ∞ θ := ((hcoord_cd i).mul (hcoord_cd j)).mul hχ_cd
      have hθ_supp : HasCompactSupport θ := hχ_supp.mul_left
      have heq_T : T (ψ₂ i j) = T θ := by
        have hdiff : T (fun x ↦ ψ₂ i j x + (-1 : ℝ) * θ x) = 0 := by
          refine hT_away _ ((hψ₂_cd i j).add (contDiff_const.mul hθ_cd))
            ((hψ₂_supp i j).add hθ_supp.mul_left) fun z hz ↦ ?_
          by_contra h0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h0; subst h0
          have hz0 :
              (fun x ↦ ψ₂ i j x + (-1 : ℝ) * θ x) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] 0 := by
            filter_upwards [hζ_one 0 (by simp), hχ_one 0 (by simpa using hε)] with y hyζ hyχ
            simp [ψ₂, θ, hyζ, hyχ]
          exact absurd hz (notMem_tsupport_iff_eventuallyEq.mpr hz0)
        have hlin := hT_lin 1 (-1) (ψ₂ i j) θ (hψ₂_cd i j) (hψ₂_supp i j) hθ_cd hθ_supp
        simp only [one_mul, neg_one_mul] at hlin
        rw [show (fun x ↦ ψ₂ i j x + -θ x) = fun x ↦ ψ₂ i j x + (-1 : ℝ) * θ x from
          funext fun x ↦ by ring, hdiff] at hlin
        linarith
      rw [heq_T]
      have hsupp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ε) →
          u x * (-Δ θ x) + u x * θ x - f x * θ x = 0 := fun x hx ↦ by
        have hx_gt : 2 * ε < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
        have hev : θ =ᶠ[𝓝 x] 0 := (hχ_zero x hx_gt).mono fun y hy ↦ by simp [θ, hy]
        have hΔ0 : Δ θ x = 0 := by
          rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_eq_sum_single]; simp
        have hθ0 : θ x = 0 := hev.eq_of_nhds
        simp [hθ0, hΔ0]
      dsimp [T, diracDistr]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hpt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ε),
          |u x * (-Δ θ x) + u x * θ x - f x * θ x| ≤ B₂ * (|u x| + |f x|) := fun x hx ↦ by
        have hx_norm : ‖x‖ ≤ 2 * ε := mem_closedBall_zero_iff.mp hx
        have hxi : |x.ofLp i| ≤ 2 * ε :=
          (PiLp.norm_apply_le x i).trans (by simpa [Real.norm_eq_abs] using hx_norm)
        have hxj : |x.ofLp j| ≤ 2 * ε :=
          (PiLp.norm_apply_le x j).trans (by simpa [Real.norm_eq_abs] using hx_norm)
        have hθ_bd : |θ x| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ_range x).1]
          calc |x.ofLp i| * |x.ofLp j| * χ x ≤ 1 * 1 * 1 :=
                mul_le_mul (mul_le_mul (hxi.trans h2ε1) (hxj.trans h2ε1) (abs_nonneg _) zero_le_one)
                  (hχ_range x).2 (hχ_range x).1 (by norm_num)
            _ = 1 := by ring
        let q : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ z.ofLp i * z.ofLp j
        have hq_cd : ContDiff ℝ 2 q :=
          ((hcoord_cd i).mul (hcoord_cd j)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hq_fderiv : ∀ z, ‖fderiv ℝ q z‖ ≤ 2 * ‖z‖ := fun z ↦ by
          have hfd : fderiv ℝ q z = z.ofLp i • (EuclideanSpace.proj j : _ →L[ℝ] ℝ) +
              z.ofLp j • (EuclideanSpace.proj i : _ →L[ℝ] ℝ) :=
            (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
              (x := z)).fun_mul ((EuclideanSpace.proj j :
                EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt (x := z))).fderiv
          rw [hfd]
          calc ‖z.ofLp i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) +
                  z.ofLp j • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖
              ≤ ‖z.ofLp i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖ +
                  ‖z.ofLp j • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖ :=
                norm_add_le _ _
            _ ≤ |z.ofLp i| * 1 + |z.ofLp j| * 1 := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
                gcongr <;> exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
                  simpa using PiLp.norm_apply_le w _
            _ ≤ ‖z‖ + ‖z‖ := by
                rw [mul_one, mul_one]; exact add_le_add (PiLp.norm_apply_le z i)
                  (PiLp.norm_apply_le z j)
            _ = 2 * ‖z‖ := by ring
        have hq_lap : |Δ q x| ≤ 2 := by
          rw [laplacian_eq_sum_single]
          have hfd2 : ∀ k : Fin N,
              fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
                2 * (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) := fun k ↦ by
            let pi : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
              EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i
            let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
              EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j
            have hd1 : ∀ z, fderiv ℝ q z = z.ofLp i • pj + z.ofLp j • pi := fun z ↦
              ((pi.hasFDerivAt (x := z)).fun_mul (pj.hasFDerivAt (x := z))).fderiv
            have hd2 : HasFDerivAt (fderiv ℝ q)
                (ContinuousLinearMap.smulRight pi pj + ContinuousLinearMap.smulRight pj pi) x := by
              rw [show fderiv ℝ q = fun z ↦ z.ofLp i • pj + z.ofLp j • pi from funext hd1]
              exact (pi.hasFDerivAt.smul_const pj).add (pj.hasFDerivAt.smul_const pi)
            rw [hd2.fderiv]
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              pi, pj, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single,
              PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]; norm_num
          simp_rw [hfd2]
          by_cases hij : i = j
          · subst hij
            rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          · rw [Finset.sum_eq_zero fun k _ ↦ by
              by_cases h1 : i = k
              · subst h1
                have h2 : j ≠ i := Ne.symm hij
                simp [h2]
              · simp [h1]]
            norm_num
        have hleib := (hq_cd.contDiffAt (x := x)).laplacian_fun_mul
          ((hχ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt)
        have hΔθ : |Δ θ x| ≤ 2 + 8 * Ccut + 4 * Ccut := by
          rw [show Δ θ x = Δ q x * χ x + 2 * ⟪∇ q x, ∇ χ x⟫_ℝ + q x * Δ χ x by
            have h1 := hleib; dsimp [θ, q] at h1 ⊢; linarith]
          have h1 : |Δ q x * χ x| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg (hχ_range x).1]
            exact (mul_le_mul hq_lap (hχ_range x).2 (hχ_range x).1 zero_le_two).trans_eq
              (mul_one _)
          have h2 : |2 * ⟪∇ q x, ∇ χ x⟫_ℝ| ≤ 8 * Ccut := by
            rw [abs_mul, abs_of_pos zero_lt_two]
            have hin : |⟪∇ q x, ∇ χ x⟫_ℝ| ≤ 2 * ‖x‖ * (Ccut / ε) := by
              refine (abs_real_inner_le_norm (∇ q x) (∇ χ x)).trans ?_
              rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
              exact mul_le_mul (hq_fderiv x) (hχ_grad x) (norm_nonneg _) (by positivity)
            calc 2 * |⟪∇ q x, ∇ χ x⟫_ℝ| ≤ 2 * (2 * ‖x‖ * (Ccut / ε)) :=
                  mul_le_mul_of_nonneg_left hin zero_le_two
              _ ≤ 2 * (2 * (2 * ε) * (Ccut / ε)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_norm zero_le_two)
                      (by positivity)) zero_le_two
              _ = 8 * Ccut := by field_simp [hε.ne']; ring
          have h3 : |q x * Δ χ x| ≤ 4 * Ccut := by
            rw [abs_mul]
            have hq_bd : |q x| ≤ 4 * ε ^ 2 := by
              dsimp [q]; rw [abs_mul]
              exact (mul_le_mul hxi hxj (abs_nonneg _) (by positivity)).trans_eq (by ring)
            calc |q x| * |Δ χ x| ≤ (4 * ε ^ 2) * (Ccut / ε ^ 2) :=
                  mul_le_mul hq_bd (by simpa [Real.norm_eq_abs] using hχ_lap x) (abs_nonneg _)
                    (by positivity)
              _ = 4 * Ccut := by field_simp [hε.ne']
          have := abs_add_le (Δ q x * χ x + 2 * ⟪∇ q x, ∇ χ x⟫_ℝ) (q x * Δ χ x)
          have := abs_add_le (Δ q x * χ x) (2 * ⟪∇ q x, ∇ χ x⟫_ℝ)
          linarith
        have h_sub : |u x * (-Δ θ x) + u x * θ x - f x * θ x| ≤
            |u x * (-Δ θ x) + u x * θ x| + |f x| * |θ x| := by
          simpa only [abs_mul] using abs_sub (u x * (-Δ θ x) + u x * θ x) (f x * θ x)
        have h_add : |u x * (-Δ θ x) + u x * θ x| ≤
            |u x| * |Δ θ x| + |u x| * |θ x| := by
          simpa only [abs_mul, abs_neg] using abs_add_le (u x * (-Δ θ x)) (u x * θ x)
        dsimp [B₂]; nlinarith [abs_nonneg (u x), abs_nonneg (f x)]
      have hint_lhs : IntegrableOn (fun x ↦ u x * (-Δ θ x) + u x * θ x - f x * θ x)
          (closedBall 0 (2 * ε)) volume :=
        (hT_int θ hθ_cd hθ_supp).integrableOn
      have hint_rhs : IntegrableOn (fun x ↦ B₂ * (|u x| + |f x|))
          (closedBall 0 (2 * ε)) volume :=
        ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * ε))).norm.add
          (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * ε))).norm).const_mul B₂
      calc |∫ x in closedBall 0 (2 * ε), (u x * (-Δ θ x) + u x * θ x - f x * θ x)|
          ≤ ∫ x in closedBall 0 (2 * ε), |u x * (-Δ θ x) + u x * θ x - f x * θ x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in closedBall 0 (2 * ε), B₂ * (|u x| + |f x|) :=
            setIntegral_mono_on hint_lhs.abs hint_rhs measurableSet_closedBall hpt
        _ = B₂ * ∫ x in closedBall 0 (2 * ε), (|u x| + |f x|) := integral_const_mul _ _
        _ = B₂ * ∫ x in closedBall 0 1,
              (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4))).indicator
                (fun x ↦ |u x| + |f x|) x := by
            congr 1
            have hrad : 2 * ε = 2 / ((n : ℝ) + 4) := by dsimp [ε]; ring
            have hsub : closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 / ((n : ℝ) + 4)) ⊆
                closedBall 0 1 := closedBall_subset_closedBall (by rw [← hrad]; exact h2ε1)
            rw [hrad, setIntegral_indicator measurableSet_closedBall,
              Set.inter_eq_self_of_subset_right hsub]
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [mul_zero] using ht_zero.const_mul B₂) hbd_n)
  let c₀ : ℝ := T ζ
  let b : Fin N → ℝ := fun i ↦ T (ψ₁ i)
  have hT_rep : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      T ξ = c₀ * ξ 0 + ∑ i : Fin N, b i * fderiv ℝ ξ 0 (e i) := by
    intro ξ hξ hξc
    let P₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ξ 0 * ζ x
    let P₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, fderiv ℝ ξ 0 (e i) * ψ₁ i x
    let P₂ : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j) * ψ₂ i j x
    let ξtilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ξ x - (P₀ x + P₁ x + P₂ x)
    obtain ⟨hP₀_cd, hP₁_cd, hP₂_cd, hP₀_supp, hP₁_supp, hP₂_supp,
      hξt_cd, hξt_supp, h0, h1, h2⟩ :=
      taylor_rem_derivs_zero hξ hξc hζ_cd hζ_supp hζ_one
    have hvan := hT_vanish2 ξtilde hξt_cd hξt_supp h0 h1 h2
    have hT_add : T ξ = T P₀ + T P₁ + T P₂ := by
      have h1' := hT_lin 1 1 ξtilde (fun x ↦ P₀ x + P₁ x + P₂ x) hξt_cd hξt_supp
        ((hP₀_cd.add hP₁_cd).add hP₂_cd) ((hP₀_supp.add hP₁_supp).add hP₂_supp)
      have hsum' : (fun x ↦ 1 * ξtilde x + 1 * (P₀ x + P₁ x + P₂ x)) = ξ :=
        funext fun x ↦ by dsimp [ξtilde]; ring
      rw [hsum', one_mul, one_mul, hvan, zero_add] at h1'
      have h2' := hT_lin 1 1 (fun x ↦ P₀ x + P₁ x) P₂ (hP₀_cd.add hP₁_cd) (hP₀_supp.add hP₁_supp)
        hP₂_cd hP₂_supp
      have h3' := hT_lin 1 1 P₀ P₁ hP₀_cd hP₀_supp hP₁_cd hP₁_supp
      simp only [one_mul] at h2' h3'
      rw [h1', h2', h3']
    have hTP₀ : T P₀ = c₀ * ξ 0 := by
      have := hT_lin (ξ 0) 0 ζ ζ hζ_cd hζ_supp hζ_cd hζ_supp
      have hfun : (fun x ↦ ξ 0 * ζ x + 0 * ζ x) = P₀ := funext fun x ↦ by simp [P₀]
      rw [hfun] at this; linarith
    have hTP₁ : T P₁ = ∑ i : Fin N, b i * fderiv ℝ ξ 0 (e i) :=
      diracDistr_single_sum_eq T hT_lin hψ₁_cd hψ₁_supp
        (fun i ↦ fderiv ℝ ξ 0 (e i)) hζ_cd hζ_supp
    have hTP₂ : T P₂ = 0 :=
      diracDistr_double_sum_eq_zero T hT_lin hψ₂_cd hψ₂_supp hT_ψ₂
        (fun i j ↦ fderiv ℝ (fderiv ℝ ξ) 0 (e i) (e j)) hζ_cd hζ_supp
    rw [hT_add, hTP₀, hTP₁, hTP₂, add_zero]
  exact ⟨c₀, b, hT_rep⟩

end DiracDipole

end Papers.arxiv_1610_09062
