module

public import Papers.arxiv_1608_06595.FirstOrderStabilizer
public import TauCeti.Topology.Algebra.Group.Connected

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Loss of Dimension in Stabilizers

This module formalizes Section 11 of Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

1. **Constant-dimension stabilizer decay**
   (`Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq`):
   If a finite-dimensional real Lie group `G` acts `C^∞`-smoothly on a finite-dimensional
   boundaryless Hausdorff real manifold `M`, the action of the identity component `G°` is fixpoint
   rare, and the isotropy Lie algebra `𝔤_p` has constant positive dimension `k ≥ 1` everywhere on
   `M`, then on a dense open subset of `M` the first-order isotropy Lie algebra `𝔤'_p` satisfies
   `dim 𝔤'_p < k`.
2. **Generic stabilizer decay**
   (`Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred`):
   Under the same smoothness and fixpoint-rarity assumptions, if `dim 𝔤_p ≤ k` (`k ≥ 1`) holds on a
   dense open subset of `M`, then `dim 𝔤'_p ≤ k - 1` holds on a dense open subset of `M`.

## Main declarations

- `Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq`: strict decay
  of first-order
  stabilizer dimension when the isotropy Lie algebra has constant positive dimension `k ≥ 1`.
- `Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred`: drop by at
  least one from a
  generic upper bound `dim 𝔤_p ≤ k` (`k ≥ 1`) to `dim 𝔤'_p ≤ k - 1`.

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Lemma 11.1 (Section 11):
    `Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq`.
  - Lemma 11.2 (Section 11):
    `Papers.arxiv_1608_06595.eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

section StabilizerDecay

variable {EG HG G EM HM M : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul IG IM ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
private theorem mulInvariantExp_mem_connectedComponentOfOne [IsTopologicalGroup G]
    [CompleteSpace EG] (ξ : GroupLieAlgebra IG G) :
    mulInvariantExp (I := IG) (G := G) ξ ∈ Subgroup.connectedComponentOfOne G := by
  have hcont : Continuous fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) :=
    (contMDiff_mulInvariantExp_smul (I := IG) (G := G) ξ).continuous
  have h1 : (1 : G) ∈ range fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) :=
    ⟨0, by simp⟩
  have hξ : mulInvariantExp (I := IG) (G := G) ξ ∈
      range fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) :=
    ⟨1, by simp⟩
  exact (isPreconnected_range hcont).subset_connectedComponent h1 hξ

omit [FiniteDimensional ℝ EG] [T2Space G] [FiniteDimensional ℝ EM] [T2Space M] in
private theorem contDiffAt_coordAction {p₀ p : M} (hp : p ∈ (extChartAt IM p₀).source) :
    ContDiffAt ℝ ∞
      (fun z : EG × EM ↦
        extChartAt IM p₀ ((extChartAt IG (1 : G)).symm z.1 • (extChartAt IM p₀).symm z.2))
      (extChartAt IG (1 : G) 1, extChartAt IM p₀ p) := by
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM p₀
  have h1src : (1 : G) ∈ φ.source := mem_extChartAt_source (1 : G)
  have h1tgt : φ 1 ∈ φ.target := mem_extChartAt_target (1 : G)
  have hptgt : ψ p ∈ ψ.target := ψ.map_source hp
  have hact : ContMDiffAt (IG.prod IM) IM ∞ (fun q : G × M ↦ q.1 • q.2) (1, p) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞) (G := G) (M := M)).contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, EG) IG ∞ φ.symm (φ 1) :=
    (contMDiffOn_extChartAt_symm (I := IG) (x := (1 : G))).contMDiffAt
      ((isOpen_extChartAt_target (1 : G)).mem_nhds h1tgt)
  have h2 : ContMDiffAt 𝓘(ℝ, EM) IM ∞ ψ.symm (ψ p) :=
    (contMDiffOn_extChartAt_symm (I := IM) (x := p₀)).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hptgt)
  have hprod : ContMDiffAt 𝓘(ℝ, EG × EM) (IG.prod IM) ∞
      (fun z : EG × EM ↦ (φ.symm z.1, ψ.symm z.2)) (φ 1, ψ p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1.prodMap h2
  have hmid : ContMDiffAt 𝓘(ℝ, EG × EM) IM ∞
      ((fun q : G × M ↦ q.1 • q.2) ∘ (fun z : EG × EM ↦ (φ.symm z.1, ψ.symm z.2)))
      (φ 1, ψ p) :=
    hact.comp_of_eq hprod (Prod.ext (φ.left_inv h1src) (ψ.left_inv hp))
  have hp_chart : p ∈ (chartAt HM p₀).source := by rwa [← extChartAt_source IM]
  have hψ_at : ContMDiffAt IM 𝓘(ℝ, EM) ∞ ψ ((1 : G) • p) := by
    rw [one_smul]
    exact (contMDiffOn_extChartAt (I := IM) (x := p₀)).contMDiffAt
      ((chartAt HM p₀).open_source.mem_nhds hp_chart)
  have hmid_val : ((fun q : G × M ↦ q.1 • q.2) ∘
      (fun z : EG × EM ↦ (φ.symm z.1, ψ.symm z.2))) (φ 1, ψ p) = (1 : G) • p := by
    simp [φ.left_inv h1src, ψ.left_inv hp]
  exact contMDiffAt_iff_contDiffAt.1 (hψ_at.comp_of_eq hmid hmid_val)

omit [T2Space G] [IM.Boundaryless] [T2Space M] in
/-- In charts around `1 : G` and `u : M`, the kernel of the coordinate orbit differential
`ξ ↦ D_z (ψ (φ⁻¹ z • ψ⁻¹ x)) |_{z = φ 1}` at `x = ψ p` coincides with the isotropy Lie algebra
`𝔤_p` transported to `EG`. -/
private theorem mem_ker_coordOrbitDeriv_iff {u p : M} (hp : p ∈ (extChartAt IM u).source)
    (v : EG) :
    fderiv ℝ (fun z : EG ↦ extChartAt IM u
        ((extChartAt IG (1 : G)).symm z • (extChartAt IM u).symm (extChartAt IM u p)))
      (extChartAt IG (1 : G) 1) v = 0 ↔
      (tangentSpaceCastModel IG (1 : G)).symm v ∈
        (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p := by
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM u
  let ξ : GroupLieAlgebra IG G := (tangentSpaceCastModel IG (1 : G)).symm v
  have hmf_orb : MDifferentiableAt IG IM (fun g : G ↦ g • p) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) p).mdifferentiableAt (by simp)
  have hchart_p : (1 : G) • p ∈ (chartAt HM u).source := by
    rw [one_smul, ← extChartAt_source IM]
    exact hp
  have hhas := hmf_orb.hasMFDerivAt.hasFDerivWithinAt_of_mem_source
    (mem_chart_source HG 1) hchart_p
  rw [IG.range_eq_univ, hasFDerivWithinAt_univ] at hhas
  have hfun_eq : (ψ ∘ (fun g : G ↦ g • p) ∘ φ.symm) =
      fun z : EG ↦ ψ (φ.symm z • ψ.symm (ψ p)) := by
    funext z
    simp [ψ.left_inv hp]
  rw [hfun_eq] at hhas
  have hp' : (1 : G) • p ∈ ψ.source := by rwa [one_smul]
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := IM) hp'
  have hB_eq : mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← IG.range_eq_univ]
    exact mfderivWithin_range_extChartAt_symm (I := IG) (x := (1 : G))
  have hD_eq := DFunLike.congr_fun hhas.fderiv v
  have hval : fderiv ℝ (fun z : EG ↦ ψ (φ.symm z • ψ.symm (ψ p))) (φ 1) v =
      tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))
        (A (mfderiv IG IM (fun g : G ↦ g • p) 1 ξ)) := by
    rw [hD_eq]
    have hBv : mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1)
        ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm v) = ξ := by
      have h1 := DFunLike.congr_fun hB_eq ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm v)
      exact h1
    change tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))
      (mfderiv IM 𝓘(ℝ, EM) ψ ((1 : G) • p)
        (mfderiv IG IM (fun g : G ↦ g • p) 1
          (mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1)
            ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm v)))) = _
    rw [hBv, ← hA]
    rfl
  rw [hval, (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))).map_eq_zero_iff,
    A.map_eq_zero_iff, TauCeti.InfinitesimalAction.mem_isotropy_iff,
    TauCeti.InfinitesimalAction.fundamental_apply, TauCeti.fundamentalVectorField_apply]
  rfl

omit [T2Space G] [T2Space M] in
/-- Local smooth section `f₀(x) = Y - χ(x)` of isotropy Lie algebras in chart coordinates around
`u ∈ M'`, taking values in an open neighborhood `Uexp \ {0}` of `0` in `EG`, where `χ` lands in a
complement `C` to `𝔤_u` that remains transverse to `𝔤_p` on
`Metric.ball (extChartAt IM u u) r`. -/
private theorem exists_local_isotropy_section {u : M} {M' : Set M} (hM'_open : IsOpen M')
    (huM' : u ∈ M') {k : ℕ} (hk : 1 ≤ k)
    (hconst : ∀ p : M,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) = k)
    {Uexp : Set EG} (hUexp_open : IsOpen Uexp) (h0Uexp : (0 : EG) ∈ Uexp) :
    ∃ (C : Submodule ℝ EG) (Y : EG) (χ : EM → C) (r : ℝ),
      0 < r ∧
      Metric.ball (extChartAt IM u u) r ⊆ (extChartAt IM u).target ∧
      (∀ x ∈ Metric.ball (extChartAt IM u u) r, (extChartAt IM u).symm x ∈ M') ∧
      (∀ x ∈ Metric.ball (extChartAt IM u u) r, DifferentiableAt ℝ χ x) ∧
      (∀ x ∈ Metric.ball (extChartAt IM u u) r, Y - (χ x : EG) ∈ Uexp ∧ Y - (χ x : EG) ≠ 0) ∧
      (∀ x ∈ Metric.ball (extChartAt IM u u) r,
        (tangentSpaceCastModel IG (1 : G)).symm (Y - (χ x : EG)) ∈
          (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy
            ((extChartAt IM u).symm x)) ∧
      (∀ x ∈ Metric.ball (extChartAt IM u u) r, ∀ v ∈ C,
        (tangentSpaceCastModel IG (1 : G)).symm v ∈
            (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy
              ((extChartAt IM u).symm x) → v = 0) := by
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM u
  let x₀ : EM := ψ u
  let a : EG → EM → EM := fun z x ↦ ψ (φ.symm z • ψ.symm x)
  let L : EM → (EG →L[ℝ] EM) := fun x ↦ fderiv ℝ (fun z ↦ a z x) (φ 1)
  have hu_src : u ∈ ψ.source := mem_extChartAt_source u
  have hx₀_tgt : x₀ ∈ ψ.target := mem_extChartAt_target u
  have hker_eq : ∀ x ∈ ψ.target,
      LinearMap.ker (L x).toLinearMap =
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy
          (ψ.symm x)).toSubmodule.map
            (tangentSpaceCastModel IG (1 : G)).toLinearEquiv.toLinearMap := by
    intro x hx
    have hpx : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have hψpx : ψ (ψ.symm x) = x := ψ.right_inv hx
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
    have hiff := mem_ker_coordOrbitDeriv_iff (IG := IG) (IM := IM) (G := G) (u := u) hpx v
    rw [hψpx] at hiff
    change L x v = 0 ↔ _ at hiff
    rw [hiff]
    constructor
    · intro hv
      exact ⟨(tangentSpaceCastModel IG (1 : G)).symm v, hv,
        (tangentSpaceCastModel IG (1 : G)).apply_symm_apply v⟩
    · rintro ⟨ξ, hξ, rfl⟩
      simpa using hξ
  have hker_dim : ∀ x ∈ ψ.target, Module.finrank ℝ (LinearMap.ker (L x).toLinearMap) = k := by
    intro x hx
    rw [hker_eq x hx,
      LinearEquiv.finrank_map_eq (tangentSpaceCastModel IG (1 : G)).toLinearEquiv]
    exact hconst (ψ.symm x)
  let K₀ : Submodule ℝ EG := LinearMap.ker (L x₀).toLinearMap
  obtain ⟨C, hK₀C⟩ := Submodule.exists_isCompl K₀
  have hC_dim : Module.finrank ℝ C + k = Module.finrank ℝ EG := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hK₀C
    rw [hker_dim x₀ hx₀_tgt] at hsum
    omega
  have hK₀_pos : 0 < Module.finrank ℝ K₀ := by
    rw [hker_dim x₀ hx₀_tgt]
    omega
  obtain ⟨Y₀, hY₀_ne⟩ : ∃ Y₀ : K₀, Y₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton K₀ := subsingleton_of_forall_eq 0 h
    have h0 : Module.finrank ℝ K₀ = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hY₀_val_ne : (Y₀ : EG) ≠ 0 := fun h0 ↦ hY₀_ne (Subtype.ext h0)
  have hscale_cont : ContinuousAt (fun t : ℝ ↦ t • (Y₀ : EG)) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hscale_mem : (fun t : ℝ ↦ t • (Y₀ : EG)) ⁻¹' Uexp ∈ 𝓝 (0 : ℝ) :=
    hscale_cont.preimage_mem_nhds (by simpa using hUexp_open.mem_nhds h0Uexp)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.1 hscale_mem
  let s₀ : ℝ := ε / 2
  have hs₀_pos : 0 < s₀ := half_pos hε_pos
  have hs₀_ball : s₀ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
    dsimp only [s₀]
    linarith
  let Y : EG := s₀ • (Y₀ : EG)
  have hY_Uexp : Y ∈ Uexp := hε_sub hs₀_ball
  have hY_ne : Y ≠ 0 := smul_ne_zero hs₀_pos.ne' hY₀_val_ne
  have hY_K₀ : Y ∈ K₀ := K₀.smul_mem s₀ Y₀.2
  let V₀ : Submodule ℝ EM := LinearMap.range (L x₀).toLinearMap
  obtain ⟨W, hV₀W⟩ := Submodule.exists_isCompl V₀
  let Φ : EM → ((C × W) →L[ℝ] EM) := fun x ↦
    (L x).comp (C.subtypeL.comp (ContinuousLinearMap.fst ℝ C W)) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ C W)
  have hΦ_apply : ∀ (x : EM) (cw : C × W), Φ x cw = L x cw.1.1 + cw.2.1 := fun _ _ ↦ rfl
  have hΦ₀_inv : (Φ x₀).IsInvertible := by
    have hinj : Injective (Φ x₀) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨c, w⟩ hcw
      rw [hΦ_apply] at hcw
      have hw_V₀ : (w : EM) ∈ V₀ := by
        refine ⟨-c.1, ?_⟩
        change L x₀ (-c.1) = w.1
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_right hcw).symm
      have hw0 : (w : EM) = 0 := by
        have hmem : (w : EM) ∈ V₀ ⊓ W := ⟨hw_V₀, w.2⟩
        rw [hV₀W.inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hc_K₀ : (c : EG) ∈ K₀ := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        simpa [hw0] using hcw
      have hc0 : (c : EG) = 0 := by
        have hmem : (c : EG) ∈ K₀ ⊓ C := ⟨hc_K₀, c.2⟩
        rw [hK₀C.inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact Prod.ext (Subtype.ext hc0) (Subtype.ext hw0)
    have hsurj : Surjective (Φ x₀) := by
      intro v
      have hv : v ∈ V₀ ⊔ W := by rw [hV₀W.sup_eq_top]; trivial
      obtain ⟨v₁, hv₁, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨ξ, rfl⟩ := hv₁
      have hξ : ξ ∈ K₀ ⊔ C := by rw [hK₀C.sup_eq_top]; trivial
      obtain ⟨k_vec, hk_vec, c_vec, hc_vec, rfl⟩ := Submodule.mem_sup.1 hξ
      refine ⟨(⟨c_vec, hc_vec⟩, ⟨w, hw⟩), ?_⟩
      rw [hΦ_apply]
      have hk0 : L x₀ k_vec = 0 := hk_vec
      change L x₀ c_vec + w = L x₀ (k_vec + c_vec) + w
      rw [map_add, hk0, zero_add]
    let eΦ : (C × W) ≃L[ℝ] EM :=
      (LinearEquiv.ofBijective (Φ x₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
    exact ⟨eΦ, rfl⟩
  have ha_smooth : ContDiffAt ℝ ∞ (fun z : EG × EM ↦ a z.1 z.2) (φ 1, x₀) :=
    contDiffAt_coordAction (IG := IG) (IM := IM) (G := G) hu_src
  have hL_smooth : ContDiffAt ℝ ∞ L x₀ := by
    have hswap : ContDiffAt ℝ ∞ (Function.uncurry fun x z ↦ a z x) (x₀, φ 1) :=
      ContDiffAt.comp (g := fun z : EG × EM ↦ a z.1 z.2) (f := Prod.swap) (x₀, φ 1)
        ha_smooth (ContinuousLinearEquiv.prodComm ℝ EM EG).contDiff.contDiffAt
    exact hswap.fderiv (g := fun _ : EM ↦ φ 1) contDiffAt_const (by simp)
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ x₀ :=
    (hL_smooth.clm_comp contDiffAt_const).add contDiffAt_const
  have hΦ_inv_smooth : ContDiffAt ℝ ∞ (fun x ↦ (Φ x).inverse) x₀ :=
    (hΦ₀_inv.contDiffAt_map_inverse).comp x₀ hΦ_smooth
  let χ : EM → C := fun x ↦ ((Φ x).inverse (L x Y)).1
  have hχ_smooth : ContDiffAt ℝ ∞ χ x₀ :=
    contDiffAt_fst.comp x₀ (hΦ_inv_smooth.clm_apply (hL_smooth.clm_apply contDiffAt_const))
  have hχ₀ : χ x₀ = 0 := by
    have hLY0 : L x₀ Y = 0 := hY_K₀
    simp [χ, hLY0]
  have hf₀_cont : ContinuousAt (fun x ↦ Y - (χ x : EG)) x₀ :=
    continuousAt_const.sub (C.subtypeL.continuous.continuousAt.comp hχ_smooth.continuousAt)
  have hev_tgt : ∀ᶠ x in 𝓝 x₀, x ∈ ψ.target :=
    (isOpen_extChartAt_target u).mem_nhds hx₀_tgt
  have hev_M' : ∀ᶠ x in 𝓝 x₀, ψ.symm x ∈ M' := by
    have hx₀_symm : ψ.symm x₀ = u := ψ.left_inv hu_src
    refine ((continuousOn_extChartAt_symm u).continuousAt hev_tgt).preimage_mem_nhds ?_
    rw [hx₀_symm]
    exact hM'_open.mem_nhds huM'
  have hev_inv : ∀ᶠ x in 𝓝 x₀, (Φ x).IsInvertible :=
    hΦ_smooth.continuousAt.eventually hΦ₀_inv.eventually_nhds
  have hev_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ χ x := by
    have h1 := (hχ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    exact h1.mono fun x hx ↦ hx.differentiableAt one_ne_zero
  have hev_Uexp : ∀ᶠ x in 𝓝 x₀, Y - (χ x : EG) ∈ Uexp \ ({0} : Set EG) := by
    have hopen : IsOpen (Uexp \ ({0} : Set EG)) := hUexp_open.sdiff isClosed_singleton
    have hmem : Y - (χ x₀ : EG) ∈ Uexp \ ({0} : Set EG) := by
      simp [hχ₀, hY_Uexp, hY_ne]
    exact hf₀_cont.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hev_all : ∀ᶠ x in 𝓝 x₀,
      x ∈ ψ.target ∧ ψ.symm x ∈ M' ∧ (Φ x).IsInvertible ∧ DifferentiableAt ℝ χ x ∧
        Y - (χ x : EG) ∈ Uexp \ ({0} : Set EG) :=
    hev_tgt.and (hev_M'.and (hev_inv.and (hev_diff.and hev_Uexp)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.1 hev_all
  refine ⟨C, Y, χ, r, hr_pos,
    fun x hx ↦ (hr_sub hx).1,
    fun x hx ↦ (hr_sub hx).2.1,
    fun x hx ↦ (hr_sub hx).2.2.2.1,
    fun x hx ↦ (hr_sub hx).2.2.2.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxtgt, -, hΦx_inv, -, -⟩ := hr_sub hx
    have hC_inj : Injective ((L x).toLinearMap.comp C.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hΦc : Φ x (c, 0) = 0 := by
        rw [hΦ_apply]
        simpa using hc
      have h0 : (c, (0 : W)) = 0 := hΦx_inv.injective (by simpa using hΦc)
      exact congrArg Prod.fst h0
    have hrange_le : LinearMap.range ((L x).toLinearMap.comp C.subtype) ≤
        LinearMap.range (L x).toLinearMap := by
      rintro _ ⟨c, rfl⟩
      exact ⟨c.1, rfl⟩
    have hrange_dim : Module.finrank ℝ (LinearMap.range ((L x).toLinearMap.comp C.subtype)) =
        Module.finrank ℝ (LinearMap.range (L x).toLinearMap) := by
      have h1 := LinearMap.finrank_range_of_inj hC_inj
      have h2 := LinearMap.finrank_range_add_finrank_ker (L x).toLinearMap
      rw [hker_dim x hxtgt] at h2
      omega
    have hrange_eq := Submodule.eq_of_le_of_finrank_eq hrange_le hrange_dim
    have hLY_mem : L x Y ∈ LinearMap.range ((L x).toLinearMap.comp C.subtype) := by
      rw [hrange_eq]
      exact ⟨Y, rfl⟩
    obtain ⟨c, hc⟩ := hLY_mem
    have hΦc : Φ x (c, 0) = L x Y := by
      rw [hΦ_apply]
      simpa using hc
    have hinv_eq : (Φ x).inverse (L x Y) = (c, 0) :=
      hΦx_inv.inverse_apply_eq.2 hΦc.symm
    have hχx : χ x = c := congrArg Prod.fst hinv_eq
    have hL_zero : L x (Y - (χ x : EG)) = 0 := by
      rw [map_sub, hχx]
      change L x Y - ((L x).toLinearMap.comp C.subtype) c = 0
      rw [hc, sub_self]
    have hmem_ker : Y - (χ x : EG) ∈ LinearMap.ker (L x).toLinearMap := hL_zero
    rw [hker_eq x hxtgt, Submodule.mem_map] at hmem_ker
    obtain ⟨ξ, hξ, hξ_eq⟩ := hmem_ker
    have hEq : (tangentSpaceCastModel IG (1 : G)).symm (Y - (χ x : EG)) = ξ := by
      rw [← hξ_eq]
      exact (tangentSpaceCastModel IG (1 : G)).symm_apply_apply ξ
    rwa [hEq]
  · intro x hx v hvC hv_iso
    obtain ⟨hxtgt, -, hΦx_inv, -, -⟩ := hr_sub hx
    have hv_ker : v ∈ LinearMap.ker (L x).toLinearMap := by
      rw [hker_eq x hxtgt, Submodule.mem_map]
      exact ⟨(tangentSpaceCastModel IG (1 : G)).symm v, hv_iso,
        (tangentSpaceCastModel IG (1 : G)).apply_symm_apply v⟩
    have hΦv : Φ x (⟨v, hvC⟩, 0) = 0 := by
      rw [hΦ_apply]
      have hLv : L x v = 0 := hv_ker
      simp [hLv]
    have h0 : ((⟨v, hvC⟩ : C), (0 : W)) = 0 := hΦx_inv.injective (by simpa using hΦv)
    exact congrArg (fun p : C × W ↦ (p.1 : EG)) h0

omit [IG.Boundaryless] in
/-- If `exp` is a local diffeomorphism at `R ∈ 𝔤_q` and `B ∉ 𝔤_q`, then the orbit map derivative at
`exp R` does not annihilate `d(exp)_R(B)`. -/
private theorem orbitMap_mfderiv_exp_ne_zero [CompleteSpace EG] {q : M} {R B : EG}
    (hR_loc : IsLocalDiffeomorphAt 𝓘(ℝ, EG) IG ∞
      (fun v : EG ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G)) R)
    (hR_iso : (tangentSpaceCastModel IG (1 : G)).symm R ∈
      (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q)
    (hB_not_iso : (tangentSpaceCastModel IG (1 : G)).symm B ∉
      (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q) :
    mfderiv IG IM (fun g : G ↦ g • q)
      (mulInvariantExp (I := IG) (G := G) (R : GroupLieAlgebra IG G))
      (mfderiv 𝓘(ℝ, EG) IG
        (fun v : EG ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G))
        R ((tangentSpaceCastModel 𝓘(ℝ, EG) R).symm B)) ≠ 0 := by
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let expG : EG → G := fun v ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G)
  let r_g : G := expG R
  let ε₀ : TangentSpace 𝓘(ℝ, EG) R ≃L[ℝ] TangentSpace IG r_g :=
    hR_loc.mfderivToContinuousLinearEquiv (by simp)
  let ε : EG ≃L[ℝ] TangentSpace IG r_g :=
    (tangentSpaceCastModel 𝓘(ℝ, EG) R).symm.trans ε₀
  let castG : GroupLieAlgebra IG G ≃ₗ[ℝ] EG := (tangentSpaceCastModel IG (1 : G)).toLinearEquiv
  let K : Submodule ℝ EG :=
    ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q).toSubmodule.map
      castG.toLinearMap
  have hK_le : K.map ε.toLinearEquiv.toLinearMap ≤
      LinearMap.ker (mfderiv IG IM (fun g : G ↦ g • q) r_g).toLinearMap := by
    rintro _ ⟨v, hvK, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hv_iso : (tangentSpaceCastModel IG (1 : G)).symm v ∈
        (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q := by
      obtain ⟨ξ, hξ, hξv⟩ := Submodule.mem_map.1 hvK
      have hEq : (tangentSpaceCastModel IG (1 : G)).symm v = ξ := by
        rw [← hξv]
        exact (tangentSpaceCastModel IG (1 : G)).symm_apply_apply ξ
      rwa [hEq]
    have hconst_curve : (fun t : ℝ ↦ expG (R + t • v) • q) = fun _ ↦ q := by
      funext t
      have hmem : (tangentSpaceCastModel IG (1 : G)).symm (R + t • v) ∈
          (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q := by
        rw [map_add, map_smul]
        exact Submodule.add_mem _ hR_iso (Submodule.smul_mem _ t hv_iso)
      have hstab := (TauCeti.Lie.mem_isotropy_fundamental_iff (I := IG) (I' := IM)).1 hmem 1
      rw [one_smul] at hstab
      exact hstab
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) (fun t : ℝ ↦ R + t • v) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((tangentSpaceCastModel 𝓘(ℝ, EG) R).symm v)) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ R + t • v) v 0 := by
        simpa using ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v).const_add R
      exact h1.hasFDerivAt.hasMFDerivAt
    have hexp_md : MDifferentiableAt 𝓘(ℝ, EG) IG expG R := hR_loc.mdifferentiableAt (by simp)
    have horb_md : MDifferentiableAt IG IM (fun g : G ↦ g • q) r_g :=
      (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) q).mdifferentiableAt
        (by simp)
    have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) (fun t : ℝ ↦ R + t • v) 0 :=
      hline.mdifferentiableAt
    have hexp_line_md : MDifferentiableAt 𝓘(ℝ, ℝ) IG (expG ∘ fun t : ℝ ↦ R + t • v) 0 :=
      MDifferentiableAt.comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EG)) (I'' := IG) (x := (0 : ℝ))
        hexp_md hline_md (by simp)
    let one_t : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm 1
    have hcomp_val := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := IG) (I'' := IM) (0 : ℝ)
      horb_md hexp_line_md (by simp [r_g]) one_t
    have hcomp_inner := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EG)) (I'' := IG)
      (0 : ℝ) hexp_md hline_md (by simp) one_t
    have hline_val : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) (fun t : ℝ ↦ R + t • v) 0 one_t =
        (tangentSpaceCastModel 𝓘(ℝ, EG) R).symm v := by
      have h1 := DFunLike.congr_fun hline.mfderiv one_t
      have h2 : ((1 : ℝ →L[ℝ] ℝ).smulRight ((tangentSpaceCastModel 𝓘(ℝ, EG) R).symm v)) one_t =
          (tangentSpaceCastModel 𝓘(ℝ, EG) R).symm v :=
        one_smul ℝ _
      exact h1.trans h2
    have hfun : ((fun g : G ↦ g • q) ∘ expG ∘ fun t : ℝ ↦ R + t • v) =
        fun t : ℝ ↦ expG (R + t • v) • q := rfl
    have hzero_lhs : mfderiv 𝓘(ℝ, ℝ) IM ((fun g : G ↦ g • q) ∘ expG ∘ fun t : ℝ ↦ R + t • v) 0
        one_t = 0 := by
      rw [hfun, hconst_curve, mfderiv_const]
      rfl
    rw [hzero_lhs, hcomp_inner, hline_val] at hcomp_val
    exact hcomp_val.symm
  have hK_dim : Module.finrank ℝ (K.map ε.toLinearEquiv.toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (mfderiv IG IM (fun g : G ↦ g • q) r_g).toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq ε.toLinearEquiv,
      LinearEquiv.finrank_map_eq castG]
    have hsum := TauCeti.finrank_ker_mfderiv_add_mfderivRank (I := IG) (J := IM)
      (f := fun g : G ↦ g • q) (x := r_g)
    rw [mfderivRank_orbitMap_eq (IG := IG) (IM := IM) q r_g] at hsum
    have hcodim := finrank_sub_mfderivRank_orbitMap_one (IG := IG) (IM := IM) (G := G) q
    have hle := TauCeti.mfderivRank_le_finrank_source (I := IG) (J := IM)
      (f := fun g : G ↦ g • q) (x := (1 : G))
    change Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q) = _
    omega
  have hK_eq := Submodule.eq_of_le_of_finrank_eq hK_le hK_dim
  intro hzero
  have hmem : ε B ∈ K.map ε.toLinearEquiv.toLinearMap := by
    rw [hK_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hzero
  rw [Submodule.mem_map] at hmem
  obtain ⟨v, hvK, hv_eq⟩ := hmem
  have hvB : v = B := ε.injective hv_eq
  rw [hvB] at hvK
  obtain ⟨ξ, hξ, hξB⟩ := Submodule.mem_map.1 hvK
  have hEq : (tangentSpaceCastModel IG (1 : G)).symm B = ξ := by
    rw [← hξB]
    exact (tangentSpaceCastModel IG (1 : G)).symm_apply_apply ξ
  exact hB_not_iso (hEq ▸ hξ)

omit [IG.Boundaryless] [IM.Boundaryless] in
/-- Differentiating a local fixing section `F(p) • p = p` (`F = exp ∘ f`) at `q` along `w` shows
that if `d(· • q)_{F(q)}(dF_q(w)) ≠ 0`, then `f(q) ∉ 𝔤'_q`. -/
private theorem not_mem_firstOrderIsotropy_of_fixing_section [CompleteSpace EG] {M₀ : Set M}
    (hM₀_open : IsOpen M₀) {q : M} (hqM₀ : q ∈ M₀) {f : M → EG}
    (hf_md : MDifferentiableAt IM 𝓘(ℝ, EG) f q)
    (hfix : ∀ p ∈ M₀, mulInvariantExp (I := IG) (G := G) (f p : GroupLieAlgebra IG G) • p = p)
    {w : TangentSpace IM q}
    (hneq : mfderiv IG IM (fun g : G ↦ g • q)
      (mulInvariantExp (I := IG) (G := G) (f q : GroupLieAlgebra IG G))
      (mfderiv IM IG
        ((fun v : EG ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G)) ∘ f)
        q w) ≠ 0) :
    (tangentSpaceCastModel IG (1 : G)).symm (f q) ∉ firstOrderIsotropy IG IM G q := by
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  let expG : EG → G := fun v ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G)
  let F : M → G := expG ∘ f
  let r_g : G := F q
  have hF_md : MDifferentiableAt IM IG F q :=
    ((contMDiff_mulInvariantExp (I := IG) (G := G)).contMDiffAt.mdifferentiableAt
      (by simp)).comp q hf_md
  let act : G × M → M := fun z ↦ z.1 • z.2
  let F₁ : M → G × M := fun p ↦ (F p, p)
  have hact_md : MDifferentiableAt (IG.prod IM) IM act (F₁ q) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞) (G := G)
      (M := M)).contMDiffAt.mdifferentiableAt (by simp)
  have hF₁_md : MDifferentiableAt IM (IG.prod IM) F₁ q := hF_md.prodMk mdifferentiableAt_id
  have hEv : (act ∘ F₁) =ᶠ[𝓝 q] id :=
    Filter.eventually_of_mem (hM₀_open.mem_nhds hqM₀) fun p hp ↦ hfix p hp
  have hmf_eq : mfderiv IM IM (act ∘ F₁) q = mfderiv IM IM id q := hEv.mfderiv_eq
  rw [mfderiv_comp q hact_md hF₁_md, mfderiv_id] at hmf_eq
  have hw_eq := DFunLike.congr_fun hmf_eq w
  let vw : TangentSpace (IG.prod IM) (F₁ q) :=
    ((mfderiv IM IG F q w : EG), (w : EM))
  have hF₁w : mfderiv IM (IG.prod IM) F₁ q w = vw := by
    have hid_md : MDifferentiableAt IM IM (fun p : M ↦ p) q := mdifferentiableAt_id
    have hid_mf : mfderiv IM IM (fun p : M ↦ p) q = ContinuousLinearMap.id ℝ (TangentSpace IM q) :=
      mfderiv_id
    have h1 := DFunLike.congr_fun (mfderiv_prodMk hF_md hid_md) w
    rw [hid_mf] at h1
    exact h1
  have hsum : (mfderiv IG IM (fun g : G ↦ g • q) r_g (mfderiv IM IG F q w) : EM) +
      (mfderiv IM IM (fun p : M ↦ r_g • p) q w : EM) = (w : EM) := by
    have hadd := mfderiv_prod_eq_add_apply (I := IG) (I' := IM) (I'' := IM) (f := act)
      (p := F₁ q) (v := vw) hact_md
    have h1 : (mfderiv (IG.prod IM) IM act (F₁ q) vw : EM) = (w : EM) := by
      rw [← hF₁w]
      exact hw_eq
    exact hadd.symm.trans h1
  intro hmem
  have hstab1 := (mem_firstOrderIsotropy_iff (IG := IG) (IM := IM) (G := G)).1 hmem 1
  rw [one_smul] at hstab1
  have hfix_w : (mfderiv IM IM (fun p : M ↦ r_g • p) q w : EM) = (w : EM) :=
    ((mem_firstOrderStabilizer_iff (IM := IM)).1 hstab1).2 w
  rw [hfix_w] at hsum
  have hzero : (mfderiv IG IM (fun g : G ↦ g • q) r_g (mfderiv IM IG F q w) : EM) = 0 :=
    add_right_cancel (hsum.trans (zero_add (w : EM)).symm)
  exact hneq hzero

/-- **Decay of constant-dimension stabilizers.** Let a finite-dimensional real Lie group `G` act
`C^∞`-smoothly on a finite-dimensional boundaryless Hausdorff real manifold `M` so that the action
of the identity component `G°` is fixpoint rare. If the isotropy Lie algebra `𝔤_p` has constant
positive dimension `k ≥ 1` everywhere on `M`, then on a dense open subset of `M` the first-order
isotropy Lie algebra satisfies `dim 𝔤'_p < k`. -/
theorem eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq
    (hrare :
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
      IsFixpointRare (Subgroup.connectedComponentOfOne G) M)
    {k : ℕ} (hk : 1 ≤ k)
    (hconst : ∀ p : M,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) = k) :
    EventuallyDenseOpen M fun p ↦
      Module.finrank ℝ (firstOrderIsotropy IG IM G p) < k := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let S : Set M := {p : M | Module.finrank ℝ (firstOrderIsotropy IG IM G p) < k}
  have hS_open : IsOpen S := isOpen_setOf_finrank_firstOrderIsotropy_lt (IG := IG) (IM := IM) k
  rw [eventuallyDenseOpen_iff]
  refine ⟨S, hS_open, ?_, fun _ hp ↦ hp⟩
  rw [dense_iff_inter_open]
  intro M' hM'_open ⟨u, huM'⟩
  let expG : EG → G := fun v ↦ mulInvariantExp (I := IG) (G := G) (v : GroupLieAlgebra IG G)
  have hexp0 : IsLocalDiffeomorphAt 𝓘(ℝ, EG) IG ∞ expG 0 :=
    isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := IG) (G := G)
  obtain ⟨t_inj, ht_inj, hinj_exp⟩ := hexp0.exists_mem_nhds_injOn
  obtain ⟨Uexp, hUexp_sub, hUexp_open, h0Uexp⟩ :=
    mem_nhds_iff.1 (Filter.inter_mem ht_inj hexp0.eventually)
  obtain ⟨C, Y, χ, r, hr_pos, hB_tgt, hB_M', hB_diff, hB_Uexp, hB_iso, hB_trans⟩ :=
    exists_local_isotropy_section (IG := IG) (IM := IM) (G := G) hM'_open huM' hk hconst
      hUexp_open h0Uexp
  let ψ := extChartAt IM u
  let x₀ : EM := ψ u
  let B₀ : Set EM := Metric.ball x₀ r
  let f₀ : EM → EG := fun x ↦ Y - (χ x : EG)
  let f : M → EG := f₀ ∘ ψ
  let M₀ : Set M := ψ.source ∩ ψ ⁻¹' B₀
  have hM₀_open : IsOpen M₀ := isOpen_extChartAt_preimage' u Metric.isOpen_ball
  have huM₀ : u ∈ M₀ := ⟨mem_extChartAt_source u, Metric.mem_ball_self hr_pos⟩
  have hfix : ∀ p ∈ M₀, expG (f p) • p = p := by
    intro p hp
    have hψp : ψ p ∈ B₀ := hp.2
    have hiso := hB_iso (ψ p) hψp
    rw [ψ.left_inv hp.1] at hiso
    have hstab := (TauCeti.Lie.mem_isotropy_fundamental_iff (I := IG) (I' := IM)).1 hiso 1
    rw [one_smul] at hstab
    exact hstab
  have hf₀_diffOn : DifferentiableOn ℝ f₀ B₀ := fun x hx ↦
    (differentiableAt_const Y |>.sub (C.subtypeL.differentiableAt.comp x (hB_diff x hx)))
      |>.differentiableWithinAt
  have hnot_zero : ∃ x₁ ∈ B₀, fderiv ℝ f₀ x₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hconst_f₀ : ∀ x ∈ B₀, f₀ x = f₀ x₀ := fun x hx ↦
      Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
        hf₀_diffOn (fun z hz ↦ hall z hz) hx (Metric.mem_ball_self hr_pos)
    let g₀_val : G := expG (f₀ x₀)
    have hg₀_mem : g₀_val ∈ Subgroup.connectedComponentOfOne G :=
      mulInvariantExp_mem_connectedComponentOfOne (IG := IG) (G := G) _
    let g₀ : Subgroup.connectedComponentOfOne G := ⟨g₀_val, hg₀_mem⟩
    have hg₀_ne : g₀ ≠ 1 := by
      intro h1
      have hval : expG (f₀ x₀) = 1 := congrArg Subtype.val h1
      have h0 : expG 0 = 1 := mulInvariantExp_zero (I := IG) (G := G)
      have hx₀_in : f₀ x₀ ∈ t_inj := (hUexp_sub (hB_Uexp x₀ (Metric.mem_ball_self hr_pos)).1).1
      have h0_in : (0 : EG) ∈ t_inj := (hUexp_sub h0Uexp).1
      exact (hB_Uexp x₀ (Metric.mem_ball_self hr_pos)).2
        (hinj_exp hx₀_in h0_in (hval.trans h0.symm))
    obtain ⟨p, hpM₀, hpg₀⟩ := hrare.effective_on_open hM₀_open ⟨u, huM₀⟩ hg₀_ne
    have hfix_p : g₀ • p = p := by
      change expG (f₀ x₀) • p = p
      rw [← hconst_f₀ (ψ p) hpM₀.2]
      exact hfix p hpM₀
    exact hpg₀ hfix_p
  obtain ⟨x₁, hx₁B, hf₀'_ne⟩ := hnot_zero
  obtain ⟨v₁, hv₁_ne⟩ : ∃ v₁ : EM, fderiv ℝ f₀ x₁ v₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf₀'_ne (ContinuousLinearMap.ext h)
  let q : M := ψ.symm x₁
  have hq_src : q ∈ ψ.source := ψ.map_target (hB_tgt hx₁B)
  have hψq : ψ q = x₁ := ψ.right_inv (hB_tgt hx₁B)
  have hqM₀ : q ∈ M₀ := ⟨hq_src, by rw [mem_preimage, hψq]; exact hx₁B⟩
  have hqM' : q ∈ M' := hB_M' x₁ hx₁B
  let B_vec : EG := fderiv ℝ f₀ x₁ v₁
  have hB_in_C : B_vec ∈ C := by
    have hfd : HasFDerivAt f₀ (-(C.subtypeL.comp (fderiv ℝ χ x₁))) x₁ := by
      have h1 := (C.subtypeL.hasFDerivAt.comp x₁ (hB_diff x₁ hx₁B).hasFDerivAt).const_sub Y
      simpa [f₀] using h1
    have hEq : B_vec = -(C.subtypeL (fderiv ℝ χ x₁ v₁)) := by
      simpa [B_vec] using DFunLike.congr_fun hfd.fderiv v₁
    rw [hEq]
    exact C.neg_mem (fderiv ℝ χ x₁ v₁).2
  have hB_not_iso : (tangentSpaceCastModel IG (1 : G)).symm B_vec ∉
      (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q :=
    fun hiso ↦ hv₁_ne (hB_trans x₁ hx₁B B_vec hB_in_C hiso)
  have hR_loc : IsLocalDiffeomorphAt 𝓘(ℝ, EG) IG ∞ expG (f q) := by
    have hfq_mem : f q ∈ Uexp := by
      simpa [f, hψq] using (hB_Uexp x₁ hx₁B).1
    exact (hUexp_sub hfq_mem).2
  have hR_iso : (tangentSpaceCastModel IG (1 : G)).symm (f q) ∈
      (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q := by
    have hfq_eq : f q = Y - (χ x₁ : EG) := by simp [f, f₀, hψq]
    rw [hfq_eq]
    exact hB_iso x₁ hx₁B
  obtain ⟨Aψ, hAψ⟩ := isInvertible_mfderiv_extChartAt (I := IM) hq_src
  let eψ : TangentSpace IM q ≃L[ℝ] EM := Aψ.trans (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q))
  let w : TangentSpace IM q := eψ.symm v₁
  have hq_chart : q ∈ (chartAt HM u).source := by rwa [← extChartAt_source IM]
  have : IsManifold IM 1 M := .of_le ENat.LEInfty.out
  have hψ_md : MDifferentiableAt IM 𝓘(ℝ, EM) ψ q := mdifferentiableAt_extChartAt hq_chart
  have hf₀_md : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EG) f₀ (ψ q) := by
    rw [hψq]
    exact (hf₀_diffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hx₁B)).mdifferentiableAt
  have hf_md : MDifferentiableAt IM 𝓘(ℝ, EG) f q := hf₀_md.comp q hψ_md
  have hmf_f : mfderiv IM 𝓘(ℝ, EG) f q w = (tangentSpaceCastModel 𝓘(ℝ, EG) (f q)).symm B_vec := by
    rw [mfderiv_comp q hf₀_md hψ_md, ContinuousLinearMap.comp_apply]
    have hψw : mfderiv IM 𝓘(ℝ, EM) ψ q w = (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q)).symm v₁ := by
      have h1 : Aψ w = (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q)).symm v₁ := by
        apply (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q)).injective
        rw [(tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q)).apply_symm_apply]
        exact eψ.apply_symm_apply v₁
      have h2 := DFunLike.congr_fun hAψ w
      exact h2.symm.trans h1
    rw [hψw]
    have hfd_val : (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EG) f₀ (ψ q)
        ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ q)).symm v₁) : EG) = B_vec := by
      rw [mfderiv_eq_fderiv, hψq]
      rfl
    exact hfd_val
  have hF_deriv : mfderiv IM IG (expG ∘ f) q w =
      mfderiv 𝓘(ℝ, EG) IG expG (f q) ((tangentSpaceCastModel 𝓘(ℝ, EG) (f q)).symm B_vec) := by
    rw [mfderiv_comp q (hR_loc.mdifferentiableAt (by simp)) hf_md,
      ContinuousLinearMap.comp_apply, hmf_f]
  have hneq :
      mfderiv IG IM (fun g : G ↦ g • q) (expG (f q)) (mfderiv IM IG (expG ∘ f) q w) ≠ 0 := by
    rw [hF_deriv]
    exact orbitMap_mfderiv_exp_ne_zero (IG := IG) (IM := IM) hR_loc hR_iso hB_not_iso
  have hnot_mem : (tangentSpaceCastModel IG (1 : G)).symm (f q) ∉
      firstOrderIsotropy IG IM G q :=
    not_mem_firstOrderIsotropy_of_fixing_section (IG := IG) (IM := IM) hM₀_open hqM₀ hf_md
      hfix hneq
  have hlt : firstOrderIsotropy IG IM G q <
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q).toSubmodule :=
    lt_of_le_of_ne (firstOrderIsotropy_le_isotropy (IG := IG) (IM := IM) q) fun hEq ↦
      hnot_mem (hEq.symm ▸ hR_iso)
  have hdim_lt : Module.finrank ℝ (firstOrderIsotropy IG IM G q) < k := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy q).toSubmodule = k :=
      hconst q
    omega
  exact ⟨q, hqM', hdim_lt⟩

omit [IG.Boundaryless] [T2Space G] [IM.Boundaryless] [T2Space M] in
/-- Isotropy Lie algebras along an orbit have the same dimension. -/
private theorem finrank_isotropy_smul (g : G) (p : M) :
    Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (g • p)) =
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) := by
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have : LieGroup IG 1 G := LieGroup.of_le (I := IG) (G := G) (m := 1) (n := ∞) ENat.LEInfty.out
  let Adg : GroupLieAlgebra IG G ≃ₗ[ℝ] GroupLieAlgebra IG G :=
    { toFun := TauCeti.Lie.adjointContinuousLinearMap (I := IG) g
      invFun := TauCeti.Lie.adjointContinuousLinearMap (I := IG) g⁻¹
      left_inv := fun ξ ↦ by
        rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
          inv_mul_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
      right_inv := fun ξ ↦ by
        rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
          mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
      map_add' := map_add _
      map_smul' := map_smul _ }
  let e : ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) ≃ₗ[ℝ]
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (g • p)) :=
    { toFun := fun ξ ↦ ⟨Adg ξ.1, TauCeti.adjointContinuousLinearMap_mem_isotropy_smul_iff.2 ξ.2⟩
      invFun := fun η ↦ ⟨Adg.symm η.1, by
        have h : TauCeti.Lie.adjointContinuousLinearMap (I := IG) g (Adg.symm η.1) = η.1 :=
          Adg.apply_symm_apply η.1
        exact (TauCeti.adjointContinuousLinearMap_mem_isotropy_smul_iff (I := IG) (I' := IM)
          (g := g) (x := p) (ξ := Adg.symm η.1)).1 (h.symm ▸ η.2)⟩
      left_inv := fun ξ ↦ Subtype.ext (Adg.symm_apply_apply ξ.1)
      right_inv := fun η ↦ Subtype.ext (Adg.apply_symm_apply η.1)
      map_add' := fun _ _ ↦ Subtype.ext (Adg.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Adg.map_smul _ _) }
  exact e.finrank_eq.symm

omit [IG.Boundaryless] [IM.Boundaryless] in
/-- Restricting a smooth action to a `G`-invariant open submanifold preserves isotropy and
first-order isotropy Lie algebras pointwise. -/
private theorem isotropy_and_firstOrderIsotropy_opens (U : TopologicalSpace.Opens M)
    [MulAction G U] [ContMDiffSMul IG IM ∞ G U]
    (hsmul : ∀ (g : G) (x : U), ((g • x : U) : M) = g • (x : M)) (x : U) :
    (TauCeti.InfinitesimalAction.fundamental IG G IM U).isotropy x =
        (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (x : M) ∧
      firstOrderIsotropy IG IM G x = firstOrderIsotropy IG IM G (x : M) := by
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let _ : ContMDiffConstSMul IM 1 G U :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  have hloc := TauCeti.isLocalDiffeomorph_subtype_val (I := IM) (n := ∞) (U := U)
  let dι : TangentSpace IM x ≃L[ℝ] TangentSpace IM (x : M) :=
    hloc.mfderivToContinuousLinearEquiv (by simp) x
  have hdι_coe : (dι : TangentSpace IM x →L[ℝ] TangentSpace IM (x : M)) =
      mfderiv IM IM (Subtype.val : U → M) x :=
    hloc.mfderivToContinuousLinearEquiv_coe (by simp) x
  constructor
  · ext ξ
    rw [TauCeti.InfinitesimalAction.mem_isotropy_iff, TauCeti.InfinitesimalAction.mem_isotropy_iff,
      TauCeti.InfinitesimalAction.fundamental_apply, TauCeti.InfinitesimalAction.fundamental_apply]
    have hpush := TauCeti.mfderiv_fundamentalVectorField_of_map_smul (I := IG) (I' := IM)
      (I'' := IM) (f := (Subtype.val : U → M)) (x := x)
      ((hloc x).mdifferentiableAt (by simp))
      ((ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) x).mdifferentiableAt
        (by simp))
      (fun g ↦ hsmul g x) ξ
    rw [← hdι_coe] at hpush
    rw [← hpush, ContinuousLinearEquiv.coe_coe, dι.map_eq_zero_iff]
  · have hstab_eq : ∀ g : G,
        g ∈ firstOrderStabilizer IM G x ↔ g ∈ firstOrderStabilizer IM G (x : M) := by
      intro g
      have hcomm : (Subtype.val : U → M) ∘ (fun y : U ↦ g • y) =
          (fun p : M ↦ g • p) ∘ (Subtype.val : U → M) := funext fun y ↦ hsmul g y
      have hι_md : ∀ y : U, MDifferentiableAt IM IM (Subtype.val : U → M) y := fun y ↦
        (hloc y).mdifferentiableAt (by simp)
      have hgU_md : MDifferentiableAt IM IM (fun y : U ↦ g • y) x :=
        (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).mdifferentiableAt
          (by simp)
      have hgM_md : MDifferentiableAt IM IM (fun p : M ↦ g • p) (x : M) :=
        (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).mdifferentiableAt
          (by simp)
      have htan : ∀ v : TangentSpace IM x,
          tangentMap IM IM (Subtype.val : U → M)
            (tangentMap IM IM (fun y : U ↦ g • y) ⟨x, v⟩) =
            tangentMap IM IM (fun p : M ↦ g • p)
              (tangentMap IM IM (Subtype.val : U → M) ⟨x, v⟩) := by
        intro v
        have h1 := tangentMap_comp_at (I := IM) (I' := IM) (I'' := IM)
          (f := fun y : U ↦ g • y) (g := (Subtype.val : U → M)) ⟨x, v⟩ (hι_md (g • x)) hgU_md
        have h2 := tangentMap_comp_at (I := IM) (I' := IM) (I'' := IM)
          (f := (Subtype.val : U → M)) (g := fun p : M ↦ g • p) ⟨x, v⟩ hgM_md (hι_md x)
        rw [← h1, hcomm, h2]
      constructor
      · intro hg w
        let v : TangentSpace IM x := dι.symm w
        have hιv : tangentMap IM IM (Subtype.val : U → M) ⟨x, v⟩ = ⟨(x : M), w⟩ := by
          change (⟨(x : M), mfderiv IM IM (Subtype.val : U → M) x v⟩ : TangentBundle IM M) = _
          rw [← hdι_coe]
          simp [v]
        rw [← hιv, ← htan v, hg v]
      · intro hg
        have hgxM : g • (x : M) = (x : M) := firstOrderStabilizer_le_stabilizer (x : M) hg
        have hgxU : g • x = x := Subtype.ext ((hsmul g x).trans hgxM)
        rw [mem_firstOrderStabilizer_iff]
        refine ⟨hgxU, fun v ↦ ?_⟩
        have hEq := htan v
        have hιv_def : tangentMap IM IM (Subtype.val : U → M) ⟨x, v⟩ =
            ⟨(x : M), mfderiv IM IM (Subtype.val : U → M) x v⟩ := rfl
        rw [hιv_def, hg (mfderiv IM IM (Subtype.val : U → M) x v)] at hEq
        have hsnd : (mfderiv IM IM (Subtype.val : U → M) (g • x)
            (mfderiv IM IM (fun y : U ↦ g • y) x v) : EM) =
            (mfderiv IM IM (Subtype.val : U → M) x v : EM) :=
          congrArg (fun z : TangentBundle IM M ↦ (z.snd : EM)) hEq
        have hstep : ∀ (y : U) (hy : y = x) (u : TangentSpace IM y),
            (mfderiv IM IM (Subtype.val : U → M) y u : EM) = (dι u : EM) := by
          rintro y rfl u
          rw [← hdι_coe]
          rfl
        have hdι_eq : dι (mfderiv IM IM (fun y : U ↦ g • y) x v) = dι v := by
          have h1 := hstep (g • x) hgxU (mfderiv IM IM (fun y : U ↦ g • y) x v)
          have h2 : (mfderiv IM IM (Subtype.val : U → M) x v : EM) = (dι v : EM) := by
            rw [← hdι_coe]
            rfl
          exact h1.symm.trans (hsnd.trans h2)
        exact dι.injective hdι_eq
    ext ξ
    rw [mem_firstOrderIsotropy_iff (IG := IG) (IM := IM) (G := G),
      mem_firstOrderIsotropy_iff (IG := IG) (IM := IM) (G := G)]
    exact forall_congr' fun t ↦ hstab_eq _

/-- **Generic decay of first-order stabilizers.** Let a finite-dimensional real Lie group `G` act
`C^∞`-smoothly on a finite-dimensional boundaryless Hausdorff real manifold `M` so that the action
of the identity component `G°` is fixpoint rare. For `k ≥ 1`, if `dim 𝔤_p ≤ k` holds on a dense open
subset of `M`, then `dim 𝔤'_p ≤ k - 1` holds on a dense open subset of `M`. -/
theorem eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred
    (hrare :
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
      IsFixpointRare (Subgroup.connectedComponentOfOne G) M)
    {k : ℕ} (hk : 1 ≤ k)
    (hle : EventuallyDenseOpen M fun p ↦
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) ≤ k) :
    EventuallyDenseOpen M fun p ↦
      Module.finrank ℝ (firstOrderIsotropy IG IM G p) ≤ k - 1 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  let S : Set M := {p : M | Module.finrank ℝ (firstOrderIsotropy IG IM G p) < k}
  have hS_open : IsOpen S := isOpen_setOf_finrank_firstOrderIsotropy_lt (IG := IG) (IM := IM) k
  rw [eventuallyDenseOpen_iff]
  refine ⟨S, hS_open, ?_, fun p hp ↦ by
    have hlt : Module.finrank ℝ (firstOrderIsotropy IG IM G p) < k := hp
    omega⟩
  let U : Set M := {p : M |
    Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k}
  have hUS : U ⊆ S := by
    intro p hp
    have hmono := Submodule.finrank_mono
      (firstOrderIsotropy_le_isotropy (IG := IG) (IM := IM) (G := G) p)
    have hlt : Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k := hp
    exact lt_of_le_of_lt hmono hlt
  have hclU_sub : closure U ⊆ closure S := closure_mono hUS
  let M₁ : Set M := {p : M |
    Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k + 1}
  have hM₁_open : IsOpen M₁ :=
    isOpen_setOf_finrank_isotropy_lt (IG := IG) (IM := IM) (k + 1)
  have hM₁_dense : closure M₁ = Set.univ := by
    obtain ⟨V, -, hVd, hV⟩ := (eventuallyDenseOpen_iff _).1 hle
    have hVM₁ : V ⊆ M₁ := fun p hp ↦ Nat.lt_succ_of_le (hV p hp)
    exact Set.univ_subset_iff.1 (hVd.closure_eq ▸ closure_mono hVM₁)
  have hU_inv : ∀ (g : G) (p : M), g • p ∈ U ↔ p ∈ U := fun g p ↦ by
    change Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (g • p)) < k ↔
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k
    rw [finrank_isotropy_smul (IG := IG) (IM := IM) g p]
  have hclU_inv : ∀ (g : G) (p : M), g • p ∈ closure U ↔ p ∈ closure U := fun g p ↦ by
    have hpre : (Homeomorph.smul g : M ≃ₜ M) ⁻¹' U = U := by
      ext y
      exact hU_inv g y
    have hcl := (Homeomorph.smul g : M ≃ₜ M).preimage_closure U
    rw [hpre] at hcl
    exact Set.ext_iff.1 hcl p
  have hM₁_inv : ∀ (g : G) (p : M), g • p ∈ M₁ ↔ p ∈ M₁ := fun g p ↦ by
    change Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (g • p)) < k + 1 ↔
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k + 1
    rw [finrank_isotropy_smul (IG := IG) (IM := IM) g p]
  let M₀_set : Set M := M₁ \ closure U
  have hM₀_open : IsOpen M₀_set := hM₁_open.sdiff isClosed_closure
  have hM₀_inv : ∀ (g : G) (p : M), g • p ∈ M₀_set ↔ p ∈ M₀_set := fun g p ↦
    and_congr (hM₁_inv g p) (not_congr (hclU_inv g p))
  let M₀ : TopologicalSpace.Opens M := ⟨M₀_set, hM₀_open⟩
  let _ : MulAction G M₀ :=
    { smul := fun g x ↦ ⟨g • x.1, (hM₀_inv g x.1).2 x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  have hM₀_smul : ContMDiffSMul IG IM ∞ G M₀ := by
    refine ⟨(TauCeti.ContMDiff.subtypeVal_comp_iff M₀ _).1 ?_⟩
    exact (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞)).comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
  have hrare₀ : IsFixpointRare (Subgroup.connectedComponentOfOne G) M₀ :=
    hrare.restrict_open hM₀_open fun _ _ ↦ rfl
  have hconst₀ : ∀ x : M₀,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M₀).isotropy x) = k := by
    intro x
    have hEq := (isotropy_and_firstOrderIsotropy_opens (IG := IG) (IM := IM) (G := G) M₀
      (fun _ _ ↦ rfl) x).1
    rw [hEq]
    have hlt : Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (x : M)) < k + 1 := x.2.1
    have hnot_lt : ¬ Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy (x : M)) < k :=
      fun h ↦ x.2.2 (subset_closure h)
    omega
  obtain ⟨W₀, -, hW₀d, hW₀⟩ := (eventuallyDenseOpen_iff _).1
    (eventuallyDenseOpen_finrank_firstOrderIsotropy_lt_of_eq (IG := IG) (IM := IM) (G := G)
      (M := M₀) hrare₀ hk hconst₀)
  have hM₀_sub : M₀_set ⊆ closure S := by
    intro p hpM₀
    rw [mem_closure_iff]
    intro O hO_open hpO
    have hpre_open : IsOpen ((Subtype.val : M₀ → M) ⁻¹' O) :=
      hO_open.preimage continuous_subtype_val
    have hpre_ne : ((Subtype.val : M₀ → M) ⁻¹' O).Nonempty := ⟨⟨p, hpM₀⟩, hpO⟩
    obtain ⟨y, hyW₀, hyO⟩ := hW₀d.exists_mem_open hpre_open hpre_ne
    have hEq := (isotropy_and_firstOrderIsotropy_opens (IG := IG) (IM := IM) (G := G) M₀
      (fun _ _ ↦ rfl) y).2
    have hyS : (y : M) ∈ S := by
      have h1 := hW₀ y hyW₀
      rwa [hEq] at h1
    exact ⟨(y : M), hyO, hyS⟩
  have hM₁_sub : M₁ ⊆ closure S := fun p hp ↦ by
    by_cases hpU : p ∈ closure U
    · exact hclU_sub hpU
    · exact hM₀_sub ⟨hp, hpU⟩
  rw [dense_iff_closure_eq]
  exact Set.univ_subset_iff.1 (hM₁_dense ▸ closure_minimal hM₁_sub isClosed_closure)

end StabilizerDecay

end Papers.arxiv_1608_06595
