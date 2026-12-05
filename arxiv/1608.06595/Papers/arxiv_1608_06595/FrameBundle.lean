module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Papers.arxiv_1608_06595.JetGroup
public import Papers.arxiv_1608_06595.PolyPushforward

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Smooth Manifold Structure on Higher-Order Frame Bundles

This module constructs the smooth manifold structure on the $j$-th order frame bundle $F^j M$ of a
$d$-dimensional boundaryless Hausdorff second-countable $C^\infty$ real manifold $M$, proves that
$\pi_M^j : F^j M \to M$ is a smooth surjective open submersion, and establishes the canonical
diffeomorphism identifying $F^j(\mathbb{R}^d)$ with the open polynomial locus
`Papers.arxiv_1608_06595.FrameOpens d j`.

## Main declarations

- `Papers.arxiv_1608_06595.frameChartPartialEquiv`,
  `Papers.arxiv_1608_06595.frameChartedSpaceCore`,
  `Papers.arxiv_1608_06595.frameOpenPartialHomeomorph`,
  `Papers.arxiv_1608_06595.instIsManifoldHigherFrameBundle`: the smooth
  atlas on $F^j M$ induced by charts on $M$.
- `Papers.arxiv_1608_06595.contMDiff_higherFrameProj`,
  `Papers.arxiv_1608_06595.continuous_higherFrameProj`,
  `Papers.arxiv_1608_06595.surjective_mfderiv_higherFrameProj`,
  `Papers.arxiv_1608_06595.isOpenMap_higherFrameProj`: smoothness,
  submersion, and openness of $\pi_M^j : F^j M \to M$.
- `Papers.arxiv_1608_06595.instT2SpaceHigherFrameBundle`,
  `Papers.arxiv_1608_06595.instSecondCountableTopologyHigherFrameBundle`:
  Hausdorff and second-countable topology on $F^j M$.
- `Papers.arxiv_1608_06595.FrameOpens`, `Papers.arxiv_1608_06595.euclidFrameDiffeomorph`:
  identification of $F^j(\mathbb{R}^d)$
  with the open subset
  $\{P \in \mathcal{P}_{\mathbb{R}^d, \mathbb{R}^d}^{0, j} \mid \det DP(0) \ne 0\}$
  (or all of $\mathcal{P}_{\mathbb{R}^d, \mathbb{R}^d}^{0, 0}$ when $j = 0$).

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 2 (lines 524–540): smooth manifold structure on $F^j M$,
    Euclidean frame-bundle diffeomorphism $F^j(\mathbb{R}^d) \simeq \mathcal{Q}$, and openness /
    submersion properties of $\pi_M^j$.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Set Topology
open scoped ContDiff Manifold

/-! ### Smooth manifold structure on `HigherFrameBundle d j IM M` -/

section FrameManifold

private lemma taylorPolyMap_comp_partial_eq {d j : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d))} (hψ : ContDiffAt ℝ j ψ (r 0)) :
    taylorPolyMap j (ψ ∘ r) 0 = polyPushforward j ψ (taylorPolyMap j r 0) := by
  have hr : ContDiffAt ℝ j r 0 := (reverseChart_euclid_contDiffAt_zero r).of_le (by simp)
  let P := taylorPolyMap j r 0
  have hPr0 : P.eval 0 = r 0 := (taylorPolyMap_agreeToOrder j hr).apply_eq
  have hcomp := AgreeToOrderEuclid.comp_left hr (P.contDiff.contDiffAt.of_le (by simp))
    hψ (taylorPolyMap_agreeToOrder j hr).symm
  exact taylorPolyMap_congr_of_agreeToOrder j (hψ.comp 0 hr)
    ((hPr0.symm ▸ hψ).comp 0 (P.contDiff.contDiffAt.of_le (by simp))) hcomp

variable {d j : ℕ} {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

private noncomputable def frameChartToFun [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (q : HigherFrameBundle d j IM M) : PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  Quotient.liftOn q
    (fun r ↦ by classical exact if r 0 ∈ μ.source then taylorPolyMap j (μ ∘ r) 0 else 0)
    (fun r₁ r₂ hab ↦ by
      classical
      have heq : r₁ 0 = r₂ 0 := hab.apply_eq
      by_cases h1 : r₁ 0 ∈ μ.source
      · have h2 : r₂ 0 ∈ μ.source := heq ▸ h1
        simp only [h1, h2, ↓reduceIte]
        have hcomp := (agreeToOrder_normedSpace_iff j 0 (μ ∘ r₁) (μ ∘ r₂)).mp
          (hab.comp_left (μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds h1)))
        exact taylorPolyMap_congr_of_agreeToOrder j (hcomp.1.of_le (by simp))
          (hcomp.2.1.of_le (by simp)) hcomp.2.2
      · have h2 : r₂ 0 ∉ μ.source := heq ▸ h1; simp [h1, h2])

private lemma frameChartToFun_jetFrameMk [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (r : ReverseChartAtZero d IM M) (hr : r 0 ∈ μ.source) :
    frameChartToFun (j := j) μ (jetFrameMk r) = taylorPolyMap j (μ ∘ r) 0 := by
  classical
  exact ite_eq_left hr

private noncomputable def frameChartInvFun
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) : HigherFrameBundle d j IM M := by
  classical exact
    if h : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ.target then
      jetFrameMk ((polyToEuclidReverseChart P h.1).postcomp μ.symm
        (by rw [polyToEuclidReverseChart_apply_zero P h.1]; exact h.2))
    else
      let r₀ : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) :=
        ⟨diffeoToPartialDiffeomorph (addConstDiffeomorph (μ hμ.choose)), mem_univ _⟩
      have hr₀ : r₀ 0 ∈ μ.symm.source := by
        change (0 : EuclideanSpace ℝ (Fin d)) + μ hμ.choose ∈ μ.target
        rw [zero_add]; exact μ.toPartialEquiv.map_source hμ.choose_spec
      jetFrameMk (r₀.postcomp μ.symm hr₀)

private lemma frameChartInvFun_eq
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ.target) :
    frameChartInvFun (j := j) μ hμ P =
      jetFrameMk ((polyToEuclidReverseChart P hP.1).postcomp μ.symm
        (by rw [polyToEuclidReverseChart_apply_zero P hP.1]; exact hP.2)) := by
  classical
  exact dite_eq_left hP

/-- Coordinate `PartialEquiv` on `HigherFrameBundle d j IM M` induced by a smooth chart `μ` on `M`
with nonempty domain. -/
noncomputable def frameChartPartialEquiv [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    PartialEquiv (HigherFrameBundle d j IM M) (PolyMap d j (EuclideanSpace ℝ (Fin d))) where
  toFun := frameChartToFun μ
  invFun := frameChartInvFun μ hμ
  source := higherFrameProj ⁻¹' μ.source
  target := FrameOpenSet d j ∩ { P | P.eval 0 ∈ μ.target }
  map_source' q hq := by
    induction q using Quotient.inductionOn with | h r =>
    have hr0 : r 0 ∈ μ.source := hq
    change frameChartToFun (j := j) μ (jetFrameMk r) ∈ _
    rw [frameChartToFun_jetFrameMk μ r hr0]
    refine ⟨taylorPolyMap_mem_frameOpenSet (r.postcomp μ hr0), ?_⟩
    change (taylorPolyMap j ⇑(r.postcomp μ hr0) 0).eval 0 ∈ μ.target
    rw [(taylorPolyMap_agreeToOrder j
      ((reverseChart_euclid_contDiffAt_zero (r.postcomp μ hr0)).of_le (by simp))).apply_eq]
    exact μ.toPartialEquiv.map_source hr0
  map_target' P hP := by
    change higherFrameProj (frameChartInvFun (j := j) μ hμ P) ∈ μ.source
    rw [frameChartInvFun_eq μ hμ hP, higherFrameProj_jetFrameMk,
      ReverseChartAtZero.coe_postcomp, Function.comp_apply, polyToEuclidReverseChart_apply_zero]
    exact μ.toPartialEquiv.map_target hP.2
  left_inv' q hq := by
    induction q using Quotient.inductionOn with | h r =>
    have hr0 : r 0 ∈ μ.source := hq
    let rE := r.postcomp μ hr0
    let P := taylorPolyMap j rE 0
    have hP1 : P ∈ FrameOpenSet d j := taylorPolyMap_mem_frameOpenSet rE
    have hP2 : P.eval 0 ∈ μ.target := by
      rw [(taylorPolyMap_agreeToOrder j
        ((reverseChart_euclid_contDiffAt_zero rE).of_le (by simp))).apply_eq]
      exact μ.toPartialEquiv.map_source hr0
    change frameChartInvFun (j := j) μ hμ (frameChartToFun (j := j) μ (jetFrameMk r)) =
      jetFrameMk r
    have hto : frameChartToFun (j := j) μ (jetFrameMk r) = P := frameChartToFun_jetFrameMk μ r hr0
    rw [hto, frameChartInvFun_eq μ hμ ⟨hP1, hP2⟩]
    apply Quotient.sound
    let rP := polyToEuclidReverseChart P hP1
    have hag_euclid : AgreeToOrder (𝓡 d) (𝓡 d) j 0 rP rE :=
      (agreeToOrder_normedSpace_iff j 0 rP rE).mpr
        ⟨reverseChart_euclid_contDiffAt_zero rP, reverseChart_euclid_contDiffAt_zero rE,
         (taylorPolyMap_agreeToOrder j
           ((reverseChart_euclid_contDiffAt_zero rP).of_le (by simp))).symm.trans
           ((taylorPolyMap_polyToEuclidReverseChart P hP1).symm ▸
             taylorPolyMap_agreeToOrder j
               ((reverseChart_euclid_contDiffAt_zero rE).of_le (by simp)))⟩
    have hrP0 : rP 0 ∈ μ.symm.source := by rw [polyToEuclidReverseChart_apply_zero P hP1]; exact hP2
    have hcomp := hag_euclid.comp_left
      (μ.symm.contMDiffOn.contMDiffAt (μ.open_target.mem_nhds hrP0))
    have hev : (μ.symm ∘ rE) =ᶠ[𝓝 0] r := by
      filter_upwards [(r.contMDiffAt_zero.continuousAt).preimage_mem_nhds
        (μ.open_source.mem_nhds hr0)] with x hx
      exact μ.toPartialEquiv.left_inv hx
    exact hcomp.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev
  right_inv' P hP := by
    have hP0 : (polyToEuclidReverseChart P hP.1).postcomp μ.symm
        (by rw [polyToEuclidReverseChart_apply_zero P hP.1]; exact hP.2) 0 ∈ μ.source := by
      simp only [ReverseChartAtZero.coe_postcomp, Function.comp_apply,
        polyToEuclidReverseChart_apply_zero P hP.1]
      exact μ.toPartialEquiv.map_target hP.2
    change frameChartToFun (j := j) μ (frameChartInvFun (j := j) μ hμ P) = P
    rw [frameChartInvFun_eq μ hμ hP, frameChartToFun_jetFrameMk μ _ hP0]
    have hev : (μ ∘ (μ.symm ∘ polyToEuclidReverseChart P hP.1)) =ᶠ[𝓝 0]
        polyToEuclidReverseChart P hP.1 := by
      filter_upwards
        [((polyToEuclidReverseChart P hP.1).contMDiffAt_zero.continuousAt).preimage_mem_nhds
          (μ.open_target.mem_nhds (by rw [polyToEuclidReverseChart_apply_zero P hP.1]; exact hP.2))]
        with x hx
      exact μ.toPartialEquiv.right_inv hx
    have hcd : ContDiffAt ℝ j (polyToEuclidReverseChart P hP.1) 0 :=
      (reverseChart_euclid_contDiffAt_zero (polyToEuclidReverseChart P hP.1)).of_le (by simp)
    change taylorPolyMap j (μ ∘ (μ.symm ∘ polyToEuclidReverseChart P hP.1)) 0 = P
    rw [taylorPolyMap_congr_of_agreeToOrder j (hcd.congr_of_eventuallyEq hev) hcd
      ((AgreeToOrderEuclid.refl j 0 _).congr_of_eventuallyEq hev.symm Filter.EventuallyEq.rfl)]
    exact taylorPolyMap_polyToEuclidReverseChart P hP.1

theorem frameChartPartialEquiv_source [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    (frameChartPartialEquiv (j := j) μ hμ).source = higherFrameProj ⁻¹' μ.source := by
  exact rfl

theorem frameChartPartialEquiv_target [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    (frameChartPartialEquiv (j := j) μ hμ).target =
      FrameOpenSet d j ∩ { P | P.eval 0 ∈ μ.target } := by
  exact rfl

theorem frameChartPartialEquiv_apply_jetFrameMk [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    (r : ReverseChartAtZero d IM M) (hr : r 0 ∈ μ.source) :
    frameChartPartialEquiv (j := j) μ hμ (jetFrameMk r) = taylorPolyMap j (μ ∘ r) 0 :=
  frameChartToFun_jetFrameMk μ r hr

theorem higherFrameProj_frameChartPartialEquiv_symm [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ.target) :
    higherFrameProj ((frameChartPartialEquiv (j := j) μ hμ).symm P) = μ.symm (P.eval 0) := by
  change higherFrameProj (frameChartInvFun (j := j) μ hμ P) = _
  rw [frameChartInvFun_eq μ hμ hP, higherFrameProj_jetFrameMk,
    ReverseChartAtZero.coe_postcomp, Function.comp_apply, polyToEuclidReverseChart_apply_zero]

theorem eval_zero_frameChartPartialEquiv [IM.Boundaryless]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    {q : HigherFrameBundle d j IM M} (hq : higherFrameProj q ∈ μ.source) :
    (frameChartPartialEquiv (j := j) μ hμ q).eval 0 = μ (higherFrameProj q) := by
  induction q using Quotient.inductionOn with | h r =>
  have hr : r 0 ∈ μ.source := hq
  change (frameChartPartialEquiv (j := j) μ hμ (jetFrameMk r)).eval 0 = μ (r 0)
  rw [frameChartPartialEquiv_apply_jetFrameMk μ hμ r hr]
  exact (taylorPolyMap_agreeToOrder j
    ((reverseChart_euclid_contDiffAt_zero (r.postcomp μ hr)).of_le (by simp))).apply_eq

private lemma isOpen_frameChart_trans_source [IM.Boundaryless]
    (μ₁ μ₂ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (hμ₁ : μ₁.source.Nonempty) (hμ₂ : μ₂.source.Nonempty) :
    IsOpen (((frameChartPartialEquiv (j := j) μ₁ hμ₁).symm.trans
      (frameChartPartialEquiv (j := j) μ₂ hμ₂)).source) := by
  let e₁ := frameChartPartialEquiv (j := j) μ₁ hμ₁
  let e₂ := frameChartPartialEquiv (j := j) μ₂ hμ₂
  let ζ : PolyMap d j (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PolyMap.evalCLM (W := EuclideanSpace ℝ (Fin d)) 0
  have hsrc : (e₁.symm.trans e₂).source =
      FrameOpenSet d j ∩ ζ ⁻¹' (μ₁.symm.trans μ₂).source := by
    ext P
    have hζ : ζ P = P.eval 0 := PolyMap.evalCLM_apply 0 P
    constructor
    · intro hP
      have h12 : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ₁.target := hP.1
      have h3 : higherFrameProj (e₁.symm P) ∈ μ₂.source := hP.2
      rw [higherFrameProj_frameChartPartialEquiv_symm μ₁ hμ₁ h12] at h3
      exact ⟨h12.1, by rw [Set.mem_preimage, hζ]; exact ⟨h12.2, h3⟩⟩
    · rintro ⟨h1, hpre⟩
      rw [Set.mem_preimage, hζ] at hpre
      rcases hpre with ⟨h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      change higherFrameProj (e₁.symm P) ∈ μ₂.source
      rwa [higherFrameProj_frameChartPartialEquiv_symm μ₁ hμ₁ ⟨h1, h2⟩]
  rw [hsrc]
  exact (isOpen_frameOpenSet d j).inter
    (((μ₁.symm.trans μ₂).open_source).preimage ζ.continuous)

private lemma contDiffOn_frameChart_trans [IM.Boundaryless]
    (μ₁ μ₂ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (hμ₁ : μ₁.source.Nonempty) (hμ₂ : μ₂.source.Nonempty) :
    ContDiffOn ℝ ∞ ((frameChartPartialEquiv (j := j) μ₁ hμ₁).symm.trans
      (frameChartPartialEquiv (j := j) μ₂ hμ₂))
      (((frameChartPartialEquiv (j := j) μ₁ hμ₁).symm.trans
        (frameChartPartialEquiv (j := j) μ₂ hμ₂)).source) := by
  let e₁ := frameChartPartialEquiv (j := j) μ₁ hμ₁
  let e₂ := frameChartPartialEquiv (j := j) μ₂ hμ₂
  let ψ := μ₁.symm.trans μ₂
  have hcd : ContDiffOn ℝ ∞ (polyPushforward j ψ) { P | P.eval 0 ∈ ψ.source } :=
    contDiffOn_polyPushforward j (contMDiffOn_iff_contDiffOn.mp ψ.contMDiffOn) ψ.open_source
  refine (hcd.mono ?_).congr fun P hP ↦ ?_
  · intro P hP
    have h12 : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ₁.target := hP.1
    have h3 : higherFrameProj (e₁.symm P) ∈ μ₂.source := hP.2
    rw [higherFrameProj_frameChartPartialEquiv_symm μ₁ hμ₁ h12] at h3
    exact ⟨h12.2, h3⟩
  · have h12 : P ∈ FrameOpenSet d j ∧ P.eval 0 ∈ μ₁.target := hP.1
    have h3 : higherFrameProj (e₁.symm P) ∈ μ₂.source := hP.2
    let rP := polyToEuclidReverseChart P h12.1
    have hrP_t : rP 0 ∈ μ₁.target := by
      rw [polyToEuclidReverseChart_apply_zero P h12.1]; exact h12.2
    have hsymm_eq : e₁.symm P = jetFrameMk (rP.postcomp μ₁.symm hrP_t) :=
      frameChartInvFun_eq μ₁ hμ₁ h12
    have hr_μ2 : (rP.postcomp μ₁.symm hrP_t) 0 ∈ μ₂.source := by
      rw [hsymm_eq] at h3; exact h3
    change e₂ (e₁.symm P) = polyPushforward j ψ P
    rw [hsymm_eq, frameChartPartialEquiv_apply_jetFrameMk μ₂ hμ₂ _ hr_μ2]
    have hψ_at : ContDiffAt ℝ j ψ (rP 0) :=
      ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds ⟨hrP_t, hr_μ2⟩)).contDiffAt).of_le
        (by simp)
    change taylorPolyMap j (ψ ∘ rP) 0 = polyPushforward j ψ P
    rw [taylorPolyMap_comp_partial_eq hψ_at, taylorPolyMap_polyToEuclidReverseChart P h12.1]

/-- Preferred smooth chart on `M` around `p` when `dim EM = d`. -/
private noncomputable def preferredChartOnBase [FiniteDimensional ℝ EM]
    [IsManifold IM ∞ M] (d : ℕ) (p : M) :
    PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞ :=
  if hdim : Module.finrank ℝ EM = d then
    let e : EM ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [hdim])).toContinuousLinearEquiv
    (TauCeti.extChartPartialDiffeomorph IM ∞ p).trans (diffeoToPartialDiffeomorph e.toDiffeomorph)
  else
    { toPartialEquiv :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ p, source := ∅, target := ∅
          map_source' := fun _ h ↦ h, map_target' := fun _ h ↦ h
          left_inv' := fun _ h ↦ h.elim, right_inv' := fun _ h ↦ h.elim }
      open_source := isOpen_empty
      open_target := isOpen_empty
      contMDiffOn_toFun := contMDiffOn_empty
      contMDiffOn_invFun := contMDiffOn_empty }

private lemma mem_preferredChartOnBase_source [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] {d : ℕ} (hdim : Module.finrank ℝ EM = d) (p : M) :
    p ∈ (preferredChartOnBase (IM := IM) d p).source := by
  have heq : preferredChartOnBase (IM := IM) d p =
      let e : EM ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (LinearEquiv.ofFinrankEq _ _ (by simp [hdim])).toContinuousLinearEquiv
      (TauCeti.extChartPartialDiffeomorph IM ∞ p).trans
        (diffeoToPartialDiffeomorph e.toDiffeomorph) :=
    dite_eq_left hdim
  rw [heq, PartialDiffeomorph.trans_source]
  exact ⟨(TauCeti.mem_extChartPartialDiffeomorph_source IM ∞ p).mpr
    BoundarylessManifold.isInteriorPoint, mem_univ _⟩

/-- The model space of any charted space admitting a reverse chart from `ℝ^d` at `0` has
`ℝ`-dimension `d`. -/
theorem finrank_eq_of_reverseChartAtZero {d : ℕ} (r : ReverseChartAtZero d IM M) :
    Module.finrank ℝ EM = d := by
  obtain ⟨e, _⟩ :=
    (r.toPartialDiffeomorph.isLocalDiffeomorphAt (𝓡 d) IM ∞ r.zero_mem_source).isInvertible_mfderiv
      (by simp)
  have h1 := e.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ EM at h1
  simpa using h1.symm

/-- `ChartedSpaceCore` building the topology and manifold atlas on `HigherFrameBundle d j IM M`. -/
noncomputable def frameChartedSpaceCore (d j : ℕ) [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] :
    ChartedSpaceCore (PolyMap d j (EuclideanSpace ℝ (Fin d))) (HigherFrameBundle d j IM M) where
  atlas :=
    { e | ∃ (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
            (hμ : μ.source.Nonempty), e = frameChartPartialEquiv (j := j) μ hμ }
  chartAt q :=
    let hdim : Module.finrank ℝ EM = d :=
      Quotient.inductionOn q fun r ↦ finrank_eq_of_reverseChartAtZero r
    let p := higherFrameProj q
    let μ := preferredChartOnBase (IM := IM) d p
    frameChartPartialEquiv (j := j) μ ⟨p, mem_preferredChartOnBase_source hdim p⟩
  mem_chart_source q := by
    let hdim : Module.finrank ℝ EM = d :=
      Quotient.inductionOn q fun r ↦ finrank_eq_of_reverseChartAtZero r
    change higherFrameProj q ∈ (preferredChartOnBase (IM := IM) d (higherFrameProj q)).source
    exact mem_preferredChartOnBase_source hdim (higherFrameProj q)
  chart_mem_atlas q := ⟨_, _, rfl⟩
  open_source := by
    rintro _ _ ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩
    exact isOpen_frameChart_trans_source μ₁ μ₂ hμ₁ hμ₂
  continuousOn_toFun := by
    rintro _ _ ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩
    exact (contDiffOn_frameChart_trans μ₁ μ₂ hμ₁ hμ₂).continuousOn

/-- Canonical topology on `HigherFrameBundle d j IM M` induced by its polynomial frame charts. -/
noncomputable instance instTopologicalSpaceHigherFrameBundle [FiniteDimensional ℝ EM]
    [IM.Boundaryless] [IsManifold IM ∞ M] :
    TopologicalSpace (HigherFrameBundle d j IM M) :=
  (frameChartedSpaceCore (IM := IM) (M := M) d j).toTopologicalSpace

/-- Canonical `ChartedSpace` structure on `HigherFrameBundle d j IM M` modeled on
`PolyMap d j ℝ^d`. -/
noncomputable instance instChartedSpaceHigherFrameBundle [FiniteDimensional ℝ EM]
    [IM.Boundaryless] [IsManifold IM ∞ M] :
    ChartedSpace (PolyMap d j (EuclideanSpace ℝ (Fin d))) (HigherFrameBundle d j IM M) :=
  (frameChartedSpaceCore (IM := IM) (M := M) d j).toChartedSpace

/-- Every smooth chart `μ` on `M` with nonempty domain induces an `OpenPartialHomeomorph` chart on
`HigherFrameBundle d j IM M` belonging to the atlas. -/
noncomputable def frameOpenPartialHomeomorph [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    OpenPartialHomeomorph (HigherFrameBundle d j IM M)
      (PolyMap d j (EuclideanSpace ℝ (Fin d))) :=
  (frameChartedSpaceCore (IM := IM) (M := M) d j).openPartialHomeomorph
    (frameChartPartialEquiv (j := j) μ hμ) ⟨μ, hμ, rfl⟩

@[simp]
theorem frameOpenPartialHomeomorph_source [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    (frameOpenPartialHomeomorph (j := j) μ hμ).source = higherFrameProj ⁻¹' μ.source := by
  exact rfl

@[simp]
theorem frameOpenPartialHomeomorph_target [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    (frameOpenPartialHomeomorph (j := j) μ hμ).target =
      FrameOpenSet d j ∩ { P | P.eval 0 ∈ μ.target } := by
  exact rfl

@[simp]
theorem frameOpenPartialHomeomorph_apply [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    (q : HigherFrameBundle d j IM M) :
    frameOpenPartialHomeomorph (j := j) μ hμ q = frameChartPartialEquiv (j := j) μ hμ q := by
  exact rfl

theorem frameOpenPartialHomeomorph_mem_atlas [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M]
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty) :
    frameOpenPartialHomeomorph (j := j) μ hμ ∈
      atlas (PolyMap d j (EuclideanSpace ℝ (Fin d))) (HigherFrameBundle d j IM M) := by
  change frameOpenPartialHomeomorph (j := j) μ hμ ∈
    ⋃ (e : PartialEquiv _ _) (he : e ∈ (frameChartedSpaceCore (IM := IM) (M := M) d j).atlas),
      {(frameChartedSpaceCore (IM := IM) (M := M) d j).openPartialHomeomorph e he}
  simp only [mem_iUnion, mem_singleton_iff]
  exact ⟨frameChartPartialEquiv (j := j) μ hμ, ⟨μ, hμ, rfl⟩, rfl⟩

/-- `HigherFrameBundle d j IM M` is a `C^∞` smooth manifold modeled on `PolyMap d j ℝ^d`. -/
instance instIsManifoldHigherFrameBundle [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] :
    IsManifold 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞ (HigherFrameBundle d j IM M) := by
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  have : HasGroupoid (HigherFrameBundle d j IM M) (contDiffGroupoid ∞ 𝓘(ℝ, V)) := by
    refine hasGroupoid_of_pregroupoid _ fun {e₁ e₂} he₁ he₂ ↦ ?_
    change e₁ ∈ ⋃ (e : PartialEquiv _ _) (he : e ∈ (frameChartedSpaceCore d j).atlas), _ at he₁
    change e₂ ∈ ⋃ (e : PartialEquiv _ _) (he : e ∈ (frameChartedSpaceCore d j).atlas), _ at he₂
    simp only [mem_iUnion, mem_singleton_iff] at he₁ he₂
    obtain ⟨_, ⟨μ₁, hμ₁, rfl⟩, rfl⟩ := he₁
    obtain ⟨_, ⟨μ₂, hμ₂, rfl⟩, rfl⟩ := he₂
    change ContDiffOn ℝ ∞
      (𝓘(ℝ, V) ∘ ((frameChartPartialEquiv (j := j) μ₁ hμ₁).symm.trans
        (frameChartPartialEquiv (j := j) μ₂ hμ₂)) ∘ 𝓘(ℝ, V).symm)
      (𝓘(ℝ, V).symm ⁻¹' ((frameChartPartialEquiv (j := j) μ₁ hμ₁).symm.trans
        (frameChartPartialEquiv (j := j) μ₂ hμ₂)).source ∩ Set.range 𝓘(ℝ, V))
    refine (contDiffOn_frameChart_trans (j := j) μ₁ μ₂ hμ₁ hμ₂).mono ?_
    intro x hx; exact hx.1
  exact IsManifold.mk' _ _ _

/-- The bundle projection `higherFrameProj : F^j M → M` is `C^∞` smooth. -/
theorem contMDiff_higherFrameProj [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] :
    ContMDiff 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) IM ∞
      (higherFrameProj (d := d) (j := j) (IM := IM) (M := M)) := by
  intro q₀
  have hdim : Module.finrank ℝ EM = d :=
    Quotient.inductionOn q₀ fun r ↦ finrank_eq_of_reverseChartAtZero r
  let p₀ := higherFrameProj q₀
  let μ := preferredChartOnBase (IM := IM) d p₀
  have hp₀ : p₀ ∈ μ.source := mem_preferredChartOnBase_source hdim p₀
  let c := frameOpenPartialHomeomorph (j := j) μ ⟨p₀, hp₀⟩
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin
  d))) ∞
      (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ ⟨p₀,
    hp₀⟩)
  have hq₀ : q₀ ∈ c.source := hp₀
  let ζ : PolyMap d j (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PolyMap.evalCLM (W := EuclideanSpace ℝ (Fin d)) 0
  have hc_at := contMDiffAt_of_mem_maximalAtlas hc_mem hq₀
  have hζc : ContMDiffAt 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) (𝓡 d) ∞ (ζ ∘ c) q₀ :=
    ζ.contDiff.contMDiff.contMDiffAt.comp q₀ hc_at
  have hζq₀ : (ζ ∘ c) q₀ = μ p₀ := by
    change ζ (frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩ q₀) = μ p₀
    rw [PolyMap.evalCLM_apply]
    exact eval_zero_frameChartPartialEquiv μ ⟨p₀, hp₀⟩ hp₀
  have hsymm_at : ContMDiffAt (𝓡 d) IM ∞ μ.symm ((ζ ∘ c) q₀) := by
    rw [hζq₀]
    exact μ.symm.contMDiffOn.contMDiffAt (μ.open_target.mem_nhds (μ.toPartialEquiv.map_source hp₀))
  refine (hsymm_at.comp q₀ hζc).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hq₀] with q hq
  have hq_μ : higherFrameProj q ∈ μ.source := hq
  change higherFrameProj q = μ.symm (ζ (frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩ q))
  rw [PolyMap.evalCLM_apply, eval_zero_frameChartPartialEquiv μ ⟨p₀, hp₀⟩ hq_μ]
  exact (μ.toPartialEquiv.left_inv hq_μ).symm

/-- Continuity of `higherFrameProj : F^j M → M`. -/
theorem continuous_higherFrameProj [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] :
    Continuous (higherFrameProj (d := d) (j := j) (IM := IM) (M := M)) :=
  contMDiff_higherFrameProj.continuous

/-- `HigherFrameBundle d j IM M` is Hausdorff whenever `M` is Hausdorff. -/
instance instT2SpaceHigherFrameBundle [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] [T2Space M] : T2Space (HigherFrameBundle d j IM M) := by
  rw [t2Space_iff]
  intro q₁ q₂ hne
  by_cases hp : higherFrameProj q₁ = higherFrameProj q₂
  · have hdim : Module.finrank ℝ EM = d :=
      Quotient.inductionOn q₁ fun r ↦ finrank_eq_of_reverseChartAtZero r
    let p₁ := higherFrameProj q₁
    let μ := preferredChartOnBase (IM := IM) d p₁
    have hp₁ : p₁ ∈ μ.source := mem_preferredChartOnBase_source hdim p₁
    let c := frameOpenPartialHomeomorph (j := j) μ ⟨p₁, hp₁⟩
    have h1 : q₁ ∈ c.source := hp₁
    have h2 : q₂ ∈ c.source := by change higherFrameProj q₂ ∈ μ.source; rw [← hp]; exact hp₁
    have hcq : c q₁ ≠ c q₂ := fun heq ↦ hne (c.injOn h1 h2 heq)
    obtain ⟨U, V, hU, hV, hc1, hc2, hdisj⟩ := t2_separation hcq
    exact ⟨c.source ∩ c ⁻¹' U, c.source ∩ c ⁻¹' V, c.isOpen_inter_preimage hU,
      c.isOpen_inter_preimage hV, ⟨h1, hc1⟩, ⟨h2, hc2⟩,
      Disjoint.mono inter_subset_right inter_subset_right (hdisj.preimage c)⟩
  · obtain ⟨U, V, hU, hV, hp1, hp2, hdisj⟩ := t2_separation hp
    exact ⟨higherFrameProj ⁻¹' U, higherFrameProj ⁻¹' V,
      hU.preimage continuous_higherFrameProj, hV.preimage continuous_higherFrameProj,
      hp1, hp2, hdisj.preimage higherFrameProj⟩

/-- `HigherFrameBundle d j IM M` is second-countable whenever `M` is second-countable. -/
instance instSecondCountableTopologyHigherFrameBundle [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] [SecondCountableTopology M] :
    SecondCountableTopology (HigherFrameBundle d j IM M) := by
  rcases isEmpty_or_nonempty (HigherFrameBundle d j IM M) with hE | hNE
  · infer_instance
  · obtain ⟨q₀⟩ := hNE
    have hdim : Module.finrank ℝ EM = d :=
      Quotient.inductionOn q₀ fun r ↦ finrank_eq_of_reverseChartAtZero r
    have hcov_M : (⋃ x : M, (preferredChartOnBase (IM := IM) d x).source) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_iUnion.mpr ⟨x, mem_preferredChartOnBase_source hdim x⟩
    obtain ⟨S, hSc, hS_union⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : M ↦ (preferredChartOnBase (IM := IM) d x).source)
      (fun x : M ↦ (preferredChartOnBase (IM := IM) d x).open_source)
    have hcov_S : (⋃ x ∈ S, (preferredChartOnBase (IM := IM) d x).source) = Set.univ :=
      hS_union.trans hcov_M
    choose q_of hq_of using fun x : M ↦ surjective_higherFrameProj (IM := IM) (M := M) d j hdim x
    have hchart_src : ∀ q : HigherFrameBundle d j IM M,
        (chartAt (PolyMap d j (EuclideanSpace ℝ (Fin d))) q).source =
          higherFrameProj ⁻¹' (preferredChartOnBase (IM := IM) d (higherFrameProj q)).source :=
      fun _ ↦ rfl
    have hcov_F : (⋃ q ∈ q_of '' S,
        (chartAt (PolyMap d j (EuclideanSpace ℝ (Fin d))) q).source) = Set.univ := by
      ext q; simp only [mem_iUnion, mem_univ, iff_true]
      have hp : higherFrameProj q ∈ ⋃ x ∈ S, (preferredChartOnBase (IM := IM) d x).source := by
        rw [hcov_S]; exact mem_univ _
      obtain ⟨x, hxS, hpx⟩ := mem_iUnion₂.mp hp
      refine ⟨q_of x, ⟨x, hxS, rfl⟩, ?_⟩
      rw [hchart_src, hq_of x]; exact hpx
    exact ChartedSpace.secondCountable_of_countable_cover
      (PolyMap d j (EuclideanSpace ℝ (Fin d))) hcov_F (hSc.image q_of)

/-- The bundle projection `higherFrameProj : F^j M → M` has surjective differential everywhere
(it is a smooth submersion). -/
theorem surjective_mfderiv_higherFrameProj [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] (q₀ : HigherFrameBundle d j IM M) :
    Function.Surjective (mfderiv 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) IM
      (higherFrameProj (d := d) (j := j) (IM := IM) (M := M)) q₀) := by
  induction q₀ using Quotient.inductionOn with | h r₀ =>
  change Function.Surjective (mfderiv 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) IM
      higherFrameProj (jetFrameMk (j := j) r₀))
  let p₀ := r₀ 0
  let μ := r₀.toPartialDiffeomorph.symm
  have hp₀ : p₀ ∈ μ.source := r₀.toPartialDiffeomorph.toPartialEquiv.map_source r₀.zero_mem_source
  let c := frameOpenPartialHomeomorph (j := j) μ ⟨p₀, hp₀⟩
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin
  d))) ∞
      (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ ⟨p₀,
    hp₀⟩)
  let P₀ := c (jetFrameMk (j := j) r₀)
  have hq₀ : jetFrameMk (j := j) r₀ ∈ c.source := hp₀
  have hP₀ : P₀ ∈ c.target := c.map_source hq₀
  let s : EuclideanSpace ℝ (Fin d) → HigherFrameBundle d j IM M :=
    fun x ↦ c.symm (P₀ + PolyMap.constCLM d j x)
  have hcont_add : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ P₀ + PolyMap.constCLM d j x) :=
    continuous_const.add (PolyMap.constCLM d j).continuous
  have h0_mem : P₀ + PolyMap.constCLM d j 0 ∈ c.target := by simpa using hP₀
  have hs0 : s 0 = jetFrameMk (j := j) r₀ := by
    simp only [s, map_zero, add_zero]; exact c.left_inv hq₀
  have hs_cd : ContMDiffAt (𝓡 d) 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞ s 0 :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc_mem h0_mem).comp 0
      ((contDiff_const.add (PolyMap.constCLM d j).contDiff).contMDiff.contMDiffAt)
  have hP₀_0 : P₀.eval 0 = 0 := by
    have hev := eval_zero_frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩
      (q := jetFrameMk (j := j) r₀) hp₀
    change P₀.eval 0 = r₀.toPartialDiffeomorph.toPartialEquiv.symm (r₀ 0) at hev
    rwa [r₀.toPartialDiffeomorph.toPartialEquiv.left_inv r₀.zero_mem_source] at hev
  have hcomp_ev : (higherFrameProj ∘ s) =ᶠ[𝓝 0] r₀ := by
    filter_upwards [hcont_add.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds h0_mem)]
      with x hx
    have hx' : P₀ + PolyMap.constCLM d j x ∈ FrameOpenSet d j ∧
        (P₀ + PolyMap.constCLM d j x).eval 0 ∈ μ.target := hx
    change higherFrameProj ((frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩).symm
      (P₀ + PolyMap.constCLM d j x)) = r₀ x
    rw [higherFrameProj_frameChartPartialEquiv_symm μ ⟨p₀, hp₀⟩ hx', PolyMap.eval_add,
      hP₀_0, zero_add, PolyMap.eval_constCLM]
    rfl
  intro v
  obtain ⟨e, he⟩ :=
    (r₀.toPartialDiffeomorph.isLocalDiffeomorphAt (𝓡 d) IM ∞
      r₀.zero_mem_source).isInvertible_mfderiv (by simp)
  have hcomp_md : mfderiv (𝓡 d) IM (higherFrameProj ∘ s) 0 = mfderiv (𝓡 d) IM r₀ 0 :=
    hcomp_ev.mfderiv_eq
  have hchain : mfderiv (𝓡 d) IM (higherFrameProj ∘ s) 0 =
      (mfderiv 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) IM higherFrameProj
        (jetFrameMk (j := j) r₀)).comp
        (mfderiv (𝓡 d) 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) s 0) := by
    rw [← hs0]
    exact mfderiv_comp 0
      ((contMDiff_higherFrameProj (s 0)).mdifferentiableAt (by simp))
      (hs_cd.mdifferentiableAt (by simp))
  refine ⟨mfderiv (𝓡 d) 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) s 0 (e.symm v), ?_⟩
  have happ := congrArg (fun T ↦ T (e.symm v)) (hchain.symm.trans hcomp_md)
  change mfderiv _ IM higherFrameProj (jetFrameMk (j := j) r₀)
      (mfderiv (𝓡 d) _ s 0 (e.symm v)) = mfderiv (𝓡 d) IM r₀ 0 (e.symm v) at happ
  rw [← he] at happ
  exact happ.trans (e.apply_symm_apply v)

/-- The bundle projection `higherFrameProj : F^j M → M` is an open map. -/
theorem isOpenMap_higherFrameProj [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] :
    IsOpenMap (higherFrameProj (d := d) (j := j) (IM := IM) (M := M)) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨q₀, hq₀U, rfl⟩
  induction q₀ using Quotient.inductionOn with | h r₀ =>
  let p₀ := r₀ 0
  let μ := r₀.toPartialDiffeomorph.symm
  have hp₀ : p₀ ∈ μ.source := r₀.toPartialDiffeomorph.toPartialEquiv.map_source r₀.zero_mem_source
  let c := frameOpenPartialHomeomorph (j := j) μ ⟨p₀, hp₀⟩
  let P₀ := c (jetFrameMk (j := j) r₀)
  have hq₀ : jetFrameMk (j := j) r₀ ∈ c.source := hp₀
  have hP₀ : P₀ ∈ c.target := c.map_source hq₀
  have hP₀_0 : P₀.eval 0 = 0 := by
    have hev := eval_zero_frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩
      (q := jetFrameMk (j := j) r₀) hp₀
    change P₀.eval 0 = r₀.toPartialDiffeomorph.toPartialEquiv.symm (r₀ 0) at hev
    rwa [r₀.toPartialDiffeomorph.toPartialEquiv.left_inv r₀.zero_mem_source] at hev
  let addP₀ : EuclideanSpace ℝ (Fin d) → PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ P₀ + PolyMap.constCLM d j x
  have hcont_add : Continuous addP₀ := continuous_const.add (PolyMap.constCLM d j).continuous
  have h0_tgt : addP₀ 0 ∈ c.target := by simpa [addP₀] using hP₀
  have h0_U : c.symm (addP₀ 0) ∈ U := by
    have hleft : c.symm (addP₀ 0) = jetFrameMk (j := j) r₀ := by
      simp only [addP₀, map_zero, add_zero]; exact c.left_inv hq₀
    rw [hleft]; exact hq₀U
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    r₀.toPartialDiffeomorph.source ∩ addP₀ ⁻¹' (c.target ∩ c.symm ⁻¹' U)
  have hW_mem : W ∈ 𝓝 0 := Filter.inter_mem
    (r₀.toPartialDiffeomorph.open_source.mem_nhds r₀.zero_mem_source)
    (hcont_add.continuousAt.preimage_mem_nhds
      ((c.isOpen_inter_preimage_symm hU).mem_nhds ⟨h0_tgt, h0_U⟩))
  obtain ⟨V, hVW, hVopen, h0V⟩ := mem_nhds_iff.mp hW_mem
  have hV_sub : V ⊆ r₀.toPartialDiffeomorph.source := fun x hx ↦ (hVW hx).1
  have hopen_img : IsOpen (r₀ '' V) :=
    (r₀.toPartialDiffeomorph.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hV_sub).mpr
      hVopen
  refine Filter.mem_of_superset (hopen_img.mem_nhds ⟨0, h0V, rfl⟩) ?_
  rintro _ ⟨x, hxV, rfl⟩
  obtain ⟨_, hx_tgt, hxU⟩ := hVW hxV
  have hx_tgt' : addP₀ x ∈ FrameOpenSet d j ∧ (addP₀ x).eval 0 ∈ μ.target := hx_tgt
  refine ⟨c.symm (addP₀ x), hxU, ?_⟩
  change higherFrameProj ((frameChartPartialEquiv (j := j) μ ⟨p₀, hp₀⟩).symm (addP₀ x)) = r₀ x
  rw [higherFrameProj_frameChartPartialEquiv_symm μ ⟨p₀, hp₀⟩ hx_tgt']
  simp only [addP₀, PolyMap.eval_add, hP₀_0, zero_add, PolyMap.eval_constCLM]
  rfl

/-- Canonical open submanifold of `PolyMap d j ℝ^d` modeling `F^j(ℝ^d)`. -/
@[expose]
def FrameOpens (d j : ℕ) : TopologicalSpace.Opens (PolyMap d j (EuclideanSpace ℝ (Fin d))) :=
  ⟨FrameOpenSet d j, isOpen_frameOpenSet d j⟩

private noncomputable def euclidIdPartialDiffeomorph (d : ℕ) :
    PartialDiffeomorph (𝓡 d) (𝓡 d) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ :=
  (ReverseChartAtZero.id d).toPartialDiffeomorph

private noncomputable def euclidFrameChart (d j : ℕ) :
    OpenPartialHomeomorph (HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d)))
      (PolyMap d j (EuclideanSpace ℝ (Fin d))) :=
  frameOpenPartialHomeomorph (j := j) (euclidIdPartialDiffeomorph d) ⟨0, mem_univ 0⟩

private lemma euclidFrameChart_mem_maximalAtlas (d j : ℕ) :
    euclidFrameChart d j ∈ IsManifold.maximalAtlas 𝓘(ℝ, PolyMap d j (EuclideanSpace
    ℝ (Fin d))) ∞
      (HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :=
  IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas _ _)

private lemma euclidFrameChart_apply (d j : ℕ)
    (q : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    euclidFrameChart d j q = euclidFrameToPoly q := by
  induction q using Quotient.inductionOn with | h r =>
  change frameChartPartialEquiv (j := j) (euclidIdPartialDiffeomorph d) ⟨0, mem_univ 0⟩
      (jetFrameMk r) = taylorPolyMap j r 0
  rw [frameChartPartialEquiv_apply_jetFrameMk (euclidIdPartialDiffeomorph d) ⟨0, mem_univ 0⟩ r
    (mem_univ _)]
  rfl

private lemma contMDiff_euclidFrameToPoly (d j : ℕ) :
    ContMDiff 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞ (euclidFrameToPoly (d := d) (j := j)) := by
  intro q
  have hq : q ∈ (euclidFrameChart d j).source := mem_univ _
  exact (contMDiffAt_of_mem_maximalAtlas (euclidFrameChart_mem_maximalAtlas d j)
    hq).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun q' ↦
      (euclidFrameChart_apply d j q').symm))

private lemma contMDiff_euclidFrameFromPoly (d j : ℕ) :
    ContMDiff 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
      (fun P : FrameOpens d j ↦ jetFrameMk (j := j) (polyToEuclidReverseChart P.1 P.2)) := by
  intro P₀
  have hP₀ : P₀.1 ∈ (euclidFrameChart d j).target := ⟨P₀.2, mem_univ _⟩
  have hsymm_eq : ∀ P : FrameOpens d j,
      jetFrameMk (j := j) (polyToEuclidReverseChart P.1 P.2) =
        (euclidFrameChart d j).symm P.1 := fun P ↦ by
    apply euclidFrameToPoly_injective d j
    have h1 : euclidFrameToPoly (jetFrameMk (j := j) (polyToEuclidReverseChart P.1 P.2)) = P.1 :=
      taylorPolyMap_polyToEuclidReverseChart P.1 P.2
    rw [h1, ← euclidFrameChart_apply d j]
    exact ((euclidFrameChart d j).right_inv ⟨P.2, mem_univ _⟩).symm
  exact ((contMDiffAt_symm_of_mem_maximalAtlas (euclidFrameChart_mem_maximalAtlas d j)
    hP₀).comp P₀ contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext hsymm_eq))

/-- On Euclidean space `ℝ^d`, `euclidFrameToPoly` is a `C^∞` diffeomorphism onto
`FrameOpens d j`. -/
noncomputable def euclidFrameDiffeomorph (d j : ℕ) :
    HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d)) ≃ₘ^∞⟮
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))),
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))⟯ FrameOpens d j where
  toFun q := ⟨euclidFrameToPoly q, by
    change euclidFrameToPoly q ∈ FrameOpenSet d j
    rw [← range_euclidFrameToPoly]; exact Set.mem_range_self q⟩
  invFun P := jetFrameMk (polyToEuclidReverseChart P.1 P.2)
  left_inv q := euclidFrameToPoly_injective d j (taylorPolyMap_polyToEuclidReverseChart _ _)
  right_inv P := Subtype.ext (taylorPolyMap_polyToEuclidReverseChart P.1 P.2)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (FrameOpens d j) _).mp (contMDiff_euclidFrameToPoly d j)
  contMDiff_invFun := contMDiff_euclidFrameFromPoly d j

@[simp]
theorem coe_euclidFrameDiffeomorph (d j : ℕ)
    (q : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    (euclidFrameDiffeomorph d j q : PolyMap d j (EuclideanSpace ℝ (Fin d))) =
      euclidFrameToPoly q := by
  rfl

end FrameManifold

end Papers.arxiv_1608_06595
