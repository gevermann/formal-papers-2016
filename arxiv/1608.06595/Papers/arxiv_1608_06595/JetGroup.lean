module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Papers.arxiv_1608_06595.PolynomialMaps

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Order-$k$ Agreement, Reverse Charts, and the Higher-Order Jet Group $H_d^j$

This module formalizes order-$k$ agreement of smooth maps on boundaryless $C^\infty$ real
manifolds, reverse charts centered at $0 \in \mathbb{R}^d$, the $j$-th order frame bundle set
$F^j M$ and projection $\pi_M^j$, and the $j$-th order jet group $H_d^j$ as a finite-dimensional
real Lie group.

## Main declarations

- `Papers.arxiv_1608_06595.AgreeToOrder`, `Papers.arxiv_1608_06595.AgreeToOrderPartial`:
  order-$k$ agreement of smooth maps
  and partial diffeomorphisms at a point, chart independence, and order-$0$/order-$1$ results.
- `Papers.arxiv_1608_06595.ReverseChartAtZero`: $C^\infty$ partial diffeomorphisms from
  $\mathbb{R}^d$ to $M$
  defined around $0$.
- `Papers.arxiv_1608_06595.HigherFrameBundle`, `Papers.arxiv_1608_06595.jetFrameMk`,
  `Papers.arxiv_1608_06595.higherFrameProj`: the $j$-th
  order frame bundle $F^j M$ and bundle projection $\pi_M^j$.
- `Papers.arxiv_1608_06595.OriginPreservingChart`, `Papers.arxiv_1608_06595.JetGroup`,
  `Papers.arxiv_1608_06595.JetGroupModel`,
  `Papers.arxiv_1608_06595.jetGroupToModel`, `Papers.arxiv_1608_06595.jetGroupDiffeomorph`,
  `Papers.arxiv_1608_06595.instLieGroupJetGroup`:
  the $j$-th order jet group $H_d^j$ and its Lie group structure.
- `Papers.arxiv_1608_06595.FrameOpenSet`, `Papers.arxiv_1608_06595.isOpen_frameOpenSet`,
  `Papers.arxiv_1608_06595.dense_frameOpenSet`,
  `Papers.arxiv_1608_06595.JetGroupOpenSet`, `Papers.arxiv_1608_06595.isOpen_jetGroupOpenSet`,
  `Papers.arxiv_1608_06595.dense_jetGroupOpenSet`,
  `Papers.arxiv_1608_06595.polyToEuclidReverseChart`,
  `Papers.arxiv_1608_06595.euclidFrameToPoly`: Euclidean polynomial
  coordinate models for $F^j(\mathbb{R}^d)$ and $H_d^j$, including openness and density of the
  invertible-linear-part loci.

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 2 (lines 365–535): partial diffeomorphisms, order-$k$
    agreement (`Papers.arxiv_1608_06595.AgreeToOrder`), reverse charts
    (`Papers.arxiv_1608_06595.ReverseChartAtZero`), jet
    group $H_d^j$ and dense open polynomial locus $\mathcal{Q}^+$
    (`Papers.arxiv_1608_06595.JetGroup`,
    `Papers.arxiv_1608_06595.JetGroupOpenSet`, `Papers.arxiv_1608_06595.dense_jetGroupOpenSet`),
    and the frame bundle $F^j M$
    and dense open polynomial locus $\mathcal{Q}$ (`Papers.arxiv_1608_06595.HigherFrameBundle`,
    `Papers.arxiv_1608_06595.FrameOpenSet`, `Papers.arxiv_1608_06595.dense_frameOpenSet`).

## Formalization notes

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision), Section 2 (lines 482–489 and
  524–531): defines $\mathcal{Q}^+ := \{P \in \mathcal{P}_{E,E}^{1,j} \mid \det(\mathrm{lin}_z^P)
  \ne 0\}$ and $\mathcal{Q} := \{P \in \mathcal{P}_{E,E}^{0,j} \mid \det(\mathrm{lin}_z^P) \ne
  0\}$ for $j \in \mathbb{N}_0$, claiming density and bijection with $H_d^j$ and $F^j E$. At
  $j = 0$ ($d \ge 1$), every $P \in \mathcal{P}_{E,E}^{0,0}$ is constant so $\mathrm{lin}_z^P =
  0$ and $\mathcal{Q} = \mathcal{Q}^+ = \emptyset$
  (`Papers.arxiv_1608_06595.erratum_zero_order_poly_det_empty`). Repaired here by taking
  `Set.univ` when `j = 0` (`Papers.arxiv_1608_06595.FrameOpenSet`,
  `Papers.arxiv_1608_06595.JetGroupOpenSet`).
-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Set Topology
open scoped ContDiff Manifold

/-! ### Order-$k$ agreement on manifolds -/

section AgreeToOrderManifold

variable {EM HM EN HN EL HL EP HP L M N P : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  (IN : ModelWithCorners ℝ EN HN)
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace L] [ChartedSpace HL L]
  [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace P] [ChartedSpace HP P]

/-- Two maps `f, g : M → N` agree to order `k` at `p ∈ M` if both are `C^∞` near `p`, take the
same value at `p`, and their coordinate representatives in the extended charts at `p` and `f p`
agree to order `k`. -/
def AgreeToOrder (k : ℕ) (p : M) (f g : M → N) : Prop :=
  ContMDiffAt IM IN ∞ f p ∧ ContMDiffAt IM IN ∞ g p ∧ f p = g p ∧
    AgreeToOrderEuclid k (extChartAt IM p p)
      (extChartAt IN (f p) ∘ f ∘ (extChartAt IM p).symm)
      (extChartAt IN (f p) ∘ g ∘ (extChartAt IM p).symm)

theorem agreeToOrder_def (k : ℕ) (p : M) (f g : M → N) :
    AgreeToOrder IM IN k p f g ↔
      ContMDiffAt IM IN ∞ f p ∧ ContMDiffAt IM IN ∞ g p ∧ f p = g p ∧
        AgreeToOrderEuclid k (extChartAt IM p p)
          (extChartAt IN (f p) ∘ f ∘ (extChartAt IM p).symm)
          (extChartAt IN (f p) ∘ g ∘ (extChartAt IM p).symm) :=
  Iff.rfl

/-- Two `PartialDiffeomorph`s agree to order `k` at `p` if `p` lies in both sources and their
underlying maps satisfy `AgreeToOrder IM IN k p f φ`. -/
def AgreeToOrderPartial (k : ℕ) (p : M) (f φ : PartialDiffeomorph IM IN M N ∞) : Prop :=
  p ∈ f.source ∧ p ∈ φ.source ∧ AgreeToOrder IM IN k p f φ

theorem agreeToOrderPartial_def (k : ℕ) (p : M) (f φ : PartialDiffeomorph IM IN M N ∞) :
    AgreeToOrderPartial IM IN k p f φ ↔
      p ∈ f.source ∧ p ∈ φ.source ∧ AgreeToOrder IM IN k p f φ := Iff.rfl

variable {IM IN}

theorem AgreeToOrderPartial.of_le {k l : ℕ} {p : M} {f φ : PartialDiffeomorph IM IN M N ∞}
    (h : AgreeToOrderPartial IM IN k p f φ) (hlk : l ≤ k) :
    AgreeToOrderPartial IM IN l p f φ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.of_le hlk⟩

theorem AgreeToOrder.contMDiffAt_left {k : ℕ} {p : M} {f g : M → N}
    (h : AgreeToOrder IM IN k p f g) : ContMDiffAt IM IN ∞ f p := h.1

theorem AgreeToOrder.contMDiffAt_right {k : ℕ} {p : M} {f g : M → N}
    (h : AgreeToOrder IM IN k p f g) : ContMDiffAt IM IN ∞ g p := h.2.1

theorem AgreeToOrder.apply_eq {k : ℕ} {p : M} {f g : M → N}
    (h : AgreeToOrder IM IN k p f g) : f p = g p := h.2.2.1

theorem AgreeToOrder.refl (k : ℕ) (p : M) {f : M → N} (hf : ContMDiffAt IM IN ∞ f p) :
    AgreeToOrder IM IN k p f f :=
  ⟨hf, hf, rfl, AgreeToOrderEuclid.refl k _ _⟩

theorem AgreeToOrder.symm {k : ℕ} {p : M} {f g : M → N} (h : AgreeToOrder IM IN k p f g) :
    AgreeToOrder IM IN k p g f :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.1 ▸ h.2.2.2.symm⟩

theorem AgreeToOrder.trans {k : ℕ} {p : M} {f g h : M → N}
    (h1 : AgreeToOrder IM IN k p f g) (h2 : AgreeToOrder IM IN k p g h) :
    AgreeToOrder IM IN k p f h :=
  ⟨h1.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans (h1.2.2.1 ▸ h2.2.2.2)⟩

theorem AgreeToOrder.of_le {k l : ℕ} {p : M} {f g : M → N}
    (h : AgreeToOrder IM IN k p f g) (hlk : l ≤ k) : AgreeToOrder IM IN l p f g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_le hlk⟩

theorem AgreeToOrder.congr_of_eventuallyEq {k : ℕ} {p : M} {f₁ f₂ g₁ g₂ : M → N}
    (hf : f₁ =ᶠ[𝓝 p] f₂) (hg : g₁ =ᶠ[𝓝 p] g₂) (h : AgreeToOrder IM IN k p f₁ g₁) :
    AgreeToOrder IM IN k p f₂ g₂ := by
  have hf_eq : f₁ p = f₂ p := hf.eq_of_nhds
  have hg_eq : g₁ p = g₂ p := hg.eq_of_nhds
  refine ⟨h.1.congr_of_eventuallyEq hf.symm, h.2.1.congr_of_eventuallyEq hg.symm,
    hf_eq.symm.trans (h.2.2.1.trans hg_eq), ?_⟩
  have hsymm : Filter.Tendsto (extChartAt IM p).symm (𝓝 (extChartAt IM p p)) (𝓝 p) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm p).tendsto
  refine h.2.2.2.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hsymm.eventually hf] with y hy
    simp only [Function.comp_apply, hf_eq, hy]
  · filter_upwards [hsymm.eventually hg] with y hy
    simp only [Function.comp_apply, hf_eq, hy]

/-- Between normed spaces with their self models, `AgreeToOrder` reduces to `ContDiffAt` and
`AgreeToOrderEuclid`. -/
theorem agreeToOrder_normedSpace_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (p : E) (f g : E → F) :
    AgreeToOrder 𝓘(ℝ, E) 𝓘(ℝ, F) k p f g ↔
      ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g p ∧ AgreeToOrderEuclid k p f g := by
  simp only [agreeToOrder_def, contMDiffAt_iff_contDiffAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq, Function.comp_id, Function.id_comp]
  exact ⟨fun ⟨hf, hg, _, h⟩ ↦ ⟨hf, hg, h⟩, fun ⟨hf, hg, h⟩ ↦ ⟨hf, hg, h.apply_eq, h⟩⟩

/-- Right-composition chain rule: when `IL` and `IM` are boundaryless and `f ~ g [[k, α x]]`, we
have `f ∘ α ~ g ∘ α [[k, x]]`. -/
theorem AgreeToOrder.comp_right [IL.Boundaryless] [IM.Boundaryless]
    {k : ℕ} {x : L} {α : L → M} {f g : M → N} (hα : ContMDiffAt IL IM ∞ α x)
    (h : AgreeToOrder IM IN k (α x) f g) :
    AgreeToOrder IL IN k x (f ∘ α) (g ∘ α) := by
  refine ⟨h.1.comp x hα, h.2.1.comp x hα, h.2.2.1, ?_⟩
  let φL := extChartAt IL x
  let φM := extChartAt IM (α x)
  let φN := extChartAt IN (f (α x))
  have hA : ContDiffAt ℝ ∞ (φM ∘ α ∘ φL.symm) (φL x) := hα.contDiffAt_writtenInExtChartAt
  have hF : ContDiffAt ℝ ∞ (φN ∘ f ∘ φM.symm) (φM (α x)) := h.1.contDiffAt_writtenInExtChartAt
  have hG : ContDiffAt ℝ ∞ (φN ∘ g ∘ φM.symm) (φM (α x)) := by
    have hg' := h.2.1.contDiffAt_writtenInExtChartAt
    simpa only [writtenInExtChartAt, φM, φN, h.2.2.1] using hg'
  have hAx : (φM ∘ α ∘ φL.symm) (φL x) = φM (α x) := by
    simp only [Function.comp_apply, φL, extChartAt_to_inv]
  have hcomp := AgreeToOrderEuclid.comp_right (k := k) (hA.of_le (by simp))
    (hAx ▸ hF.of_le (by simp)) (hAx ▸ hG.of_le (by simp)) (hAx ▸ h.2.2.2)
  have hsymmL : ContinuousAt φL.symm (φL x) := continuousAt_extChartAt_symm x
  have hmemM : ∀ᶠ y in 𝓝 (φL x), α (φL.symm y) ∈ φM.source :=
    (hα.continuousAt.tendsto.comp
      (by simpa only [φL, extChartAt_to_inv] using hsymmL.tendsto)).eventually_mem
      (extChartAt_source_mem_nhds (I := IM) (α x))
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmemM] with y hy
    change φN (f (φM.symm (φM (α (φL.symm y))))) = φN (f (α (φL.symm y)))
    rw [φM.left_inv hy]
  · filter_upwards [hmemM] with y hy
    change φN (g (φM.symm (φM (α (φL.symm y))))) = φN (g (α (φL.symm y)))
    rw [φM.left_inv hy]

/-- Left-composition chain rule: when `IM` and `IN` are boundaryless and `f ~ g [[k, p]]`, we have
`ψ ∘ f ~ ψ ∘ g [[k, p]]`. -/
theorem AgreeToOrder.comp_left [IM.Boundaryless] [IN.Boundaryless]
    {k : ℕ} {p : M} {f g : M → N} {ψ : N → P} (hψ : ContMDiffAt IN IP ∞ ψ (f p))
    (h : AgreeToOrder IM IN k p f g) :
    AgreeToOrder IM IP k p (ψ ∘ f) (ψ ∘ g) := by
  refine ⟨hψ.comp p h.1, (h.2.2.1 ▸ hψ).comp p h.2.1, congrArg ψ h.2.2.1, ?_⟩
  let φM := extChartAt IM p
  let φN := extChartAt IN (f p)
  let φP := extChartAt IP (ψ (f p))
  have hF : ContDiffAt ℝ ∞ (φN ∘ f ∘ φM.symm) (φM p) := h.1.contDiffAt_writtenInExtChartAt
  have hG : ContDiffAt ℝ ∞ (φN ∘ g ∘ φM.symm) (φM p) := by
    have hg' := h.2.1.contDiffAt_writtenInExtChartAt
    simpa only [writtenInExtChartAt, φM, φN, h.2.2.1] using hg'
  have hW : ContDiffAt ℝ ∞ (φP ∘ ψ ∘ φN.symm) (φN (f p)) := hψ.contDiffAt_writtenInExtChartAt
  have hFp : (φN ∘ f ∘ φM.symm) (φM p) = φN (f p) := by
    simp only [Function.comp_apply, φM, extChartAt_to_inv]
  have hcomp := AgreeToOrderEuclid.comp_left (k := k) (hF.of_le (by simp))
    (hG.of_le (by simp)) (hFp ▸ hW.of_le (by simp)) h.2.2.2
  have hsymmM : Filter.Tendsto φM.symm (𝓝 (φM p)) (𝓝 p) := by
    simpa only [φM, extChartAt_to_inv] using (continuousAt_extChartAt_symm p).tendsto
  have hsrcN : φN.source ∈ 𝓝 (f p) := extChartAt_source_mem_nhds (I := IN) (f p)
  have hmemf : ∀ᶠ y in 𝓝 (φM p), f (φM.symm y) ∈ φN.source :=
    (h.1.continuousAt.tendsto.comp hsymmM).eventually_mem hsrcN
  have hmemg : ∀ᶠ y in 𝓝 (φM p), g (φM.symm y) ∈ φN.source :=
    (h.2.1.continuousAt.tendsto.comp hsymmM).eventually_mem (h.2.2.1 ▸ hsrcN)
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmemf] with y hy
    change φP (ψ (φN.symm (φN (f (φM.symm y))))) = φP (ψ (f (φM.symm y)))
    rw [φN.left_inv hy]
  · filter_upwards [hmemg] with y hy
    change φP (ψ (φN.symm (φN (g (φM.symm y))))) = φP (ψ (g (φM.symm y)))
    rw [φN.left_inv hy]

/-- Right-composition with a `PartialDiffeomorph` preserves and reflects order-`k` agreement. -/
theorem agreeToOrder_comp_right_iff [IL.Boundaryless] [IM.Boundaryless]
    {k : ℕ} (α : PartialDiffeomorph IL IM L M ∞) {x : L} (hx : x ∈ α.source) (f g : M → N) :
    AgreeToOrder IL IN k x (f ∘ α) (g ∘ α) ↔ AgreeToOrder IM IN k (α x) f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_right (α.contMDiffOn.contMDiffAt (α.open_source.mem_nhds hx))⟩
  have hx_inv : α.symm (α x) = x := α.toPartialEquiv.left_inv hx
  have h' : AgreeToOrder IL IN k (α.symm (α x)) (f ∘ α) (g ∘ α) := hx_inv.symm ▸ h
  have hsymm := h'.comp_right
    (α.symm.contMDiffOn.contMDiffAt (α.open_target.mem_nhds (α.toPartialEquiv.map_source hx)))
  have hev : ∀ φ : M → N, ((φ ∘ α) ∘ α.symm) =ᶠ[𝓝 (α x)] φ := fun φ ↦ by
    filter_upwards [α.open_target.mem_nhds (α.toPartialEquiv.map_source hx)] with y hy
    change φ (α.toPartialEquiv (α.toPartialEquiv.symm y)) = φ y
    rw [α.toPartialEquiv.right_inv hy]
  exact hsymm.congr_of_eventuallyEq (hev f) (hev g)

/-- Left-composition with a `PartialDiffeomorph` preserves and reflects order-`k` agreement. -/
theorem agreeToOrder_comp_left_iff [IM.Boundaryless] [IN.Boundaryless] [IP.Boundaryless]
    {k : ℕ} (ψ : PartialDiffeomorph IN IP N P ∞) {p : M} {f g : M → N}
    (hfc : ContinuousAt f p) (hgc : ContinuousAt g p)
    (hfp : f p ∈ ψ.source) (hgp : g p ∈ ψ.source) :
    AgreeToOrder IM IP k p (ψ ∘ f) (ψ ∘ g) ↔ AgreeToOrder IM IN k p f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hfp))⟩
  have hψs : ContMDiffAt IP IN ∞ ψ.symm ((ψ ∘ f) p) :=
    ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds (ψ.toPartialEquiv.map_source hfp))
  have hsymm := h.comp_left hψs
  have hev : ∀ (φ : M → N), ContinuousAt φ p → φ p ∈ ψ.source →
      (ψ.symm ∘ (ψ ∘ φ)) =ᶠ[𝓝 p] φ := fun φ hφc hφp ↦ by
    filter_upwards [hφc.preimage_mem_nhds (ψ.open_source.mem_nhds hφp)] with y hy
    change ψ.toPartialEquiv.symm (ψ.toPartialEquiv (φ y)) = φ y
    exact ψ.toPartialEquiv.left_inv hy
  exact hsymm.congr_of_eventuallyEq (hev f hfc hfp) (hev g hgc hgp)

/-- Chart-independence of `AgreeToOrder`: for any smooth charts `r` around `p` and `μ` around
`f p`, `AgreeToOrder IM IN k p f g` holds iff `μ ∘ f ∘ r` and `μ ∘ g ∘ r` agree to order `k` at
`0` (assuming `f` and `g` are continuous at `p` and `f p, g p ∈ μ.source`). -/
theorem agreeToOrder_iff_euclid_of_charts [IM.Boundaryless] [IN.Boundaryless]
    {d d' : ℕ} (k : ℕ) {p : M} {f g : M → N}
    (r : PartialDiffeomorph (𝓡 d) IM (EuclideanSpace ℝ (Fin d)) M ∞)
    (μ : PartialDiffeomorph IN (𝓡 d') N (EuclideanSpace ℝ (Fin d')) ∞)
    (hr0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ r.source) (hrp : r 0 = p)
    (hfc : ContinuousAt f p) (hgc : ContinuousAt g p)
    (hfμ : f p ∈ μ.source) (hgμ : g p ∈ μ.source) :
    AgreeToOrder IM IN k p f g ↔
      ContDiffAt ℝ ∞ (μ ∘ f ∘ r) 0 ∧ ContDiffAt ℝ ∞ (μ ∘ g ∘ r) 0 ∧
        AgreeToOrderEuclid k 0 (μ ∘ f ∘ r) (μ ∘ g ∘ r) := by
  have hrc : ContinuousAt r 0 :=
    r.contMDiffOn.continuousOn.continuousAt (r.open_source.mem_nhds hr0)
  have hfc' : ContinuousAt (f ∘ r) 0 := (hrp ▸ hfc).comp hrc
  have hgc' : ContinuousAt (g ∘ r) 0 := (hrp ▸ hgc).comp hrc
  have hfμ' : (f ∘ r) 0 ∈ μ.source := by simpa only [Function.comp_apply, hrp] using hfμ
  have hgμ' : (g ∘ r) 0 ∈ μ.source := by simpa only [Function.comp_apply, hrp] using hgμ
  rw [← hrp, ← agreeToOrder_comp_right_iff r hr0 f g,
    ← agreeToOrder_comp_left_iff μ hfc' hgc' hfμ' hgμ']
  exact agreeToOrder_normedSpace_iff k 0 (μ ∘ f ∘ r) (μ ∘ g ∘ r)

/-- Order-`0` agreement of `C^∞` maps at `p` is equality of their values at `p`. -/
theorem agreeToOrder_zero_iff {p : M} {f g : M → N}
    (hf : ContMDiffAt IM IN ∞ f p) (hg : ContMDiffAt IM IN ∞ g p) :
    AgreeToOrder IM IN 0 p f g ↔ f p = g p := by
  refine ⟨fun h ↦ h.apply_eq, fun h ↦ ⟨hf, hg, h, ?_⟩⟩
  rw [agreeToOrderEuclid_zero_iff]; simp only [Function.comp_apply, extChartAt_to_inv, h]

/-- Order-`1` agreement of `C^∞` maps at `p` on a manifold with boundaryless model `IM` is
agreement on all tangent vectors at `p`. -/
theorem agreeToOrder_one_iff [IM.Boundaryless] {p : M} {f g : M → N}
    (hf : ContMDiffAt IM IN ∞ f p) (hg : ContMDiffAt IM IN ∞ g p) :
    AgreeToOrder IM IN 1 p f g ↔
      ∀ v : TangentSpace IM p, tangentMap IM IN f ⟨p, v⟩ = tangentMap IM IN g ⟨p, v⟩ := by
  have hmd_f : MDifferentiableAt IM IN f p := hf.mdifferentiableAt (by simp)
  have hmd_g : MDifferentiableAt IM IN g p := hg.mdifferentiableAt (by simp)
  constructor
  · intro h v
    have hfg : f p = g p := h.apply_eq
    have hfd := (agreeToOrderEuclid_one_iff _ _ _).mp h.2.2.2 |>.2
    have hmf_f := hmd_f.mfderiv_eq_fderiv_extChartAt_conj rfl
    have hmf_g := hmd_g.mfderiv_eq_fderiv_extChartAt_conj hfg.symm
    have hvec : (mfderiv IM IN f p v : EN) = (mfderiv IM IN g p v : EN) := by
      have h1 := congrArg (fun L : EM →L[ℝ] EN ↦ L v) hmf_f
      have h2 := congrArg (fun L : EM →L[ℝ] EN ↦ L v) hmf_g
      exact h1.trans ((congrArg (fun L : EM →L[ℝ] EN ↦ L v) hfd).trans h2.symm)
    exact Bundle.TotalSpace.ext hfg (heq_of_eq hvec)
  · intro h
    have hfg : f p = g p := congrArg Bundle.TotalSpace.proj (h 0)
    refine ⟨hf, hg, hfg, (agreeToOrderEuclid_one_iff _ _ _).mpr ⟨by simp [hfg], ?_⟩⟩
    rw [← hmd_f.mfderiv_eq_fderiv_extChartAt_conj rfl,
      ← hmd_g.mfderiv_eq_fderiv_extChartAt_conj hfg.symm]
    ext v
    exact congrArg (fun z : TangentBundle IN N ↦ tangentSpaceCastModel IN z.1 z.2) (h v)

end AgreeToOrderManifold

/-! ### Reverse charts, frame bundle `HigherFrameBundle`, and jet group `JetGroup` -/

section FrameAndJetDefs

/-- Convert a global `C^∞` diffeomorphism into a `PartialDiffeomorph`. -/
@[expose]
noncomputable def diffeoToPartialDiffeomorph {EM HM EN HN M N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) : PartialDiffeomorph IM IN M N ∞ where
  toPartialEquiv := Φ.toHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := Φ.contMDiff.contMDiffOn
  contMDiffOn_invFun := Φ.symm.contMDiff.contMDiffOn

@[simp]
theorem diffeoToPartialDiffeomorph_source {EM HM EN HN M N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) : (diffeoToPartialDiffeomorph Φ).source = Set.univ := rfl

@[simp]
theorem diffeoToPartialDiffeomorph_target {EM HM EN HN M N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) : (diffeoToPartialDiffeomorph Φ).target = Set.univ := rfl

@[simp]
theorem coe_diffeoToPartialDiffeomorph {EM HM EN HN M N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) : ⇑(diffeoToPartialDiffeomorph Φ) = Φ := rfl

/-- Constant translation diffeomorphism `x ↦ x + c` on a normed space. -/
@[expose]
noncomputable def addConstDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

@[simp]
theorem addConstDiffeomorph_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) : addConstDiffeomorph c x = x + c := rfl

/-- A reverse chart centered at `0 ∈ ℝ^d` on `M`: a `C^∞` partial diffeomorphism `ℝ^d → M`
whose source contains `0`. -/
@[ext]
structure ReverseChartAtZero (d : ℕ) {EM HM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] where
  /-- Underlying `C^∞` partial diffeomorphism from `ℝ^d` to `M`. -/
  toPartialDiffeomorph : PartialDiffeomorph (𝓡 d) IM (EuclideanSpace ℝ (Fin d)) M ∞
  /-- Membership of `0 ∈ ℝ^d` in the domain of the reverse chart. -/
  zero_mem_source : (0 : EuclideanSpace ℝ (Fin d)) ∈ toPartialDiffeomorph.source

section ReverseChartAPI

variable {d : ℕ} {EM HM EN HN M N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]

/-- Coercion of a reverse chart at `0` to a function `ℝ^d → M`. -/
instance instCoeFunReverseChartAtZero :
    CoeFun (ReverseChartAtZero d IM M) (fun _ ↦ EuclideanSpace ℝ (Fin d) → M) :=
  ⟨fun r ↦ r.toPartialDiffeomorph⟩

/-- Every reverse chart at `0` is `C^∞` at `0`. -/
theorem ReverseChartAtZero.contMDiffAt_zero (r : ReverseChartAtZero d IM M) :
    ContMDiffAt (𝓡 d) IM ∞ r 0 :=
  r.toPartialDiffeomorph.contMDiffOn.contMDiffAt
    (r.toPartialDiffeomorph.open_source.mem_nhds r.zero_mem_source)

theorem reverseChart_euclid_contDiffAt_zero
    (r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d))) : ContDiffAt ℝ ∞ r 0 :=
  r.contMDiffAt_zero.contDiffAt

namespace ReverseChartAtZero

/-- The identity reverse chart on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def id (d : ℕ) : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) where
  toPartialDiffeomorph :=
    { toPartialEquiv := PartialEquiv.refl _
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  zero_mem_source := mem_univ _

@[simp]
theorem coe_id (d : ℕ) :
    (⇑(ReverseChartAtZero.id d) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      _root_.id :=
  funext fun _ ↦ rfl

@[simp]
theorem id_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ReverseChartAtZero.id d x = x := rfl

/-- Postcomposition of a reverse chart at `0` with a partial diffeomorphism defined at `r 0`. -/
@[expose]
noncomputable def postcomp (r : ReverseChartAtZero d IM M) (f : PartialDiffeomorph IM IN M N ∞)
    (h0 : r 0 ∈ f.source) : ReverseChartAtZero d IN N where
  toPartialDiffeomorph := r.toPartialDiffeomorph.trans f
  zero_mem_source := ⟨r.zero_mem_source, h0⟩

@[simp]
theorem coe_postcomp (r : ReverseChartAtZero d IM M) (f : PartialDiffeomorph IM IN M N ∞)
    (h0 : r 0 ∈ f.source) : ⇑(r.postcomp f h0) = f ∘ r := rfl

end ReverseChartAtZero

/-- Every point `p` of a `d`-dimensional boundaryless `C^∞` manifold admits a reverse chart at
`0` sending `0` to `p`. -/
theorem exists_reverseChartAtZero_apply_zero_eq [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] (hdim : Module.finrank ℝ EM = d) (p : M) :
    ∃ r : ReverseChartAtZero d IM M, r 0 = p := by
  have e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EM :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [hdim])).toContinuousLinearEquiv
  let φ := TauCeti.extChartPartialDiffeomorph IM ∞ p
  have hp : p ∈ φ.source := (TauCeti.mem_extChartPartialDiffeomorph_source IM ∞ p).mpr
    BoundarylessManifold.isInteriorPoint
  let ψ0 := diffeoToPartialDiffeomorph
    ((addConstDiffeomorph (e.symm (φ p))).trans e.toDiffeomorph)
  let ψ := ψ0.trans φ.symm
  have h01 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ψ0.source := mem_univ 0
  have h02 : ψ0 0 ∈ φ.symm.source := by
    change e (0 + e.symm (φ p)) ∈ φ.target
    simpa using φ.toPartialEquiv.map_source hp
  refine ⟨⟨ψ, (PartialDiffeomorph.trans_source ψ0 φ.symm).symm ▸ ⟨h01, h02⟩⟩, ?_⟩
  change φ.symm (e (0 + e.symm (φ p))) = p
  simpa using φ.toPartialEquiv.left_inv hp

end ReverseChartAPI

section FrameBundleType

variable {EM HM : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]

/-- The `j`-jet equivalence relation on `ReverseChartAtZero d IM M`. -/
@[expose]
def reverseChartJetSetoid (d j : ℕ) (IM : ModelWithCorners ℝ EM HM) (M : Type*)
    [TopologicalSpace M] [ChartedSpace HM M] : Setoid (ReverseChartAtZero d IM M) where
  r r₁ r₂ := AgreeToOrder (𝓡 d) IM j 0 r₁ r₂
  iseqv :=
    ⟨fun r ↦ AgreeToOrder.refl j 0 r.contMDiffAt_zero,
     fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The `j`-th order frame bundle `F^j M` of a `d`-dimensional manifold `M`, defined as the set of
`j`-jets at `0` of reverse charts `ℝ^d → M`. -/
@[expose]
def HigherFrameBundle (d j : ℕ) (IM : ModelWithCorners ℝ EM HM) (M : Type*)
    [TopologicalSpace M] [ChartedSpace HM M] : Type _ :=
  Quotient (reverseChartJetSetoid d j IM M)

variable {d : ℕ} {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M]

/-- The `j`-jet class `J_M^j r ∈ F^j M` of a reverse chart `r`. -/
@[expose]
def jetFrameMk {j : ℕ} (r : ReverseChartAtZero d IM M) : HigherFrameBundle d j IM M :=
  Quotient.mk (reverseChartJetSetoid d j IM M) r

theorem jetFrameMk_eq_iff {j : ℕ} (r₁ r₂ : ReverseChartAtZero d IM M) :
    jetFrameMk (j := j) r₁ = jetFrameMk (j := j) r₂ ↔ AgreeToOrder (𝓡 d) IM j 0 r₁ r₂ :=
  Quotient.eq (r := reverseChartJetSetoid d j IM M)

/-- The canonical bundle projection `π_M^j : F^j M → M` sending `J_M^j r ↦ r(0)`. -/
@[expose]
def higherFrameProj {j : ℕ} (q : HigherFrameBundle d j IM M) : M :=
  Quotient.liftOn q (fun r ↦ r 0) (fun _ _ h ↦ h.apply_eq)

@[simp]
theorem higherFrameProj_jetFrameMk {j : ℕ} (r : ReverseChartAtZero d IM M) :
    higherFrameProj (jetFrameMk (j := j) r) = r 0 := rfl

/-- On any `d`-dimensional boundaryless `C^∞` manifold `M`, `higherFrameProj` is surjective. -/
theorem surjective_higherFrameProj (d j : ℕ) [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] (hdim : Module.finrank ℝ EM = d) :
    Function.Surjective (higherFrameProj (d := d) (j := j) (IM := IM) (M := M)) := fun p ↦ by
  obtain ⟨r, hr⟩ := exists_reverseChartAtZero_apply_zero_eq (IM := IM) (M := M) hdim p
  exact ⟨jetFrameMk r, hr⟩

end FrameBundleType

/-! #### The jet group `JetGroup d j` (`H_d^j`) -/

/-- Origin-preserving reverse charts `η : ℝ^d → ℝ^d` (`η 0 = 0`). -/
abbrev OriginPreservingChart (d : ℕ) : Type :=
  { η : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) // η 0 = 0 }

/-- The `j`-jet equivalence relation on `OriginPreservingChart d`. -/
@[expose]
def jetGroupSetoid (d j : ℕ) : Setoid (OriginPreservingChart d) where
  r η₁ η₂ := AgreeToOrder (𝓡 d) (𝓡 d) j 0 η₁.1 η₂.1
  iseqv :=
    ⟨fun η ↦ AgreeToOrder.refl j 0 η.1.contMDiffAt_zero,
     fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The `j`-th order jet group `H_d^j` of `j`-jets at `0` of origin-preserving local
diffeomorphisms of `ℝ^d`. -/
@[expose]
def JetGroup (d j : ℕ) : Type := Quotient (jetGroupSetoid d j)

/-- The `j`-jet class `J_d^j η ∈ H_d^j`. -/
@[expose]
def jetGroupMk {d j : ℕ} (η : OriginPreservingChart d) : JetGroup d j :=
  Quotient.mk (jetGroupSetoid d j) η

theorem jetGroupMk_eq_iff {d j : ℕ} (η₁ η₂ : OriginPreservingChart d) :
    jetGroupMk (j := j) η₁ = jetGroupMk (j := j) η₂ ↔
      AgreeToOrder (𝓡 d) (𝓡 d) j 0 η₁.1 η₂.1 :=
  Quotient.eq (r := jetGroupSetoid d j)

/-- Composition of origin-preserving reverse charts. -/
@[expose]
noncomputable def originChartMul {d : ℕ} (η₁ η₂ : OriginPreservingChart d) :
    OriginPreservingChart d :=
  ⟨η₂.1.postcomp η₁.1.toPartialDiffeomorph (by rw [η₂.2]; exact η₁.1.zero_mem_source),
   by simp only [ReverseChartAtZero.coe_postcomp, Function.comp_apply, η₂.2, η₁.2]⟩

/-- Inversion of an origin-preserving reverse chart. -/
@[expose]
noncomputable def originChartInv {d : ℕ} (η : OriginPreservingChart d) :
    OriginPreservingChart d :=
  ⟨⟨η.1.toPartialDiffeomorph.symm, by
      let φ := η.1.toPartialDiffeomorph
      have h0 : φ 0 = 0 := η.2
      change (0 : EuclideanSpace ℝ (Fin d)) ∈ φ.target
      rw [← h0]
      exact φ.toPartialEquiv.map_source η.1.zero_mem_source⟩,
   by let φ := η.1.toPartialDiffeomorph
      have h0 : φ 0 = 0 := η.2
      calc φ.toPartialEquiv.symm 0 = φ.toPartialEquiv.symm (φ 0) := congrArg _ h0.symm
        _ = 0 := φ.toPartialEquiv.left_inv η.1.zero_mem_source⟩

/-- Group structure on `JetGroup d j` induced by composition of local diffeomorphisms at `0`. -/
noncomputable instance instGroupJetGroup (d j : ℕ) : Group (JetGroup d j) where
  one := jetGroupMk ⟨ReverseChartAtZero.id d, by simp⟩
  mul := Quotient.lift₂ (fun η₁ η₂ ↦ jetGroupMk (originChartMul η₁ η₂))
    fun a₁ b₁ a₂ b₂ ha hb ↦ Quotient.sound (by
      change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (a₁.1 ∘ b₁.1) (a₂.1 ∘ b₂.1)
      have ha₀ : AgreeToOrder (𝓡 d) (𝓡 d) j 0 a₁.1 a₂.1 := ha
      have hb₀ : AgreeToOrder (𝓡 d) (𝓡 d) j 0 b₁.1 b₂.1 := hb
      have ha_at : AgreeToOrder (𝓡 d) (𝓡 d) j (b₁.1 0) a₁.1 a₂.1 := by rw [b₁.2]; exact ha₀
      have ha' := ha_at.comp_right b₁.1.contMDiffAt_zero
      have hb' := hb₀.comp_left (a₂.1.toPartialDiffeomorph.contMDiffOn.contMDiffAt
        (a₂.1.toPartialDiffeomorph.open_source.mem_nhds
          (by rw [b₁.2]; exact a₂.1.zero_mem_source)))
      exact ha'.trans hb')
  inv := Quotient.lift (fun η ↦ jetGroupMk (originChartInv η)) fun η₁ η₂ h ↦ Quotient.sound (by
    change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (originChartInv η₁).1 (originChartInv η₂).1
    have h' : AgreeToOrder (𝓡 d) (𝓡 d) j 0 η₁.1 η₂.1 := h
    let φ₁ := η₁.1.toPartialDiffeomorph
    have hmem0 : (η₁.1 0 : EuclideanSpace ℝ (Fin d)) ∈ φ₁.symm.source :=
      φ₁.toPartialEquiv.map_source η₁.1.zero_mem_source
    have hid := h'.comp_left (φ₁.symm.contMDiffOn.contMDiffAt (φ₁.open_target.mem_nhds hmem0))
    have hinv2_0 : (originChartInv η₂).1 0 = 0 := (originChartInv η₂).2
    have hid_at : AgreeToOrder (𝓡 d) (𝓡 d) j ((originChartInv η₂).1 0)
        (φ₁.symm ∘ η₁.1) (φ₁.symm ∘ η₂.1) := by rw [hinv2_0]; exact hid
    have hcomp := hid_at.comp_right (originChartInv η₂).1.contMDiffAt_zero
    have hev1 : ((φ₁.symm ∘ η₁.1) ∘ (originChartInv η₂).1) =ᶠ[𝓝 0] (originChartInv η₂).1 := by
      have hmem := ((originChartInv η₂).1.contMDiffAt_zero.continuousAt).preimage_mem_nhds
        (hinv2_0 ▸ φ₁.open_source.mem_nhds η₁.1.zero_mem_source)
      filter_upwards [hmem] with x hx
      change φ₁.toPartialEquiv.symm (φ₁.toPartialEquiv ((originChartInv η₂).1 x)) =
        (originChartInv η₂).1 x
      exact φ₁.toPartialEquiv.left_inv hx
    have hev2 : ((φ₁.symm ∘ η₂.1) ∘ (originChartInv η₂).1) =ᶠ[𝓝 0] (originChartInv η₁).1 := by
      filter_upwards [(originChartInv η₂).1.toPartialDiffeomorph.open_source.mem_nhds
        (originChartInv η₂).1.zero_mem_source] with x hx
      change φ₁.symm (η₂.1.toPartialDiffeomorph.toPartialEquiv
        (η₂.1.toPartialDiffeomorph.toPartialEquiv.symm x)) = φ₁.symm x
      rw [η₂.1.toPartialDiffeomorph.toPartialEquiv.right_inv hx]
    exact (hcomp.congr_of_eventuallyEq hev1 hev2).symm)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun η₁ η₂ η₃ ↦ Quotient.sound
    (AgreeToOrder.refl j 0 (originChartMul (originChartMul η₁ η₂) η₃).1.contMDiffAt_zero)
  one_mul a := Quotient.inductionOn a fun η ↦ Quotient.sound (by
    change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (ReverseChartAtZero.id d ∘ η.1) η.1
    rw [ReverseChartAtZero.coe_id, Function.id_comp]
    exact AgreeToOrder.refl j 0 η.1.contMDiffAt_zero)
  mul_one a := Quotient.inductionOn a fun η ↦ Quotient.sound (by
    change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (η.1 ∘ ReverseChartAtZero.id d) η.1
    rw [ReverseChartAtZero.coe_id, Function.comp_id]
    exact AgreeToOrder.refl j 0 η.1.contMDiffAt_zero)
  inv_mul_cancel a := Quotient.inductionOn a fun η ↦ Quotient.sound (by
    change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (originChartMul (originChartInv η) η).1
      (ReverseChartAtZero.id d)
    have hev : (originChartMul (originChartInv η) η).1 =ᶠ[𝓝 0]
        (ReverseChartAtZero.id d : EuclideanSpace ℝ (Fin d) → _) := by
      filter_upwards [η.1.toPartialDiffeomorph.open_source.mem_nhds η.1.zero_mem_source] with x hx
      simp only [originChartMul, originChartInv, ReverseChartAtZero.coe_postcomp,
        Function.comp_apply, ReverseChartAtZero.id_apply]
      exact η.1.toPartialDiffeomorph.toPartialEquiv.left_inv hx
    rw [ReverseChartAtZero.coe_id] at hev ⊢
    exact (AgreeToOrder.refl j 0 contMDiffAt_id).congr_of_eventuallyEq hev.symm
      Filter.EventuallyEq.rfl)

@[simp]
theorem jetGroupMk_one (d j : ℕ) :
    jetGroupMk (j := j) ⟨ReverseChartAtZero.id d, by simp⟩ = 1 := rfl

@[simp]
theorem jetGroupMk_mul {d j : ℕ} (η₁ η₂ : OriginPreservingChart d) :
    jetGroupMk (j := j) η₁ * jetGroupMk (j := j) η₂ =
      jetGroupMk (j := j) (originChartMul η₁ η₂) := rfl

@[simp]
theorem jetGroupMk_inv {d j : ℕ} (η : OriginPreservingChart d) :
    (jetGroupMk (j := j) η)⁻¹ = jetGroupMk (j := j) (originChartInv η) := rfl

end FrameAndJetDefs

/-! ### Polynomial coordinate models for `JetGroup d j` and `HigherFrameBundle d j (𝓡 d) ℝ^d` -/

section CoordModels

/-- Multi-indices `α` with `1 ≤ |α| ≤ j`. -/
abbrev PosMultiIndex (d j : ℕ) : Type := { α : MultiIndexLe d j // 1 ≤ ∑ i, α.1 i }

/-- The model normed vector space `JetGroupModel d j` of `JetGroup d j`. -/
abbrev JetGroupModel (d j : ℕ) : Type := PosMultiIndex d j → EuclideanSpace ℝ (Fin d)

/-- Canonical linear inclusion of positive-degree coefficients into `PolyMap d j ℝ^d`. -/
@[expose]
noncomputable def posCoeffToPolyMap (d j : ℕ) :
    JetGroupModel d j →L[ℝ] PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  let L : JetGroupModel d j →ₗ[ℝ] PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun c ↦ ⟨fun α ↦ if h : 1 ≤ ∑ i, α.1 i then c ⟨α, h⟩ else 0⟩
      map_add' := fun x y ↦ by
        apply PolyMap.ext; funext α; dsimp only; by_cases h : 1 ≤ ∑ i, α.1 i <;> simp [h]
      map_smul' := fun r x ↦ by
        apply PolyMap.ext; funext α; dsimp only; by_cases h : 1 ≤ ∑ i, α.1 i <;> simp [h] }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp]
theorem posCoeffToPolyMap_coeff (d j : ℕ) (c : JetGroupModel d j) (α : MultiIndexLe d j) :
    (posCoeffToPolyMap d j c).coeff α = if h : 1 ≤ ∑ i, α.1 i then c ⟨α, h⟩ else 0 := rfl

/-- Canonical continuous linear projection from `PolyMap d j ℝ^d` to positive-degree
coefficients. -/
@[expose]
noncomputable def polyMapToPosCoeff (d j : ℕ) :
    PolyMap d j (EuclideanSpace ℝ (Fin d)) →L[ℝ] JetGroupModel d j :=
  let L : PolyMap d j (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] JetGroupModel d j :=
    { toFun := fun P α ↦ P.coeff α.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp]
theorem polyMapToPosCoeff_apply (d j : ℕ) (P : PolyMap d j (EuclideanSpace ℝ (Fin d)))
    (α : PosMultiIndex d j) : polyMapToPosCoeff d j P α = P.coeff α.1 := rfl

@[simp]
theorem polyMapToPosCoeff_posCoeffToPolyMap (d j : ℕ) (c : JetGroupModel d j) :
    polyMapToPosCoeff d j (posCoeffToPolyMap d j c) = c := by
  ext ⟨α, hα⟩ i; simp [hα]

theorem posCoeffToPolyMap_eval_zero (d j : ℕ) (c : JetGroupModel d j) :
    (posCoeffToPolyMap d j c).eval 0 = 0 := by
  rw [PolyMap.eval_zero_eq_coeff_zero]; simp

theorem posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero {d j : ℕ}
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))} (hP : P.eval 0 = 0) :
    posCoeffToPolyMap d j (polyMapToPosCoeff d j P) = P := by
  apply PolyMap.ext; funext α
  by_cases hα : 1 ≤ ∑ k, α.1 k
  · simp [hα]
  · have h0 : α = MultiIndexLe.zero d j := Subtype.ext (funext fun i ↦ by
      have hs : ∑ k, α.1 k = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i))
    rw [h0]; simpa [hα] using hP.symm

/-- Open subset of `PolyMap d j ℝ^d` modeling `F^j(ℝ^d)`: all of `PolyMap d 0 ℝ^d` when `j = 0`,
and `{P | det(DP(0)) ≠ 0}` when `1 ≤ j`. -/
@[expose]
def FrameOpenSet (d j : ℕ) : Set (PolyMap d j (EuclideanSpace ℝ (Fin d))) :=
  if j = 0 then Set.univ else { P | IsUnit P.linearPart.toLinearMap.det }

/-- `FrameOpenSet d j` is open in `PolyMap d j (EuclideanSpace ℝ (Fin d))`. -/
theorem isOpen_frameOpenSet (d j : ℕ) : IsOpen (FrameOpenSet d j) := by
  by_cases hj : j = 0
  · simp [FrameOpenSet, hj]
  · simpa [FrameOpenSet, hj] using PolyMap.isOpen_isInvertible_linearPart d j

/-- Open subset of `JetGroupModel d j` modeling the Lie group `JetGroup d j`. -/
@[expose]
noncomputable def JetGroupOpenSet (d j : ℕ) : Set (JetGroupModel d j) :=
  posCoeffToPolyMap d j ⁻¹' FrameOpenSet d j

/-- `JetGroupOpenSet d j` is open in `JetGroupModel d j`. -/
theorem isOpen_jetGroupOpenSet (d j : ℕ) : IsOpen (JetGroupOpenSet d j) :=
  (isOpen_frameOpenSet d j).preimage (posCoeffToPolyMap d j).continuous

private lemma eventually_add_smul_id_mem_frameOpenSet {d j : ℕ} (hj : 1 ≤ j)
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, P + t • PolyMap.id d j hj ∈ FrameOpenSet d j := by
  let E := EuclideanSpace ℝ (Fin d)
  have hj0 : j ≠ 0 := Nat.ne_of_gt hj
  have hlin_id : (PolyMap.id d j hj).linearPart = ContinuousLinearMap.id ℝ E := by
    rw [PolyMap.linearPart_def, PolyMap.eval_id]
    exact fderiv_id
  have hdet : ∀ t : ℝ, ((P + t • PolyMap.id d j hj).linearPart).toLinearMap.det =
      (-P.linearPart.toLinearMap).charpoly.eval t := fun t ↦ by
    have hlin : (P + t • PolyMap.id d j hj).linearPart =
        P.linearPart + t • ContinuousLinearMap.id ℝ E := by
      simp only [PolyMap.linearPart_def]
      rw [show (P + t • PolyMap.id d j hj).eval = P.eval + (t • PolyMap.id d j hj).eval from
          funext fun x ↦ PolyMap.eval_add P _ x,
        fderiv_add (P.contDiff.differentiable (by simp) 0)
          ((t • PolyMap.id d j hj).contDiff.differentiable (by simp) 0),
        show (t • PolyMap.id d j hj).eval = t • (PolyMap.id d j hj).eval from
          funext fun x ↦ PolyMap.eval_smul t _ x,
        fderiv_const_smul ((PolyMap.id d j hj).contDiff.differentiable (by simp) 0),
        ← PolyMap.linearPart_def, ← PolyMap.linearPart_def, hlin_id]
    rw [LinearMap.eval_charpoly]
    congr 1
    exact LinearMap.ext fun x ↦ by simp [hlin, sub_neg_eq_add, add_comm]
  let q : Polynomial ℝ := (-P.linearPart.toLinearMap).charpoly
  have hq : q ≠ 0 := (LinearMap.charpoly_monic (-P.linearPart.toLinearMap)).ne_zero
  have hfin : ({ t : ℝ | q.IsRoot t } \ {0}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hq).sdiff
  have hnhds : ({ t : ℝ | q.IsRoot t } \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht ht0
  have hne : q.eval t ≠ 0 := fun hr ↦ ht ⟨hr, ht0⟩
  simp only [FrameOpenSet, hj0, ↓reduceIte, Set.mem_ofPred_eq, hdet t, isUnit_iff_ne_zero]
  exact hne

/-- `FrameOpenSet d j` is dense in `PolyMap d j (EuclideanSpace ℝ (Fin d))`. -/
theorem dense_frameOpenSet (d j : ℕ) : Dense (FrameOpenSet d j) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro P
  by_cases hj : j = 0
  · simp [FrameOpenSet, hj]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hcont : Continuous fun t : ℝ ↦ P + t • PolyMap.id d j hj1 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ P + t • PolyMap.id d j hj1) (𝓝[≠] 0) (𝓝 P) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend (eventually_add_smul_id_mem_frameOpenSet hj1 P)

/-- `JetGroupOpenSet d j` is dense in `JetGroupModel d j`. -/
theorem dense_jetGroupOpenSet (d j : ℕ) : Dense (JetGroupOpenSet d j) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro c
  by_cases hj : j = 0
  · simp [JetGroupOpenSet, FrameOpenSet, hj]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    let cId := polyMapToPosCoeff d j (PolyMap.id d j hj1)
    have hcont : Continuous fun t : ℝ ↦ c + t • cId :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ c + t • cId) (𝓝[≠] 0) (𝓝 c) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcId : posCoeffToPolyMap d j cId = PolyMap.id d j hj1 :=
      posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero (PolyMap.id_eval_apply d j hj1 0)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, c + t • cId ∈ JetGroupOpenSet d j := by
      filter_upwards [eventually_add_smul_id_mem_frameOpenSet hj1 (posCoeffToPolyMap d j c)]
        with t ht
      change posCoeffToPolyMap d j (c + t • cId) ∈ FrameOpenSet d j
      rwa [map_add, map_smul, hcId]
    exact mem_closure_of_tendsto htend hev

private lemma linearPart_continuousLinearEquiv {d j : ℕ}
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))} (hu : IsUnit P.linearPart.toLinearMap.det) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = P.linearPart := by
  obtain ⟨u, hu_eq⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr hu
  let le : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := u.1, invFun := (u⁻¹).1
      left_inv := fun x ↦ congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _ ↦ f x) u.inv_mul
      right_inv := fun x ↦ congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _ ↦ f x) u.mul_inv
      map_add' := u.1.map_add', map_smul' := u.1.map_smul' }
  refine ⟨le.toContinuousLinearEquiv, ContinuousLinearMap.ext fun x ↦ ?_⟩
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _ ↦ f x) hu_eq

theorem taylorPolyMap_mem_frameOpenSet {d j : ℕ}
    (r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    taylorPolyMap j r 0 ∈ FrameOpenSet d j := by
  by_cases hj : j = 0
  · simp [FrameOpenSet, hj]
  · simp only [FrameOpenSet, hj, ↓reduceIte, Set.mem_ofPred_eq]
    have hld := r.toPartialDiffeomorph.isLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ r.zero_mem_source
    obtain ⟨e, he⟩ := hld.isInvertible_mfderiv (by simp)
    have hcd := reverseChart_euclid_contDiffAt_zero r
    have hag := (taylorPolyMap_agreeToOrder j (hcd.of_le (by simp))).of_le
      (Nat.one_le_iff_ne_zero.mpr hj)
    have hfd : (taylorPolyMap j r 0).linearPart = fderiv ℝ r 0 := by
      rw [PolyMap.linearPart_def]; exact (agreeToOrderEuclid_one_iff _ _ _).mp hag |>.2
    let e' : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv := e.toLinearEquiv
        continuous_toFun := e.continuous_toFun
        continuous_invFun := e.continuous_invFun }
    have hmf : (e' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = fderiv ℝ r 0 := by
      apply ContinuousLinearMap.ext; intro x
      have hx := congrArg (fun T : TangentSpace (𝓡 d) (0 : EuclideanSpace ℝ (Fin d)) →L[ℝ]
          TangentSpace (𝓡 d) (r 0) ↦ (T x : EuclideanSpace ℝ (Fin d))) he
      rw [mfderiv_eq_fderiv] at hx
      exact hx
    rw [hfd.trans hmf.symm]
    exact LinearMap.isUnit_det _ ⟨⟨e'.toLinearMap, e'.symm.toLinearMap,
      LinearMap.ext fun x ↦ e'.apply_symm_apply x,
      LinearMap.ext fun x ↦ e'.symm_apply_apply x⟩, rfl⟩

private lemma exists_reverseChartAtZero_taylorPolyMap_eq {d j : ℕ}
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) (hP : P ∈ FrameOpenSet d j) :
    ∃ r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)), taylorPolyMap j r 0 = P := by
  by_cases hj : j = 0
  · subst hj
    let r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) :=
      ⟨diffeoToPartialDiffeomorph (addConstDiffeomorph (P.eval 0)), mem_univ _⟩
    refine ⟨r, ?_⟩
    have hcoe : (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ x + P.eval 0 := rfl
    apply PolyMap.ext; funext α
    have hα : α = MultiIndexLe.zero d 0 := Subtype.ext (funext fun k ↦
      (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp α.2)) k (Finset.mem_univ k))
    subst hα
    rw [hcoe, taylorPolyMap_zero_coeff]
    simp [PolyMap.eval_zero_eq_coeff_zero]
  · have hu : IsUnit P.linearPart.toLinearMap.det := by simpa [FrameOpenSet, hj] using hP
    obtain ⟨e, he⟩ := linearPart_continuousLinearEquiv hu
    have he' : (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        fderiv ℝ P.eval 0 := by rw [← PolyMap.linearPart_def]; exact he
    obtain ⟨Θ, hΘcoe, hΘ0, _, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
      (hg := P.contDiff.contDiffOn) isOpen_univ (mem_univ 0) (by simp) he'
    have hcd_to : ContDiffOn ℝ ∞ Θ.toPartialEquiv Θ.source := by
      change ContDiffOn ℝ ∞ (⇑Θ) Θ.source; rw [hΘcoe]; exact P.contDiff.contDiffOn
    let r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) :=
      ⟨{ toPartialEquiv := Θ.toPartialEquiv
         open_source := Θ.open_source
         open_target := Θ.open_target
         contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 hcd_to
         contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 hΘsymm }, hΘ0⟩
    refine ⟨r, ?_⟩
    change taylorPolyMap j (⇑Θ) 0 = P
    rw [hΘcoe]; exact taylorPolyMap_polyMap j P 0

/-- A reverse chart on `ℝ^d` realizing a polynomial `P ∈ FrameOpenSet d j` as its `j`-th Taylor
polynomial at `0`. -/
noncomputable def polyToEuclidReverseChart {d j : ℕ}
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) (hP : P ∈ FrameOpenSet d j) :
    ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d)) :=
  (exists_reverseChartAtZero_taylorPolyMap_eq P hP).choose

theorem taylorPolyMap_polyToEuclidReverseChart {d j : ℕ}
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) (hP : P ∈ FrameOpenSet d j) :
    taylorPolyMap j (polyToEuclidReverseChart P hP) 0 = P :=
  (exists_reverseChartAtZero_taylorPolyMap_eq P hP).choose_spec

theorem polyToEuclidReverseChart_apply_zero {d j : ℕ}
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) (hP : P ∈ FrameOpenSet d j) :
    polyToEuclidReverseChart P hP 0 = P.eval 0 := by
  have ht := congrArg (fun Q : PolyMap d j (EuclideanSpace ℝ (Fin d)) ↦ Q.eval 0)
    (taylorPolyMap_polyToEuclidReverseChart P hP)
  have hcd : ContDiffAt ℝ j (polyToEuclidReverseChart P hP) 0 :=
    (reverseChart_euclid_contDiffAt_zero (polyToEuclidReverseChart P hP)).of_le (by simp)
  exact (taylorPolyMap_agreeToOrder j hcd).apply_eq.symm.trans ht

/-- Embedding of `JetGroup d j` into its model normed space `JetGroupModel d j`. -/
@[expose]
noncomputable def jetGroupToModel {d j : ℕ} (h : JetGroup d j) : JetGroupModel d j :=
  Quotient.liftOn h (fun η ↦ polyMapToPosCoeff d j (taylorPolyMap j η.1 0))
    (fun η₁ η₂ hab ↦ by
      have hab' := (agreeToOrder_normedSpace_iff j 0 η₁.1 η₂.1).mp hab
      rw [taylorPolyMap_congr_of_agreeToOrder j (hab'.1.of_le (by simp))
        (hab'.2.1.of_le (by simp)) hab'.2.2])

@[simp]
theorem jetGroupToModel_mk {d j : ℕ} (η : OriginPreservingChart d) :
    jetGroupToModel (jetGroupMk (j := j) η) = polyMapToPosCoeff d j (taylorPolyMap j η.1 0) := rfl

theorem jetGroupToModel_injective (d j : ℕ) :
    Function.Injective (jetGroupToModel (d := d) (j := j)) := fun h₁ h₂ h ↦ by
  induction h₁ using Quotient.inductionOn with | h η₁ =>
  induction h₂ using Quotient.inductionOn with | h η₂ =>
  apply Quotient.sound
  have hcd₁ := reverseChart_euclid_contDiffAt_zero η₁.1
  have hcd₂ := reverseChart_euclid_contDiffAt_zero η₂.1
  have ht₁ : (taylorPolyMap j η₁.1 0).eval 0 = 0 := by
    rw [(taylorPolyMap_agreeToOrder j (hcd₁.of_le (by simp))).apply_eq, η₁.2]
  have ht₂ : (taylorPolyMap j η₂.1 0).eval 0 = 0 := by
    rw [(taylorPolyMap_agreeToOrder j (hcd₂.of_le (by simp))).apply_eq, η₂.2]
  have ht : taylorPolyMap j η₁.1 0 = taylorPolyMap j η₂.1 0 := by
    have h'' := congrArg (posCoeffToPolyMap d j) h
    change posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₁)) =
      posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₂)) at h''
    rwa [jetGroupToModel_mk, jetGroupToModel_mk,
      posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero ht₁,
      posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero ht₂] at h''
  exact (agreeToOrder_normedSpace_iff j 0 η₁.1 η₂.1).mpr ⟨hcd₁, hcd₂,
    (taylorPolyMap_agreeToOrder j (hcd₁.of_le (by simp))).symm.trans
      (ht ▸ taylorPolyMap_agreeToOrder j (hcd₂.of_le (by simp)))⟩

theorem range_jetGroupToModel (d j : ℕ) :
    Set.range (jetGroupToModel (d := d) (j := j)) = JetGroupOpenSet d j := by
  ext c; constructor
  · rintro ⟨h, rfl⟩
    induction h using Quotient.inductionOn with | h η =>
    have hcd := reverseChart_euclid_contDiffAt_zero η.1
    have ht0 : (taylorPolyMap j η.1 0).eval 0 = 0 := by
      rw [(taylorPolyMap_agreeToOrder j (hcd.of_le (by simp))).apply_eq, η.2]
    change (posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η))) ∈ FrameOpenSet d j
    rw [jetGroupToModel_mk, posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero ht0]
    exact taylorPolyMap_mem_frameOpenSet η.1
  · intro hc
    let P := posCoeffToPolyMap d j c
    let η : OriginPreservingChart d :=
      ⟨polyToEuclidReverseChart P hc,
       by rw [polyToEuclidReverseChart_apply_zero P hc, posCoeffToPolyMap_eval_zero]⟩
    refine ⟨jetGroupMk η, ?_⟩
    rw [jetGroupToModel_mk, taylorPolyMap_polyToEuclidReverseChart P hc,
      polyMapToPosCoeff_posCoeffToPolyMap]

theorem jetGroupToModel_mul {d j : ℕ} (h₁ h₂ : JetGroup d j) :
    jetGroupToModel (h₁ * h₂) = polyMapToPosCoeff d j
      (PolyMap.polyComp (posCoeffToPolyMap d j (jetGroupToModel h₁))
        (posCoeffToPolyMap d j (jetGroupToModel h₂))) := by
  induction h₁ using Quotient.inductionOn with | h η₁ =>
  induction h₂ using Quotient.inductionOn with | h η₂ =>
  have hcd₁ : ContDiffAt ℝ j η₁.1 0 := (reverseChart_euclid_contDiffAt_zero η₁.1).of_le (by simp)
  have hcd₂ : ContDiffAt ℝ j η₂.1 0 := (reverseChart_euclid_contDiffAt_zero η₂.1).of_le (by simp)
  have ht₁ : posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₁)) =
      taylorPolyMap j η₁.1 0 := posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero <| by
    rw [(taylorPolyMap_agreeToOrder j hcd₁).apply_eq, η₁.2]
  have ht₂ : posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₂)) =
      taylorPolyMap j η₂.1 0 := posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero <| by
    rw [(taylorPolyMap_agreeToOrder j hcd₂).apply_eq, η₂.2]
  change jetGroupToModel (jetGroupMk (j := j) η₁ * jetGroupMk (j := j) η₂) =
    polyMapToPosCoeff d j
      (PolyMap.polyComp (posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₁)))
        (posCoeffToPolyMap d j (jetGroupToModel (jetGroupMk (j := j) η₂))))
  rw [ht₁, ht₂, jetGroupMk_mul, jetGroupToModel_mk]
  congr 1
  have hη₂0 : (η₂.1 0 : EuclideanSpace ℝ (Fin d)) = 0 := η₂.2
  have hcd₁_at : ContDiffAt ℝ j η₁.1 (η₂.1 0) := by rw [hη₂0]; exact hcd₁
  have hag₁_at : AgreeToOrderEuclid j (η₂.1 0) (taylorPolyMap j η₁.1 0).eval η₁.1 := by
    rw [hη₂0]; exact taylorPolyMap_agreeToOrder j hcd₁
  have h1 := AgreeToOrderEuclid.comp_right hcd₂
    ((taylorPolyMap j η₁.1 0).contDiff.contDiffAt.of_le (by simp)) hcd₁_at hag₁_at
  have h2 := AgreeToOrderEuclid.comp_left
    ((taylorPolyMap j η₂.1 0).contDiff.contDiffAt.of_le (by simp)) hcd₂
    ((taylorPolyMap j η₁.1 0).contDiff.contDiffAt.of_le (by simp))
    (taylorPolyMap_agreeToOrder j hcd₂)
  exact taylorPolyMap_congr_of_agreeToOrder j (hcd₁_at.comp 0 hcd₂)
    (((taylorPolyMap j η₁.1 0).contDiff.comp (taylorPolyMap j η₂.1 0).contDiff).contDiffAt.of_le
      (by simp)) (h2.trans h1).symm

/-- Canonical embedding of `F^j(ℝ^d)` onto the open set `FrameOpenSet d j ⊆ PolyMap d j ℝ^d`. -/
@[expose]
noncomputable def euclidFrameToPoly {d j : ℕ}
    (q : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  Quotient.liftOn q (fun r ↦ taylorPolyMap j r 0) fun r₁ r₂ h ↦ by
    have h' := (agreeToOrder_normedSpace_iff j 0 r₁ r₂).mp h
    exact taylorPolyMap_congr_of_agreeToOrder j (h'.1.of_le (by simp))
      (h'.2.1.of_le (by simp)) h'.2.2

@[simp]
theorem euclidFrameToPoly_jetFrameMk {d j : ℕ}
    (r : ReverseChartAtZero d (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    euclidFrameToPoly (jetFrameMk (j := j) r) = taylorPolyMap j r 0 := rfl

theorem euclidFrameToPoly_injective (d j : ℕ) :
    Function.Injective (euclidFrameToPoly (d := d) (j := j)) := fun q₁ q₂ h ↦ by
  induction q₁ using Quotient.inductionOn with | h r₁ =>
  induction q₂ using Quotient.inductionOn with | h r₂ =>
  apply Quotient.sound
  have hcd₁ := reverseChart_euclid_contDiffAt_zero r₁
  have hcd₂ := reverseChart_euclid_contDiffAt_zero r₂
  have ht : taylorPolyMap j r₁ 0 = taylorPolyMap j r₂ 0 := h
  exact (agreeToOrder_normedSpace_iff j 0 r₁ r₂).mpr ⟨hcd₁, hcd₂,
    (taylorPolyMap_agreeToOrder j (hcd₁.of_le (by simp))).symm.trans
      (ht ▸ taylorPolyMap_agreeToOrder j (hcd₂.of_le (by simp)))⟩

theorem range_euclidFrameToPoly (d j : ℕ) :
    Set.range (euclidFrameToPoly (d := d) (j := j)) = FrameOpenSet d j := by
  ext P; constructor
  · rintro ⟨q, rfl⟩; induction q using Quotient.inductionOn with | h r =>
    exact taylorPolyMap_mem_frameOpenSet r
  · intro hP
    exact ⟨jetFrameMk (polyToEuclidReverseChart P hP), taylorPolyMap_polyToEuclidReverseChart P hP⟩

theorem higherFrameProj_euclid {d j : ℕ}
    (q : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    higherFrameProj q = (euclidFrameToPoly q).eval 0 := by
  induction q using Quotient.inductionOn with | h r =>
  exact (taylorPolyMap_agreeToOrder j
    ((reverseChart_euclid_contDiffAt_zero r).of_le (by simp))).apply_eq.symm

end CoordModels

/-! ### Lie group structure on `JetGroup d j` -/

section JetGroupLie

/-- Induced topology on `JetGroup d j` from the open subset `JetGroupOpenSet d j`. -/
noncomputable instance instTopologicalSpaceJetGroup (d j : ℕ) :
    TopologicalSpace (JetGroup d j) :=
  TopologicalSpace.induced (jetGroupToModel (d := d) (j := j)) inferInstance

theorem isOpenEmbedding_jetGroupToModel (d j : ℕ) :
    Topology.IsOpenEmbedding (jetGroupToModel (d := d) (j := j)) where
  toIsInducing := ⟨rfl⟩
  injective := jetGroupToModel_injective d j
  isOpen_range := by rw [range_jetGroupToModel]; exact isOpen_jetGroupOpenSet d j

/-- `JetGroup d j` is Hausdorff. -/
instance instT2SpaceJetGroup (d j : ℕ) : T2Space (JetGroup d j) :=
  (isOpenEmbedding_jetGroupToModel d j).t2Space

/-- `JetGroup d j` is second-countable. -/
instance instSecondCountableTopologyJetGroup (d j : ℕ) :
    SecondCountableTopology (JetGroup d j) :=
  (isOpenEmbedding_jetGroupToModel d j).secondCountableTopology

/-- Charted space structure on `JetGroup d j` modeled on `JetGroupModel d j`. -/
noncomputable instance instChartedSpaceJetGroup (d j : ℕ) :
    ChartedSpace (JetGroupModel d j) (JetGroup d j) :=
  (isOpenEmbedding_jetGroupToModel d j).singletonChartedSpace

/-- Smooth manifold structure on `JetGroup d j`. -/
instance instIsManifoldJetGroup (d j : ℕ) :
    IsManifold 𝓘(ℝ, JetGroupModel d j) ∞ (JetGroup d j) :=
  (isOpenEmbedding_jetGroupToModel d j).isManifold_singleton

theorem contMDiff_jetGroupToModel (d j : ℕ) :
    ContMDiff 𝓘(ℝ, JetGroupModel d j) 𝓘(ℝ, JetGroupModel d j) ∞
      (jetGroupToModel (d := d) (j := j)) :=
  contMDiff_isOpenEmbedding (isOpenEmbedding_jetGroupToModel d j)

private noncomputable def jetModelMul (d j : ℕ) (p : JetGroupModel d j × JetGroupModel d j) :
    JetGroupModel d j :=
  polyMapToPosCoeff d j
    (PolyMap.polyComp (posCoeffToPolyMap d j p.1) (posCoeffToPolyMap d j p.2))

private lemma contDiff_jetModelMul (d j : ℕ) : ContDiff ℝ ∞ (jetModelMul d j) := by
  let E := EuclideanSpace ℝ (Fin d)
  let V := PolyMap d j E
  let W := JetGroupModel d j
  let ι : W × W → V × V := Prod.map (posCoeffToPolyMap d j) (posCoeffToPolyMap d j)
  have hι : ContDiff ℝ ∞ ι :=
    ((posCoeffToPolyMap d j : W →L[ℝ] V).contDiff).prodMap
      ((posCoeffToPolyMap d j : W →L[ℝ] V).contDiff)
  have hcomp : ContDiff ℝ ∞ (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘ ι) :=
    (PolyMap.contDiff_polyComp d j).comp hι
  exact (polyMapToPosCoeff d j : V →L[ℝ] W).contDiff.comp hcomp

private noncomputable def skewTriangularCLE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L₁ : V →L[ℝ] V) (L : V ≃L[ℝ] V) : (V × V) ≃L[ℝ] (V × V) where
  toFun p := (p.1, L₁ p.1 + L p.2)
  invFun q := (q.1, L.symm (q.2 - L₁ q.1))
  left_inv p := Prod.ext rfl (by simp)
  right_inv q := Prod.ext rfl (by simp)
  map_add' p q := Prod.ext rfl (by simp [add_add_add_comm])
  map_smul' c p := Prod.ext rfl (by simp [smul_add])
  continuous_toFun := continuous_fst.prodMk
    ((L₁.continuous.comp continuous_fst).add (L.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (L.symm.continuous.comp (continuous_snd.sub (L₁.continuous.comp continuous_fst)))

private lemma contMDiffAt_jetGroupToModel_inv (d j : ℕ) (h₀ : JetGroup d j) :
    ContMDiffAt 𝓘(ℝ, JetGroupModel d j) 𝓘(ℝ, JetGroupModel d j) ∞
      (fun h : JetGroup d j ↦ jetGroupToModel h⁻¹) h₀ := by
  let V := JetGroupModel d j
  let x₀ := jetGroupToModel h₀
  let y₀ := jetGroupToModel h₀⁻¹
  let e₁ := jetGroupToModel (1 : JetGroup d j)
  let L_fwd : V → V := fun y ↦ jetModelMul d j (x₀, y)
  let L_bwd : V → V := fun y ↦ jetModelMul d j (y₀, y)
  have hμ_mem : ∀ h₁ h₂ : JetGroup d j,
      jetModelMul d j (jetGroupToModel h₁, jetGroupToModel h₂) = jetGroupToModel (h₁ * h₂) :=
    fun h₁ h₂ ↦ (jetGroupToModel_mul h₁ h₂).symm
  have hleft : L_bwd ∘ L_fwd =ᶠ[𝓝 y₀] id := by
    filter_upwards [(isOpen_jetGroupOpenSet d j).mem_nhds
      ((range_jetGroupToModel d j) ▸ ⟨h₀⁻¹, rfl⟩)] with y hy
    obtain ⟨k, rfl⟩ := (range_jetGroupToModel d j).symm.subset hy
    simp [L_bwd, L_fwd, x₀, y₀, hμ_mem, ← mul_assoc]
  have hright : L_fwd ∘ L_bwd =ᶠ[𝓝 e₁] id := by
    filter_upwards [(isOpen_jetGroupOpenSet d j).mem_nhds
      ((range_jetGroupToModel d j) ▸ ⟨1, rfl⟩)] with y hy
    obtain ⟨k, rfl⟩ := (range_jetGroupToModel d j).symm.subset hy
    simp [L_bwd, L_fwd, x₀, y₀, hμ_mem, ← mul_assoc]
  have hLfwd_diff : DifferentiableAt ℝ L_fwd y₀ := ((contDiff_jetModelMul d j).comp
    ((contDiff_const (c := x₀)).prodMk contDiff_id)).differentiable (by simp) y₀
  have hLbwd_diff : DifferentiableAt ℝ L_bwd e₁ := ((contDiff_jetModelMul d j).comp
    ((contDiff_const (c := y₀)).prodMk contDiff_id)).differentiable (by simp) e₁
  have hLfwd_y₀ : L_fwd y₀ = e₁ := by simp [L_fwd, x₀, y₀, e₁, hμ_mem]
  have hLbwd_e₁ : L_bwd e₁ = y₀ := by simp [L_bwd, y₀, e₁, hμ_mem]
  have hcomp_L : (fderiv ℝ L_bwd e₁).comp (fderiv ℝ L_fwd y₀) = ContinuousLinearMap.id ℝ V := by
    rw [← hLfwd_y₀, ← fderiv_comp y₀ (hLfwd_y₀.symm ▸ hLbwd_diff) hLfwd_diff,
      hleft.fderiv_eq, fderiv_id]
  have hcomp_R : (fderiv ℝ L_fwd y₀).comp (fderiv ℝ L_bwd e₁) = ContinuousLinearMap.id ℝ V := by
    rw [← hLbwd_e₁, ← fderiv_comp e₁ (hLbwd_e₁.symm ▸ hLfwd_diff) hLbwd_diff,
      hright.fderiv_eq, fderiv_id]
  let L_cle : V ≃L[ℝ] V :=
    { toLinearEquiv :=
        { toFun := fderiv ℝ L_fwd y₀
          invFun := fderiv ℝ L_bwd e₁
          left_inv := fun v ↦ congrArg (fun T : V →L[ℝ] V ↦ T v) hcomp_L
          right_inv := fun v ↦ congrArg (fun T : V →L[ℝ] V ↦ T v) hcomp_R
          map_add' := (fderiv ℝ L_fwd y₀).map_add
          map_smul' := (fderiv ℝ L_fwd y₀).map_smul }
      continuous_toFun := (fderiv ℝ L_fwd y₀).continuous
      continuous_invFun := (fderiv ℝ L_bwd e₁).continuous }
  let L₁ : V →L[ℝ] V := fderiv ℝ (fun x ↦ jetModelMul d j (x, y₀)) x₀
  let F : V × V → V × V := fun p ↦ (p.1, jetModelMul d j p)
  have hμ_diff := (contDiff_jetModelMul d j).differentiable (by simp) (x₀, y₀)
  have hF_has : HasFDerivAt F (skewTriangularCLE L₁ L_cle : (V × V) →L[ℝ] (V × V)) (x₀, y₀) := by
    have hsum : fderiv ℝ (jetModelMul d j) (x₀, y₀) = (ContinuousLinearMap.snd ℝ V V).comp
        (skewTriangularCLE L₁ L_cle : (V × V) →L[ℝ] (V × V)) := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      have h1 : L₁ u = fderiv ℝ (jetModelMul d j) (x₀, y₀) (u, 0) := by
        have hg1 : HasFDerivAt (fun x : V ↦ (x, y₀))
            ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V)) x₀ :=
          (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
        have hc := HasFDerivAt.comp x₀ hμ_diff.hasFDerivAt hg1
        exact congrArg (fun T : V →L[ℝ] V ↦ T u) hc.fderiv
      have h2 : L_cle v = fderiv ℝ (jetModelMul d j) (x₀, y₀) (0, v) := by
        have hg2 : HasFDerivAt (fun y : V ↦ (x₀, y))
            ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)) y₀ :=
          (hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)
        have hc := HasFDerivAt.comp y₀ hμ_diff.hasFDerivAt hg2
        exact congrArg (fun T : V →L[ℝ] V ↦ T v) hc.fderiv
      have hsplit : ((u, v) : V × V) = (u, 0) + (0, v) := by simp
      have hadd := congrArg (fderiv ℝ (jetModelMul d j) (x₀, y₀)) hsplit
      rw [(fderiv ℝ (jetModelMul d j) (x₀, y₀)).map_add, ← h1, ← h2] at hadd
      exact hadd
    exact (hasFDerivAt_fst (p := (x₀, y₀))).prodMk (hsum ▸ hμ_diff.hasFDerivAt)
  obtain ⟨Θ, hΘcoe, hΘmem, _, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (contDiff_fst.prodMk (contDiff_jetModelMul d j)).contDiffOn isOpen_univ
    (mem_univ (x₀, y₀)) (by simp) hF_has.fderiv.symm
  have hFe₁ : Θ (x₀, y₀) = (x₀, e₁) := by rw [hΘcoe]; simp [hμ_mem, x₀, y₀, e₁]
  have hmem_tgt : (x₀, e₁) ∈ Θ.target := hFe₁ ▸ Θ.map_source hΘmem
  have hg_cd : ContDiffAt ℝ ∞ (fun x ↦ (Θ.symm (x, e₁)).2) x₀ :=
    contDiffAt_snd.comp x₀ ((hΘsymm.contDiffAt (Θ.open_target.mem_nhds hmem_tgt)).comp x₀
      (contDiffAt_id.prodMk contDiffAt_const))
  have hg_ev : (fun h : JetGroup d j ↦ jetGroupToModel h⁻¹) =ᶠ[𝓝 h₀]
      (fun x ↦ (Θ.symm (x, e₁)).2) ∘ jetGroupToModel := by
    have hpair_cont : ContinuousAt (fun x : V ↦ (x, e₁)) x₀ :=
      continuousAt_id.prodMk (continuousAt_const (y := e₁))
    have hΘsymm_at : ContinuousAt Θ.symm (x₀, e₁) :=
      Θ.continuousOn_symm.continuousAt (Θ.open_target.mem_nhds hmem_tgt)
    have hcontΘ : ContinuousAt (Θ.symm ∘ fun x : V ↦ (x, e₁)) x₀ :=
      hΘsymm_at.comp_of_eq hpair_cont rfl
    have hsymm_eq : Θ.symm (x₀, e₁) = (x₀, y₀) := by rw [← hFe₁, Θ.left_inv hΘmem]
    have hopen_prod : IsOpen (Θ.source ∩ Prod.snd ⁻¹' JetGroupOpenSet d j) :=
      Θ.open_source.inter ((isOpen_jetGroupOpenSet d j).preimage continuous_snd)
    have hmem_prod : Θ.symm ((fun x : V ↦ (x, e₁)) x₀) ∈
        Θ.source ∩ Prod.snd ⁻¹' JetGroupOpenSet d j := by
      change Θ.symm (x₀, e₁) ∈ _; rw [hsymm_eq]
      exact ⟨hΘmem, (range_jetGroupToModel d j) ▸ ⟨h₀⁻¹, rfl⟩⟩
    have h1 := hcontΘ.preimage_mem_nhds (hopen_prod.mem_nhds hmem_prod)
    have h2 := hpair_cont.preimage_mem_nhds (Θ.open_target.mem_nhds hmem_tgt)
    filter_upwards [(contMDiff_jetGroupToModel d j h₀).continuousAt.preimage_mem_nhds
      (Filter.inter_mem h1 h2)] with h ⟨⟨_, hy_Ω⟩, hxt⟩
    have hright' : F (Θ.symm (jetGroupToModel h, e₁)) = (jetGroupToModel h, e₁) := by
      have hr := Θ.right_inv hxt
      rwa [hΘcoe] at hr
    have hfst : (Θ.symm (jetGroupToModel h, e₁)).1 = jetGroupToModel h := congrArg Prod.fst hright'
    have hsnd : jetModelMul d j (Θ.symm (jetGroupToModel h, e₁)) = e₁ := congrArg Prod.snd hright'
    obtain ⟨k, hk⟩ := (range_jetGroupToModel d j).symm.subset hy_Ω
    have hk' : jetGroupToModel k = (Θ.symm (jetGroupToModel h, e₁)).2 := hk
    have hpair_eq : Θ.symm (jetGroupToModel h, e₁) = (jetGroupToModel h, jetGroupToModel k) :=
      Prod.ext hfst hk'.symm
    have hμ_eq : jetGroupToModel (h * k) = e₁ := by rw [← hμ_mem, ← hpair_eq]; exact hsnd
    have hk_inv : k = h⁻¹ := eq_inv_of_mul_eq_one_right (jetGroupToModel_injective d j hμ_eq)
    exact hk_inv ▸ hk'
  exact (hg_cd.comp_contMDiffAt (contMDiff_jetGroupToModel d j h₀)).congr_of_eventuallyEq hg_ev

/-- `JetGroup d j` is a finite-dimensional real `C^∞` Lie group. -/
instance instLieGroupJetGroup (d j : ℕ) :
    LieGroup 𝓘(ℝ, JetGroupModel d j) ∞ (JetGroup d j) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_jetGroupToModel d j)
    have hcomp : jetGroupToModel ∘ (fun p : JetGroup d j × JetGroup d j ↦ p.1 * p.2) =
        jetModelMul d j ∘ (fun p : JetGroup d j × JetGroup d j ↦
          (jetGroupToModel p.1, jetGroupToModel p.2)) :=
      funext fun p ↦ jetGroupToModel_mul p.1 p.2
    rw [hcomp]
    exact (contDiff_jetModelMul d j).contMDiff.comp
      ((contMDiff_jetGroupToModel d j |>.comp contMDiff_fst).prodMk_space
        (contMDiff_jetGroupToModel d j |>.comp contMDiff_snd))
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_jetGroupToModel d j)
    exact fun h₀ ↦ contMDiffAt_jetGroupToModel_inv d j h₀

/-- Canonical open submanifold of `JetGroupModel d j` diffeomorphic to `JetGroup d j`. -/
@[expose]
noncomputable def JetGroupOpens (d j : ℕ) : TopologicalSpace.Opens (JetGroupModel d j) :=
  ⟨JetGroupOpenSet d j, isOpen_jetGroupOpenSet d j⟩

/-- Canonical `C^∞` diffeomorphism identifying `JetGroup d j` with `JetGroupOpens d j`. -/
@[expose]
noncomputable def jetGroupDiffeomorph (d j : ℕ) :
    JetGroup d j ≃ₘ^∞⟮𝓘(ℝ, JetGroupModel d j), 𝓘(ℝ, JetGroupModel d j)⟯ JetGroupOpens d j where
  toFun h := ⟨jetGroupToModel h, by
    change jetGroupToModel h ∈ JetGroupOpenSet d j
    rw [← range_jetGroupToModel]; exact Set.mem_range_self h⟩
  invFun c :=
    ((isOpenEmbedding_jetGroupToModel d j).toOpenPartialHomeomorph jetGroupToModel).symm c.1
  left_inv h := by
    apply jetGroupToModel_injective d j
    exact (isOpenEmbedding_jetGroupToModel d j).toOpenPartialHomeomorph_right_inv _
      (Set.mem_range_self h)
  right_inv c := Subtype.ext <|
    (isOpenEmbedding_jetGroupToModel d j).toOpenPartialHomeomorph_right_inv _
      ((range_jetGroupToModel d j).symm.subset c.2)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (JetGroupOpens d j) _).mp (contMDiff_jetGroupToModel d j)
  contMDiff_invFun c₀ := by
    let emb := isOpenEmbedding_jetGroupToModel d j
    have hmem : c₀.1 ∈ Set.range (jetGroupToModel (d := d) (j := j)) :=
      (range_jetGroupToModel d j).symm.subset c₀.2
    exact ((contMDiffOn_isOpenEmbedding_symm emb c₀.1 hmem).contMDiffAt
      (emb.isOpen_range.mem_nhds hmem)).comp c₀ contMDiff_subtype_val.contMDiffAt

@[simp]
theorem coe_jetGroupDiffeomorph (d j : ℕ) (h : JetGroup d j) :
    (jetGroupDiffeomorph d j h : JetGroupModel d j) = jetGroupToModel h := rfl

end JetGroupLie

/-! ### Formalization note counterexample (`main.tex` lines 484, 529 at `j = 0`) -/

/-- Counterexample to the `j = 0` case of `main.tex`
(`arXiv:1608.06595`, May 24, 2017 revision, lines 484–489 and 529–531): when `d ≥ 1` and
`j = 0`, every `P : PolyMap d 0 (EuclideanSpace ℝ (Fin d))` is constant, so `P.linearPart = 0`,
`{P | IsUnit P.linearPart.toLinearMap.det} = ∅` (hence not dense), while both
`HigherFrameBundle d 0 (𝓡 d) (EuclideanSpace ℝ (Fin d))` and `JetGroup d 0` are nonempty
(witnessed at `d = 1` here and for every `1 ≤ d`). -/
theorem erratum_zero_order_poly_det_empty {d : ℕ} (hd : 1 ≤ d) :
    { P : PolyMap d 0 (EuclideanSpace ℝ (Fin d)) |
        IsUnit P.linearPart.toLinearMap.det } = ∅ ∧
      ¬ Dense { P : PolyMap d 0 (EuclideanSpace ℝ (Fin d)) |
        IsUnit P.linearPart.toLinearMap.det } ∧
      Nonempty (HigherFrameBundle d 0 (𝓡 d) (EuclideanSpace ℝ (Fin d))) ∧
      Nonempty (JetGroup d 0) := by
  have hlin0 : ∀ P : PolyMap d 0 (EuclideanSpace ℝ (Fin d)), P.linearPart = 0 := by
    intro P
    have hev : P.eval = fun _ ↦ P.coeff (MultiIndexLe.zero d 0) := by
      funext x
      rw [PolyMap.eval_def, Finset.sum_eq_single_of_mem (MultiIndexLe.zero d 0) (Finset.mem_univ _)]
      · simp
      · intro α _ hne
        exfalso
        apply hne
        ext i
        have hsum : ∑ k : Fin d, α.1 k = 0 := Nat.le_zero.mp α.2
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    rw [PolyMap.linearPart_def, hev, fderiv_const_apply]
  have hempty : { P : PolyMap d 0 (EuclideanSpace ℝ (Fin d)) |
      IsUnit P.linearPart.toLinearMap.det } = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [hlin0 P]
    have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hdet0 : ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det = 0 :=
      LinearMap.det_zero' (PiLp.basisFun 2 ℝ (Fin d))
    rw [hdet0]
    exact not_isUnit_zero
  refine ⟨hempty, ?_, ⟨jetFrameMk (ReverseChartAtZero.id d)⟩, ⟨1⟩⟩
  rw [hempty]
  intro hdense
  have hmem := hdense.closure_eq ▸ Set.mem_univ (0 : PolyMap d 0 (EuclideanSpace ℝ (Fin d)))
  rw [closure_empty] at hmem
  exact hmem

end Papers.arxiv_1608_06595
