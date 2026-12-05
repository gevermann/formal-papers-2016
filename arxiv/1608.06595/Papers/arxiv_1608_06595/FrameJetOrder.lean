module

public import Papers.arxiv_1608_06595.FrameProlongation

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Jet-Order Reduction on Frame Bundles

This module formalizes Section 8 (lines 970–1114) of Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

- `Papers.arxiv_1608_06595.higherFrameZeroDiffeomorph`: canonical identification of $F^0 M$ with
  $M$.
- `Papers.arxiv_1608_06595.agreeToOrderPartial_iff_higherFrameMap` and
  `Papers.arxiv_1608_06595.agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph`
  (Lemma 8.1): $f \sim \phi \, [[i + j, \pi_M^j(q)]] \iff
  F^j f \sim F^j \phi \, [[i, q]]$.
- `Papers.arxiv_1608_06595.agreeToOrderPartial_of_higherFrameMap_eq` and
  `Papers.arxiv_1608_06595.agreeToOrder_of_higherFrameDiffeomorph_eq`
  (Lemma 8.2): $(F^j f)(q) = (F^j \phi)(q) \implies
  f \sim \phi \, [[j, \pi_M^j(q)]]$.

## Main declarations

- `Papers.arxiv_1608_06595.higherFrameZeroDiffeomorph`
- `Papers.arxiv_1608_06595.agreeToOrderPartial_of_higherFrameMap_eq`
- `Papers.arxiv_1608_06595.agreeToOrder_of_higherFrameDiffeomorph_eq`
- `Papers.arxiv_1608_06595.agreeToOrderPartial_iff_higherFrameMap`
- `Papers.arxiv_1608_06595.agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph`

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 8 (lines 970–1114):
    - Lemma 8.1:
      `Papers.arxiv_1608_06595.agreeToOrderPartial_iff_higherFrameMap`,
      `Papers.arxiv_1608_06595.agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph`.
    - Lemma 8.2:
      `Papers.arxiv_1608_06595.agreeToOrderPartial_of_higherFrameMap_eq`,
      `Papers.arxiv_1608_06595.agreeToOrder_of_higherFrameDiffeomorph_eq`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function MulOpposite Set Topology
open scoped ContDiff Manifold

/-! ### Section 8: Jet-order reduction lemmas -/

section Section8

variable {d j i : ℕ}
  {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N]

omit [IN.Boundaryless] in
/-- **Section 8 (Lemma 8.2):** If two partial diffeomorphisms
`f, φ` satisfy `q ∈ (F^j f).source ∩ (F^j φ).source` and `(F^j f) q = (F^j φ) q`, then `f` and
`φ` agree to order `j` at `p = π_M^j q`. -/
theorem agreeToOrderPartial_of_higherFrameMap_eq
    {f φ : PartialDiffeomorph IM IN M N ∞} {q : HigherFrameBundle d j IM M}
    (hqf : higherFrameProj q ∈ f.source) (hqφ : higherFrameProj q ∈ φ.source)
    (heq : higherFrameMap (d := d) (j := j) f q hqf = higherFrameMap (d := d) (j := j) φ q hqφ) :
    AgreeToOrderPartial IM IN j (higherFrameProj q) f φ := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameMap_jetFrameMk f r hqf, higherFrameMap_jetFrameMk φ r hqφ,
    jetFrameMk_eq_iff] at heq
  have heq' : AgreeToOrder (𝓡 d) IN j (r.toPartialDiffeomorph.symm (r 0)) (f ∘ r) (φ ∘ r) := by
    change AgreeToOrder (𝓡 d) IN j (r.toPartialDiffeomorph.toPartialEquiv.symm (r 0))
      (f ∘ r) (φ ∘ r)
    rw [r.toPartialDiffeomorph.toPartialEquiv.left_inv r.zero_mem_source]; exact heq
  have hcomp := heq'.comp_right (r.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt
    (r.toPartialDiffeomorph.open_target.mem_nhds
      (r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source)))
  have hev : ∀ ψ : M → N, ((ψ ∘ r) ∘ r.toPartialDiffeomorph.symm) =ᶠ[𝓝 (r 0)] ψ := fun ψ ↦ by
    filter_upwards [r.toPartialDiffeomorph.open_target.mem_nhds
      (r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source)] with y hy
    exact congrArg ψ (r.toPartialDiffeomorph.toPartialEquiv.right_inv hy)
  rw [agreeToOrderPartial_def]; exact ⟨hqf, hqφ, hcomp.congr_of_eventuallyEq (hev f) (hev φ)⟩

/-- Global diffeomorphism version of Lemma 8.2. -/
theorem agreeToOrder_of_higherFrameDiffeomorph_eq
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    {Φ Ψ : M ≃ₘ^∞⟮IM, IN⟯ N} {q : HigherFrameBundle d j IM M}
    (heq : higherFrameDiffeomorph (d := d) (j := j) Φ q =
      higherFrameDiffeomorph (d := d) (j := j) Ψ q) :
    AgreeToOrder IM IN j (higherFrameProj q) Φ Ψ := by
  have heq' : higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph Φ) q (mem_univ _) =
      higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph Ψ) q (mem_univ _) := by
    change higherFrameDiffeoMap Φ q = higherFrameDiffeoMap Ψ q at heq
    rwa [higherFrameDiffeoMap_eq_higherFrameMap, higherFrameDiffeoMap_eq_higherFrameMap] at heq
  exact ((agreeToOrderPartial_def IM IN j _ _ _).mp
    (agreeToOrderPartial_of_higherFrameMap_eq (mem_univ _) (mem_univ _) heq')).2.2

/-- When `j = 0`, `higherFrameProj : F^0 M → M` is a `C^∞` diffeomorphism (assuming `dim M = d`). -/
noncomputable def higherFrameZeroDiffeomorph
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] (hdim : Module.finrank ℝ EM = d) :
    HigherFrameBundle d 0 IM M ≃ₘ^∞⟮𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ (Fin d))), IM⟯ M where
  toFun := higherFrameProj
  invFun p := jetFrameMk (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p).choose
  left_inv q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    exact Quotient.sound ((agreeToOrder_zero_iff
      (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim (r 0)).choose.contMDiffAt_zero
      r.contMDiffAt_zero).mpr
      (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim (r 0)).choose_spec)
  right_inv p := (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p).choose_spec
  contMDiff_toFun := contMDiff_higherFrameProj
  contMDiff_invFun p₀ := by
    let r₀ := (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p₀).choose
    let μ := r₀.toPartialDiffeomorph.symm
    have hp₀ : p₀ ∈ μ.source := by
      rw [← (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p₀).choose_spec]
      exact r₀.toPartialDiffeomorph.toPartialEquiv.map_source r₀.zero_mem_source
    let c := frameOpenPartialHomeomorph (j := 0) μ ⟨p₀, hp₀⟩
    have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ
    (Fin d))) ∞
        (HigherFrameBundle d 0 IM M) :=
      IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ ⟨p₀,
      hp₀⟩)
    let ψ : M → PolyMap d 0 (EuclideanSpace ℝ (Fin d)) := fun p ↦ PolyMap.constCLM d 0 (μ p)
    have hψ_at : ContMDiffAt IM 𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ (Fin d))) ∞ ψ p₀ :=
      (PolyMap.constCLM d 0).contDiff.contMDiff.contMDiffAt.comp p₀
        (μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds hp₀))
    have hψ0 : ψ p₀ ∈ c.target := by
      rw [frameOpenPartialHomeomorph_target μ ⟨p₀, hp₀⟩]
      exact ⟨Set.mem_univ _, by
        change (PolyMap.constCLM d 0 (μ p₀)).eval 0 ∈ μ.target
        rw [PolyMap.eval_constCLM]; exact μ.toPartialEquiv.map_source hp₀⟩
    refine ((contMDiffAt_symm_of_mem_maximalAtlas hc_mem hψ0).comp p₀ hψ_at).congr_of_eventuallyEq
      ?_
    filter_upwards [μ.open_source.mem_nhds hp₀] with p hp
    let rp := (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p).choose
    have hrp0 : rp 0 = p := (exists_reverseChartAtZero_apply_zero_eq (IM := IM) hdim p).choose_spec
    have hrp_src : jetFrameMk (j := 0) rp ∈ c.source := by
      rw [frameOpenPartialHomeomorph_source μ ⟨p₀, hp₀⟩, Set.mem_preimage,
        higherFrameProj_jetFrameMk, hrp0]; exact hp
    have hc_eq : c (jetFrameMk (j := 0) rp) = ψ p := by
      apply PolyMap.ext; funext α
      have hα : α = MultiIndexLe.zero d 0 := Subtype.ext (funext fun k ↦
        (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp α.2)) k (Finset.mem_univ k))
      rw [hα, ← PolyMap.eval_zero_eq_coeff_zero, ← PolyMap.eval_zero_eq_coeff_zero,
        frameOpenPartialHomeomorph_apply μ ⟨p₀, hp₀⟩,
        eval_zero_frameChartPartialEquiv μ ⟨p₀, hp₀⟩ (q := jetFrameMk (j := 0) rp)
          (by rw [higherFrameProj_jetFrameMk, hrp0]; exact hp),
        higherFrameProj_jetFrameMk, hrp0, PolyMap.eval_constCLM]
    change jetFrameMk (j := 0) rp = c.symm (ψ p)
    rw [← hc_eq, c.left_inv hrp_src]

private lemma agreeToOrderPartial_iff_higherFrameMap_zero
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    {f φ : PartialDiffeomorph IM IN M N ∞} {q : HigherFrameBundle d 0 IM M} :
    AgreeToOrderPartial IM IN i (higherFrameProj q) f φ ↔
      ∃ (hqf : higherFrameProj q ∈ f.source) (hqφ : higherFrameProj q ∈ φ.source),
        AgreeToOrderPartial 𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ (Fin d)))
          𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ (Fin d)))
          i q (higherFramePartialDiffeomorph (d := d) (j := 0) f
            (higherFramePreimage_nonempty hqf))
          (higherFramePartialDiffeomorph (d := d) (j := 0) φ
            (higherFramePreimage_nonempty hqφ)) := by
  by_cases hp : higherFrameProj q ∈ f.source ∧ higherFrameProj q ∈ φ.source
  · rcases hp with ⟨hqf, hqφ⟩
    have hdimM : Module.finrank ℝ EM = d :=
      Quotient.inductionOn q fun r ↦ finrank_eq_of_reverseChartAtZero r
    have hdimN : Module.finrank ℝ EN = d :=
      Quotient.inductionOn (higherFrameMap (d := d) (j := 0) f q hqf) fun r ↦
        finrank_eq_of_reverseChartAtZero r
    let πM := higherFrameZeroDiffeomorph (IM := IM) (M := M) hdimM
    let πN := higherFrameZeroDiffeomorph (IM := IN) (M := N) hdimN
    constructor
    · intro h
      obtain ⟨_, _, hag⟩ := (agreeToOrderPartial_def IM IN i _ _ _).mp h
      refine ⟨hqf, hqφ, ?_⟩
      rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
        higherFramePartialDiffeomorph_source]
      refine ⟨hqf, hqφ, ?_⟩
      have hcomp := (hag.comp_right πM.contMDiff.contMDiffAt).comp_left
        πN.symm.contMDiff.contMDiffAt
      have hev : ∀ (ψ : PartialDiffeomorph IM IN M N ∞) (hψ : higherFrameProj q ∈ ψ.source),
          (⇑πN.symm ∘ (⇑ψ ∘ ⇑πM)) =ᶠ[𝓝 q]
            ⇑(higherFramePartialDiffeomorph (d := d) (j := 0) ψ
              (higherFramePreimage_nonempty hψ)) := fun ψ hψ ↦ by
        filter_upwards [(continuous_higherFrameProj.continuousAt (x := q)).preimage_mem_nhds
          (ψ.open_source.mem_nhds hψ)] with q' hq'
        obtain ⟨r', rfl⟩ : ∃ r', jetFrameMk r' = q' := Quotient.inductionOn q' fun r' ↦ ⟨r', rfl⟩
        rw [higherFramePartialDiffeomorph_apply ψ (higherFramePreimage_nonempty hψ) hq',
          higherFrameMap_jetFrameMk ψ r' hq']
        exact Quotient.sound ((agreeToOrder_zero_iff
          (exists_reverseChartAtZero_apply_zero_eq (IM := IN) hdimN
            (ψ (r' 0))).choose.contMDiffAt_zero
          (r'.postcomp ψ hq').contMDiffAt_zero).mpr
          (exists_reverseChartAtZero_apply_zero_eq (IM := IN) hdimN (ψ (r' 0))).choose_spec)
      exact hcomp.congr_of_eventuallyEq (hev f hqf) (hev φ hqφ)
    · rintro ⟨hqf', hqφ', h⟩
      rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
        higherFramePartialDiffeomorph_source] at h
      obtain ⟨_, _, hag⟩ := h
      rw [agreeToOrderPartial_def]
      refine ⟨hqf, hqφ, ?_⟩
      have hq_eq : πM.symm (higherFrameProj q) = q := πM.left_inv q
      have hag' : AgreeToOrder 𝓘(ℝ, PolyMap d 0 (EuclideanSpace ℝ (Fin d))) IN i
          (πM.symm (higherFrameProj q))
          (⇑πN ∘ ⇑(higherFramePartialDiffeomorph (d := d) (j := 0) f
            (higherFramePreimage_nonempty hqf')))
          (⇑πN ∘ ⇑(higherFramePartialDiffeomorph (d := d) (j := 0) φ
            (higherFramePreimage_nonempty hqφ'))) := by
        rw [hq_eq]; exact hag.comp_left πN.contMDiff.contMDiffAt
      have hcomp := hag'.comp_right πM.symm.contMDiff.contMDiffAt
      have hev : ∀ (ψ : PartialDiffeomorph IM IN M N ∞) (hψ : higherFrameProj q ∈ ψ.source),
          ((⇑πN ∘ ⇑(higherFramePartialDiffeomorph (d := d) (j := 0) ψ
            (higherFramePreimage_nonempty hψ))) ∘ ⇑πM.symm) =ᶠ[
            𝓝 (higherFrameProj q)] ψ := fun ψ hψ ↦ by
        filter_upwards [ψ.open_source.mem_nhds hψ] with p hp
        have hproj : higherFrameProj (πM.symm p) = p := πM.right_inv p
        have hp' : higherFrameProj (πM.symm p) ∈ ψ.source := by rwa [hproj]
        change higherFrameProj
          (higherFramePartialDiffeomorph (d := d) (j := 0) ψ
            (higherFramePreimage_nonempty hψ) (πM.symm p)) = ψ p
        rw [higherFramePartialDiffeomorph_apply ψ (higherFramePreimage_nonempty hψ) hp',
          higherFrameProj_higherFrameMap ψ hp', hproj]
      exact hcomp.congr_of_eventuallyEq (hev f hqf') (hev φ hqφ')
  · constructor
    · intro h
      obtain ⟨hqf, hqφ, _⟩ := (agreeToOrderPartial_def IM IN i _ _ _).mp h
      exact False.elim (hp ⟨hqf, hqφ⟩)
    · rintro ⟨hqf, hqφ, _⟩
      exact False.elim (hp ⟨hqf, hqφ⟩)

/-- **Section 8, Claim 1 (`main.tex` lines 1022–1064):** Under `euclidFrameToPoly`, `F^j g`
intertwines with `polyPushforward j g` on `higherFrameProj ⁻¹' g.source`. -/
private lemma euclidFrameToPoly_higherFrameMap
    (g : PartialDiffeomorph (𝓡 d) (𝓡 d) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞)
    {q : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))}
    (hq : higherFrameProj q ∈ g.source) :
    euclidFrameToPoly (higherFrameMap (d := d) (j := j) g q hq) =
      polyPushforward j g (euclidFrameToPoly q) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  have hr0 : r 0 ∈ g.source := hq
  rw [higherFrameMap_jetFrameMk g r hr0, euclidFrameToPoly_jetFrameMk,
    euclidFrameToPoly_jetFrameMk, ReverseChartAtZero.coe_postcomp, polyPushforward_def]
  let P := taylorPolyMap j r 0
  have hr : ContDiffAt ℝ j r 0 := (reverseChart_euclid_contDiffAt_zero r).of_le (by simp)
  have hg : ContDiffAt ℝ j g (r 0) :=
    (g.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hr0)).contDiffAt.of_le (by simp)
  have hag : AgreeToOrderEuclid j 0 r P.eval := (taylorPolyMap_agreeToOrder j hr).symm
  have hPr0 : P.eval 0 = r 0 := hag.apply_eq.symm
  have hcomp := AgreeToOrderEuclid.comp_left hr (P.contDiff.contDiffAt.of_le (by simp)) hg hag
  exact taylorPolyMap_congr_of_agreeToOrder j (hg.comp 0 hr)
    ((hPr0.symm ▸ hg).comp 0 (P.contDiff.contDiffAt.of_le (by simp))) hcomp

private lemma euclidFrameToPoly_id (hj1 : 1 ≤ j) :
    euclidFrameToPoly (jetFrameMk (j := j) (ReverseChartAtZero.id d)) = PolyMap.id d j hj1 := by
  rw [euclidFrameToPoly_jetFrameMk, ReverseChartAtZero.coe_id, ← PolyMap.eval_id d j hj1,
    taylorPolyMap_polyMap]

/-- Euclidean core of Lemma 8.1 (`main.tex` lines 1007–1085). -/
private lemma agreeToOrder_euclid_iff_higherFrameMap (hj1 : 1 ≤ j)
    {ψ : PartialDiffeomorph (𝓡 d) (𝓡 d) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞}
    (h0ψ : 0 ∈ ψ.source) :
    AgreeToOrder (𝓡 d) (𝓡 d) (i + j) 0 ψ
        (diffeoToPartialDiffeomorph (Diffeomorph.refl (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞)) ↔
      AgreeToOrder
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        i (jetFrameMk (ReverseChartAtZero.id d))
        (higherFramePartialDiffeomorph (d := d) (j := j) ψ
          (higherFramePreimage_nonempty
            (q := jetFrameMk (j := j) (ReverseChartAtZero.id d)) h0ψ))
        (higherFramePartialDiffeomorph (d := d) (j := j)
          (diffeoToPartialDiffeomorph (Diffeomorph.refl (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞))
          (higherFramePreimage_nonempty
            (q := jetFrameMk (j := j) (ReverseChartAtZero.id d)) (mem_univ _))) := by
  let E := EuclideanSpace ℝ (Fin d); let V := PolyMap d j E
  let I_E : PartialDiffeomorph (𝓡 d) (𝓡 d) E E ∞ :=
    diffeoToPartialDiffeomorph (Diffeomorph.refl (𝓡 d) E ∞)
  let σ : HigherFrameBundle d j (𝓡 d) E := jetFrameMk (ReverseChartAtZero.id d)
  have h0I : (0 : E) ∈ I_E.source := mem_univ 0
  have hσ_ψ : higherFrameProj σ ∈ ψ.source := h0ψ
  have hσ_I : higherFrameProj σ ∈ I_E.source := mem_univ _
  let Fψ := higherFramePartialDiffeomorph (d := d) (j := j) ψ
    (higherFramePreimage_nonempty hσ_ψ)
  let FI := higherFramePartialDiffeomorph (d := d) (j := j) I_E
    (higherFramePreimage_nonempty hσ_I)
  let cE := frameOpenPartialHomeomorph (j := j) I_E ⟨0, h0I⟩
  have hcE_mem : cE ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (HigherFrameBundle d j (𝓡 d) E) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas I_E ⟨0, h0I⟩)
  let T : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) (HigherFrameBundle d j (𝓡 d) E) V ∞ :=
    cE.toPartialDiffeomorphOfMemMaximalAtlas hcE_mem
  have hT_src : T.source = Set.univ := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source,
      frameOpenPartialHomeomorph_source I_E ⟨0, h0I⟩, diffeoToPartialDiffeomorph_source,
      Set.preimage_univ]
  have hT_apply : ∀ q : HigherFrameBundle d j (𝓡 d) E, T q = euclidFrameToPoly q := fun q ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply,
      modelWithCornersSelf_coe, id_eq, frameOpenPartialHomeomorph_apply I_E ⟨0, h0I⟩,
      frameChartPartialEquiv_apply_jetFrameMk I_E ⟨0, h0I⟩ r (mem_univ _)]
    rfl
  let IV : V := PolyMap.id d j hj1
  have hIV_zero : IV.eval 0 = 0 := PolyMap.id_eval_apply d j hj1 0
  let ζ : V →L[ℝ] E := PolyMap.evalCLM (W := E) 0
  have hopen_ψ : IsOpen { P : V | P.eval 0 ∈ ψ.source } := by
    have h1 : { P : V | P.eval 0 ∈ ψ.source } = ζ ⁻¹' ψ.source := by
      ext P; rw [Set.mem_ofPred_eq, Set.mem_preimage, PolyMap.evalCLM_apply]
    rw [h1]; exact ψ.open_source.preimage ζ.continuous
  have hIV_ψ : IV.eval 0 ∈ ψ.source := by rwa [hIV_zero]
  have hTσ : T σ = IV := (hT_apply σ).trans (euclidFrameToPoly_id hj1)
  have hσ_Tsymm : IV ∈ T.symm.source := by
    rw [← hTσ]; exact T.toPartialEquiv.map_source (by rw [hT_src]; exact mem_univ _)
  have hTsymm_IV : T.symm IV = σ := by
    rw [← hTσ]; exact T.left_inv (by rw [hT_src]; exact mem_univ _)
  have hFc1 : ContinuousAt Fψ σ :=
    (Fψ.contMDiffOn.continuousOn.continuousAt (Fψ.open_source.mem_nhds hσ_ψ))
  have hFc2 : ContinuousAt FI σ :=
    (FI.contMDiffOn.continuousOn.continuousAt (FI.open_source.mem_nhds hσ_I))
  have hconj_ev : ∀ (g : PartialDiffeomorph (𝓡 d) (𝓡 d) E E ∞)
      (hg_ne : (higherFrameProj (d := d) (j := j) (IM := 𝓡 d) (M := E) ⁻¹' g.source).Nonempty),
      (0 : E) ∈ g.source →
      ((T ∘ higherFramePartialDiffeomorph (d := d) (j := j) g hg_ne) ∘ T.symm) =ᶠ[𝓝 IV]
        polyPushforward j g :=
    fun g hg_ne h0g ↦ by
      filter_upwards [(T.symm.open_source.inter (g.open_source.preimage ζ.continuous)).mem_nhds
        ⟨hσ_Tsymm, by rw [Set.mem_preimage, PolyMap.evalCLM_apply, hIV_zero]; exact h0g⟩]
        with P ⟨hPT, hPg⟩
      have hTP : euclidFrameToPoly (T.symm P) = P := by rw [← hT_apply]; exact T.right_inv hPT
      have hproj : higherFrameProj (T.symm P) ∈ g.source := by
        rw [higherFrameProj_euclid, hTP]; rwa [Set.mem_preimage, PolyMap.evalCLM_apply] at hPg
      change T (higherFramePartialDiffeomorph (d := d) (j := j) g hg_ne (T.symm P)) =
        polyPushforward j g P
      rw [higherFramePartialDiffeomorph_apply g hg_ne hproj, hT_apply,
        euclidFrameToPoly_higherFrameMap g hproj, hTP]
  have hcd_ψ : ContDiffAt ℝ ∞ (polyPushforward j ψ) IV :=
    (contDiffOn_polyPushforward j (contMDiffOn_iff_contDiffOn.mp ψ.contMDiffOn) ψ.open_source
      IV hIV_ψ).contDiffAt (hopen_ψ.mem_nhds hIV_ψ)
  have hcd_I : ContDiffAt ℝ ∞ (polyPushforward j I_E) IV := by
    change ContDiffAt ℝ ∞ (polyPushforward j _root_.id) IV
    rw [polyPushforward_id]; exact contDiffAt_id
  have hrhs_red : AgreeToOrder 𝓘(ℝ, V) 𝓘(ℝ, V) i σ Fψ FI ↔
      AgreeToOrderEuclid i IV (polyPushforward j ψ) (polyPushforward j I_E) := by
    rw [← agreeToOrder_comp_left_iff T hFc1 hFc2 (by rw [hT_src]; exact mem_univ _)
      (by rw [hT_src]; exact mem_univ _), ← hTsymm_IV,
      ← agreeToOrder_comp_right_iff T.symm hσ_Tsymm (T ∘ Fψ) (T ∘ FI)]
    have hcongr : AgreeToOrder 𝓘(ℝ, V) 𝓘(ℝ, V) i IV
          ((T ∘ Fψ) ∘ T.symm) ((T ∘ FI) ∘ T.symm) ↔
        AgreeToOrder 𝓘(ℝ, V) 𝓘(ℝ, V) i IV (polyPushforward j ψ) (polyPushforward j I_E) :=
      ⟨fun h1 ↦ h1.congr_of_eventuallyEq (hconj_ev ψ (higherFramePreimage_nonempty hσ_ψ) h0ψ)
          (hconj_ev I_E (higherFramePreimage_nonempty hσ_I) h0I),
       fun h1 ↦ h1.congr_of_eventuallyEq (hconj_ev ψ (higherFramePreimage_nonempty hσ_ψ) h0ψ).symm
          (hconj_ev I_E (higherFramePreimage_nonempty hσ_I) h0I).symm⟩
    rw [hcongr, agreeToOrder_normedSpace_iff]
    exact ⟨fun h1 ↦ h1.2.2, fun h1 ↦ ⟨hcd_ψ, hcd_I, h1⟩⟩
  rw [hrhs_red]
  let χ : E → E := ⇑ψ - _root_.id
  have hpush_sub_ev : polyPushforward j χ =ᶠ[𝓝 IV] polyPushforward j ψ - polyPushforward j I_E :=
    Filter.Eventually.mono (hopen_ψ.mem_nhds hIV_ψ) fun P hP ↦
      polyPushforward_sub j
        (((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hP)).contDiffAt).of_le (by simp))
        contDiffAt_id
  have hpush_iff : AgreeToOrderEuclid i IV (polyPushforward j ψ) (polyPushforward j I_E) ↔
      AgreeToOrderEuclid i IV (polyPushforward j χ) 0 := by
    rw [← AgreeToOrderEuclid.sub_zero_iff (hcd_ψ.of_le (by simp)) (hcd_I.of_le (by simp))]
    exact ⟨fun h1 ↦ h1.congr_of_eventuallyEq hpush_sub_ev.symm Filter.EventuallyEq.rfl,
      fun h1 ↦ h1.congr_of_eventuallyEq hpush_sub_ev Filter.EventuallyEq.rfl⟩
  have hpush_iff0 : AgreeToOrderEuclid (i + j) 0 χ 0 ↔
      AgreeToOrderEuclid i IV (polyPushforward j χ) 0 :=
    agreeToOrder_polyPushforward_zero_iff (i := i) hj1 ψ.open_source
      ((contMDiffOn_iff_contDiffOn.mp ψ.contMDiffOn).sub contDiffOn_id) h0ψ
  have hψ_at : ContDiffAt ℝ ∞ ψ 0 :=
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds h0ψ)).contDiffAt
  have hlhs_iff : AgreeToOrder (𝓡 d) (𝓡 d) (i + j) 0 ψ _root_.id ↔
      AgreeToOrderEuclid (i + j) 0 χ 0 := by
    change AgreeToOrder 𝓘(ℝ, E) 𝓘(ℝ, E) (i + j) 0 ψ _root_.id ↔ AgreeToOrderEuclid (i + j) 0 χ 0
    rw [agreeToOrder_normedSpace_iff,
      AgreeToOrderEuclid.sub_zero_iff (hψ_at.of_le (by simp)) contDiffAt_id]
    exact ⟨fun h1 ↦ h1.2.2, fun h1 ↦ ⟨hψ_at, contDiffAt_id, h1⟩⟩
  exact hlhs_iff.trans (hpush_iff0.trans hpush_iff.symm)

private lemma agreeToOrder_conj_partialDiffeomorph_iff
    {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {IL : ModelWithCorners ℝ EL HL} [IL.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L]
    {k : ℕ} {x₀ : L} (R : PartialDiffeomorph IL IM L M ∞) {F G : PartialDiffeomorph IM IN M N ∞}
    (hx₀ : x₀ ∈ R.source) (hpF : R x₀ ∈ F.source) (hpG : R x₀ ∈ G.source)
    (hFG : F (R x₀) = G (R x₀)) :
    AgreeToOrder IM IN k (R x₀) F G ↔
      AgreeToOrder IL IL k x₀ ((R.trans (F.trans G.symm)).trans R.symm)
        (diffeoToPartialDiffeomorph (Diffeomorph.refl IL L ∞)) := by
  let H := F.trans G.symm; let ιM := diffeoToPartialDiffeomorph (Diffeomorph.refl IM M ∞)
  let ιL := diffeoToPartialDiffeomorph (Diffeomorph.refl IL L ∞)
  have hpH : R x₀ ∈ H.source := ⟨hpF, by
    change F (R x₀) ∈ G.target; rw [hFG]; exact G.toPartialEquiv.map_source hpG⟩
  have hHp : H (R x₀) = R x₀ := by change G.symm (F (R x₀)) = R x₀; rw [hFG]; exact G.left_inv hpG
  have hFc : ContinuousAt F (R x₀) :=
    F.contMDiffOn.continuousOn.continuousAt (F.open_source.mem_nhds hpF)
  have hGc : ContinuousAt G (R x₀) :=
    G.contMDiffOn.continuousOn.continuousAt (G.open_source.mem_nhds hpG)
  have hm_F : F (R x₀) ∈ G.symm.source := by
    change F (R x₀) ∈ G.target; rw [hFG]; exact G.toPartialEquiv.map_source hpG
  rw [← agreeToOrder_comp_left_iff G.symm hFc hGc hm_F (G.toPartialEquiv.map_source hpG)]
  have hev1 : (G.symm ∘ G) =ᶠ[𝓝 (R x₀)] ιM := by
    filter_upwards [G.open_source.mem_nhds hpG] with x hx; exact G.left_inv hx
  have hlhs1 : AgreeToOrder IM IM k (R x₀) (G.symm ∘ F) (G.symm ∘ G) ↔
      AgreeToOrder IM IM k (R x₀) H ιM :=
    ⟨fun h1 ↦ h1.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev1,
     fun h1 ↦ h1.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev1.symm⟩
  rw [hlhs1]
  have hRc : ContinuousAt R x₀ :=
    R.contMDiffOn.continuousOn.continuousAt (R.open_source.mem_nhds hx₀)
  have hc1 : ContinuousAt (H ∘ R) x₀ :=
    (H.contMDiffOn.continuousOn.continuousAt (H.open_source.mem_nhds hpH)).comp hRc
  have hm1 : (H ∘ R) x₀ ∈ R.symm.source := by
    change H (R x₀) ∈ R.target; rw [hHp]; exact R.toPartialEquiv.map_source hx₀
  have hcomp_R : AgreeToOrder IL IM k x₀ (⇑H ∘ ⇑R) (⇑ιM ∘ ⇑R) ↔ AgreeToOrder IM IM k (R x₀) H ιM :=
    agreeToOrder_comp_right_iff R hx₀ H ιM
  have hlhs2 : AgreeToOrder IM IM k (R x₀) H ιM ↔
      AgreeToOrder IL IL k x₀ (⇑R.symm ∘ (⇑H ∘ ⇑R)) (⇑R.symm ∘ (⇑ιM ∘ ⇑R)) :=
    ⟨fun h1 ↦ (agreeToOrder_comp_left_iff R.symm hc1 hRc hm1
        (R.toPartialEquiv.map_source hx₀)).mpr (hcomp_R.mpr h1),
     fun h1 ↦ hcomp_R.mp ((agreeToOrder_comp_left_iff R.symm hc1 hRc hm1
        (R.toPartialEquiv.map_source hx₀)).mp h1)⟩
  rw [hlhs2]
  have hev2 : (R.symm ∘ (ιM ∘ R)) =ᶠ[𝓝 x₀] ιL := by
    filter_upwards [R.open_source.mem_nhds hx₀] with x hx; exact R.left_inv hx
  exact ⟨fun h1 ↦ h1.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev2,
    fun h1 ↦ h1.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev2.symm⟩

private lemma agreeToOrder_higherFrameMap_conj_iff
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (r : ReverseChartAtZero d IM M) {f φ : PartialDiffeomorph IM IN M N ∞}
    (hpf : r 0 ∈ f.source) (hpφ : r 0 ∈ φ.source) (hfp : f (r 0) = φ (r 0)) :
    AgreeToOrder 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i (jetFrameMk r)
        (higherFramePartialDiffeomorph (d := d) (j := j) f
          (higherFramePreimage_nonempty (q := jetFrameMk (j := j) r) hpf))
        (higherFramePartialDiffeomorph (d := d) (j := j) φ
          (higherFramePreimage_nonempty (q := jetFrameMk (j := j) r) hpφ)) ↔
      AgreeToOrder 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i (jetFrameMk (ReverseChartAtZero.id d))
        (higherFramePartialDiffeomorph (d := d) (j := j)
          ((r.toPartialDiffeomorph.trans (f.trans φ.symm)).trans r.toPartialDiffeomorph.symm)
          (higherFramePreimage_nonempty (q := jetFrameMk (j := j) (ReverseChartAtZero.id d))
            ⟨⟨r.zero_mem_source, ⟨hpf, by
              change f (r 0) ∈ φ.target; rw [hfp]; exact φ.toPartialEquiv.map_source hpφ⟩⟩, by
              change φ.toPartialEquiv.symm (f (r 0)) ∈ r.toPartialDiffeomorph.target
              rw [hfp, φ.toPartialEquiv.left_inv hpφ]
              exact r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source⟩))
        (higherFramePartialDiffeomorph (d := d) (j := j)
          (diffeoToPartialDiffeomorph (Diffeomorph.refl (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞))
          (higherFramePreimage_nonempty
            (q := jetFrameMk (j := j) (ReverseChartAtZero.id d)) (mem_univ _))) := by
  let E := EuclideanSpace ℝ (Fin d); let V := PolyMap d j E; let h := f.trans φ.symm
  let I_E := diffeoToPartialDiffeomorph (Diffeomorph.refl (𝓡 d) E ∞)
  let q : HigherFrameBundle d j IM M := jetFrameMk r
  let σ : HigherFrameBundle d j (𝓡 d) E := jetFrameMk (ReverseChartAtZero.id d)
  have hqf : higherFrameProj q ∈ f.source := hpf
  have hqφ : higherFrameProj q ∈ φ.source := hpφ
  let Ff := higherFramePartialDiffeomorph (d := d) (j := j) f (higherFramePreimage_nonempty hqf)
  let Fφ := higherFramePartialDiffeomorph (d := d) (j := j) φ (higherFramePreimage_nonempty hqφ)
  let ψ := (r.toPartialDiffeomorph.trans h).trans r.toPartialDiffeomorph.symm
  have hph : r 0 ∈ h.source := ⟨hpf, by
    change f (r 0) ∈ φ.target; rw [hfp]; exact φ.toPartialEquiv.map_source hpφ⟩
  have hhp : h (r 0) = r 0 := by change φ.symm (f (r 0)) = r 0; rw [hfp]; exact φ.left_inv hpφ
  have h0_ψ : higherFrameProj σ ∈ ψ.source := ⟨⟨r.zero_mem_source, hph⟩, by
    change h (r 0) ∈ r.toPartialDiffeomorph.target
    rw [hhp]; exact r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source⟩
  have h0_I : higherFrameProj σ ∈ I_E.source := mem_univ _
  have h0_r : higherFrameProj σ ∈ r.toPartialDiffeomorph.source := r.zero_mem_source
  let Fψ := higherFramePartialDiffeomorph (d := d) (j := j) ψ (higherFramePreimage_nonempty h0_ψ)
  let FI := higherFramePartialDiffeomorph (d := d) (j := j) I_E (higherFramePreimage_nonempty h0_I)
  let Fr := higherFramePartialDiffeomorph (d := d) (j := j) r.toPartialDiffeomorph
    (higherFramePreimage_nonempty h0_r)
  have hσ_Fψ : σ ∈ Fψ.source := h0_ψ
  have hFrσ : Fr σ = q := by
    rw [higherFramePartialDiffeomorph_apply r.toPartialDiffeomorph
        (higherFramePreimage_nonempty h0_r) h0_r,
      higherFrameMap_jetFrameMk r.toPartialDiffeomorph _ r.zero_mem_source]
    apply Quotient.sound
    change AgreeToOrder (𝓡 d) IM j 0 (r ∘ ReverseChartAtZero.id d) r
    rw [ReverseChartAtZero.coe_id, Function.comp_id]; exact AgreeToOrder.refl j 0 r.contMDiffAt_zero
  have hFψ_val : ∀ q' ∈ Fψ.source, Fψ q' = Fr.symm (Fφ.symm (Ff (Fr q'))) := fun q' hq' ↦ by
    have hq'm : higherFrameProj q' ∈ ψ.source := hq'
    have hq'1 : higherFrameProj q' ∈ (r.toPartialDiffeomorph.trans h).source := hq'm.1
    have hqr : higherFrameProj q' ∈ r.toPartialDiffeomorph.source := hq'1.1
    have hqh : higherFrameProj (higherFrameMap r.toPartialDiffeomorph q' hqr) ∈ h.source := by
      rw [higherFrameProj_higherFrameMap]; exact hq'1.2
    have hqf' : higherFrameProj (higherFrameMap r.toPartialDiffeomorph q' hqr) ∈ f.source := hqh.1
    have hqφt : higherFrameProj
        (higherFrameMap f (higherFrameMap r.toPartialDiffeomorph q' hqr) hqf') ∈ φ.symm.source := by
      rw [higherFrameProj_higherFrameMap]; exact hqh.2
    have hqr_tgt : higherFrameProj
        (higherFrameMap h (higherFrameMap r.toPartialDiffeomorph q' hqr) hqh) ∈
        r.toPartialDiffeomorph.symm.source := by
      rw [higherFrameProj_higherFrameMap, higherFrameProj_higherFrameMap]
      exact hq'm.2
    have h1 := higherFrameMap_trans r.toPartialDiffeomorph h hq'1 hqr hqh
    have h2 := higherFrameMap_trans f φ.symm hqh hqf' hqφt
    have hqr_tgt' : higherFrameProj
        (higherFrameMap φ.symm
          (higherFrameMap f (higherFrameMap r.toPartialDiffeomorph q' hqr) hqf') hqφt) ∈
        r.toPartialDiffeomorph.symm.source := h2 ▸ hqr_tgt
    have hstep1 := higherFrameMap_trans (r.toPartialDiffeomorph.trans h) r.toPartialDiffeomorph.symm
      hq'm hq'1 (by
        rw [higherFrameProj_higherFrameMap]
        exact hq'm.2)
    have hstep2 := higherFrameMap_congr r.toPartialDiffeomorph.symm h1
      (by rw [higherFrameProj_higherFrameMap]; exact hq'm.2) hqr_tgt
    have hstep3 := higherFrameMap_congr r.toPartialDiffeomorph.symm h2 hqr_tgt hqr_tgt'
    rw [higherFramePartialDiffeomorph_apply ψ (higherFramePreimage_nonempty h0_ψ) hq'm,
      higherFramePartialDiffeomorph_apply r.toPartialDiffeomorph
        (higherFramePreimage_nonempty h0_r) hqr,
      higherFramePartialDiffeomorph_apply f (higherFramePreimage_nonempty hqf) hqf',
      higherFramePartialDiffeomorph_symm_apply φ (higherFramePreimage_nonempty hqφ) hqφt,
      higherFramePartialDiffeomorph_symm_apply r.toPartialDiffeomorph
        (higherFramePreimage_nonempty h0_r) hqr_tgt']
    exact hstep1.trans (hstep2.trans hstep3)
  by_cases hFq : Ff q = Fφ q
  · have hFq' : Ff (Fr σ) = Fφ (Fr σ) := by rw [hFrσ, hFq]
    have hconj := agreeToOrder_conj_partialDiffeomorph_iff (k := i) Fr h0_r
      (by rw [hFrσ]; exact hqf) (by rw [hFrσ]; exact hqφ) hFq'
    rw [hFrσ] at hconj
    have hev : ⇑((Fr.trans (Ff.trans Fφ.symm)).trans Fr.symm) =ᶠ[𝓝 σ] ⇑Fψ := by
      filter_upwards [Fψ.open_source.mem_nhds hσ_Fψ] with q' hq'; exact (hFψ_val q' hq').symm
    have hevI : ⇑(diffeoToPartialDiffeomorph
        (Diffeomorph.refl 𝓘(ℝ, V) (HigherFrameBundle d j (𝓡 d) E) ∞)) =ᶠ[𝓝 σ] ⇑FI :=
      Filter.Eventually.of_forall fun q' ↦ by
        change q' = FI q'
        rw [higherFramePartialDiffeomorph_apply I_E (higherFramePreimage_nonempty h0_I)
            (mem_univ _), higherFrameMap_diffeo_refl]
    exact hconj.trans ⟨fun h1 ↦ h1.congr_of_eventuallyEq hev hevI,
      fun h1 ↦ h1.congr_of_eventuallyEq hev.symm hevI.symm⟩
  · refine ⟨fun h1 ↦ False.elim (hFq h1.apply_eq), fun h1 ↦ False.elim (hFq ?_)⟩
    have happ : Fψ σ = FI σ := h1.apply_eq
    have hFIσ : FI σ = σ := by
      rw [higherFramePartialDiffeomorph_apply I_E (higherFramePreimage_nonempty h0_I) h0_I,
        higherFrameMap_diffeo_refl]
    rw [hFψ_val σ hσ_Fψ, hFIσ, hFrσ] at happ
    have hm1 : Ff q ∈ Fφ.symm.source := by
      change higherFrameProj (Ff q) ∈ φ.target
      rw [higherFramePartialDiffeomorph_apply f (higherFramePreimage_nonempty hqf) hqf,
        higherFrameProj_higherFrameMap f hqf, higherFrameProj_jetFrameMk, hfp]
      exact φ.toPartialEquiv.map_source hpφ
    have hm2 : Fφ.symm (Ff q) ∈ Fr.symm.source := by
      have hm1' : higherFrameProj (Ff q) ∈ φ.target := hm1
      have h1 : higherFrameProj (higherFrameMap φ.symm (Ff q) hm1') =
          φ.symm (higherFrameProj (Ff q)) := higherFrameProj_higherFrameMap φ.symm hm1'
      have h2 : higherFrameProj (Ff q) = f (r 0) := by
        rw [higherFramePartialDiffeomorph_apply f (higherFramePreimage_nonempty hqf) hqf]
        exact higherFrameProj_higherFrameMap f hqf
      change higherFrameProj (Fφ.symm (Ff q)) ∈ r.toPartialDiffeomorph.target
      rw [higherFramePartialDiffeomorph_symm_apply φ (higherFramePreimage_nonempty hqφ) hm1',
        h1, h2, hfp]
      change φ.toPartialEquiv.symm (φ (r 0)) ∈ r.toPartialDiffeomorph.target
      rw [φ.toPartialEquiv.left_inv hpφ]
      exact r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source
    have h2 : Fr (Fr.symm (Fφ.symm (Ff q))) = Fr σ := congrArg Fr happ
    rw [show Fr (Fr.symm (Fφ.symm (Ff q))) = Fφ.symm (Ff q) from Fr.toPartialEquiv.right_inv hm2,
      hFrσ] at h2
    have h3 : Fφ (Fφ.symm (Ff q)) = Fφ q := congrArg Fφ h2
    rwa [show Fφ (Fφ.symm (Ff q)) = Ff q from Fφ.toPartialEquiv.right_inv hm1] at h3

/-- **Section 8 (Lemma 8.1):** For partial diffeomorphisms `f, φ`
between `d`-dimensional manifolds and `q ∈ F^j M` with `p = π_M^j q`,
`f ~ φ [[i + j, p]] ↔ F^j f ~ F^j φ [[i, q]]`. -/
theorem agreeToOrderPartial_iff_higherFrameMap
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    {f φ : PartialDiffeomorph IM IN M N ∞} {q : HigherFrameBundle d j IM M} :
    AgreeToOrderPartial IM IN (i + j) (higherFrameProj q) f φ ↔
      ∃ (hqf : higherFrameProj q ∈ f.source) (hqφ : higherFrameProj q ∈ φ.source),
        AgreeToOrderPartial 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
          𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
          i q (higherFramePartialDiffeomorph (d := d) (j := j) f
            (higherFramePreimage_nonempty hqf))
          (higherFramePartialDiffeomorph (d := d) (j := j) φ
            (higherFramePreimage_nonempty hqφ)) := by
  by_cases hj : j = 0
  · subst hj; simpa only [Nat.add_zero] using agreeToOrderPartial_iff_higherFrameMap_zero
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    by_cases hp : higherFrameProj q ∈ f.source ∧ higherFrameProj q ∈ φ.source ∧
        f (higherFrameProj q) = φ (higherFrameProj q)
    · obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
      rcases hp with ⟨hpf, hpφ, hfp⟩
      simp only [higherFrameProj_jetFrameMk] at hpf hpφ hfp
      have h0ψ : (0 : EuclideanSpace ℝ (Fin d)) ∈
          ((r.toPartialDiffeomorph.trans (f.trans φ.symm)).trans
            r.toPartialDiffeomorph.symm).source := ⟨⟨r.zero_mem_source, ⟨hpf, by
        change f (r 0) ∈ φ.target; rw [hfp]; exact φ.toPartialEquiv.map_source hpφ⟩⟩, by
        change φ.toPartialEquiv.symm (f (r 0)) ∈ r.toPartialDiffeomorph.target
        rw [hfp, φ.toPartialEquiv.left_inv hpφ]
        exact r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source⟩
      have hred := ((agreeToOrder_conj_partialDiffeomorph_iff (k := i + j) r.toPartialDiffeomorph
        r.zero_mem_source hpf hpφ hfp).trans
        (agreeToOrder_euclid_iff_higherFrameMap (i := i) hj1 h0ψ)).trans
        (agreeToOrder_higherFrameMap_conj_iff (i := i) r hpf hpφ hfp).symm
      constructor
      · intro h
        obtain ⟨_, _, hag⟩ := (agreeToOrderPartial_def IM IN (i + j) _ _ _).mp h
        refine ⟨hpf, hpφ, ?_⟩
        rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
          higherFramePartialDiffeomorph_source]
        exact ⟨hpf, hpφ, hred.mp hag⟩
      · rintro ⟨hqf', hqφ', h⟩
        rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
          higherFramePartialDiffeomorph_source] at h
        rw [agreeToOrderPartial_def]
        exact ⟨hpf, hpφ, hred.mpr h.2.2⟩
    · constructor
      · intro h
        obtain ⟨hpf, hpφ, hag⟩ := (agreeToOrderPartial_def IM IN (i + j) _ _ _).mp h
        exact False.elim (hp ⟨hpf, hpφ, hag.apply_eq⟩)
      · rintro ⟨hqf, hqφ, h⟩
        rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
          higherFramePartialDiffeomorph_source] at h
        refine False.elim (hp ⟨hqf, hqφ, ?_⟩)
        have heq : higherFramePartialDiffeomorph (d := d) (j := j) f
              (higherFramePreimage_nonempty hqf) q =
            higherFramePartialDiffeomorph (d := d) (j := j) φ
              (higherFramePreimage_nonempty hqφ) q := h.2.2.apply_eq
        rw [higherFramePartialDiffeomorph_apply f (higherFramePreimage_nonempty hqf) hqf,
          higherFramePartialDiffeomorph_apply φ (higherFramePreimage_nonempty hqφ) hqφ] at heq
        rw [← higherFrameProj_higherFrameMap f hqf, ← higherFrameProj_higherFrameMap φ hqφ, heq]

/-- Global diffeomorphism version of Lemma 8.1: two global `C^∞`
diffeomorphisms `Φ, Ψ : M ≃ₘ^∞ N` agree to order `i + j` at `π_M^j q` if and only if their
prolongations `F^j Φ, F^j Ψ : F^j M ≃ₘ^∞ F^j N` agree to order `i` at `q`. -/
theorem agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    {Φ Ψ : M ≃ₘ^∞⟮IM, IN⟯ N} {q : HigherFrameBundle d j IM M} :
    AgreeToOrder IM IN (i + j) (higherFrameProj q) Φ Ψ ↔
      AgreeToOrder 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        i q (higherFrameDiffeomorph (d := d) (j := j) Φ)
        (higherFrameDiffeomorph (d := d) (j := j) Ψ) := by
  have hiff := agreeToOrderPartial_iff_higherFrameMap (d := d) (j := j) (i := i)
    (f := diffeoToPartialDiffeomorph Φ) (φ := diffeoToPartialDiffeomorph Ψ) (q := q)
  simp only [agreeToOrderPartial_def, diffeoToPartialDiffeomorph_source,
    coe_diffeoToPartialDiffeomorph, higherFramePartialDiffeomorph_source,
    Set.preimage_univ, Set.mem_univ, exists_true_left, true_and] at hiff
  refine hiff.trans ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · refine h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q' ↦ ?_) (Filter.Eventually.of_forall fun q' ↦ ?_)
    · rw [higherFramePartialDiffeomorph_apply _ _ (mem_univ _)]
      exact (higherFrameDiffeoMap_eq_higherFrameMap Φ q').symm
    · rw [higherFramePartialDiffeomorph_apply _ _ (mem_univ _)]
      exact (higherFrameDiffeoMap_eq_higherFrameMap Ψ q').symm
  · refine h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q' ↦ ?_) (Filter.Eventually.of_forall fun q' ↦ ?_)
    · rw [higherFramePartialDiffeomorph_apply _ _ (mem_univ _)]
      exact higherFrameDiffeoMap_eq_higherFrameMap Φ q'
    · rw [higherFramePartialDiffeomorph_apply _ _ (mem_univ _)]
      exact higherFrameDiffeoMap_eq_higherFrameMap Ψ q'

end Section8

end Papers.arxiv_1608_06595
