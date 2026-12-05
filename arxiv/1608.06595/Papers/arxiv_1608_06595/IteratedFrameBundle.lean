module

public import Papers.arxiv_1608_06595.FrameJetOrder

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Iterated Frame Bundle Inclusions and Naturality

This module formalizes Sections 9 (lines 1115–1175) and 10
(lines 1176–1260) of Scot Adams, *Local freeness in frame bundle
prolongations of $C^\infty$ actions* (`arXiv:1608.06595`, May 24, 2017 revision):

- `Papers.arxiv_1608_06595.iteratedFrameBaseChart` ($R_\kappa \in \mathcal{R}_{F^j E}^0$):
  reverse chart at $0 \in \mathbb{R}^m$ into $F^j(\mathbb{R}^d)$ induced by a linear isomorphism
  $\kappa : \mathcal{P}_{\mathbb{R}^d, \mathbb{R}^d}^{0, j} \simeq_{\mathbb{R}} \mathbb{R}^m$ and
  centered at $q_0 = J_E^j(\mathrm{id}_E)$.
- `Papers.arxiv_1608_06595.iteratedFrameLiftChart` ($R_\kappa^\lambda \in \mathcal{R}_{F^j X}^0$):
  lift $(F^j \lambda) \circ R_\kappa$ of a reverse chart $\lambda$ on $X$ to $F^j X$.
- `Papers.arxiv_1608_06595.agreeToOrder_iff_iteratedFrameLiftChart`
  (Lemma 9.1): $\lambda \sim \mu \, [[i + j, 0_d]] \iff
  R_\kappa^\lambda \sim R_\kappa^\mu \, [[i, 0_m]]$.
- `Papers.arxiv_1608_06595.iteratedFrameInclusion` ($\Phi_{X, \kappa}^{i, j} : F^{i+j} X \to
  F^i(F^j X)$), `Papers.arxiv_1608_06595.existsUnique_iteratedFrameInclusion`
  (Lemma 9.2), and `Papers.arxiv_1608_06595.injective_iteratedFrameInclusion`
  (Lemma 9.3): canonical injective inclusion of $F^{i+j} X$ into
  $F^i(F^j X)$.
- `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_partial` and
  `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_diffeomorph`
  (Lemma 10.1): naturality $(F^i(F^j f)) \circ \Phi_{M, \kappa}^{i, j} =
  \Phi_{N, \kappa}^{i, j} \circ (F^{i+j} f)$ with respect to partial and global diffeomorphisms.

## Main declarations

- `Papers.arxiv_1608_06595.iteratedFrameBaseChart`
- `Papers.arxiv_1608_06595.iteratedFrameBaseChart_apply_zero`
- `Papers.arxiv_1608_06595.iteratedFrameLiftChart`
- `Papers.arxiv_1608_06595.iteratedFrameLiftChart_apply_zero`
- `Papers.arxiv_1608_06595.coe_iteratedFrameLiftChart`
- `Papers.arxiv_1608_06595.iteratedFrameLiftChart_apply`
- `Papers.arxiv_1608_06595.agreeToOrder_iff_iteratedFrameLiftChart`
- `Papers.arxiv_1608_06595.iteratedFrameInclusion`
- `Papers.arxiv_1608_06595.iteratedFrameInclusion_jetFrameMk`
- `Papers.arxiv_1608_06595.existsUnique_iteratedFrameInclusion`
- `Papers.arxiv_1608_06595.injective_iteratedFrameInclusion`
- `Papers.arxiv_1608_06595.iteratedFrameInclusion_injective`
- `Papers.arxiv_1608_06595.higherFrameProj_higherFrameProj_iteratedFrameInclusion`
- `Papers.arxiv_1608_06595.iteratedFrameInclusion_source_iff`
- `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_partial`
- `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_diffeomorph`
- `Papers.arxiv_1608_06595.iteratedFrameInclusion_smul`

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 9 (lines 1115–1175):
    - `R_\kappa` and `R_\kappa^\lambda` (lines 1120–1131):
      `Papers.arxiv_1608_06595.iteratedFrameBaseChart`,
      `Papers.arxiv_1608_06595.iteratedFrameLiftChart`.
    - Lemma 9.1 (lines 1134–1155):
      `Papers.arxiv_1608_06595.agreeToOrder_iff_iteratedFrameLiftChart`.
    - Lemma 9.2 (lines 1157–1160):
      `Papers.arxiv_1608_06595.iteratedFrameInclusion`,
      `Papers.arxiv_1608_06595.existsUnique_iteratedFrameInclusion`.
    - Lemma 9.3 (lines 1166–1170):
      `Papers.arxiv_1608_06595.injective_iteratedFrameInclusion`,
      `Papers.arxiv_1608_06595.iteratedFrameInclusion_injective`.
  - Section 10 (lines 1176–1260):
    - Lemma 10.1 (lines 1194–1259):
      `Papers.arxiv_1608_06595.higherFrameProj_higherFrameProj_iteratedFrameInclusion`,
      `Papers.arxiv_1608_06595.iteratedFrameInclusion_source_iff`,
      `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_partial`,
      `Papers.arxiv_1608_06595.naturality_iteratedFrameInclusion_diffeomorph`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Set Topology
open scoped ContDiff Manifold

/-! ### Section 9: Iterated frame bundles contain frame bundles -/

section Section9

/-- **Section 9 (`R_κ ∈ R_{F^j E}^0`, `main.tex` lines 1120–1128):** Given a linear isomorphism
`κ : PolyMap d j ℝ^d ≃ₗ[ℝ] ℝ^m`, `iteratedFrameBaseChart d j m κ` is the reverse chart at
`0 ∈ ℝ^m` into `F^j(ℝ^d)` inverse to `q ↦ κ(euclidFrameToPoly q) - κ(euclidFrameToPoly q₀)`,
where `q₀ = J_E^j(id_E)`. -/
noncomputable def iteratedFrameBaseChart (d j m : ℕ)
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ReverseChartAtZero m 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      (HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let V := PolyMap d j E
  let M_m := EuclideanSpace ℝ (Fin m)
  let eκ : V ≃L[ℝ] M_m := κ.toContinuousLinearEquiv
  let q₀ : HigherFrameBundle d j (𝓡 d) E := jetFrameMk (j := j) (ReverseChartAtZero.id d)
  let P₀ : FrameOpens d j := euclidFrameDiffeomorph d j q₀
  let c₀ : M_m := eκ (euclidFrameToPoly q₀)
  let S : Set M_m := { y : M_m | eκ.symm (y + c₀) ∈ FrameOpenSet d j }
  have hS_open : IsOpen S :=
    (isOpen_frameOpenSet d j).preimage
      (eκ.symm.continuous.comp (continuous_id.add continuous_const))
  have h0S : (0 : M_m) ∈ S := by
    change eκ.symm ((0 : M_m) + c₀) ∈ FrameOpenSet d j
    rw [zero_add]
    have hc₀ : eκ.symm c₀ = euclidFrameToPoly q₀ := eκ.symm_apply_apply _
    rw [hc₀, ← range_euclidFrameToPoly]
    exact Set.mem_range_self q₀
  have hinv_mem : ∀ q : HigherFrameBundle d j (𝓡 d) E,
      eκ (euclidFrameToPoly q) - c₀ ∈ S := fun q ↦ by
    change eκ.symm ((eκ (euclidFrameToPoly q) - c₀) + c₀) ∈ FrameOpenSet d j
    rw [sub_add_cancel, eκ.symm_apply_apply, ← range_euclidFrameToPoly]
    exact Set.mem_range_self q
  refine
    { toPartialDiffeomorph :=
        { toPartialEquiv :=
            { toFun := fun y ↦
                if hy : y ∈ S then
                  (euclidFrameDiffeomorph d j).symm ⟨eκ.symm (y + c₀), hy⟩
                else q₀
              invFun := fun q ↦ eκ (euclidFrameToPoly q) - c₀
              source := S
              target := Set.univ
              map_source' := fun _ _ ↦ Set.mem_univ _
              map_target' := fun q _ ↦ hinv_mem q
              left_inv' := fun y hy ↦ by
                simp only [hy, ↓reduceDIte]
                have h1 : euclidFrameToPoly
                    ((euclidFrameDiffeomorph d j).symm ⟨eκ.symm (y + c₀), hy⟩) =
                    eκ.symm (y + c₀) := by
                  rw [← coe_euclidFrameDiffeomorph]
                  exact congrArg Subtype.val
                    ((euclidFrameDiffeomorph d j).right_inv ⟨eκ.symm (y + c₀), hy⟩)
                rw [h1, eκ.apply_symm_apply, add_sub_cancel_right]
              right_inv' := fun q _ ↦ by
                have hq : eκ (euclidFrameToPoly q) - c₀ ∈ S := hinv_mem q
                have hmem : eκ.symm ((eκ (euclidFrameToPoly q) - c₀) + c₀) ∈ FrameOpenSet d j := hq
                have hif :
                    (if hy : eκ (euclidFrameToPoly q) - c₀ ∈ S then
                      (euclidFrameDiffeomorph d j).symm
                        ⟨eκ.symm ((eκ (euclidFrameToPoly q) - c₀) + c₀), hy⟩
                    else q₀) =
                    (euclidFrameDiffeomorph d j).symm
                      ⟨eκ.symm ((eκ (euclidFrameToPoly q) - c₀) + c₀), hmem⟩ :=
                  dite_eq_left hq
                rw [hif]
                apply (euclidFrameDiffeomorph d j).injective
                exact ((euclidFrameDiffeomorph d j).toEquiv.apply_symm_apply _).trans
                  (Subtype.ext (by
                    change (⟨eκ.symm (eκ (euclidFrameToPoly q) - c₀ + c₀), hmem⟩ :
                        FrameOpens d j).1 =
                      (euclidFrameDiffeomorph d j q : V)
                    rw [coe_euclidFrameDiffeomorph]
                    exact (congrArg eκ.symm (sub_add_cancel _ _)).trans
                      (eκ.symm_apply_apply _))) }
          open_source := hS_open
          open_target := isOpen_univ
          contMDiffOn_toFun := by
            let g : M_m → FrameOpens d j := fun y ↦
              if hy : y ∈ S then ⟨eκ.symm (y + c₀), hy⟩ else P₀
            have hg_eq : ∀ y (hy : y ∈ S),
                g y = ⟨eκ.symm (y + c₀), (hy : eκ.symm (y + c₀) ∈ FrameOpenSet d j)⟩ :=
              fun y hy ↦ dite_eq_left hy
            have hg_val : ContMDiffOn (𝓡 m) 𝓘(ℝ, V) ∞ (Subtype.val ∘ g) S := by
              have hsmooth : ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ (fun y : M_m ↦ eκ.symm (y + c₀)) :=
                (eκ.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff
              exact hsmooth.contMDiffOn.congr fun y hy ↦ by
                change (Subtype.val ∘ g) y = eκ.symm (y + c₀)
                rw [Function.comp_apply, hg_eq y hy]
            have hg : ContMDiffOn (𝓡 m) 𝓘(ℝ, V) ∞ g S :=
              (TauCeti.ContMDiffOn.subtypeVal_comp_iff (FrameOpens d j) _ S).mp hg_val
            exact ((euclidFrameDiffeomorph d j).symm.contMDiff.comp_contMDiffOn hg).congr
              fun y hy ↦ by
                change (if hy : y ∈ S then
                    (euclidFrameDiffeomorph d j).symm ⟨eκ.symm (y + c₀), hy⟩ else q₀) =
                  (euclidFrameDiffeomorph d j).symm (g y)
                rw [dite_eq_left hy, hg_eq y hy]
          contMDiffOn_invFun := by
            have hpoly : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
                (euclidFrameToPoly (d := d) (j := j)) := by
              have h1 : (euclidFrameToPoly (d := d) (j := j)) =
                  Subtype.val ∘ euclidFrameDiffeomorph d j := by
                ext q; rw [Function.comp_apply, coe_euclidFrameDiffeomorph]
              rw [h1]
              exact contMDiff_subtype_val.comp (euclidFrameDiffeomorph d j).contMDiff
            have hlin : ContMDiff 𝓘(ℝ, V) (𝓡 m) ∞ (fun v : V ↦ eκ v - c₀) :=
              (eκ.contDiff.sub contDiff_const).contMDiff
            exact (hlin.comp hpoly).contMDiffOn }
      zero_mem_source := h0S }

/-- **Section 9 (`R_κ(0_m) = q_0`, `main.tex` line 1128):** `iteratedFrameBaseChart` maps `0 ∈ ℝ^m`
to the canonical identity frame `J_E^j(id_E)`. -/
@[simp]
theorem iteratedFrameBaseChart_apply_zero (d j m : ℕ)
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    iteratedFrameBaseChart d j m κ 0 = jetFrameMk (j := j) (ReverseChartAtZero.id d) := by
  let eκ := κ.toContinuousLinearEquiv
  let q₀ : HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d)) :=
    jetFrameMk (j := j) (ReverseChartAtZero.id d)
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈
      (iteratedFrameBaseChart d j m κ).toPartialDiffeomorph.source :=
    (iteratedFrameBaseChart d j m κ).zero_mem_source
  apply (iteratedFrameBaseChart d j m κ).toPartialDiffeomorph.toPartialEquiv.symm.injOn
    ((iteratedFrameBaseChart d j m κ).toPartialDiffeomorph.toPartialEquiv.map_source h0)
    (Set.mem_univ q₀)
  rw [(iteratedFrameBaseChart d j m κ).toPartialDiffeomorph.toPartialEquiv.left_inv h0]
  change (0 : EuclideanSpace ℝ (Fin m)) = eκ (euclidFrameToPoly q₀) - eκ (euclidFrameToPoly q₀)
  rw [sub_self]

variable {d j i m : ℕ}
  {EX HX X : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IM : ModelWithCorners ℝ EX HX} [IM.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X]

/-- **Section 9 (`R_κ^λ = (F^j λ) ∘ R_κ ∈ R_{F^j X}^0`, `main.tex` lines 1129–1131):** Lift of a
reverse chart `r` on `X` to a reverse chart centered at `0 ∈ ℝ^m` on `F^j X`. -/
@[expose]
noncomputable def iteratedFrameLiftChart
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ReverseChartAtZero d IM X) :
    ReverseChartAtZero m 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      (HigherFrameBundle d j IM X) :=
  (iteratedFrameBaseChart d j m κ).postcomp
    (higherFramePartialDiffeomorph (d := d) (j := j) r.toPartialDiffeomorph
      (higherFramePreimage_nonempty (q := iteratedFrameBaseChart d j m κ 0) (by
        rw [iteratedFrameBaseChart_apply_zero, higherFrameProj_jetFrameMk,
          ReverseChartAtZero.id_apply]
        exact r.zero_mem_source)))
    (by
      rw [higherFramePartialDiffeomorph_source, Set.mem_preimage,
        iteratedFrameBaseChart_apply_zero, higherFrameProj_jetFrameMk, ReverseChartAtZero.id_apply]
      exact r.zero_mem_source)

@[simp]
theorem iteratedFrameLiftChart_apply_zero
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ReverseChartAtZero d IM X) :
    iteratedFrameLiftChart κ r 0 = jetFrameMk (j := j) r := by
  have h0 : higherFrameProj (iteratedFrameBaseChart d j m κ 0) ∈ r.toPartialDiffeomorph.source := by
    rw [iteratedFrameBaseChart_apply_zero, higherFrameProj_jetFrameMk, ReverseChartAtZero.id_apply]
    exact r.zero_mem_source
  change higherFramePartialDiffeomorph (d := d) (j := j) r.toPartialDiffeomorph
      (higherFramePreimage_nonempty h0) (iteratedFrameBaseChart d j m κ 0) =
    jetFrameMk (j := j) r
  rw [higherFramePartialDiffeomorph_apply r.toPartialDiffeomorph
      (higherFramePreimage_nonempty h0) h0,
    higherFrameMap_congr r.toPartialDiffeomorph (iteratedFrameBaseChart_apply_zero d j m κ) h0
      (by rw [higherFrameProj_jetFrameMk, ReverseChartAtZero.id_apply]; exact r.zero_mem_source),
    higherFrameMap_jetFrameMk r.toPartialDiffeomorph (ReverseChartAtZero.id d) r.zero_mem_source]
  exact Quotient.sound (AgreeToOrder.refl j 0 r.contMDiffAt_zero)

theorem coe_iteratedFrameLiftChart
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ReverseChartAtZero d IM X) :
    ⇑(iteratedFrameLiftChart κ r) =
      higherFramePartialDiffeomorph (d := d) (j := j) r.toPartialDiffeomorph
        (higherFramePreimage_nonempty (q := iteratedFrameBaseChart d j m κ 0) (by
          rw [iteratedFrameBaseChart_apply_zero, higherFrameProj_jetFrameMk,
            ReverseChartAtZero.id_apply]
          exact r.zero_mem_source)) ∘
        iteratedFrameBaseChart d j m κ :=
  rfl

/-- Evaluation of `iteratedFrameLiftChart κ r` on points whose projection lies in `r.source`. -/
theorem iteratedFrameLiftChart_apply
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ReverseChartAtZero d IM X) {y : EuclideanSpace ℝ (Fin m)}
    (hy : higherFrameProj (iteratedFrameBaseChart d j m κ y) ∈ r.toPartialDiffeomorph.source) :
    iteratedFrameLiftChart κ r y =
      higherFrameMap (d := d) (j := j) r.toPartialDiffeomorph
        (iteratedFrameBaseChart d j m κ y) hy := by
  rw [coe_iteratedFrameLiftChart, Function.comp_apply,
    higherFramePartialDiffeomorph_apply r.toPartialDiffeomorph _ hy]

/-- **Section 9 (Lemma 9.1, `main.tex` lines 1134–1155):** Two reverse
charts `r₁, r₂` on `X` agree to order `i + j` at `0 ∈ ℝ^d` if and only if their lifted charts
`iteratedFrameLiftChart κ r₁` and `iteratedFrameLiftChart κ r₂` on `F^j X` agree to order `i` at
`0 ∈ ℝ^m`. -/
theorem agreeToOrder_iff_iteratedFrameLiftChart
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r₁ r₂ : ReverseChartAtZero d IM X) :
    AgreeToOrder (𝓡 d) IM (i + j) 0 r₁ r₂ ↔
      AgreeToOrder (𝓡 m) 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i 0
        (iteratedFrameLiftChart κ r₁) (iteratedFrameLiftChart κ r₂) := by
  let Rκ := iteratedFrameBaseChart d j m κ
  have h0_Rκ : Rκ 0 = jetFrameMk (j := j) (ReverseChartAtZero.id d) :=
    iteratedFrameBaseChart_apply_zero d j m κ
  have hproj_Rκ : higherFrameProj (Rκ 0) = 0 := by
    rw [h0_Rκ, higherFrameProj_jetFrameMk, ReverseChartAtZero.id_apply]
  have hr₁0 : higherFrameProj (Rκ 0) ∈ r₁.toPartialDiffeomorph.source := by
    rw [hproj_Rκ]; exact r₁.zero_mem_source
  have hr₂0 : higherFrameProj (Rκ 0) ∈ r₂.toPartialDiffeomorph.source := by
    rw [hproj_Rκ]; exact r₂.zero_mem_source
  let Fr₁ := higherFramePartialDiffeomorph (d := d) (j := j) r₁.toPartialDiffeomorph
    (higherFramePreimage_nonempty hr₁0)
  let Fr₂ := higherFramePartialDiffeomorph (d := d) (j := j) r₂.toPartialDiffeomorph
    (higherFramePreimage_nonempty hr₂0)
  have hcomp :
      AgreeToOrder (𝓡 m) 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i 0
        (iteratedFrameLiftChart κ r₁) (iteratedFrameLiftChart κ r₂) ↔
      AgreeToOrder 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i (Rκ 0) Fr₁ Fr₂ :=
    agreeToOrder_comp_right_iff Rκ.toPartialDiffeomorph Rκ.zero_mem_source Fr₁ Fr₂
  have hred := agreeToOrderPartial_iff_higherFrameMap (d := d) (j := j) (i := i)
    (f := r₁.toPartialDiffeomorph) (φ := r₂.toPartialDiffeomorph) (q := Rκ 0)
  constructor
  · intro h
    have h' : AgreeToOrderPartial (𝓡 d) IM (i + j) (higherFrameProj (Rκ 0))
        r₁.toPartialDiffeomorph r₂.toPartialDiffeomorph := by
      rw [agreeToOrderPartial_def, hproj_Rκ]
      exact ⟨r₁.zero_mem_source, r₂.zero_mem_source, h⟩
    obtain ⟨_, _, h2⟩ := hred.mp h'
    rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
      higherFramePartialDiffeomorph_source, Set.mem_preimage, Set.mem_preimage] at h2
    exact hcomp.mpr h2.2.2
  · intro h
    have h2 : AgreeToOrderPartial 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) i (Rκ 0) Fr₁ Fr₂ := by
      rw [agreeToOrderPartial_def, higherFramePartialDiffeomorph_source,
        higherFramePartialDiffeomorph_source, Set.mem_preimage, Set.mem_preimage]
      exact ⟨hr₁0, hr₂0, hcomp.mp h⟩
    have h' := hred.mpr ⟨hr₁0, hr₂0, h2⟩
    rw [agreeToOrderPartial_def, hproj_Rκ] at h'
    exact h'.2.2

/-- **Section 9 (`Φ_{X, κ}^{i, j} : F^{i+j} X → F^i(F^j X)`, `main.tex` lines 1157–1160):**
Canonical inclusion sending `J_X^{i+j} r ↦ J_{F^j X}^i(R_κ^r)`. -/
@[expose]
noncomputable def iteratedFrameInclusion
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (q : HigherFrameBundle d (i + j) IM X) :
    HigherFrameBundle m i 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      (HigherFrameBundle d j IM X) :=
  Quotient.liftOn q
    (fun r ↦ jetFrameMk (j := i) (iteratedFrameLiftChart κ r))
    (fun r₁ r₂ hab ↦ Quotient.sound ((agreeToOrder_iff_iteratedFrameLiftChart κ r₁ r₂).mp hab))

@[simp]
theorem iteratedFrameInclusion_jetFrameMk
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ReverseChartAtZero d IM X) :
    iteratedFrameInclusion (i := i) κ (jetFrameMk (j := i + j) r) =
      jetFrameMk (j := i) (iteratedFrameLiftChart κ r) :=
  rfl

/-- **Section 9 (Lemma 9.2, `main.tex` lines 1157–1160):** Existence and
uniqueness of the map `Φ : F^{i+j} X → F^i(F^j X)` satisfying `Φ(J_X^{i+j} λ) = J_{F^j X}^i R_κ^λ`
for all `λ ∈ R_X^0`. -/
theorem existsUnique_iteratedFrameInclusion
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃! Φ : HigherFrameBundle d (i + j) IM X →
        HigherFrameBundle m i 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
          (HigherFrameBundle d j IM X),
      ∀ r : ReverseChartAtZero d IM X,
        Φ (jetFrameMk (j := i + j) r) = jetFrameMk (j := i) (iteratedFrameLiftChart κ r) := by
  refine ⟨iteratedFrameInclusion (i := i) κ, fun r ↦ iteratedFrameInclusion_jetFrameMk κ r, ?_⟩
  intro Φ hΦ
  funext q
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  exact hΦ r

/-- **Section 9 (Lemma 9.3, `main.tex` lines 1166–1170):** Any function
`Φ : F^{i+j} X → F^i(F^j X)` sending `J_X^{i+j} λ ↦ J_{F^j X}^i R_κ^λ` is injective. -/
theorem injective_iteratedFrameInclusion
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {Φ : HigherFrameBundle d (i + j) IM X →
      HigherFrameBundle m i 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d j IM X)}
    (hΦ : ∀ r : ReverseChartAtZero d IM X,
      Φ (jetFrameMk (j := i + j) r) = jetFrameMk (j := i) (iteratedFrameLiftChart κ r)) :
    Function.Injective Φ := by
  intro q₁ q₂ heq
  obtain ⟨r₁, rfl⟩ : ∃ r₁, jetFrameMk r₁ = q₁ := Quotient.inductionOn q₁ fun r₁ ↦ ⟨r₁, rfl⟩
  obtain ⟨r₂, rfl⟩ : ∃ r₂, jetFrameMk r₂ = q₂ := Quotient.inductionOn q₂ fun r₂ ↦ ⟨r₂, rfl⟩
  rw [hΦ r₁, hΦ r₂, jetFrameMk_eq_iff] at heq
  exact Quotient.sound ((agreeToOrder_iff_iteratedFrameLiftChart κ r₁ r₂).mpr heq)

/-- Injectivity of `iteratedFrameInclusion`. -/
theorem iteratedFrameInclusion_injective
    [FiniteDimensional ℝ EX] [IsManifold IM ∞ X]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Function.Injective
      (iteratedFrameInclusion (i := i) (EX := EX) (HX := HX) (X := X) (IM := IM) κ) :=
  injective_iteratedFrameInclusion (i := i) κ
    (Φ := iteratedFrameInclusion (i := i) (EX := EX) (HX := HX) (X := X) (IM := IM) κ)
    fun _ ↦ rfl

end Section9

/-! ### Section 10: Naturality of inclusion in iterated frame bundles -/

section Section10

variable {d j i m : ℕ}
  {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N]

/-- **Section 10 (`Π ∘ S = π`, `main.tex` lines 1205–1221):** Projecting
`iteratedFrameInclusion κ q` twice along `F^i(F^j M) → F^j M → M` recovers `higherFrameProj q`. -/
@[simp]
theorem higherFrameProj_higherFrameProj_iteratedFrameInclusion
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (q : HigherFrameBundle d (i + j) IM M) :
    higherFrameProj (higherFrameProj (iteratedFrameInclusion (i := i) κ q)) =
      higherFrameProj q := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [iteratedFrameInclusion_jetFrameMk, higherFrameProj_jetFrameMk,
    iteratedFrameLiftChart_apply_zero, higherFrameProj_jetFrameMk, higherFrameProj_jetFrameMk]

omit [IN.Boundaryless] in
/-- **Section 10 (`S^*(dom[F^i(F^j f)]) = dom[F^{i+j} f]`, `main.tex` lines 1222–1237):**
`q` lies in `dom[F^{i+j} f]` if and only if `iteratedFrameInclusion κ q` lies in
`dom[F^i(F^j f)]`. -/
theorem iteratedFrameInclusion_source_iff
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (f : PartialDiffeomorph IM IN M N ∞)
    (q : HigherFrameBundle d (i + j) IM M) :
    higherFrameProj q ∈ f.source ↔
      higherFrameProj (iteratedFrameInclusion (i := i) κ q) ∈
        higherFrameSource (d := d) (j := j) f := by
  change higherFrameProj q ∈ f.source ↔
    higherFrameProj (higherFrameProj (iteratedFrameInclusion (i := i) κ q)) ∈ f.source
  rw [higherFrameProj_higherFrameProj_iteratedFrameInclusion]

/-- **Section 10 (Lemma 10.1, `main.tex` lines 1194–1259):** Naturality of
`iteratedFrameInclusion` with respect to partial diffeomorphisms `f ∈ D_O^∞(M, N)`:
`(F^i(F^j f))(Φ_{M, κ}^{i, j}(q)) = Φ_{N, κ}^{i, j}((F^{i+j} f)(q))` for all `q` with
`π_M^{i+j}(q) ∈ dom[f]`. -/
theorem naturality_iteratedFrameInclusion_partial
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (f : PartialDiffeomorph IM IN M N ∞)
    {q : HigherFrameBundle d (i + j) IM M}
    (hq : higherFrameProj q ∈ f.source) :
    higherFrameMap (d := m) (j := i)
        (higherFramePartialDiffeomorph (d := d) (j := j) f
          (higherFramePreimage_nonempty
            (q := higherFrameProj (iteratedFrameInclusion (i := i) κ q))
            (by rwa [higherFrameProj_higherFrameProj_iteratedFrameInclusion])))
        (iteratedFrameInclusion (i := i) κ q)
        (by
          rw [higherFramePartialDiffeomorph_source, Set.mem_preimage,
            higherFrameProj_higherFrameProj_iteratedFrameInclusion]
          exact hq) =
      iteratedFrameInclusion (i := i) κ (higherFrameMap (d := d) (j := i + j) f q hq) := by
  obtain ⟨μ, rfl⟩ : ∃ μ, jetFrameMk μ = q := Quotient.inductionOn q fun μ ↦ ⟨μ, rfl⟩
  have hμ0 : μ 0 ∈ f.source := hq
  let φ : ReverseChartAtZero d IN N := μ.postcomp f hμ0
  have hq0_src : higherFrameProj (higherFrameProj (iteratedFrameInclusion (i := i) κ
      (jetFrameMk (j := i + j) μ))) ∈ f.source := by
    rwa [higherFrameProj_higherFrameProj_iteratedFrameInclusion]
  let f' := higherFramePartialDiffeomorph (d := d) (j := j) f
    (higherFramePreimage_nonempty hq0_src)
  have h0' : iteratedFrameLiftChart κ μ 0 ∈ f'.source := by
    rw [iteratedFrameLiftChart_apply_zero, higherFramePartialDiffeomorph_source, Set.mem_preimage,
      higherFrameProj_jetFrameMk]
    exact hμ0
  have hmap_src : higherFrameProj (iteratedFrameInclusion (i := i) κ
      (jetFrameMk (j := i + j) μ)) ∈ f'.source := by
    rw [higherFramePartialDiffeomorph_source, Set.mem_preimage,
      higherFrameProj_higherFrameProj_iteratedFrameInclusion]
    exact hμ0
  rw [higherFrameMap_congr f' (iteratedFrameInclusion_jetFrameMk κ μ) hmap_src
      (by rw [higherFrameProj_jetFrameMk]; exact h0'),
    higherFrameMap_jetFrameMk f' (iteratedFrameLiftChart κ μ) h0',
    higherFrameMap_jetFrameMk f μ hμ0, iteratedFrameInclusion_jetFrameMk]
  apply Quotient.sound
  have hev : ⇑((iteratedFrameLiftChart κ μ).postcomp f' h0') =ᶠ[𝓝 0]
      ⇑(iteratedFrameLiftChart κ φ) := by
    have hcont : ContinuousAt
        (fun y ↦ higherFrameProj (iteratedFrameLiftChart κ μ y)) 0 :=
      continuous_higherFrameProj.continuousAt.comp
        (iteratedFrameLiftChart κ μ).contMDiffAt_zero.continuousAt
    have h0_mem : higherFrameProj (iteratedFrameLiftChart κ μ 0) ∈ f.source := by
      rw [iteratedFrameLiftChart_apply_zero, higherFrameProj_jetFrameMk]; exact hμ0
    have h0_μ : higherFrameProj (iteratedFrameBaseChart d j m κ 0) ∈
        μ.toPartialDiffeomorph.source := by
      rw [iteratedFrameBaseChart_apply_zero, higherFrameProj_jetFrameMk,
        ReverseChartAtZero.id_apply]
      exact μ.zero_mem_source
    filter_upwards [(iteratedFrameLiftChart κ μ).toPartialDiffeomorph.open_source.mem_nhds
        (iteratedFrameLiftChart κ μ).zero_mem_source,
      hcont.preimage_mem_nhds (f.open_source.mem_nhds h0_mem)] with y hy_src hy_f
    let q_y := iteratedFrameBaseChart d j m κ y
    have hy_μ : higherFrameProj q_y ∈ μ.toPartialDiffeomorph.source := by
      have hy_lift : q_y ∈ (higherFramePartialDiffeomorph (d := d) (j := j)
          μ.toPartialDiffeomorph (higherFramePreimage_nonempty h0_μ)).source := hy_src.2
      rwa [higherFramePartialDiffeomorph_source, Set.mem_preimage] at hy_lift
    have hy_f' : μ.toPartialDiffeomorph (higherFrameProj q_y) ∈ f.source := by
      have h1 : higherFrameProj (iteratedFrameLiftChart κ μ y) ∈ f.source := hy_f
      rw [iteratedFrameLiftChart_apply κ μ hy_μ, higherFrameProj_higherFrameMap] at h1
      exact h1
    have h_lifted : higherFrameProj (higherFrameMap (d := d) (j := j) μ.toPartialDiffeomorph
        q_y hy_μ) ∈ f.source := by
      rw [higherFrameProj_higherFrameMap]; exact hy_f'
    have hy_φ : higherFrameProj q_y ∈ (μ.toPartialDiffeomorph.trans f).source :=
      (PartialDiffeomorph.trans_source μ.toPartialDiffeomorph f).symm ▸ ⟨hy_μ, hy_f'⟩
    have h_f'_eq : f' (iteratedFrameLiftChart κ μ y) =
        higherFrameMap (d := d) (j := j) f
          (higherFrameMap (d := d) (j := j) μ.toPartialDiffeomorph q_y hy_μ) h_lifted := by
      rw [higherFramePartialDiffeomorph_apply f (higherFramePreimage_nonempty hq0_src)
          (by rw [iteratedFrameLiftChart_apply κ μ hy_μ]; exact h_lifted)]
      exact higherFrameMap_congr f (iteratedFrameLiftChart_apply κ μ hy_μ) _ h_lifted
    change f' (iteratedFrameLiftChart κ μ y) = iteratedFrameLiftChart κ φ y
    rw [h_f'_eq, iteratedFrameLiftChart_apply κ φ hy_φ]
    exact (higherFrameMap_trans μ.toPartialDiffeomorph f hy_φ hy_μ h_lifted).symm
  exact (AgreeToOrder.refl i 0 (iteratedFrameLiftChart κ φ).contMDiffAt_zero).congr_of_eventuallyEq
    hev.symm Filter.EventuallyEq.rfl

/-- **Section 10 (Lemma 10.1, global diffeomorphism version):** Naturality of
`iteratedFrameInclusion` with respect to global `C^∞` diffeomorphisms `Φ : M ≃ₘ^∞ N`. -/
theorem naturality_iteratedFrameInclusion_diffeomorph
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N)
    (q : HigherFrameBundle d (i + j) IM M) :
    higherFrameDiffeomorph (d := m) (j := i) (higherFrameDiffeomorph (d := d) (j := j) Φ)
        (iteratedFrameInclusion (i := i) κ q) =
      iteratedFrameInclusion (i := i) κ (higherFrameDiffeomorph (d := d) (j := i + j) Φ q) := by
  have hpart := naturality_iteratedFrameInclusion_partial (i := i) κ
    (diffeoToPartialDiffeomorph Φ) (q := q) (Set.mem_univ _)
  have hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹'
      (diffeoToPartialDiffeomorph Φ).source).Nonempty :=
    higherFramePreimage_nonempty (q := higherFrameProj (iteratedFrameInclusion (i := i) κ q))
      (Set.mem_univ _)
  have h1 : diffeoToPartialDiffeomorph (higherFrameDiffeomorph (d := d) (j := j) Φ) =
      higherFramePartialDiffeomorph (d := d) (j := j) (diffeoToPartialDiffeomorph Φ) hsrc := by
    cases hA : diffeoToPartialDiffeomorph (higherFrameDiffeomorph (d := d) (j := j) Φ)
    cases hB : higherFramePartialDiffeomorph (d := d) (j := j)
      (diffeoToPartialDiffeomorph Φ) hsrc
    congr 1
    have hAB : (diffeoToPartialDiffeomorph
        (higherFrameDiffeomorph (d := d) (j := j) Φ)).toPartialEquiv =
        (higherFramePartialDiffeomorph (d := d) (j := j)
          (diffeoToPartialDiffeomorph Φ) hsrc).toPartialEquiv := by
      ext x
      · change higherFrameDiffeoMap Φ x =
          higherFramePartialDiffeomorph (d := d) (j := j) (diffeoToPartialDiffeomorph Φ) hsrc x
        rw [higherFramePartialDiffeomorph_apply _ hsrc (Set.mem_univ _),
          higherFrameDiffeoMap_eq_higherFrameMap]
      · change higherFrameDiffeoMap Φ.symm x =
          (higherFramePartialDiffeomorph (d := d) (j := j)
            (diffeoToPartialDiffeomorph Φ) hsrc).symm x
        rw [higherFramePartialDiffeomorph_symm_apply _ hsrc (Set.mem_univ _),
          higherFrameDiffeoMap_eq_higherFrameMap]
        rfl
      · simp
    rwa [hA, hB] at hAB
  have hcongr : ∀ {f₁ f₂ : PartialDiffeomorph
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d j IM M) (HigherFrameBundle d j IN N) ∞}
      (hf : f₁ = f₂)
      (h₁ : higherFrameProj (iteratedFrameInclusion (i := i) κ q) ∈ f₁.source)
      (h₂ : higherFrameProj (iteratedFrameInclusion (i := i) κ q) ∈ f₂.source),
      higherFrameMap (d := m) (j := i) f₁ (iteratedFrameInclusion (i := i) κ q) h₁ =
        higherFrameMap (d := m) (j := i) f₂ (iteratedFrameInclusion (i := i) κ q) h₂ := by
    rintro f₁ f₂ rfl h₁ h₂; rfl
  change higherFrameDiffeoMap (higherFrameDiffeomorph (d := d) (j := j) Φ)
      (iteratedFrameInclusion κ q) =
    iteratedFrameInclusion κ (higherFrameDiffeoMap Φ q)
  rw [higherFrameDiffeoMap_eq_higherFrameMap, higherFrameDiffeoMap_eq_higherFrameMap]
  exact (hcongr h1 (Set.mem_univ _) (by
    rw [higherFramePartialDiffeomorph_source, Set.mem_preimage,
      higherFrameProj_higherFrameProj_iteratedFrameInclusion]
    exact Set.mem_univ _)).trans hpart

/-- Equivariance of `iteratedFrameInclusion` under the prolonged action of any group `G` acting by
`C^∞` maps on `M`. -/
theorem iteratedFrameInclusion_smul
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    (κ : PolyMap d j (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]
    (g : G) (q : HigherFrameBundle d (i + j) IM M) :
    g • iteratedFrameInclusion (i := i) κ q = iteratedFrameInclusion (i := i) κ (g • q) := by
  have h1 : Diffeomorph.constSmul (M := HigherFrameBundle d j IM M)
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞ g =
      higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.constSmul IM ∞ g) := by
    ext q'
    exact (Diffeomorph.constSmul_apply g q').trans (smul_eq_higherFrameDiffeoMap g q')
  change higherFrameDiffeomorph (d := m) (j := i)
      (Diffeomorph.constSmul (M := HigherFrameBundle d j IM M)
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞ g)
      (iteratedFrameInclusion κ q) =
    iteratedFrameInclusion κ
      (higherFrameDiffeomorph (d := d) (j := i + j) (Diffeomorph.constSmul IM ∞ g) q)
  rw [h1]
  exact naturality_iteratedFrameInclusion_diffeomorph (i := i) κ (Diffeomorph.constSmul IM ∞ g) q

end Section10

end Papers.arxiv_1608_06595
