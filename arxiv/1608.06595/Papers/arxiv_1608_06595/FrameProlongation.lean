module

public import Papers.arxiv_1608_06595.FrameBundle
public import TauCeti.Geometry.Manifold.Algebra.SMul

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Functoriality, Principal Bundle Structure, and Section 8 Jet-Order Reduction

This module develops the functorial prolongations $F^j f$ of partial diffeomorphisms, smooth
actions of $G$ and right principal $H_d^j$-actions on $F^j M$, equivariant local trivializations
of the principal $H_d^j$-bundle $\pi_M^j : F^j M \to M$, local principal-bundle isomorphism
properties of $F^j f$, and the Section 8 jet-order reduction theorems.

## Main declarations

- `Papers.arxiv_1608_06595.higherFrameSource`,
  `Papers.arxiv_1608_06595.higherFrameTarget`,
  `Papers.arxiv_1608_06595.higherFrameMap`,
  `Papers.arxiv_1608_06595.higherFrameOpenDiffeomorph`,
  `Papers.arxiv_1608_06595.higherFramePartialDiffeomorph`,
  `Papers.arxiv_1608_06595.higherFramePartialDiffeomorph_trans`,
  `Papers.arxiv_1608_06595.higherFrameDiffeomorph`,
  `Papers.arxiv_1608_06595.higherFrameDiffeomorph_trans`: functorial lifts of partial
  diffeomorphisms and global diffeomorphisms to $F^j$.
- `Papers.arxiv_1608_06595.instMulActionHigherFrameBundle`,
  `Papers.arxiv_1608_06595.contMDiffConstSMul_higherFrameBundle`,
  `Papers.arxiv_1608_06595.contMDiffSMul_higherFrameBundle`: prolonged smooth left group actions
  on $F^j M$.
- `Papers.arxiv_1608_06595.instMulActionOppositeHigherFrameBundle`,
  `Papers.arxiv_1608_06595.contMDiff_op_smul_higherFrameBundle`,
  `Papers.arxiv_1608_06595.higherFrameDivision`,
  `Papers.arxiv_1608_06595.higherFrameLocalTriv`: free transitive fiberwise right $H_d^j$-action,
  equivariant local trivializations, and division map on $F^j M$.

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 2 (lines 510–556): functoriality
    (`Papers.arxiv_1608_06595.higherFrameMap`,
    `Papers.arxiv_1608_06595.higherFrameOpenDiffeomorph`,
    `Papers.arxiv_1608_06595.higherFramePartialDiffeomorph_trans`), principal $H_d^j$-bundle
    structure (`Papers.arxiv_1608_06595.higherFrameLocalTriv`,
    `Papers.arxiv_1608_06595.higherFrameDivision`), and local principal-bundle
    isomorphism properties of $F^j f$ (`Papers.arxiv_1608_06595.higherFramePartialDiffeomorph`,
    `Papers.arxiv_1608_06595.higherFrameMap_op_smul`).

## Formalization notes

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision), Section 2 (line 552): asserts
  $\pi_N^j((F^j f)(q)) = \pi_M^j(q)$ for all $q \in \mathrm{dom}[F^j f]$, omitting $f$ on the
  right-hand side
  (`Papers.arxiv_1608_06595.erratum_higherFrameProj_higherFrameMap_counterexample`).
  Repaired in `Papers.arxiv_1608_06595.higherFrameProj_higherFrameMap` to
  $\pi_N^j((F^j f)(q)) = f(\pi_M^j(q))$.
-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function MulOpposite Set Topology
open scoped ContDiff Manifold

/-! ### Functorial lifts of partial diffeomorphisms and diffeomorphisms -/

section Functoriality

variable {EL HL L EM HM M EN HN N : Type*}
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL} [IL.Boundaryless]
  [TopologicalSpace L] [ChartedSpace HL L]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N]

/-- The frame bundle `F^j(ℝ^d)` is always nonempty, witnessed by the identity reverse chart. -/
instance instNonemptyHigherFrameBundleEuclid (d j : ℕ) :
    Nonempty (HigherFrameBundle d j (𝓡 d) (EuclideanSpace ℝ (Fin d))) :=
  ⟨jetFrameMk (ReverseChartAtZero.id d)⟩

/-- Open domain `(π_M^j)⁻¹(f.source)` of the prolongation `F^j f` in `F^j M`. -/
@[expose]
def higherFrameSource {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    (f : PartialDiffeomorph IM IN M N ∞) :
    TopologicalSpace.Opens (HigherFrameBundle d j IM M) :=
  ⟨higherFrameProj ⁻¹' f.source, f.open_source.preimage continuous_higherFrameProj⟩

/-- Open codomain `(π_N^j)⁻¹(f.target)` of the prolongation `F^j f` in `F^j N`. -/
@[expose]
def higherFrameTarget {d j : ℕ}
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞) :
    TopologicalSpace.Opens (HigherFrameBundle d j IN N) :=
  ⟨higherFrameProj ⁻¹' f.target, f.open_target.preimage continuous_higherFrameProj⟩

/-- Functorial lift `F^j f : (π_M^j)⁻¹(f.source) → (π_N^j)⁻¹(f.target)` sending
`J_M^j r ↦ J_N^j (f ∘ r)` for any `q` with `higherFrameProj q ∈ f.source`. -/
@[expose]
noncomputable def higherFrameMap {d j : ℕ}
    (f : PartialDiffeomorph IM IN M N ∞)
    (q : HigherFrameBundle d j IM M) (hq : higherFrameProj q ∈ f.source) :
    HigherFrameBundle d j IN N :=
  let r₀ : ReverseChartAtZero d IM M := Quot.out q
  have hr₀ : r₀ 0 ∈ f.source := by
    have hout : jetFrameMk (j := j) r₀ = q := Quotient.out_eq q
    change higherFrameProj (jetFrameMk (j := j) r₀) ∈ f.source
    rw [hout]
    exact hq
  jetFrameMk (r₀.postcomp f hr₀)

omit [IN.Boundaryless] in
@[simp]
theorem higherFrameMap_jetFrameMk {d j : ℕ}
    (f : PartialDiffeomorph IM IN M N ∞) (r : ReverseChartAtZero d IM M) (hr : r 0 ∈ f.source) :
    higherFrameMap (j := j) f (jetFrameMk r) hr = jetFrameMk (r.postcomp f hr) := by
  let r₀ : ReverseChartAtZero d IM M := Quot.out (jetFrameMk (j := j) r)
  have hr₀_eq : jetFrameMk (j := j) r₀ = jetFrameMk (j := j) r := Quotient.out_eq _
  have hag := (jetFrameMk_eq_iff (j := j) r₀ r).mp hr₀_eq
  have hr₀ : r₀ 0 ∈ f.source := hag.apply_eq ▸ hr
  exact Quotient.sound (hag.comp_left (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hr₀)))

omit [IM.Boundaryless] [IN.Boundaryless] in
theorem higherFrameMap_congr {d j : ℕ}
    (f : PartialDiffeomorph IM IN M N ∞) {q₁ q₂ : HigherFrameBundle d j IM M}
    (hq : q₁ = q₂) (hq₁ : higherFrameProj q₁ ∈ f.source) (hq₂ : higherFrameProj q₂ ∈ f.source) :
    higherFrameMap (d := d) (j := j) f q₁ hq₁ = higherFrameMap (d := d) (j := j) f q₂ hq₂ := by
  subst hq; rfl

omit [IN.Boundaryless] in
theorem higherFrameProj_higherFrameMap {d j : ℕ}
    (f : PartialDiffeomorph IM IN M N ∞) {q : HigherFrameBundle d j IM M}
    (hq : higherFrameProj q ∈ f.source) :
    higherFrameProj (higherFrameMap (j := j) f q hq) = f (higherFrameProj q) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameMap_jetFrameMk f r hq]; rfl

omit [IN.Boundaryless] in
theorem higherFrameMap_eq_of_agreeToOrder {d j : ℕ}
    {f g : PartialDiffeomorph IM IN M N ∞} (q : HigherFrameBundle d j IM M)
    (hqf : higherFrameProj q ∈ f.source) (hqg : higherFrameProj q ∈ g.source)
    (hag : AgreeToOrder IM IN j (higherFrameProj q) f g) :
    higherFrameMap (j := j) f q hqf = higherFrameMap (j := j) g q hqg := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameMap_jetFrameMk f r hqf, higherFrameMap_jetFrameMk g r hqg]
  apply Quotient.sound
  exact AgreeToOrder.comp_right (f := f) (g := g) r.contMDiffAt_zero hag

omit [IN.Boundaryless] in
/-- Functoriality on compositions: on `higherFrameProj ⁻¹' (f.trans g).source`,
`F^j (f.trans g) = F^j g ∘ F^j f`. -/
theorem higherFrameMap_trans {d j : ℕ}
    (f : PartialDiffeomorph IL IM L M ∞) (g : PartialDiffeomorph IM IN M N ∞)
    {q : HigherFrameBundle d j IL L}
    (hqfg : higherFrameProj q ∈ (f.trans g).source)
    (hqf : higherFrameProj q ∈ f.source)
    (hqg : higherFrameProj (higherFrameMap (d := d) (j := j) f q hqf) ∈ g.source) :
    higherFrameMap (d := d) (j := j) (f.trans g) q hqfg =
      higherFrameMap (d := d) (j := j) g
        (higherFrameMap (d := d) (j := j) f q hqf) hqg := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  have h1 : higherFrameMap (d := d) (j := j) f (jetFrameMk r) hqf =
      jetFrameMk (r.postcomp f hqf) :=
    higherFrameMap_jetFrameMk f r hqf
  have hg2 : (r.postcomp f hqf) 0 ∈ g.source := by
    change f (higherFrameProj (jetFrameMk (j := j) r)) ∈ g.source
    rw [← higherFrameProj_higherFrameMap f hqf]
    exact hqg
  have h2 : higherFrameMap (d := d) (j := j) g
        (higherFrameMap (d := d) (j := j) f (jetFrameMk r) hqf) hqg =
      higherFrameMap (d := d) (j := j) g (jetFrameMk (r.postcomp f hqf)) hg2 :=
    higherFrameMap_congr g h1 hqg hg2
  rw [higherFrameMap_jetFrameMk (f.trans g) r hqfg, h2,
    higherFrameMap_jetFrameMk g (r.postcomp f hqf) hg2]
  exact Quotient.sound (AgreeToOrder.refl j 0 (r.postcomp (f.trans g) hqfg).contMDiffAt_zero)

/-- Functoriality on identities: `F^j (refl) = id`. -/
@[simp]
theorem higherFrameMap_diffeo_refl {d j : ℕ} (q : HigherFrameBundle d j IM M) :
    higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph (Diffeomorph.refl IM M ∞))
      q (mem_univ _) = q := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameMap_jetFrameMk _ r (mem_univ _)]
  exact Quotient.sound (AgreeToOrder.refl j 0 r.contMDiffAt_zero)

/-- Smoothness on `higherFrameProj ⁻¹' f.source` of any map agreeing there with
`higherFrameMap f`. -/
theorem contMDiffOn_of_eqOn_higherFrameMap {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    {F : HigherFrameBundle d j IM M → HigherFrameBundle d j IN N}
    (hF : ∀ q (hq : higherFrameProj q ∈ f.source), F q = higherFrameMap (d := d) (j := j) f q hq) :
    ContMDiffOn 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
      F (higherFrameProj ⁻¹' f.source) := by
  intro q₀ hq₀
  obtain ⟨r₀, rfl⟩ : ∃ r₀, jetFrameMk r₀ = q₀ := Quotient.inductionOn q₀ fun r₀ ↦ ⟨r₀, rfl⟩
  have hmem0 : r₀ 0 ∈ f.source := hq₀
  let r₁ : ReverseChartAtZero d IN N := r₀.postcomp f hmem0
  let p₀ := r₀ 0; let p₁ := f p₀
  let μN := r₁.toPartialDiffeomorph.symm
  have hp₁ : p₁ ∈ μN.source := r₁.toPartialDiffeomorph.toPartialEquiv.map_source r₁.zero_mem_source
  let μM := f.trans μN
  have hp₀_M : p₀ ∈ μM.source := ⟨hmem0, hp₁⟩
  let cM := frameOpenPartialHomeomorph (j := j) μM ⟨p₀, hp₀_M⟩
  let cN := frameOpenPartialHomeomorph (j := j) μN ⟨p₁, hp₁⟩
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  have hcM_mem : cM ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μM ⟨p₀, hp₀_M⟩)
  have hcN_mem : cN ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (HigherFrameBundle d j IN N) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μN ⟨p₁, hp₁⟩)
  have hcM_src : cM.source = higherFrameProj ⁻¹' μM.source :=
    frameOpenPartialHomeomorph_source μM ⟨p₀, hp₀_M⟩
  have hcN_src : cN.source = higherFrameProj ⁻¹' μN.source :=
    frameOpenPartialHomeomorph_source μN ⟨p₁, hp₁⟩
  have hq₀_cM : jetFrameMk (j := j) r₀ ∈ cM.source := by rw [hcM_src]; exact hp₀_M
  have hcomp_id : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (cN.symm ∘ cM) (jetFrameMk (j := j) r₀) := by
    have hP₀ : cM (jetFrameMk (j := j) r₀) ∈ cN.target := by
      have h1 := cM.map_source hq₀_cM
      rw [frameOpenPartialHomeomorph_target μM ⟨p₀, hp₀_M⟩] at h1
      rw [frameOpenPartialHomeomorph_target μN ⟨p₁, hp₁⟩]
      exact ⟨h1.1, h1.2.1⟩
    exact (contMDiffAt_symm_of_mem_maximalAtlas hcN_mem hP₀).comp _
      (contMDiffAt_of_mem_maximalAtlas hcM_mem hq₀_cM)
  refine hcomp_id.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hq₀
  filter_upwards [nhdsWithin_le_nhds (cM.open_source.mem_nhds hq₀_cM)] with q hq
  rw [hcM_src] at hq; have hq_μM : higherFrameProj q ∈ μM.source := hq
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [hF (jetFrameMk r) hq_μM.1, higherFrameMap_jetFrameMk f r hq_μM.1]
  have hEq : cM (jetFrameMk r) = cN (jetFrameMk (r.postcomp f hq_μM.1)) := by
    rw [frameOpenPartialHomeomorph_apply μM ⟨p₀, hp₀_M⟩ (jetFrameMk r),
      frameOpenPartialHomeomorph_apply μN ⟨p₁, hp₁⟩ (jetFrameMk (r.postcomp f hq_μM.1)),
      frameChartPartialEquiv_apply_jetFrameMk μM ⟨p₀, hp₀_M⟩ r hq_μM,
      frameChartPartialEquiv_apply_jetFrameMk μN ⟨p₁, hp₁⟩ (r.postcomp f hq_μM.1) hq_μM.2]
    rfl
  change jetFrameMk (r.postcomp f hq_μM.1) = cN.symm (cM (jetFrameMk r))
  rw [hEq, cN.left_inv (by rw [hcN_src]; exact hq_μM.2)]

/-- `F^j f` as an intrinsic `C^∞` diffeomorphism between the open subsets
`(π_M^j)⁻¹(f.source)` and `(π_N^j)⁻¹(f.target)`, requiring no nonemptiness assumptions. -/
@[expose]
noncomputable def higherFrameOpenDiffeomorph {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞) :
    higherFrameSource (d := d) (j := j) f ≃ₘ^∞⟮
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))),
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))⟯
    higherFrameTarget (d := d) (j := j) f where
  toFun q := ⟨higherFrameMap (d := d) (j := j) f q.1 q.2, by
    change higherFrameProj (higherFrameMap (d := d) (j := j) f q.1 q.2) ∈ f.target
    rw [higherFrameProj_higherFrameMap f q.2]
    exact f.toPartialEquiv.map_source q.2⟩
  invFun q := ⟨higherFrameMap (d := d) (j := j) f.symm q.1 q.2, by
    change higherFrameProj (higherFrameMap (d := d) (j := j) f.symm q.1 q.2) ∈ f.source
    rw [higherFrameProj_higherFrameMap f.symm q.2]
    exact f.toPartialEquiv.map_target q.2⟩
  left_inv q := by
    obtain ⟨q1, hq1⟩ := q
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q1 := Quotient.inductionOn q1 fun r ↦ ⟨r, rfl⟩
    apply Subtype.ext
    have h1 : higherFrameMap (d := d) (j := j) f (jetFrameMk r) hq1 =
        jetFrameMk (r.postcomp f hq1) :=
      higherFrameMap_jetFrameMk f r hq1
    have hm : higherFrameProj (higherFrameMap (d := d) (j := j) f (jetFrameMk r) hq1) ∈
        f.symm.source := by
      rw [higherFrameProj_higherFrameMap f hq1]
      exact f.toPartialEquiv.map_source hq1
    have h2 : higherFrameMap (d := d) (j := j) f.symm
          (higherFrameMap (d := d) (j := j) f (jetFrameMk r) hq1) hm =
        jetFrameMk ((r.postcomp f hq1).postcomp f.symm (f.toPartialEquiv.map_source hq1)) :=
      (higherFrameMap_congr f.symm h1 hm (f.toPartialEquiv.map_source hq1)).trans
        (higherFrameMap_jetFrameMk f.symm (r.postcomp f hq1) (f.toPartialEquiv.map_source hq1))
    refine h2.trans (Quotient.sound ?_)
    exact (AgreeToOrder.refl j 0 r.contMDiffAt_zero).congr_of_eventuallyEq
      (by filter_upwards [(r.contMDiffAt_zero.continuousAt).preimage_mem_nhds
            (f.open_source.mem_nhds hq1)] with x hx; exact (f.toPartialEquiv.left_inv hx).symm)
      Filter.EventuallyEq.rfl
  right_inv q := by
    obtain ⟨q1, hq1⟩ := q
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q1 := Quotient.inductionOn q1 fun r ↦ ⟨r, rfl⟩
    apply Subtype.ext
    have h1 : higherFrameMap (d := d) (j := j) f.symm (jetFrameMk r) hq1 =
        jetFrameMk (r.postcomp f.symm hq1) :=
      higherFrameMap_jetFrameMk f.symm r hq1
    have hm : higherFrameProj (higherFrameMap (d := d) (j := j) f.symm (jetFrameMk r) hq1) ∈
        f.source := by
      rw [higherFrameProj_higherFrameMap f.symm hq1]
      exact f.toPartialEquiv.map_target hq1
    have h2 : higherFrameMap (d := d) (j := j) f
          (higherFrameMap (d := d) (j := j) f.symm (jetFrameMk r) hq1) hm =
        jetFrameMk ((r.postcomp f.symm hq1).postcomp f (f.toPartialEquiv.map_target hq1)) :=
      (higherFrameMap_congr f h1 hm (f.toPartialEquiv.map_target hq1)).trans
        (higherFrameMap_jetFrameMk f (r.postcomp f.symm hq1) (f.toPartialEquiv.map_target hq1))
    refine h2.trans (Quotient.sound ?_)
    exact (AgreeToOrder.refl j 0 r.contMDiffAt_zero).congr_of_eventuallyEq
      (by filter_upwards [(r.contMDiffAt_zero.continuousAt).preimage_mem_nhds
            (f.open_target.mem_nhds hq1)] with x hx; exact (f.toPartialEquiv.right_inv hx).symm)
      Filter.EventuallyEq.rfl
  contMDiff_toFun q₀ := by
    classical
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (higherFrameTarget (d := d) (j := j) f) _).1
      (fun q ↦ ?_) q₀
    let F : HigherFrameBundle d j IM M → HigherFrameBundle d j IN N := fun q' ↦
      if hq' : higherFrameProj q' ∈ f.source then higherFrameMap f q' hq'
      else higherFrameMap f q₀.1 q₀.2
    have hF_cd : ContMDiffOn 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
        F (higherFrameProj ⁻¹' f.source) :=
      contMDiffOn_of_eqOn_higherFrameMap f fun q' hq' ↦ dite_eq_left hq'
    have hF_at := (hF_cd q.1 q.2).contMDiffAt
      ((f.open_source.preimage continuous_higherFrameProj).mem_nhds q.2)
    refine (hF_at.comp q contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q' ↦ ?_)
    have hq' : higherFrameProj q'.1 ∈ f.source := q'.2
    change higherFrameMap f q'.1 q'.2 =
      if hq'' : higherFrameProj q'.1 ∈ f.source then higherFrameMap f q'.1 hq''
      else higherFrameMap f q₀.1 q₀.2
    exact (dite_eq_left hq').symm
  contMDiff_invFun q₀ := by
    classical
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (higherFrameSource (d := d) (j := j) f) _).1
      (fun q ↦ ?_) q₀
    let F : HigherFrameBundle d j IN N → HigherFrameBundle d j IM M := fun q' ↦
      if hq' : higherFrameProj q' ∈ f.target then higherFrameMap f.symm q' hq'
      else higherFrameMap f.symm q₀.1 q₀.2
    have hF_cd : ContMDiffOn 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
        F (higherFrameProj ⁻¹' f.target) :=
      contMDiffOn_of_eqOn_higherFrameMap f.symm fun q' hq' ↦ dite_eq_left hq'
    have hF_at := (hF_cd q.1 q.2).contMDiffAt
      ((f.open_target.preimage continuous_higherFrameProj).mem_nhds q.2)
    refine (hF_at.comp q contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q' ↦ ?_)
    have hq' : higherFrameProj q'.1 ∈ f.target := q'.2
    change higherFrameMap f.symm q'.1 q'.2 =
      if hq'' : higherFrameProj q'.1 ∈ f.target then higherFrameMap f.symm q'.1 hq''
      else higherFrameMap f.symm q₀.1 q₀.2
    exact (dite_eq_left hq').symm

@[simp]
theorem coe_higherFrameOpenDiffeomorph {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞) (q : higherFrameSource (d := d) (j := j) f) :
    ((higherFrameOpenDiffeomorph (d := d) (j := j) f q : HigherFrameBundle d j IN N)) =
      higherFrameMap (d := d) (j := j) f q.1 q.2 :=
  rfl

omit [IM.Boundaryless] [IN.Boundaryless] in
/-- Any frame `q` with `higherFrameProj q ∈ f.source` witnesses nonemptiness of
`higherFrameProj ⁻¹' f.source`. -/
theorem higherFramePreimage_nonempty {d j : ℕ}
    {f : PartialDiffeomorph IM IN M N ∞} {q : HigherFrameBundle d j IM M}
    (hq : higherFrameProj q ∈ f.source) :
    (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty :=
  ⟨q, hq⟩

/-- For `f : PartialDiffeomorph IM IN M N ∞` with `(higherFrameProj ⁻¹' f.source).Nonempty`,
`F^j f` packaged as an ambient `PartialDiffeomorph` between `F^j M` and `F^j N` with source
`higherFrameProj ⁻¹' f.source` and target `higherFrameProj ⁻¹' f.target`. -/
@[expose]
noncomputable def higherFramePartialDiffeomorph {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    (hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty) :
    PartialDiffeomorph 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      (HigherFrameBundle d j IM M) (HigherFrameBundle d j IN N) ∞ :=
  { toPartialEquiv :=
      { toFun := fun q ↦
          @dite _ (higherFrameProj q ∈ f.source) (Classical.propDecidable _)
            (higherFrameMap f q) (fun _ ↦ higherFrameMap f hsrc.some hsrc.some_mem)
        invFun := fun q ↦
          @dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
            (higherFrameMap f.symm q) (fun _ ↦ hsrc.some)
        source := higherFrameProj ⁻¹' f.source
        target := higherFrameProj ⁻¹' f.target
        map_source' := fun q hq ↦ by
          have hq' : higherFrameProj q ∈ f.source := hq
          change (@dite _ (higherFrameProj q ∈ f.source) (Classical.propDecidable _)
            (higherFrameMap f q) _) ∈ higherFrameProj ⁻¹' f.target
          rw [dite_eq_left hq']
          change higherFrameProj (higherFrameMap f q hq') ∈ f.target
          rw [higherFrameProj_higherFrameMap f hq']
          exact f.toPartialEquiv.map_source hq
        map_target' := fun q hq ↦ by
          have hq' : higherFrameProj q ∈ f.symm.source := hq
          change (@dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
            (higherFrameMap f.symm q) _) ∈ higherFrameProj ⁻¹' f.source
          rw [dite_eq_left hq']
          change higherFrameProj (higherFrameMap f.symm q hq') ∈ f.source
          rw [higherFrameProj_higherFrameMap f.symm hq']
          exact f.toPartialEquiv.map_target hq
        left_inv' := fun q hq ↦ by
          have hq' : higherFrameProj q ∈ f.source := hq
          have h1 : @dite _ (higherFrameProj q ∈ f.source) (Classical.propDecidable _)
              (higherFrameMap f q) (fun _ ↦ higherFrameMap f hsrc.some hsrc.some_mem) =
            higherFrameMap f q hq' := dite_eq_left hq'
          have htgt : higherFrameProj (higherFrameMap f q hq') ∈ f.symm.source := by
            rw [higherFrameProj_higherFrameMap f hq']
            exact f.toPartialEquiv.map_source hq
          have hmem : higherFrameProj
              (@dite _ (higherFrameProj q ∈ f.source) (Classical.propDecidable _)
                (higherFrameMap f q) (fun _ ↦ higherFrameMap f hsrc.some hsrc.some_mem)) ∈
              f.symm.source := by
            rw [h1]; exact htgt
          change (@dite _ (higherFrameProj _ ∈ f.symm.source) (Classical.propDecidable _)
            (higherFrameMap f.symm _) _) = q
          rw [dite_eq_left hmem, higherFrameMap_congr f.symm h1 hmem htgt]
          exact congrArg Subtype.val
            ((higherFrameOpenDiffeomorph (d := d) (j := j) f).left_inv ⟨q, hq'⟩)
        right_inv' := fun q hq ↦ by
          have hq' : higherFrameProj q ∈ f.symm.source := hq
          have h1 : @dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
              (higherFrameMap f.symm q) (fun _ ↦ hsrc.some) =
            higherFrameMap f.symm q hq' := dite_eq_left hq'
          have hsrc' : higherFrameProj (higherFrameMap f.symm q hq') ∈ f.source := by
            rw [higherFrameProj_higherFrameMap f.symm hq']
            exact f.toPartialEquiv.map_target hq
          have hmem : higherFrameProj
              (@dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
                (higherFrameMap f.symm q) (fun _ ↦ hsrc.some)) ∈
              f.source := by
            rw [h1]; exact hsrc'
          change (@dite _ (higherFrameProj _ ∈ f.source) (Classical.propDecidable _)
            (higherFrameMap f _) _) = q
          rw [dite_eq_left hmem, higherFrameMap_congr f h1 hmem hsrc']
          exact congrArg Subtype.val
            ((higherFrameOpenDiffeomorph (d := d) (j := j) f).right_inv ⟨q, hq'⟩) }
    open_source := f.open_source.preimage continuous_higherFrameProj
    open_target := f.open_target.preimage continuous_higherFrameProj
    contMDiffOn_toFun := by
      refine contMDiffOn_of_eqOn_higherFrameMap f fun q hq ↦ ?_
      exact dite_eq_left hq
    contMDiffOn_invFun := by
      refine contMDiffOn_of_eqOn_higherFrameMap f.symm fun q hq ↦ ?_
      have hq' : higherFrameProj q ∈ f.symm.source := hq
      change (@dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
        (higherFrameMap f.symm q) _) = _
      exact dite_eq_left hq' }

@[simp] theorem higherFramePartialDiffeomorph_source {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    (hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty) :
    (higherFramePartialDiffeomorph (d := d) (j := j) f hsrc).source =
      higherFrameProj ⁻¹' f.source := rfl

@[simp] theorem higherFramePartialDiffeomorph_target {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    (hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty) :
    (higherFramePartialDiffeomorph (d := d) (j := j) f hsrc).target =
      higherFrameProj ⁻¹' f.target := rfl

@[simp] theorem higherFramePartialDiffeomorph_apply {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    (hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty)
    {q : HigherFrameBundle d j IM M} (hq : higherFrameProj q ∈ f.source) :
    higherFramePartialDiffeomorph (d := d) (j := j) f hsrc q = higherFrameMap f q hq :=
  dite_eq_left hq

theorem higherFramePartialDiffeomorph_symm_apply {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IM IN M N ∞)
    (hsrc : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' f.source).Nonempty)
    {q : HigherFrameBundle d j IN N} (hq : higherFrameProj q ∈ f.target) :
    (higherFramePartialDiffeomorph (d := d) (j := j) f hsrc).symm q =
      higherFrameMap f.symm q hq := by
  have hq' : higherFrameProj q ∈ f.symm.source := hq
  change (@dite _ (higherFrameProj q ∈ f.symm.source) (Classical.propDecidable _)
    (higherFrameMap f.symm q) _) = _
  exact dite_eq_left hq'

/-- Functoriality of `higherFramePartialDiffeomorph` on compositions (`F^j(g ∘ f) = F^j g ∘ F^j f`
as partial diffeomorphisms on their domains, expressed via `PartialEquiv.EqOnSource` `≈`, which
gives equality of `source`, `target`, forward maps on `source`, and inverse maps on `target`). -/
theorem higherFramePartialDiffeomorph_trans {d j : ℕ}
    [FiniteDimensional ℝ EL] [IsManifold IL ∞ L] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (f : PartialDiffeomorph IL IM L M ∞) (g : PartialDiffeomorph IM IN M N ∞)
    (hf : (higherFrameProj (d := d) (j := j) (IM := IL) (M := L) ⁻¹' f.source).Nonempty)
    (hg : (higherFrameProj (d := d) (j := j) (IM := IM) (M := M) ⁻¹' g.source).Nonempty)
    (hfg : (higherFrameProj (d := d) (j := j) (IM := IL) (M := L) ⁻¹'
      (f.trans g).source).Nonempty) :
    (higherFramePartialDiffeomorph (d := d) (j := j) (f.trans g) hfg).toPartialEquiv ≈
      ((higherFramePartialDiffeomorph (d := d) (j := j) f hf).trans
        (higherFramePartialDiffeomorph (d := d) (j := j) g hg)).toPartialEquiv := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · ext q
    simp only [higherFramePartialDiffeomorph_source, PartialDiffeomorph.trans_source,
      Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨hf1, hg1⟩ ↦ ⟨hf1, ?_⟩, fun ⟨hf1, hg1⟩ ↦ ⟨hf1, ?_⟩⟩
    · rw [higherFramePartialDiffeomorph_apply f hf hf1, higherFrameProj_higherFrameMap f hf1]
      exact hg1
    · rw [higherFramePartialDiffeomorph_apply f hf hf1, higherFrameProj_higherFrameMap f hf1] at hg1
      exact hg1
  · rw [higherFramePartialDiffeomorph_source, Set.mem_preimage] at hq
    have hq1 : higherFrameProj q ∈ f.source := (PartialDiffeomorph.trans_source f g ▸ hq).1
    have hq2 : f (higherFrameProj q) ∈ g.source := (PartialDiffeomorph.trans_source f g ▸ hq).2
    have hq2' : higherFrameProj (higherFrameMap (d := d) (j := j) f q hq1) ∈ g.source := by
      rw [higherFrameProj_higherFrameMap f hq1]
      exact hq2
    rw [higherFramePartialDiffeomorph_apply (f.trans g) hfg hq,
      PartialDiffeomorph.coe_trans, Function.comp_apply,
      higherFramePartialDiffeomorph_apply f hf hq1,
      higherFramePartialDiffeomorph_apply g hg hq2']
    exact higherFrameMap_trans f g hq hq1 hq2'

/-- Totalized functorial lift of a global diffeomorphism `Φ : M ≃ₘ^∞⟮IM, IN⟯ N` to `F^j M → F^j N`
without requiring any nonempty assumption on `N`. -/
@[expose]
noncomputable def higherFrameDiffeoMap {d j : ℕ} (Φ : M ≃ₘ^∞⟮IM, IN⟯ N)
    (q : HigherFrameBundle d j IM M) : HigherFrameBundle d j IN N :=
  Quotient.liftOn q
    (fun r ↦ jetFrameMk (r.postcomp (diffeoToPartialDiffeomorph Φ) (mem_univ _)))
    (fun _ _ hab ↦ Quotient.sound (hab.comp_left Φ.contMDiff.contMDiffAt))

omit [IN.Boundaryless] in
@[simp]
theorem higherFrameDiffeoMap_jetFrameMk {d j : ℕ} (Φ : M ≃ₘ^∞⟮IM, IN⟯ N)
    (r : ReverseChartAtZero d IM M) :
    higherFrameDiffeoMap (j := j) Φ (jetFrameMk r) =
      jetFrameMk (r.postcomp (diffeoToPartialDiffeomorph Φ) (mem_univ _)) := rfl

omit [IN.Boundaryless] in
theorem higherFrameDiffeoMap_eq_higherFrameMap {d j : ℕ}
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) (q : HigherFrameBundle d j IM M) :
    higherFrameDiffeoMap (d := d) (j := j) Φ q =
      higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph Φ) q (mem_univ _) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameDiffeoMap_jetFrameMk, higherFrameMap_jetFrameMk _ r (mem_univ _)]

omit [IN.Boundaryless] in
@[simp]
theorem higherFrameProj_higherFrameDiffeoMap {d j : ℕ} (Φ : M ≃ₘ^∞⟮IM, IN⟯ N)
    (q : HigherFrameBundle d j IM M) :
    higherFrameProj (higherFrameDiffeoMap (j := j) Φ q) = Φ (higherFrameProj q) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩; rfl

/-- Functorial lift `F^j Φ : F^j M ≃ₘ^∞ F^j N` of a `C^∞` diffeomorphism `Φ : M ≃ₘ^∞ N`. -/
@[expose]
noncomputable def higherFrameDiffeomorph {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) :
    HigherFrameBundle d j IM M ≃ₘ^∞⟮
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))),
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))⟯
    HigherFrameBundle d j IN N where
  toFun := higherFrameDiffeoMap Φ
  invFun := higherFrameDiffeoMap Φ.symm
  left_inv q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    simp only [higherFrameDiffeoMap_jetFrameMk]; apply Quotient.sound
    have hev : (⇑(diffeoToPartialDiffeomorph Φ.symm) ∘ (⇑(diffeoToPartialDiffeomorph Φ) ∘ r)) = r :=
      funext fun x ↦ by simp
    change AgreeToOrder (𝓡 d) IM j 0
      (⇑(diffeoToPartialDiffeomorph Φ.symm) ∘ (⇑(diffeoToPartialDiffeomorph Φ) ∘ r)) r
    rw [hev]; exact AgreeToOrder.refl j 0 r.contMDiffAt_zero
  right_inv q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    simp only [higherFrameDiffeoMap_jetFrameMk]; apply Quotient.sound
    have hev : (⇑(diffeoToPartialDiffeomorph Φ) ∘ (⇑(diffeoToPartialDiffeomorph Φ.symm) ∘ r)) = r :=
      funext fun x ↦ by simp
    change AgreeToOrder (𝓡 d) IN j 0
      (⇑(diffeoToPartialDiffeomorph Φ) ∘ (⇑(diffeoToPartialDiffeomorph Φ.symm) ∘ r)) r
    rw [hev]; exact AgreeToOrder.refl j 0 r.contMDiffAt_zero
  contMDiff_toFun := fun q₀ ↦
    ((contMDiffOn_of_eqOn_higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph Φ)
      fun q _ ↦ higherFrameDiffeoMap_eq_higherFrameMap Φ q) q₀ (mem_univ _)).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))
  contMDiff_invFun := fun q₀ ↦
    ((contMDiffOn_of_eqOn_higherFrameMap (d := d) (j := j) (diffeoToPartialDiffeomorph Φ.symm)
      fun q _ ↦ higherFrameDiffeoMap_eq_higherFrameMap Φ.symm q) q₀ (mem_univ _)).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))

@[simp] theorem higherFrameDiffeomorph_jetFrameMk {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) (r : ReverseChartAtZero d IM M) :
    higherFrameDiffeomorph (j := j) Φ (jetFrameMk r) =
      jetFrameMk (r.postcomp (diffeoToPartialDiffeomorph Φ) (mem_univ _)) := rfl

@[simp] theorem higherFrameDiffeomorph_symm {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) :
    (higherFrameDiffeomorph (d := d) (j := j) Φ).symm = higherFrameDiffeomorph Φ.symm := rfl

@[simp] theorem higherFrameProj_higherFrameDiffeomorph {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (Φ : M ≃ₘ^∞⟮IM, IN⟯ N) (q : HigherFrameBundle d j IM M) :
    higherFrameProj (higherFrameDiffeomorph (j := j) Φ q) = Φ (higherFrameProj q) :=
  higherFrameProj_higherFrameDiffeoMap Φ q

@[simp] theorem higherFrameDiffeomorph_refl {d j : ℕ}
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] :
    higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.refl IM M ∞) =
      Diffeomorph.refl 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d j IM M) ∞ := by
  ext q; obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  rw [higherFrameDiffeomorph_jetFrameMk]
  exact Quotient.sound (AgreeToOrder.refl j 0 r.contMDiffAt_zero)

theorem higherFrameDiffeomorph_trans {d j : ℕ} [FiniteDimensional ℝ EL] [IsManifold IL ∞ L]
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
    (Φ : L ≃ₘ^∞⟮IL, IM⟯ M) (Ψ : M ≃ₘ^∞⟮IM, IN⟯ N) :
    higherFrameDiffeomorph (d := d) (j := j) (Φ.trans Ψ) =
      (higherFrameDiffeomorph Φ).trans (higherFrameDiffeomorph Ψ) := by
  ext q; obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  change higherFrameDiffeomorph (Φ.trans Ψ) (jetFrameMk r) =
    higherFrameDiffeomorph Ψ (higherFrameDiffeomorph Φ (jetFrameMk r))
  simp only [higherFrameDiffeomorph_jetFrameMk]
  exact Quotient.sound (AgreeToOrder.refl j 0
    (r.postcomp (diffeoToPartialDiffeomorph (Φ.trans Ψ)) (mem_univ _)).contMDiffAt_zero)

end Functoriality

/-! ### Prolonged left group actions and principal `JetGroup` bundle structure -/

section SmoothActionsAndPrincipal

variable {d j : ℕ} {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] [TopologicalSpace M] [ChartedSpace HM M]

/-- Induced action of a group `G` acting by `C^∞` maps (`ContMDiffConstSMul IM ∞ G M`) on
`HigherFrameBundle d j IM M` via `g • J_M^j r = J_M^j (g • r)`. -/
noncomputable instance instMulActionHigherFrameBundle
    (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M] :
    MulAction G (HigherFrameBundle d j IM M) where
  smul g q := higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ g) q
  one_smul q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    change higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ (1 : G)) (jetFrameMk r) = jetFrameMk r
    rw [higherFrameDiffeoMap_jetFrameMk]
    have hev : (⇑(diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ (1 : G))) ∘ r) = r :=
      funext fun x ↦ by simp
    exact Quotient.sound (by
      change AgreeToOrder (𝓡 d) IM j 0
        (⇑(diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ (1 : G))) ∘ r) r
      rw [hev]; exact AgreeToOrder.refl j 0 r.contMDiffAt_zero)
  mul_smul g₁ g₂ q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    change higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ (g₁ * g₂)) (jetFrameMk r) =
      higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ g₁)
        (higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ g₂) (jetFrameMk r))
    simp only [higherFrameDiffeoMap_jetFrameMk]
    have h12 : (⇑(diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ (g₁ * g₂))) ∘ r) =
        ⇑((r.postcomp (diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ g₂))
          (mem_univ _)).postcomp (diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ g₁))
          (mem_univ _)) := funext fun x ↦ by
      change (Diffeomorph.constSmul IM ∞ (g₁ * g₂)) (r x) =
        (Diffeomorph.constSmul IM ∞ g₁) ((Diffeomorph.constSmul IM ∞ g₂) (r x))
      simp only [Diffeomorph.constSmul_apply, mul_smul]
    exact Quotient.sound (by
      change AgreeToOrder (𝓡 d) IM j 0
        (⇑(diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ (g₁ * g₂))) ∘ r) _
      rw [h12]
      exact AgreeToOrder.refl j 0 ((r.postcomp
        (diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ g₂)) (mem_univ _)).postcomp
        (diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ g₁)) (mem_univ _)).contMDiffAt_zero)

@[simp] theorem smul_eq_higherFrameDiffeoMap
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]
    (g : G) (q : HigherFrameBundle d j IM M) :
    g • q = higherFrameDiffeoMap (Diffeomorph.constSmul IM ∞ g) q := rfl

theorem higherFrameProj_smul
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]
    (g : G) (q : HigherFrameBundle d j IM M) :
    higherFrameProj (g • q) = g • higherFrameProj q := by
  rw [smul_eq_higherFrameDiffeoMap, higherFrameProj_higherFrameDiffeoMap,
    Diffeomorph.constSmul_apply]

/-- If `G` acts by `C^∞` maps on `M`, then `G` acts by `C^∞` maps on `F^j M`. -/
instance contMDiffConstSMul_higherFrameBundle
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M] :
    ContMDiffConstSMul 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
      G (HigherFrameBundle d j IM M) where
  contMDiff_const_smul g := by
    have hsm : (fun q : HigherFrameBundle d j IM M ↦ g • q) =
        higherFrameDiffeomorph (Diffeomorph.constSmul IM ∞ g) :=
      funext fun q ↦ smul_eq_higherFrameDiffeoMap g q
    rw [hsm]; exact (higherFrameDiffeomorph (Diffeomorph.constSmul IM ∞ g)).contMDiff

private lemma frameChartPartialEquiv_smul_eq
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]
    (μ₀ μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (hμ₀ : μ₀.source.Nonempty) (hμ : μ.source.Nonempty)
    (g : G) {q : HigherFrameBundle d j IM M}
    (hq₀ : higherFrameProj q ∈ μ₀.source) (hgq : g • higherFrameProj q ∈ μ.source) :
    taylorPolyMap j (fun x ↦ μ (g • μ₀.symm
        ((frameChartPartialEquiv (j := j) μ₀ hμ₀ q).eval x))) 0 =
      frameChartPartialEquiv (j := j) μ hμ (g • q) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  have hr0 : r 0 ∈ μ₀.source := hq₀
  have hgr : g • r 0 ∈ μ.source := hgq
  let fg := diffeoToPartialDiffeomorph (Diffeomorph.constSmul (M := M) IM ∞ g)
  have hgr0 : (r.postcomp fg (mem_univ _)) 0 ∈ μ.source := by
    change (Diffeomorph.constSmul (M := M) IM ∞ g) (r 0) ∈ μ.source
    rw [Diffeomorph.constSmul_apply]; exact hgr
  rw [frameChartPartialEquiv_apply_jetFrameMk μ₀ hμ₀ r hr0,
    smul_eq_higherFrameDiffeoMap, higherFrameDiffeoMap_jetFrameMk,
    frameChartPartialEquiv_apply_jetFrameMk μ hμ (r.postcomp fg (mem_univ _)) hgr0]
  let rE := r.postcomp μ₀ hr0
  have hcd_r : ContDiffAt ℝ j rE 0 :=
    (reverseChart_euclid_contDiffAt_zero rE).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_T : ContDiffAt ℝ j (taylorPolyMap j rE 0).eval 0 :=
    (taylorPolyMap j rE 0).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hag_T : AgreeToOrderEuclid j 0 (taylorPolyMap j rE 0).eval rE :=
    taylorPolyMap_agreeToOrder j hcd_r
  have hψ_at : ContDiffAt ℝ j (fun y ↦ μ (g • μ₀.symm y)) (rE 0) := by
    have hc1 : ContMDiffAt (𝓡 d) IM ∞ μ₀.symm (μ₀ (r 0)) :=
      μ₀.symm.contMDiffOn.contMDiffAt
        (μ₀.open_target.mem_nhds (μ₀.toPartialEquiv.map_source hr0))
    have hc2 : ContMDiffAt (𝓡 d) IM ∞ (fun y ↦ g • μ₀.symm y) (μ₀ (r 0)) :=
      (contMDiff_const_smul (I := IM) (n := ∞) g).contMDiffAt.comp (μ₀ (r 0)) hc1
    have hcomp_s : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun y ↦ μ (g • μ₀.symm y)) (μ₀ (r 0)) :=
      (μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds hgr)).comp_of_eq hc2
        (by change g • μ₀.toPartialEquiv.symm (μ₀ (r 0)) = g • r 0
            rw [μ₀.toPartialEquiv.left_inv hr0])
    exact (contMDiffAt_iff_contDiffAt.mp hcomp_s).of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_at' : ContDiffAt ℝ j (fun y ↦ μ (g • μ₀.symm y)) ((taylorPolyMap j rE 0).eval 0) := by
    rw [hag_T.apply_eq]; exact hψ_at
  have h1 := AgreeToOrderEuclid.comp_left hcd_T hcd_r hψ_at' hag_T
  have hev_μ₀ : (μ ∘ (r.postcomp fg (mem_univ _))) =ᶠ[𝓝 0]
      ((fun y ↦ μ (g • μ₀.symm y)) ∘ rE) := by
    filter_upwards [(r.contMDiffAt_zero.continuousAt).preimage_mem_nhds
      (μ₀.open_source.mem_nhds hr0)] with x hx
    change μ ((Diffeomorph.constSmul IM ∞ g) (r x)) = μ (g • μ₀.toPartialEquiv.symm (μ₀ (r x)))
    rw [Diffeomorph.constSmul_apply, μ₀.toPartialEquiv.left_inv hx]
  exact taylorPolyMap_congr_of_agreeToOrder j (hψ_at'.comp 0 hcd_T)
    ((hψ_at.comp 0 hcd_r).congr_of_eventuallyEq hev_μ₀)
    (h1.congr_of_eventuallyEq Filter.EventuallyEq.rfl hev_μ₀.symm)

private lemma contDiffAt_coordinateDeriv_slice {P A : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : P × EuclideanSpace ℝ (Fin d) → A} {p₀ : P} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ ∞ g (p₀, x₀)) (w : List (Fin d)) :
    ContDiffAt ℝ ∞
      (fun q : P × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.coordinateDeriv w (fun x ↦ g (q.1, x)) q.2) (p₀, x₀) := by
  induction w with
  | nil => simpa using hg
  | cons i is ih =>
    have ih' : ContDiffAt ℝ ∞
        (Function.uncurry fun (q : P × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ↦
          TauCeti.coordinateDeriv is (fun x ↦ g (q.1, x)) y) ((p₀, x₀), x₀) :=
      ih.comp ((p₀, x₀), x₀)
        ((contDiffAt_fst.comp ((p₀, x₀), x₀) contDiffAt_fst).prodMk contDiffAt_snd)
    have hfd : ContDiffAt ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ TauCeti.coordinateDeriv is (fun x ↦ g (q.1, x)) y) q.2) (p₀, x₀) :=
      ih'.fderiv contDiffAt_snd (by simp)
    simpa [TauCeti.coordinateDeriv_cons] using hfd.clm_apply contDiffAt_const

private lemma contMDiffAt_smul_chart_helper
    {EG HG G : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [LieGroup IG ∞ G] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [MulAction G M] [ContMDiffSMul IG IM ∞ G M]
    (g₀ : G) (r₀ : ReverseChartAtZero d IM M)
    (μ₀ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (hp₀ : r₀ 0 ∈ μ₀.source)
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (hp₁ : g₀ • r₀ 0 ∈ μ.source) :
    ContDiffAt ℝ ∞
      (fun p : EG × PolyMap d j (EuclideanSpace ℝ (Fin d)) ↦
        taylorPolyMap j (fun x ↦ μ ((extChartAt IG g₀).symm p.1 • μ₀.symm (p.2.eval x))) 0)
      (extChartAt IG g₀ g₀,
        frameOpenPartialHomeomorph (j := j) μ₀ ⟨r₀ 0, hp₀⟩ (jetFrameMk r₀)) := by
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d)); let E := EuclideanSpace ℝ (Fin d)
  let φG := extChartAt IG g₀; let c₀ := frameOpenPartialHomeomorph (j := j) μ₀ ⟨r₀ 0, hp₀⟩
  let P₀ : V := c₀ (jetFrameMk (j := j) r₀)
  have hev0 : P₀.eval 0 = μ₀ (r₀ 0) := by
    change (frameOpenPartialHomeomorph (j := j) μ₀ ⟨r₀ 0, hp₀⟩ (jetFrameMk r₀)).eval 0 = μ₀ (r₀ 0)
    rw [frameOpenPartialHomeomorph_apply μ₀ ⟨r₀ 0, hp₀⟩]
    exact eval_zero_frameChartPartialEquiv μ₀ ⟨r₀ 0, hp₀⟩ (q := jetFrameMk (j := j) r₀) hp₀
  have hcomp_cd : ContDiffAt ℝ ∞
      (fun q : (EG × V) × E ↦ μ (φG.symm q.1.1 • μ₀.symm (q.1.2.eval q.2))) ((φG g₀, P₀), 0) := by
    have hq11 : ContMDiffAt 𝓘(ℝ, (EG × V) × E) 𝓘(ℝ, EG) ∞
        (fun q : (EG × V) × E ↦ q.1.1) ((φG g₀, P₀), 0) :=
      ((contDiffAt_fst (𝕜 := ℝ) (E := EG) (F := V)).comp ((φG g₀, P₀), (0 : E))
        (contDiffAt_fst (𝕜 := ℝ) (E := EG × V) (F := E))).contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℝ, (EG × V) × E) IG ∞
        (fun q : (EG × V) × E ↦ φG.symm q.1.1) ((φG g₀, P₀), 0) :=
      ((contMDiffOn_extChartAt_symm (I := IG) g₀).contMDiffAt
        ((isOpen_extChartAt_target g₀).mem_nhds (mem_extChartAt_target g₀))).comp
        ((φG g₀, P₀), 0) hq11
    have h2 : ContMDiffAt 𝓘(ℝ, (EG × V) × E) IM ∞
        (fun q : (EG × V) × E ↦ μ₀.symm (q.1.2.eval q.2)) ((φG g₀, P₀), 0) :=
      (μ₀.symm.contMDiffOn.contMDiffAt
        (μ₀.open_target.mem_nhds (hev0 ▸ μ₀.toPartialEquiv.map_source hp₀))).comp _
        (PolyMap.contDiff_eval_uncurry.contDiffAt.comp ((φG g₀, P₀), (0 : E))
          (((contDiffAt_snd (𝕜 := ℝ) (E := EG) (F := V)).comp ((φG g₀, P₀), (0 : E))
            (contDiffAt_fst (𝕜 := ℝ) (E := EG × V) (F := E))).prodMk
            (contDiffAt_snd (𝕜 := ℝ) (E := EG × V) (F := E)))).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp
      ((μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds hp₁)).comp_of_eq (h1.smul h2)
        (by simp [φG.left_inv (mem_extChartAt_source g₀), hev0, μ₀.toPartialEquiv.left_inv hp₀]))
  let eV : V ≃L[ℝ] (MultiIndexLe d j → E) :=
    (PolyMap.coeffEquiv (d := d) (j := j) (W := E)).toContinuousLinearEquiv
  refine eV.comp_contDiffAt_iff.mp (contDiffAt_pi.mpr fun α ↦ ?_)
  have hslice : ContDiffAt ℝ ∞ (fun p : EG × V ↦ (multiFactorial α.1 : ℝ)⁻¹ •
      TauCeti.coordinateDeriv (multiIndexWord α.1)
        (fun x ↦ μ (φG.symm p.1 • μ₀.symm (p.2.eval x))) 0) (φG g₀, P₀) :=
    ((contDiffAt_coordinateDeriv_slice hcomp_cd (multiIndexWord α.1)).comp
      (φG g₀, P₀) (contDiffAt_id.prodMk contDiffAt_const)).const_smul (multiFactorial α.1 : ℝ)⁻¹
  refine hslice.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  change (taylorPolyMap j (fun x ↦ μ (φG.symm p.1 • μ₀.symm (p.2.eval x))) 0).coeff α = _
  rw [taylorPolyMap_zero_coeff, multiIndexPartial_def]

/-- If a `C^∞` Lie group `G` acts jointly `C^∞`-smoothly on `M`, then the prolonged action
on `F^j M` is jointly `C^∞`-smooth (`ContMDiffSMul`). -/
theorem contMDiffSMul_higherFrameBundle
    {EG HG G : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [LieGroup IG ∞ G] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [MulAction G M] [ContMDiffSMul IG IM ∞ G M] :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    ContMDiffSMul IG 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
      G (HigherFrameBundle d j IM M) := by
  let _ : ContMDiffConstSMul IM ∞ G M :=
    ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
  refine ⟨?_⟩
  let _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  rintro ⟨g₀, q₀⟩
  obtain ⟨r₀, rfl⟩ : ∃ r₀, jetFrameMk r₀ = q₀ := Quotient.inductionOn q₀ fun r₀ ↦ ⟨r₀, rfl⟩
  let p₀ := r₀ 0; let p₁ := g₀ • p₀
  let r₁ := r₀.postcomp (diffeoToPartialDiffeomorph (Diffeomorph.constSmul IM ∞ g₀)) (mem_univ _)
  let μ := r₁.toPartialDiffeomorph.symm
  have hp₁ : p₁ ∈ μ.source := by
    have h1 : (r₁.toPartialDiffeomorph) 0 ∈ r₁.toPartialDiffeomorph.target :=
      r₁.toPartialDiffeomorph.toPartialEquiv.map_source r₁.zero_mem_source
    change (Diffeomorph.constSmul IM ∞ g₀) (r₀ 0) ∈ μ.source at h1
    rwa [Diffeomorph.constSmul_apply] at h1
  have hμ₁ : μ.source.Nonempty := ⟨p₁, hp₁⟩
  let c := frameOpenPartialHomeomorph (j := j) μ hμ₁
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ hμ₁)
  let μ₀ := r₀.toPartialDiffeomorph.symm
  have hp₀ : p₀ ∈ μ₀.source :=
    r₀.toPartialDiffeomorph.toPartialEquiv.map_source r₀.zero_mem_source
  have hμ₀ : μ₀.source.Nonempty := ⟨p₀, hp₀⟩
  let c₀ := frameOpenPartialHomeomorph (j := j) μ₀ hμ₀
  have hc₀_mem : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ₀ hμ₀)
  have hc₀_src : c₀.source = higherFrameProj ⁻¹' μ₀.source :=
    frameOpenPartialHomeomorph_source μ₀ hμ₀
  have hc_src : c.source = higherFrameProj ⁻¹' μ.source :=
    frameOpenPartialHomeomorph_source μ hμ₁
  have hq₀_c₀ : jetFrameMk (j := j) r₀ ∈ c₀.source := by rw [hc₀_src]; exact hp₀
  have hgq₀_c : g₀ • jetFrameMk (j := j) r₀ ∈ c.source := by
    rw [hc_src, Set.mem_preimage, higherFrameProj_smul]; exact hp₁
  have hnhds : { p : G × HigherFrameBundle d j IM M |
      p.1 • higherFrameProj p.2 ∈ μ.source ∧ higherFrameProj p.2 ∈ μ₀.source } ∈
      𝓝 (g₀, jetFrameMk (j := j) r₀) :=
    Filter.inter_mem
      (((continuous_fst.smul (continuous_higherFrameProj.comp continuous_snd)).continuousAt
        (x := (g₀, jetFrameMk (j := j) r₀))).preimage_mem_nhds (μ.open_source.mem_nhds hp₁))
      (((continuous_higherFrameProj.comp continuous_snd).continuousAt
        (x := (g₀, jetFrameMk (j := j) r₀))).preimage_mem_nhds (μ₀.open_source.mem_nhds hp₀))
  let φG := extChartAt IG g₀
  let Φ_cd : EG × V → V := fun p ↦
    taylorPolyMap j (fun x ↦ μ (φG.symm p.1 • μ₀.symm (p.2.eval x))) 0
  have hpoly_cd : ContDiffAt ℝ ∞ Φ_cd (φG g₀, c₀ (jetFrameMk (j := j) r₀)) :=
    contMDiffAt_smul_chart_helper (j := j) (IG := IG) g₀ r₀ μ₀ hp₀ μ hp₁
  have hφG_at : ContMDiffAt IG 𝓘(ℝ, EG) ∞ φG g₀ :=
    (contMDiffOn_extChartAt (x := g₀)).contMDiffAt
      ((chartAt HG g₀).open_source.mem_nhds (mem_chart_source HG g₀))
  have hc₀_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c₀ (jetFrameMk (j := j) r₀) :=
    contMDiffAt_of_mem_maximalAtlas hc₀_mem hq₀_c₀
  have hfst : ContMDiffAt (IG.prod 𝓘(ℝ, V)) 𝓘(ℝ, EG) ∞
      (fun p : G × HigherFrameBundle d j IM M ↦ φG p.1) (g₀, jetFrameMk (j := j) r₀) :=
    hφG_at.comp (g₀, jetFrameMk (j := j) r₀) contMDiffAt_fst
  have hsnd : ContMDiffAt (IG.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun p : G × HigherFrameBundle d j IM M ↦ c₀ p.2) (g₀, jetFrameMk (j := j) r₀) :=
    hc₀_at.comp (g₀, jetFrameMk (j := j) r₀) contMDiffAt_snd
  have hpair : ContMDiffAt (IG.prod 𝓘(ℝ, V)) 𝓘(ℝ, EG × V) ∞
      (fun p : G × HigherFrameBundle d j IM M ↦ (φG p.1, c₀ p.2))
      (g₀, jetFrameMk (j := j) r₀) := hfst.prodMk_space hsnd
  have hchart_at : ContMDiffAt (IG.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun p : G × HigherFrameBundle d j IM M ↦ Φ_cd (φG p.1, c₀ p.2))
      (g₀, jetFrameMk (j := j) r₀) :=
    ContMDiffAt.comp (g := Φ_cd) (f := fun p : G × HigherFrameBundle d j IM M ↦ (φG p.1, c₀ p.2))
      (g₀, jetFrameMk (j := j) r₀) hpoly_cd.contMDiffAt hpair
  have hval0 : Φ_cd (φG g₀, c₀ (jetFrameMk (j := j) r₀)) =
      c (g₀ • jetFrameMk (j := j) r₀) := by
    dsimp only [Φ_cd, c₀, c]
    rw [frameOpenPartialHomeomorph_apply μ₀ hμ₀, frameOpenPartialHomeomorph_apply μ hμ₁,
      φG.left_inv (mem_extChartAt_source g₀)]
    exact frameChartPartialEquiv_smul_eq μ₀ μ hμ₀ hμ₁ g₀ hp₀ hp₁
  have hfinal := (contMDiffAt_symm_of_mem_maximalAtlas hc_mem
    (hval0 ▸ c.map_source hgq₀_c)).comp_of_eq hchart_at hval0
  refine hfinal.congr_of_eventuallyEq ?_
  have hφG_nhds :=
    (continuous_fst.continuousAt (x := (g₀, jetFrameMk (j := j) r₀))).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := IG) g₀).mem_nhds (mem_extChartAt_source (I := IG) g₀))
  filter_upwards [hnhds, hφG_nhds] with ⟨g, q⟩ ⟨hgq, hq₀⟩ hg_φ
  have hgq_c : g • q ∈ c.source := by
    rw [hc_src, Set.mem_preimage, higherFrameProj_smul]; exact hgq
  have hval : Φ_cd (φG g, c₀ q) = c (g • q) := by
    dsimp only [Φ_cd, c₀, c]
    rw [frameOpenPartialHomeomorph_apply μ₀ hμ₀, frameOpenPartialHomeomorph_apply μ hμ₁,
      φG.left_inv hg_φ]
    exact frameChartPartialEquiv_smul_eq μ₀ μ hμ₀ hμ₁ g hq₀ hgq
  exact (c.left_inv hgq_c).symm.trans (congrArg c.symm hval.symm)

/-- Fiberwise right `JetGroup d j`-action on `HigherFrameBundle d j IM M` given by
`(J_M^j r) • (J_d^j η) = J_M^j (r ∘ η)`, encoded via `MulOpposite` (`MulOpposite.op h • q`). -/
noncomputable instance instMulActionOppositeHigherFrameBundle :
    MulAction (JetGroup d j)ᵐᵒᵖ (HigherFrameBundle d j IM M) where
  smul h q :=
    Quotient.liftOn₂ h.unop q
      (fun η r ↦ jetFrameMk (η.1.postcomp r.toPartialDiffeomorph
        (by rw [η.2]; exact r.zero_mem_source)))
      (fun η₁ r₁ η₂ r₂ hη hr ↦ Quotient.sound (by
        change AgreeToOrder (𝓡 d) IM j 0 (r₁ ∘ η₁.1) (r₂ ∘ η₂.1)
        have hη' : AgreeToOrder (𝓡 d) (𝓡 d) j 0 η₁.1 η₂.1 := hη
        have hr' : AgreeToOrder (𝓡 d) IM j (η₂.1 0) r₁ r₂ := by rw [η₂.2]; exact hr
        have hleft := hη'.comp_left (r₁.toPartialDiffeomorph.contMDiffOn.contMDiffAt
          (r₁.toPartialDiffeomorph.open_source.mem_nhds
            (by rw [η₁.2]; exact r₁.zero_mem_source)))
        have hright := hr'.comp_right η₂.1.contMDiffAt_zero
        exact hleft.trans hright))
  one_smul q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    apply Quotient.sound
    change AgreeToOrder (𝓡 d) IM j 0 (r ∘ ReverseChartAtZero.id d) r
    rw [ReverseChartAtZero.coe_id, Function.comp_id]
    exact AgreeToOrder.refl j 0 r.contMDiffAt_zero
  mul_smul h₁ h₂ q := by
    obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
    induction h₁ using MulOpposite.rec' with | h k₁ =>
    induction h₂ using MulOpposite.rec' with | h k₂ =>
    obtain ⟨η₁, rfl⟩ : ∃ η₁, jetGroupMk η₁ = k₁ := Quotient.inductionOn k₁ fun η₁ ↦ ⟨η₁, rfl⟩
    obtain ⟨η₂, rfl⟩ : ∃ η₂, jetGroupMk η₂ = k₂ := Quotient.inductionOn k₂ fun η₂ ↦ ⟨η₂, rfl⟩
    apply Quotient.sound
    exact AgreeToOrder.refl j 0
      ((originChartMul η₂ η₁).1.postcomp r.toPartialDiffeomorph
        (by rw [(originChartMul η₂ η₁).2]; exact r.zero_mem_source)).contMDiffAt_zero

omit [IM.Boundaryless] in
@[simp] theorem op_jetGroupMk_smul (η : OriginPreservingChart d) (r : ReverseChartAtZero d IM M) :
    MulOpposite.op (jetGroupMk (j := j) η) • jetFrameMk (j := j) r =
      jetFrameMk (η.1.postcomp r.toPartialDiffeomorph (by rw [η.2]; exact r.zero_mem_source)) :=
  rfl

omit [IM.Boundaryless] in
@[simp] theorem higherFrameProj_op_smul (h : JetGroup d j) (q : HigherFrameBundle d j IM M) :
    higherFrameProj (MulOpposite.op h • q) = higherFrameProj q := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η, jetGroupMk η = h := Quotient.inductionOn h fun η ↦ ⟨η, rfl⟩
  rw [op_jetGroupMk_smul, higherFrameProj_jetFrameMk, ReverseChartAtZero.coe_postcomp,
    Function.comp_apply, η.2, higherFrameProj_jetFrameMk]

private lemma agreeToOrder_reverseChart_symm
    {r₁ r₁' : ReverseChartAtZero d IM M} (h : AgreeToOrder (𝓡 d) IM j 0 r₁ r₁') :
    AgreeToOrder IM (𝓡 d) j (r₁ 0) r₁.toPartialDiffeomorph.symm r₁'.toPartialDiffeomorph.symm := by
  have h10 : r₁ 0 = r₁' 0 := h.apply_eq
  let φ₁ := r₁.toPartialDiffeomorph; let φ₁' := r₁'.toPartialDiffeomorph
  have hmem0 : (r₁ 0 : M) ∈ φ₁.symm.source := φ₁.toPartialEquiv.map_source r₁.zero_mem_source
  have hmem0' : (r₁ 0 : M) ∈ φ₁'.symm.source :=
    h10 ▸ φ₁'.toPartialEquiv.map_source r₁'.zero_mem_source
  have hinv_0 : φ₁'.symm (r₁ 0) = 0 := by
    rw [h10]; exact φ₁'.toPartialEquiv.left_inv r₁'.zero_mem_source
  have hcomp := (hinv_0 ▸ (h.comp_left (φ₁.symm.contMDiffOn.contMDiffAt
    (φ₁.open_target.mem_nhds hmem0)))).comp_right
    (φ₁'.symm.contMDiffOn.contMDiffAt (φ₁'.open_target.mem_nhds hmem0'))
  have hev1 : ((φ₁.symm ∘ r₁) ∘ φ₁'.symm) =ᶠ[𝓝 (r₁ 0)] φ₁'.symm := by
    filter_upwards [(φ₁'.symm.contMDiffOn.contMDiffAt
      (φ₁'.open_target.mem_nhds hmem0')).continuousAt.preimage_mem_nhds
      (hinv_0 ▸ φ₁.open_source.mem_nhds r₁.zero_mem_source)] with y hy
    exact φ₁.toPartialEquiv.left_inv hy
  have hev2 : ((φ₁.symm ∘ r₁') ∘ φ₁'.symm) =ᶠ[𝓝 (r₁ 0)] φ₁.symm := by
    filter_upwards [φ₁'.open_target.mem_nhds hmem0'] with y hy
    change φ₁.symm (φ₁'.toPartialEquiv (φ₁'.toPartialEquiv.symm y)) = φ₁.symm y
    rw [φ₁'.toPartialEquiv.right_inv hy]
  exact (hcomp.congr_of_eventuallyEq hev1 hev2).symm

/-- Division map on a fiber of `HigherFrameBundle d j IM M`: for `q₁, q₂` over the same base point
`π_M^j q₁ = π_M^j q₂`, returns the unique `h ∈ H_d^j` such that `q₁ • h = q₂`. -/
noncomputable def higherFrameDivision {q₁ q₂ : HigherFrameBundle d j IM M}
    (_ : higherFrameProj q₁ = higherFrameProj q₂) : JetGroup d j := by
  classical
  exact Quotient.liftOn₂ q₁ q₂
    (fun r₁ r₂ ↦ if h : r₁ 0 = r₂ 0 then
      jetGroupMk ⟨⟨r₂.toPartialDiffeomorph.trans r₁.toPartialDiffeomorph.symm,
        ⟨r₂.zero_mem_source, by
          change r₂ 0 ∈ r₁.toPartialDiffeomorph.target
          rw [← h]; exact r₁.toPartialDiffeomorph.toPartialEquiv.map_source r₁.zero_mem_source⟩⟩,
        by change r₁.toPartialDiffeomorph.toPartialEquiv.symm (r₂ 0) = 0
           rw [← h, r₁.toPartialDiffeomorph.toPartialEquiv.left_inv r₁.zero_mem_source]⟩
      else 1)
    (fun r₁ r₂ r₁' r₂' hr₁ hr₂ ↦ by
      have h10 : r₁ 0 = r₁' 0 := hr₁.apply_eq; have h20 : r₂ 0 = r₂' 0 := hr₂.apply_eq
      by_cases h12 : r₁ 0 = r₂ 0
      · have h12' : r₁' 0 = r₂' 0 := h10.symm.trans (h12.trans h20)
        rw [dite_eq_left h12, dite_eq_left h12']; apply Quotient.sound
        change AgreeToOrder (𝓡 d) (𝓡 d) j 0
          (r₁.toPartialDiffeomorph.symm ∘ r₂) (r₁'.toPartialDiffeomorph.symm ∘ r₂')
        exact ((h12 ▸ agreeToOrder_reverseChart_symm hr₁).comp_right r₂.contMDiffAt_zero).trans
          (hr₂.comp_left (r₁'.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt
            (r₁'.toPartialDiffeomorph.open_target.mem_nhds (by
              rw [h20, ← h12']
              exact r₁'.toPartialDiffeomorph.toPartialEquiv.map_source r₁'.zero_mem_source))))
      · rw [dite_eq_right h12, dite_eq_right (fun heq ↦ h12 (h10.trans (heq.trans h20.symm)))])

theorem op_higherFrameDivision_smul {q₁ q₂ : HigherFrameBundle d j IM M}
    (hp : higherFrameProj q₁ = higherFrameProj q₂) :
    MulOpposite.op (higherFrameDivision hp) • q₁ = q₂ := by
  classical
  obtain ⟨r₁, rfl⟩ : ∃ r₁, jetFrameMk r₁ = q₁ := Quotient.inductionOn q₁ fun r₁ ↦ ⟨r₁, rfl⟩
  obtain ⟨r₂, rfl⟩ : ∃ r₂, jetFrameMk r₂ = q₂ := Quotient.inductionOn q₂ fun r₂ ↦ ⟨r₂, rfl⟩
  have h12 : r₁ 0 = r₂ 0 := hp
  change MulOpposite.op (if h : r₁ 0 = r₂ 0 then _ else 1) • jetFrameMk r₁ = jetFrameMk r₂
  rw [dite_eq_left h12, op_jetGroupMk_smul]; apply Quotient.sound
  have hev : (r₁ ∘ (r₁.toPartialDiffeomorph.symm ∘ r₂)) =ᶠ[𝓝 0] r₂ := by
    filter_upwards [(r₂.contMDiffAt_zero.continuousAt).preimage_mem_nhds
      (r₁.toPartialDiffeomorph.open_target.mem_nhds
        (h12 ▸ r₁.toPartialDiffeomorph.toPartialEquiv.map_source r₁.zero_mem_source))] with x hx
    exact r₁.toPartialDiffeomorph.toPartialEquiv.right_inv hx
  exact (AgreeToOrder.refl j 0 r₂.contMDiffAt_zero).congr_of_eventuallyEq hev.symm
    Filter.EventuallyEq.rfl

theorem op_smul_eq_iff {q : HigherFrameBundle d j IM M} {h₁ h₂ : JetGroup d j} :
    MulOpposite.op h₁ • q = MulOpposite.op h₂ • q ↔ h₁ = h₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  obtain ⟨η₁, rfl⟩ : ∃ η₁, jetGroupMk η₁ = h₁ := Quotient.inductionOn h₁ fun η₁ ↦ ⟨η₁, rfl⟩
  obtain ⟨η₂, rfl⟩ : ∃ η₂, jetGroupMk η₂ = h₂ := Quotient.inductionOn h₂ fun η₂ ↦ ⟨η₂, rfl⟩
  rw [op_jetGroupMk_smul, op_jetGroupMk_smul, jetFrameMk_eq_iff] at h; apply Quotient.sound
  change AgreeToOrder (𝓡 d) (𝓡 d) j 0 η₁.1 η₂.1
  have hcomp := (h : AgreeToOrder (𝓡 d) IM j 0 (r ∘ η₁.1) (r ∘ η₂.1)).comp_left
    (r.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt
      (r.toPartialDiffeomorph.open_target.mem_nhds (by
        change r (η₁.1 0) ∈ r.toPartialDiffeomorph.target
        rw [η₁.2]; exact r.toPartialDiffeomorph.toPartialEquiv.map_source r.zero_mem_source)))
  have hev : ∀ η : OriginPreservingChart d, (r.toPartialDiffeomorph.symm ∘ (r ∘ η.1)) =ᶠ[𝓝 0] η.1 :=
    fun η ↦ by
      filter_upwards [(η.1.contMDiffAt_zero.continuousAt).preimage_mem_nhds
        (η.2.symm ▸ r.toPartialDiffeomorph.open_source.mem_nhds r.zero_mem_source)] with x hx
      exact r.toPartialDiffeomorph.toPartialEquiv.left_inv hx
  exact hcomp.congr_of_eventuallyEq (hev η₁) (hev η₂)

private lemma frameChartPartialEquiv_op_smul_eq
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞) (hμ : μ.source.Nonempty)
    {q : HigherFrameBundle d j IM M} (hq : higherFrameProj q ∈ μ.source) (h : JetGroup d j) :
    PolyMap.polyComp (frameChartPartialEquiv (j := j) μ hμ q)
        (posCoeffToPolyMap d j (jetGroupToModel h)) =
      frameChartPartialEquiv (j := j) μ hμ (MulOpposite.op h • q) := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η, jetGroupMk η = h := Quotient.inductionOn h fun η ↦ ⟨η, rfl⟩
  have hr0 : r 0 ∈ μ.source := hq
  let rη := η.1.postcomp r.toPartialDiffeomorph (by rw [η.2]; exact r.zero_mem_source)
  have hrη0 : rη 0 ∈ μ.source := by change r (η.1 0) ∈ μ.source; rw [η.2]; exact hr0
  rw [op_jetGroupMk_smul, frameChartPartialEquiv_apply_jetFrameMk μ hμ r hr0,
    frameChartPartialEquiv_apply_jetFrameMk μ hμ rη hrη0, jetGroupToModel_mk]
  have hcdη : ContDiffAt ℝ j η.1 0 :=
    (reverseChart_euclid_contDiffAt_zero η.1).of_le (WithTop.coe_le_coe.mpr le_top)
  have ht0 : (taylorPolyMap j η.1 0).eval 0 = 0 := by
    rw [(taylorPolyMap_agreeToOrder j hcdη).apply_eq, η.2]
  rw [posCoeffToPolyMap_polyMapToPosCoeff_of_eval_zero ht0, PolyMap.polyComp_def]
  have hcd_μr0 : ContDiffAt ℝ j (μ ∘ r) 0 :=
    (contMDiffAt_iff_contDiffAt.mp
      ((μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds hr0)).comp 0 r.contMDiffAt_zero)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_μr : ContDiffAt ℝ j (μ ∘ r) (η.1 0) := by rw [η.2]; exact hcd_μr0
  have hcd_P0 : ContDiffAt ℝ j (taylorPolyMap j (μ ∘ r) 0).eval 0 :=
    (taylorPolyMap j (μ ∘ r) 0).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_P_η : ContDiffAt ℝ j (taylorPolyMap j (μ ∘ r) 0).eval (η.1 0) := by
    rw [η.2]; exact hcd_P0
  have hcd_P_T : ContDiffAt ℝ j (taylorPolyMap j (μ ∘ r) 0).eval
      ((taylorPolyMap j η.1 0).eval 0) := by rw [ht0]; exact hcd_P0
  have hcd_Q : ContDiffAt ℝ j (taylorPolyMap j η.1 0).eval 0 :=
    (taylorPolyMap j η.1 0).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hag_P : AgreeToOrderEuclid j (η.1 0) (taylorPolyMap j (μ ∘ r) 0).eval (μ ∘ r) := by
    rw [η.2]; exact taylorPolyMap_agreeToOrder j hcd_μr0
  have h1 : AgreeToOrderEuclid j 0 ((taylorPolyMap j (μ ∘ r) 0).eval ∘ η.1) ((μ ∘ r) ∘ η.1) :=
    AgreeToOrderEuclid.comp_right hcdη hcd_P_η hcd_μr hag_P
  have h2 : AgreeToOrderEuclid j 0
      ((taylorPolyMap j (μ ∘ r) 0).eval ∘ (taylorPolyMap j η.1 0).eval)
      ((taylorPolyMap j (μ ∘ r) 0).eval ∘ η.1) :=
    AgreeToOrderEuclid.comp_left hcd_Q hcdη hcd_P_T (taylorPolyMap_agreeToOrder j hcdη)
  have hrη_eq : (μ ∘ rη) = (μ ∘ r) ∘ η.1 := by ext x; rfl
  have hPQ_cd : ContDiffAt ℝ j
      ((taylorPolyMap j (μ ∘ r) 0).eval ∘ (taylorPolyMap j η.1 0).eval) 0 := hcd_P_T.comp 0 hcd_Q
  rw [hrη_eq]
  exact taylorPolyMap_congr_of_agreeToOrder j hPQ_cd (hcd_μr.comp 0 hcdη) (h2.trans h1)

private noncomputable def polyCompRightAction (d j : ℕ) :
    PolyMap d j (EuclideanSpace ℝ (Fin d)) × JetGroupModel d j →
      PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘
    Prod.map _root_.id (posCoeffToPolyMap d j)

private lemma contDiff_polyCompRightAction (d j : ℕ) :
    ContDiff ℝ ∞ (polyCompRightAction d j) :=
  (PolyMap.contDiff_polyComp d j).comp (contDiff_id.prodMap (posCoeffToPolyMap d j).contDiff)

/-- The right `JetGroup d j`-action on `HigherFrameBundle d j IM M` is jointly `C^∞`-smooth. -/
theorem contMDiff_op_smul_higherFrameBundle [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] :
    ContMDiff (𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))).prod 𝓘(ℝ, JetGroupModel d j))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
      (fun p : HigherFrameBundle d j IM M × JetGroup d j ↦ MulOpposite.op p.2 • p.1) := by
  rintro ⟨q₀, h₀⟩
  obtain ⟨r₀, rfl⟩ : ∃ r₀, jetFrameMk r₀ = q₀ := Quotient.inductionOn q₀ fun r₀ ↦ ⟨r₀, rfl⟩
  obtain ⟨η₀, rfl⟩ : ∃ η₀, jetGroupMk η₀ = h₀ := Quotient.inductionOn h₀ fun η₀ ↦ ⟨η₀, rfl⟩
  let p₀ := r₀ 0; let μ := r₀.toPartialDiffeomorph.symm
  have hp₀ : p₀ ∈ μ.source := r₀.toPartialDiffeomorph.toPartialEquiv.map_source r₀.zero_mem_source
  have hμ : μ.source.Nonempty := ⟨p₀, hp₀⟩
  let c := frameOpenPartialHomeomorph (j := j) μ hμ
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin
  d))) ∞
      (HigherFrameBundle d j IM M) :=
    IsManifold.subset_maximalAtlas (frameOpenPartialHomeomorph_mem_atlas μ hμ)
  have hc_src : c.source = higherFrameProj ⁻¹' μ.source :=
    frameOpenPartialHomeomorph_source μ hμ
  have hq₀_c : jetFrameMk (j := j) r₀ ∈ c.source := by rw [hc_src]; exact hp₀
  have hsm_c : MulOpposite.op (jetGroupMk (j := j) η₀) • jetFrameMk (j := j) r₀ ∈ c.source := by
    rw [hc_src, Set.mem_preimage, higherFrameProj_op_smul]; exact hp₀
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d)); let W := JetGroupModel d j
  let p_init : HigherFrameBundle d j IM M × JetGroup d j :=
    (jetFrameMk (j := j) r₀, jetGroupMk (j := j) η₀)
  have hfst : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, V) ∞
      (fun p : HigherFrameBundle d j IM M × JetGroup d j ↦ c p.1) p_init :=
    (contMDiffAt_of_mem_maximalAtlas hc_mem hq₀_c).comp p_init contMDiffAt_fst
  have hsnd : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞
      (fun p : HigherFrameBundle d j IM M × JetGroup d j ↦ jetGroupToModel p.2) p_init :=
    (contMDiff_jetGroupToModel d j).contMDiffAt.comp p_init contMDiffAt_snd
  have hpair : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, V × W) ∞
      (fun p : HigherFrameBundle d j IM M × JetGroup d j ↦ (c p.1, jetGroupToModel p.2))
      p_init := hfst.prodMk_space hsnd
  have hcomp_at : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, V) ∞
      (fun p : HigherFrameBundle d j IM M × JetGroup d j ↦
        polyCompRightAction d j (c p.1, jetGroupToModel p.2)) p_init :=
    ContMDiffAt.comp (g := polyCompRightAction d j)
      (f := fun p : HigherFrameBundle d j IM M × JetGroup d j ↦ (c p.1, jetGroupToModel p.2))
      p_init (contDiff_polyCompRightAction d j).contMDiff.contMDiffAt hpair
  have hval_eq : ∀ q ∈ c.source, ∀ h : JetGroup d j,
      polyCompRightAction d j (c q, jetGroupToModel h) = c (MulOpposite.op h • q) := fun q hq h ↦ by
    dsimp only [polyCompRightAction, Function.comp_apply, Prod.map_apply, _root_.id, c]
    rw [frameOpenPartialHomeomorph_apply μ hμ, frameOpenPartialHomeomorph_apply μ hμ]
    rw [hc_src] at hq
    exact frameChartPartialEquiv_op_smul_eq μ hμ hq h
  have hfinal := (contMDiffAt_symm_of_mem_maximalAtlas hc_mem (c.map_source hsm_c)).comp_of_eq
    hcomp_at (hval_eq p_init.1 hq₀_c p_init.2)
  refine hfinal.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := p_init)).preimage_mem_nhds
    (c.open_source.mem_nhds hq₀_c)] with ⟨q, h⟩ hq
  have hqc : q ∈ c.source := hq
  have hqh_c : MulOpposite.op h • q ∈ c.source := by
    rw [hc_src, Set.mem_preimage, higherFrameProj_op_smul]; rw [hc_src] at hqc; exact hqc
  exact (c.left_inv hqh_c).symm.trans (congrArg c.symm (hval_eq q hqc h).symm)

/-- Smooth equivariant local trivialization of `HigherFrameBundle d j IM M` over `μ.source`
induced by a smooth chart `μ : PartialDiffeomorph IM (𝓡 d) M ℝ^d ∞`: sends `J_M^j r` (with
`r 0 ∈ μ.source`) to `(r 0, J_d^j (T_{-μ(r 0)} ∘ μ ∘ r))`. -/
noncomputable def higherFrameLocalTriv
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    (q : HigherFrameBundle d j IM M) : M × JetGroup d j := by
  classical
  exact (higherFrameProj q,
    Quotient.liftOn q
      (fun r ↦ if hr : r 0 ∈ μ.source then
        jetGroupMk ⟨⟨(r.toPartialDiffeomorph.trans μ).trans
            (diffeoToPartialDiffeomorph (addConstDiffeomorph (-(μ (r 0))))),
          ⟨⟨r.zero_mem_source, hr⟩, mem_univ _⟩⟩,
          by change μ (r 0) + -(μ (r 0)) = 0; exact add_neg_cancel _⟩
        else 1)
      (fun r₁ r₂ hab ↦ by
        have heq : r₁ 0 = r₂ 0 := hab.apply_eq
        by_cases h1 : r₁ 0 ∈ μ.source
        · rw [dite_eq_left h1, dite_eq_left (heq ▸ h1 : r₂ 0 ∈ μ.source)]
          apply Quotient.sound
          change AgreeToOrder (𝓡 d) (𝓡 d) j 0 (addConstDiffeomorph (-(μ (r₁ 0))) ∘ (μ ∘ r₁))
            (addConstDiffeomorph (-(μ (r₂ 0))) ∘ (μ ∘ r₂))
          rw [← heq]
          exact (hab.comp_left (μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds h1))).comp_left
            (addConstDiffeomorph (-(μ (r₁ 0)))).contMDiff.contMDiffAt
        · rw [dite_eq_right h1, dite_eq_right (heq ▸ h1 : r₂ 0 ∉ μ.source)]))

theorem higherFrameLocalTriv_op_smul
    (μ : PartialDiffeomorph IM (𝓡 d) M (EuclideanSpace ℝ (Fin d)) ∞)
    {q : HigherFrameBundle d j IM M} (hq : higherFrameProj q ∈ μ.source) (h : JetGroup d j) :
    higherFrameLocalTriv (j := j) μ (MulOpposite.op h • q) =
      ((higherFrameLocalTriv (j := j) μ q).1, (higherFrameLocalTriv (j := j) μ q).2 * h) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η, jetGroupMk η = h := Quotient.inductionOn h fun η ↦ ⟨η, rfl⟩
  let rη := η.1.postcomp r.toPartialDiffeomorph (by rw [η.2]; exact r.zero_mem_source)
  have hrη : rη 0 ∈ μ.source := by change r (η.1 0) ∈ μ.source; rw [η.2]; exact hq
  have h1 : (higherFrameLocalTriv (j := j) μ (jetFrameMk rη)).2 =
      jetGroupMk ⟨⟨(rη.toPartialDiffeomorph.trans μ).trans
        (diffeoToPartialDiffeomorph (addConstDiffeomorph (-(μ (rη 0))))),
        ⟨⟨rη.zero_mem_source, hrη⟩, mem_univ _⟩⟩,
        by change μ (rη 0) + -(μ (rη 0)) = 0; exact add_neg_cancel _⟩ := dite_eq_left hrη
  have h2 : (higherFrameLocalTriv (j := j) μ (jetFrameMk r)).2 =
      jetGroupMk ⟨⟨(r.toPartialDiffeomorph.trans μ).trans
        (diffeoToPartialDiffeomorph (addConstDiffeomorph (-(μ (r 0))))),
        ⟨⟨r.zero_mem_source, hq⟩, mem_univ _⟩⟩,
        by change μ (r 0) + -(μ (r 0)) = 0; exact add_neg_cancel _⟩ :=
    dite_eq_left (hq : r 0 ∈ μ.source)
  rw [op_jetGroupMk_smul]
  refine Prod.ext (by change r (η.1 0) = r 0; rw [η.2]) ?_
  rw [h1, h2, jetGroupMk_mul]; apply Quotient.sound
  have hcd1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun x ↦ μ (r (η.1 x)) + -(μ (r 0))) 0 :=
    (addConstDiffeomorph (-(μ (r 0)))).contMDiff.contMDiffAt.comp 0
      ((μ.contMDiffOn.contMDiffAt (μ.open_source.mem_nhds hrη)).comp 0 rη.contMDiffAt_zero)
  change AgreeToOrder (𝓡 d) (𝓡 d) j 0
    (fun x ↦ μ (r (η.1 x)) + -(μ (r (η.1 0)))) (fun x ↦ μ (r (η.1 x)) + -(μ (r 0)))
  rw [η.2]; exact AgreeToOrder.refl j 0 hcd1

/-- Equivariance of `higherFrameMap` with respect to the right `JetGroup d j`-action:
`F^j f (q • h) = (F^j f q) • h` for `q ∈ π⁻¹(f.source)`. -/
theorem higherFrameMap_op_smul
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N]
    (f : PartialDiffeomorph IM IN M N ∞) {q : HigherFrameBundle d j IM M}
    (hq : higherFrameProj q ∈ f.source) (h : JetGroup d j) :
    higherFrameMap (j := j) f (MulOpposite.op h • q) (by simpa [higherFrameProj_op_smul] using hq) =
      MulOpposite.op h • higherFrameMap (j := j) f q hq := by
  obtain ⟨r, rfl⟩ : ∃ r, jetFrameMk r = q := Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η, jetGroupMk η = h := Quotient.inductionOn h fun η ↦ ⟨η, rfl⟩
  let rη := η.1.postcomp r.toPartialDiffeomorph (by rw [η.2]; exact r.zero_mem_source)
  have hrη : rη 0 ∈ f.source := by change r (η.1 0) ∈ f.source; rw [η.2]; exact hq
  change higherFrameMap (j := j) f (jetFrameMk rη) hrη =
    MulOpposite.op (jetGroupMk η) • higherFrameMap (j := j) f (jetFrameMk r) hq
  rw [higherFrameMap_jetFrameMk f rη hrη,
    higherFrameMap_jetFrameMk f r hq, op_jetGroupMk_smul]
  exact Quotient.sound (AgreeToOrder.refl j 0 (rη.postcomp f hrη).contMDiffAt_zero)

end SmoothActionsAndPrincipal

/-! ### Formalization note counterexample (`main.tex` line 552) -/

/-- Counterexample to `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision, Section 2,
line 552), which prints `π_N^j((F^j f)(q)) = π_M^j(q)` instead of `f(π_M^j(q))`. On `M = N = ℝ¹`
with translation `f(x) = x + (1 : ℝ¹)` and identity frame `q = J_ℝ^0(id)`,
`π_ℝ^0((F^0 f)(q)) = 1 ≠ 0 = π_ℝ^0(q)`. -/
theorem erratum_higherFrameProj_higherFrameMap_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let c : E := WithLp.toLp 2 ![1]
    let f : PartialDiffeomorph (𝓡 1) (𝓡 1) E E ∞ :=
      diffeoToPartialDiffeomorph (addConstDiffeomorph c)
    let q : HigherFrameBundle 1 0 (𝓡 1) E := jetFrameMk (ReverseChartAtZero.id 1)
    higherFrameProj (higherFrameMap (d := 1) (j := 0) f q (mem_univ _)) ≠ higherFrameProj q := by
  intro E c f q
  rw [higherFrameProj_higherFrameMap f (mem_univ _), higherFrameProj_jetFrameMk,
    ReverseChartAtZero.id_apply]
  change (addConstDiffeomorph c) 0 ≠ 0
  rw [addConstDiffeomorph_apply, zero_add]
  intro h0
  have h1 : (1 : ℝ) = 0 := by simpa [c] using congrArg (fun v : E ↦ v 0) h0
  norm_num at h1

end Papers.arxiv_1608_06595
