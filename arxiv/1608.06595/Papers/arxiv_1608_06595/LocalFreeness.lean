module

public import Papers.arxiv_1608_06595.Actions
public import Papers.arxiv_1608_06595.FirstOrderStabilizer
public import Papers.arxiv_1608_06595.FrameJetOrder
public import Papers.arxiv_1608_06595.StabilizerDecay
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Local Freeness in Frame Bundle Prolongations of $C^\infty$ Actions

This module formalizes Section 12 (lines 1563–1776) of Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

1. **Higher-order jet stabilizers and isotropy algebras**:
   `Papers.arxiv_1608_06595.highOrderStabilizer` ($G_p^{(j)} = \{g \in G \mid \overline{g} \sim I
   \, [[j, p]]\}$) and `Papers.arxiv_1608_06595.highOrderIsotropy` ($\mathfrak{g}_p^{(j)} =
   T_{1_G} G_p^{(j)}$), together with base-case identification $G_p^{(0)} = \mathrm{Stab}_G(p)$,
   $\mathfrak{g}_p^{(0)} = \mathfrak{g}_p$ and the Section 12 inclusion relations
   $\mathfrak{g}_q \subseteq \mathfrak{g}_{\pi_M^j(q)}^{(j)}$ and
   $\mathfrak{g}_{\pi_M^j(q)}^{(j+1)} \subseteq \mathfrak{g}'_q$.
2. **Local freeness on a dense open subset of $F^{n-1} M$**
   (`Papers.arxiv_1608_06595.exists_invariant_dense_open_isLocallyFree_higherFrameBundle` and
   `Papers.arxiv_1608_06595.isLocallyFree_setOf_mem_invariant_dense_open`,
   Theorem 12.1):
   For a $C^\infty$ action of a finite-dimensional real Lie group $G$ of dimension $n \ge 1$ on a
   $d$-dimensional boundaryless Hausdorff second-countable $C^\infty$ manifold $M$ whose identity
   component $G^\circ$ acts fixpoint-rarely on $M$, there exists a $G$-invariant dense open subset
   $Q \subseteq F^{n-1} M$ on which the induced $G$-action is locally free.
3. **Sharpness at order $n - 2$**
   (`Papers.arxiv_1608_06595.example_not_locallyFree_higherFrameBundle_sub_two`):
   For every $n \ge 2$, the $C^\infty$ action of $\mathbb{R}^n$ on $\mathbb{R}^2$ given by
   $(s_1, \dots, s_n) \cdot (x, y) = (x, y + \sum_{j=1}^n s_j x^j)$ is fixpoint rare, yet every
   point of $F^{n-2}(\mathbb{R}^2)$ has a non-discrete stabilizer (of positive dimension), so
   $F^{n-1} M$ cannot be replaced by $F^{n-2} M$.

## Main declarations

- `Papers.arxiv_1608_06595.highOrderStabilizer`
- `Papers.arxiv_1608_06595.highOrderStabilizer_def`
- `Papers.arxiv_1608_06595.mem_highOrderStabilizer_iff`
- `Papers.arxiv_1608_06595.highOrderStabilizer_zero`
- `Papers.arxiv_1608_06595.highOrderIsotropy`
- `Papers.arxiv_1608_06595.highOrderIsotropy_def`
- `Papers.arxiv_1608_06595.highOrderIsotropy_zero`
- `Papers.arxiv_1608_06595.stabilizer_higherFrameBundle_le_highOrderStabilizer`
- `Papers.arxiv_1608_06595.isotropy_higherFrameBundle_le_highOrderIsotropy`
- `Papers.arxiv_1608_06595.highOrderStabilizer_succ_le_firstOrderStabilizer`
- `Papers.arxiv_1608_06595.highOrderIsotropy_succ_le_firstOrderIsotropy`
- `Papers.arxiv_1608_06595.exists_invariant_dense_open_isLocallyFree_higherFrameBundle`
- `Papers.arxiv_1608_06595.isLocallyFree_setOf_mem_invariant_dense_open`
- `Papers.arxiv_1608_06595.example_not_locallyFree_higherFrameBundle_sub_two`

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 12 (lines 1563–1776):
    - Theorem 12.1:
      `Papers.arxiv_1608_06595.exists_invariant_dense_open_isLocallyFree_higherFrameBundle`,
      `Papers.arxiv_1608_06595.isLocallyFree_setOf_mem_invariant_dense_open`.
    - Sharpness example (`lines 1704–1775`):
      `Papers.arxiv_1608_06595.example_not_locallyFree_higherFrameBundle_sub_two`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Module Set Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### Higher-order jet stabilizers and isotropy Lie algebras -/

section HighOrderStabilizers

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]

/-- The **`j`-th order jet stabilizer** `G_p^{(j)}` of a point `p : M`: the subgroup of group
elements `g : G` whose action diffeomorphism `x ↦ g • x` agrees with the identity map to order
`j` at `p`. -/
@[expose]
def highOrderStabilizer (j : ℕ) (p : M) : Subgroup G where
  carrier := {g : G | AgreeToOrder IM IM j p
    (Diffeomorph.constSmul (M := M) IM ∞ g) (Diffeomorph.refl IM M ∞)}
  one_mem' := by
    have h1 : ⇑(Diffeomorph.constSmul (M := M) IM ∞ (1 : G)) = ⇑(Diffeomorph.refl IM M ∞) :=
      funext fun x ↦ (Diffeomorph.constSmul_apply (1 : G) x).trans (one_smul G x)
    change AgreeToOrder IM IM j p
      (Diffeomorph.constSmul (M := M) IM ∞ (1 : G)) (Diffeomorph.refl IM M ∞)
    rw [h1]
    exact AgreeToOrder.refl j p (Diffeomorph.refl IM M ∞).contMDiff.contMDiffAt
  mul_mem' := by
    intro g₁ g₂ hg₁ hg₂
    have h12 : ⇑(Diffeomorph.constSmul (M := M) IM ∞ (g₁ * g₂)) =
        ⇑(Diffeomorph.constSmul (M := M) IM ∞ g₁) ∘
          ⇑(Diffeomorph.constSmul (M := M) IM ∞ g₂) :=
      funext fun x ↦ by
        rw [Diffeomorph.constSmul_apply, Function.comp_apply,
          Diffeomorph.constSmul_apply, Diffeomorph.constSmul_apply, mul_smul]
    have hleft : AgreeToOrder IM IM j p
        (⇑(Diffeomorph.constSmul (M := M) IM ∞ g₁) ∘
          ⇑(Diffeomorph.constSmul (M := M) IM ∞ g₂))
        (⇑(Diffeomorph.constSmul (M := M) IM ∞ g₁) ∘ ⇑(Diffeomorph.refl IM M ∞)) :=
      hg₂.comp_left ((Diffeomorph.constSmul (M := M) IM ∞ g₁).contMDiff.contMDiffAt)
    have hright : AgreeToOrder IM IM j p
        (⇑(Diffeomorph.constSmul (M := M) IM ∞ g₁) ∘ ⇑(Diffeomorph.refl IM M ∞))
        (Diffeomorph.refl IM M ∞) := by
      simpa [Function.comp_id] using hg₁
    change AgreeToOrder IM IM j p
      (Diffeomorph.constSmul (M := M) IM ∞ (g₁ * g₂)) (Diffeomorph.refl IM M ∞)
    rw [h12]
    exact hleft.trans hright
  inv_mem' := by
    intro g hg
    have hinv_comp :
        (⇑(Diffeomorph.constSmul (M := M) IM ∞ g⁻¹) ∘
          ⇑(Diffeomorph.constSmul (M := M) IM ∞ g)) =
          ⇑(Diffeomorph.refl IM M ∞) :=
      funext fun x ↦ by
        rw [Function.comp_apply, Diffeomorph.constSmul_apply,
          Diffeomorph.constSmul_apply, inv_smul_smul]
        rfl
    have hcomp := hg.comp_left (Diffeomorph.constSmul (M := M) IM ∞ g⁻¹).contMDiff.contMDiffAt
    have hid_comp :
        (⇑(Diffeomorph.constSmul (M := M) IM ∞ g⁻¹) ∘ ⇑(Diffeomorph.refl IM M ∞)) =
          ⇑(Diffeomorph.constSmul (M := M) IM ∞ g⁻¹) :=
      rfl
    rw [hinv_comp, hid_comp] at hcomp
    exact hcomp.symm

/-- Unfolding definition of `Papers.arxiv_1608_06595.highOrderStabilizer`. -/
theorem highOrderStabilizer_def (j : ℕ) (p : M) :
    (highOrderStabilizer IM G j p : Set G) =
      {g : G | AgreeToOrder IM IM j p
        (Diffeomorph.constSmul (M := M) IM ∞ g) (Diffeomorph.refl IM M ∞)} :=
  rfl

variable {IM G}

/-- Membership characterization of `Papers.arxiv_1608_06595.highOrderStabilizer`. -/
@[simp, grind =]
theorem mem_highOrderStabilizer_iff {j : ℕ} {p : M} {g : G} :
    g ∈ highOrderStabilizer IM G j p ↔
      AgreeToOrder IM IM j p (Diffeomorph.constSmul (M := M) IM ∞ g) (Diffeomorph.refl IM M ∞) :=
  Iff.rfl

/-- At order `0`, the higher-order stabilizer `G_p^{(0)}` coincides with
`MulAction.stabilizer G p`. -/
theorem highOrderStabilizer_zero (p : M) :
    highOrderStabilizer IM G 0 p = MulAction.stabilizer G p := by
  ext g
  rw [mem_highOrderStabilizer_iff,
    agreeToOrder_zero_iff (Diffeomorph.constSmul (M := M) IM ∞ g).contMDiff.contMDiffAt
      (Diffeomorph.refl IM M ∞).contMDiff.contMDiffAt,
    Diffeomorph.constSmul_apply, MulAction.mem_stabilizer_iff]
  rfl

end HighOrderStabilizers

section HighOrderIsotropy

variable {EG HG : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G]
  [MulAction G M] [ContMDiffConstSMul IM ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- The **`j`-th order isotropy Lie algebra** `𝔤_p^{(j)}` of a point `p : M`, defined as the
submodule of `GroupLieAlgebra IG G` corresponding to the Lie algebra of `G_p^{(j)}`. -/
@[expose]
noncomputable def highOrderIsotropy (j : ℕ) (p : M) :
    Submodule ℝ (GroupLieAlgebra IG G) :=
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
    (highOrderStabilizer IM G j p)).toSubmodule).map e.toLinearEquiv.toLinearMap

omit [IG.Boundaryless] in
/-- Unfolding definition of `Papers.arxiv_1608_06595.highOrderIsotropy`. -/
theorem highOrderIsotropy_def (j : ℕ) (p : M) :
    highOrderIsotropy IG IM G j p =
      let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
        BoundarylessManifold.isInteriorPoint
      ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
        (highOrderStabilizer IM G j p)).toSubmodule).map e.toLinearEquiv.toLinearMap :=
  rfl

omit [IG.Boundaryless] [ContMDiffConstSMul IM ∞ G M] in
/-- At order `0`, `𝔤_p^{(0)}` coincides with the isotropy Lie algebra `𝔤_p`. -/
theorem highOrderIsotropy_zero [FiniteDimensional ℝ EM]
    [IsManifold IM ∞ M] [T2Space M] [ContMDiffSMul IG IM ∞ G M] (p : M) :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    highOrderIsotropy IG IM G 0 p =
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule := by
  intro _
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [highOrderIsotropy_def, highOrderStabilizer_zero,
    TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer (I' := IM)
      BoundarylessManifold.isInteriorPoint p]
  exact Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective _

end HighOrderIsotropy

/-! ### Section 12: Subgroup inclusion lemmas for higher-order stabilizers -/

section LocalFreenessSubgroups

variable {d j : ℕ}
  {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]

/-- **Section 12, Claim 2 (subgroup level, `main.tex` lines 1627–1640):** For any
`q : HigherFrameBundle d j IM M`, the stabilizer of `q` in `G` is contained in the `j`-th order
stabilizer `G_{\pi_M^j(q)}^{(j)}`. -/
theorem stabilizer_higherFrameBundle_le_highOrderStabilizer
    (q : HigherFrameBundle d j IM M) :
    MulAction.stabilizer G q ≤ highOrderStabilizer IM G j (higherFrameProj q) := by
  intro g hg
  rw [mem_highOrderStabilizer_iff]
  have hgq : higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.constSmul IM ∞ g) q =
      higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.refl IM M ∞) q := by
    rw [higherFrameDiffeomorph_refl]
    exact hg
  exact agreeToOrder_of_higherFrameDiffeomorph_eq hgq

/-- **Section 12, Claim 3 (subgroup level, `main.tex` lines 1642–1656):** For any
`q : HigherFrameBundle d j IM M`, the `(j + 1)`-st order stabilizer
`G_{\pi_M^j(q)}^{(j + 1)}` is contained in the first-order stabilizer `Stab'_G(q)`. -/
theorem highOrderStabilizer_succ_le_firstOrderStabilizer
    (q : HigherFrameBundle d j IM M) :
    highOrderStabilizer IM G (j + 1) (higherFrameProj q) ≤
      firstOrderStabilizer 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) G q := by
  intro g hg
  rw [mem_highOrderStabilizer_iff, Nat.add_comm] at hg
  have h1 : AgreeToOrder
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) 1 q
      (higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.constSmul IM ∞ g))
      (higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.refl IM M ∞)) :=
    (agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph (d := d) (j := j) (i := 1)).1 hg
  have hsm : ⇑(higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.constSmul IM ∞ g)) =
      fun x : HigherFrameBundle d j IM M ↦ g • x :=
    funext fun x ↦ (smul_eq_higherFrameDiffeoMap g x).symm
  have hid : ⇑(higherFrameDiffeomorph (d := d) (j := j) (Diffeomorph.refl IM M ∞)) =
      _root_.id := by
    rw [higherFrameDiffeomorph_refl]
    rfl
  rw [agreeToOrder_one_iff
      (higherFrameDiffeomorph (d := d) (j := j)
        (Diffeomorph.constSmul IM ∞ g)).contMDiff.contMDiffAt
      (higherFrameDiffeomorph (d := d) (j := j)
        (Diffeomorph.refl IM M ∞)).contMDiff.contMDiffAt,
    hsm, hid] at h1
  intro v
  simpa [tangentMap_id] using h1 v

end LocalFreenessSubgroups

/-! ### Section 12: Local freeness on a dense open subset of `F^{n-1} M` -/

section LocalFreenessTheorem

variable {d j : ℕ}
  {EG HG G : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G]
  {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul IG IM ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [IG.Boundaryless] in
private theorem exists_nontrivial_mem_connectedComponentOfOne
    (hn : 1 ≤ Module.finrank ℝ EG) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
    ∃ g₀ : Subgroup.connectedComponentOfOne G, g₀ ≠ 1 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : Nontrivial EG := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ EG)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EG)
  obtain ⟨U, hU, hinj⟩ := exists_injOn_mulInvariantExp_modelSpace (I := IG) (G := G)
  obtain ⟨r, hr0, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := (r / 2) / ‖v₀‖
  have ht0 : 0 < t := div_pos (half_pos hr0) (norm_pos_iff.mpr hv₀)
  have htv_norm : ‖t • v₀‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    dsimp only [t]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
    exact half_lt_self hr0
  have htvU : t • v₀ ∈ U := hrU (by simpa [Metric.mem_ball] using htv_norm)
  have h0U : (0 : EG) ∈ U := hrU (Metric.mem_ball_self hr0)
  let ξ₀ : GroupLieAlgebra IG G := (t • v₀ : EG)
  let g₀ : G := mulInvariantExp (I := IG) (G := G) ξ₀
  have hg₀_ne : g₀ ≠ 1 := by
    intro h1
    have h1' : mulInvariantExp (I := IG) (G := G) ((t • v₀ : EG) : GroupLieAlgebra IG G) =
        mulInvariantExp (I := IG) (G := G) ((0 : EG) : GroupLieAlgebra IG G) :=
      h1.trans (mulInvariantExp_zero (I := IG) (G := G)).symm
    exact smul_ne_zero ht0.ne' hv₀ (hinj htvU h0U h1')
  have hg₀_mem : g₀ ∈ Subgroup.connectedComponentOfOne G := by
    have hcont : Continuous fun s : ℝ ↦ mulInvariantExp (I := IG) (G := G) (s • ξ₀) :=
      (contMDiff_mulInvariantExp_smul (I := IG) (G := G) ξ₀).continuous
    have h0 : (1 : G) ∈ range fun s : ℝ ↦ mulInvariantExp (I := IG) (G := G) (s • ξ₀) :=
      ⟨0, by simp⟩
    have h1 : g₀ ∈ range fun s : ℝ ↦ mulInvariantExp (I := IG) (G := G) (s • ξ₀) :=
      ⟨1, by simp [g₀]⟩
    exact (isPreconnected_range hcont).subset_connectedComponent h0 h1
  exact ⟨⟨g₀, hg₀_mem⟩, fun h ↦ hg₀_ne (congrArg Subtype.val h)⟩

omit [IG.Boundaryless] in
/-- **Section 12, Claim 1 (`main.tex` lines 1599–1612):** If `dim G ≥ 1` and `G°` acts
fixpoint-rarely on `M`, then `dim 𝔤_p < dim G` on a dense open subset of `M`. -/
private theorem eventuallyDenseOpen_finrank_isotropy_lt
    (hrare :
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
      IsFixpointRare (Subgroup.connectedComponentOfOne G) M)
    (hn : 1 ≤ Module.finrank ℝ EG) :
    EventuallyDenseOpen M fun p ↦
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) <
        Module.finrank ℝ EG := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let _ : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  obtain ⟨g₀, hg₀⟩ := exists_nontrivial_mem_connectedComponentOfOne (IG := IG) (G := G) hn
  let F₀ : Set M := MulAction.fixedBy M (g₀ : G)
  have hF₀_closed : IsClosed F₀ := isClosed_eq (continuous_const_smul (g₀ : G)) continuous_id
  have hF₀_int : interior F₀ = ∅ := (isFixpointRare_iff _ _).mp hrare g₀ hg₀
  have hF₀_dense : Dense F₀ᶜ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_contra! hdisj
    have hsub : U ⊆ F₀ := fun x hxU ↦ by
      by_contra hxF
      exact Set.notMem_empty x (hdisj ▸ ⟨hxU, hxF⟩)
    have hmem : hUne.some ∈ interior F₀ := interior_maximal hsub hUo hUne.some_mem
    rw [hF₀_int] at hmem
    exact hmem
  refine (eventuallyDenseOpen_iff _).mpr ⟨F₀ᶜ, hF₀_closed.isOpen_compl, hF₀_dense, ?_⟩
  intro p hp
  by_contra hnot_lt
  have hle : Module.finrank ℝ
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) ≤
      Module.finrank ℝ (GroupLieAlgebra IG G) :=
    Submodule.finrank_le _
  have hcast_eq : Module.finrank ℝ (GroupLieAlgebra IG G) = Module.finrank ℝ EG :=
    (tangentSpaceCastModel IG (1 : G)).toLinearEquiv.finrank_eq
  have heq_fin : Module.finrank ℝ
      (((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule) =
      Module.finrank ℝ (GroupLieAlgebra IG G) := by
    change Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) = _
    omega
  have htop : ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq heq_fin
  have hmem_iso : ∀ ξ : GroupLieAlgebra IG G,
      ξ ∈ (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p := fun ξ ↦ by
    rw [← LieSubalgebra.mem_toSubmodule, htop]
    trivial
  have hstab : ∀ ξ : GroupLieAlgebra IG G,
      mulInvariantExp (I := IG) (G := G) ξ ∈ MulAction.stabilizer G p := fun ξ ↦ by
    simpa using (TauCeti.Lie.mem_isotropy_fundamental_iff (I := IG) (I' := IM)).1 (hmem_iso ξ) 1
  have hopen_stab : (MulAction.stabilizer G p : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [eventually_mulInvariantExp_log (I := IG) (G := G)] with g hg
    change g ∈ MulAction.stabilizer G p
    rw [← hg]
    exact hstab (mulInvariantLog (I := IG) (G := G) g)
  have hconn_le : Subgroup.connectedComponentOfOne G ≤ MulAction.stabilizer G p :=
    Subgroup.connectedComponentOfOne_le_of_mem_nhds_one hopen_stab
  have hg₀_fix : (g₀ : G) • p = p := hconn_le g₀.2
  exact hp hg₀_fix

/-- **Section 12, Claim 2 (Lie algebra level, `main.tex` lines 1627–1640):** For any
`q : HigherFrameBundle d j IM M`, the isotropy algebra `𝔤_q` is contained in
`𝔤_{\pi_M^j(q)}^{(j)}`. -/
theorem isotropy_higherFrameBundle_le_highOrderIsotropy
    (q : HigherFrameBundle d j IM M) :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    let _ : ContMDiffSMul IG 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
        G (HigherFrameBundle d j IM M) :=
      contMDiffSMul_higherFrameBundle (IG := IG)
    ((TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) (HigherFrameBundle d j IM M)).isotropy
        q).toSubmodule ≤
      highOrderIsotropy IG IM G j (higherFrameProj q) := by
  intro _ _
  let _ : CompleteSpace (PolyMap d j (EuclideanSpace ℝ (Fin d))) := inferInstance
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hmono := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := IG)
    (stabilizer_higherFrameBundle_le_highOrderStabilizer (d := d) (j := j) (G := G) q)
  rw [TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer
      (I' := 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))))
      BoundarylessManifold.isInteriorPoint q] at hmono
  have hmap : Submodule.map e.toLinearEquiv.toLinearMap
      (Submodule.comap e.toLinearEquiv.toLinearMap
        ((TauCeti.InfinitesimalAction.fundamental IG G
          𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))
          (HigherFrameBundle d j IM M)).isotropy q).toSubmodule) ≤
      highOrderIsotropy IG IM G j (higherFrameProj q) :=
    Submodule.map_mono hmono
  rwa [Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective] at hmap

omit [T2Space M] in
/-- **Section 12, Claim 3 (Lie algebra level, `main.tex` lines 1642–1656):** For any
`q : HigherFrameBundle d j IM M`, `𝔤_{\pi_M^j(q)}^{(j + 1)} ≤ 𝔤'_q`. -/
theorem highOrderIsotropy_succ_le_firstOrderIsotropy
    (q : HigherFrameBundle d j IM M) :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    let _ : ContMDiffSMul IG 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) ∞
        G (HigherFrameBundle d j IM M) :=
      contMDiffSMul_higherFrameBundle (IG := IG)
    highOrderIsotropy IG IM G (j + 1) (higherFrameProj q) ≤
      firstOrderIsotropy IG 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) G q := by
  intro _ _
  let _ : ContMDiffConstSMul 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d))) 1
      G (HigherFrameBundle d j IM M) :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul
      (I := IG) (I' := 𝓘(ℝ, PolyMap d j (EuclideanSpace ℝ (Fin d)))) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  have hmono := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := IG)
    (highOrderStabilizer_succ_le_firstOrderStabilizer (d := d) (j := j) (G := G) q)
  exact Submodule.map_mono hmono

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

/-- **Main Theorem (Theorem 12.1, `main.tex` lines 1567–1702):** Let a
finite-dimensional real Lie group `G` of dimension `n ≥ 1` act `C^∞`-smoothly on a `d`-dimensional
boundaryless Hausdorff second-countable `C^∞` manifold `M` such that the identity component `G°`
acts fixpoint-rarely on `M`. Then there exists a `G`-invariant dense open subset `Q` of
`F^{n-1} M` such that every point `q ∈ Q` has discrete stabilizer in `G`. -/
theorem exists_invariant_dense_open_isLocallyFree_higherFrameBundle
    (hrare :
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
      IsFixpointRare (Subgroup.connectedComponentOfOne G) M)
    (hdim : Module.finrank ℝ EM = d) (hn : 1 ≤ Module.finrank ℝ EG) :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    ∃ Q : Set (HigherFrameBundle d (Module.finrank ℝ EG - 1) IM M),
      IsOpen Q ∧ Dense Q ∧
      (∀ (g : G) (q : HigherFrameBundle d (Module.finrank ℝ EG - 1) IM M), q ∈ Q → g • q ∈ Q) ∧
      ∀ q ∈ Q, DiscreteTopology (MulAction.stabilizer G q) := by
  intro _
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let m : ℕ := Module.finrank ℝ EG - 1
  let _ : ContMDiffSMul IG 𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d))) ∞
      G (HigherFrameBundle d m IM M) :=
    contMDiffSMul_higherFrameBundle (IG := IG)
  have hind : ∀ k : ℕ, k ≤ m →
      EventuallyDenseOpen M fun p ↦ Module.finrank ℝ (highOrderIsotropy IG IM G k p) ≤ m - k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (eventuallyDenseOpen_finrank_isotropy_lt (IG := IG) (IM := IM) hrare hn).mono
        fun p hp ↦ ?_
      rw [highOrderIsotropy_zero (IG := IG) (IM := IM) (G := G) p]
      change Module.finrank ℝ
        ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) ≤ m - 0
      omega
    | succ k ih =>
      intro hkm
      let _ : ContMDiffSMul IG 𝓘(ℝ, PolyMap d k (EuclideanSpace ℝ (Fin d))) ∞
          G (HigherFrameBundle d k IM M) :=
        contMDiffSMul_higherFrameBundle (IG := IG)
      have hk_le : k ≤ m := Nat.le_of_succ_le hkm
      have h1 : EventuallyDenseOpen (HigherFrameBundle d k IM M) fun q ↦
          Module.finrank ℝ (highOrderIsotropy IG IM G k (higherFrameProj q)) ≤ m - k :=
        (ih hk_le).preimage_of_isOpenMap_surjective
          continuous_higherFrameProj isOpenMap_higherFrameProj
      have h2 : EventuallyDenseOpen (HigherFrameBundle d k IM M) fun q ↦
          Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G
            𝓘(ℝ, PolyMap d k (EuclideanSpace ℝ (Fin d)))
            (HigherFrameBundle d k IM M)).isotropy q) ≤ m - k :=
        h1.mono fun q hq ↦
          (Submodule.finrank_mono
            (isotropy_higherFrameBundle_le_highOrderIsotropy
              (IG := IG) (d := d) (j := k) q)).trans hq
      have hrare_k : IsFixpointRare (Subgroup.connectedComponentOfOne G)
          (HigherFrameBundle d k IM M) :=
        hrare.of_isOpenMap_equivariant isOpenMap_higherFrameProj
          fun g q ↦ higherFrameProj_smul (g : G) q
      have h3 : EventuallyDenseOpen (HigherFrameBundle d k IM M) fun q ↦
          Module.finrank ℝ (firstOrderIsotropy IG
            𝓘(ℝ, PolyMap d k (EuclideanSpace ℝ (Fin d))) G q) ≤ (m - k) - 1 :=
        eventuallyDenseOpen_finrank_firstOrderIsotropy_le_pred
          (IG := IG) (IM := 𝓘(ℝ, PolyMap d k (EuclideanSpace ℝ (Fin d))))
          hrare_k (by omega : 1 ≤ m - k) h2
      have h4 : EventuallyDenseOpen M fun p ↦
          ∃ q : HigherFrameBundle d k IM M, higherFrameProj q = p ∧
            Module.finrank ℝ (firstOrderIsotropy IG
              𝓘(ℝ, PolyMap d k (EuclideanSpace ℝ (Fin d))) G q) ≤ (m - k) - 1 :=
        h3.image_of_isOpenMap_surjective
          continuous_higherFrameProj isOpenMap_higherFrameProj
          (surjective_higherFrameProj d k hdim)
      refine h4.mono fun p ⟨q, hqp, hq⟩ ↦ ?_
      have hmono := Submodule.finrank_mono
        (highOrderIsotropy_succ_le_firstOrderIsotropy (IG := IG) (IM := IM) (G := G) q)
      rw [hqp] at hmono
      have hsub_eq : m - (k + 1) = (m - k) - 1 := by omega
      omega
  have hm_base : EventuallyDenseOpen M fun p ↦
      Module.finrank ℝ (highOrderIsotropy IG IM G m p) ≤ 0 := by
    simpa only [Nat.sub_self] using hind m le_rfl
  have hm_frame : EventuallyDenseOpen (HigherFrameBundle d m IM M) fun q ↦
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d m IM M)).isotropy q) ≤ 0 :=
    (hm_base.preimage_of_isOpenMap_surjective
      continuous_higherFrameProj isOpenMap_higherFrameProj).mono fun q hq ↦
        (Submodule.finrank_mono
          (isotropy_higherFrameBundle_le_highOrderIsotropy
            (IG := IG) (d := d) (j := m) q)).trans hq
  let Q : Set (HigherFrameBundle d m IM M) :=
    {q : HigherFrameBundle d m IM M |
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d m IM M)).isotropy q) < 1}
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · exact isOpen_setOf_finrank_isotropy_lt (IG := IG)
      (IM := 𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))) 1
  · obtain ⟨W, _, hWd, hW⟩ := (eventuallyDenseOpen_iff _).mp hm_frame
    exact hWd.mono fun q hqW ↦ Nat.lt_one_iff.mpr (Nat.le_zero.mp (hW q hqW))
  · intro g q hq
    change Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G
      𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
      (HigherFrameBundle d m IM M)).isotropy (g • q)) < 1
    rw [finrank_isotropy_smul (IG := IG)
      (IM := 𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))) g q]
    exact hq
  · intro q hq
    let _ : CompleteSpace (PolyMap d m (EuclideanSpace ℝ (Fin d))) := inferInstance
    have hfin0 : Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d m IM M)).isotropy q) = 0 :=
      Nat.lt_one_iff.mp hq
    have hbot_sub : ((TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d m IM M)).isotropy q).toSubmodule = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin0
    have hbot : (TauCeti.InfinitesimalAction.fundamental IG G
        𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d)))
        (HigherFrameBundle d m IM M)).isotropy q = ⊥ := by
      ext ξ
      rw [← LieSubalgebra.mem_toSubmodule, hbot_sub]
      simp
    exact (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
      (I := IG) (I' := 𝓘(ℝ, PolyMap d m (EuclideanSpace ℝ (Fin d))))).2 hbot

/-- Corollary of Theorem 12.1 phrased directly via `IsLocallyFree` on the invariant
dense open subset `Q ⊆ F^{n-1} M`. -/
theorem isLocallyFree_setOf_mem_invariant_dense_open
    (hrare :
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
      IsFixpointRare (Subgroup.connectedComponentOfOne G) M)
    (hdim : Module.finrank ℝ EM = d) (hn : 1 ≤ Module.finrank ℝ EG) :
    let _ : ContMDiffConstSMul IM ∞ G M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g⟩
    ∃ Q : Set (HigherFrameBundle d (Module.finrank ℝ EG - 1) IM M),
      IsOpen Q ∧ Dense Q ∧
      ∃ (hinv : ∀ (g : G) (q : HigherFrameBundle d (Module.finrank ℝ EG - 1) IM M),
          q ∈ Q → g • q ∈ Q),
        let instAct : MulAction G Q :=
          { smul := fun g q ↦ ⟨g • q.1, hinv g q.1 q.2⟩
            one_smul := fun q ↦ Subtype.ext (one_smul G q.1)
            mul_smul := fun g₁ g₂ q ↦ Subtype.ext (mul_smul g₁ g₂ q.1) }
        @IsLocallyFree G Q _ _ instAct := by
  intro _
  obtain ⟨Q, hQo, hQd, hinv, hdisc⟩ :=
    exists_invariant_dense_open_isLocallyFree_higherFrameBundle
      (IG := IG) (IM := IM) hrare hdim hn
  let instAct : MulAction G Q :=
    { smul := fun g q ↦ ⟨g • q.1, hinv g q.1 q.2⟩
      one_smul := fun q ↦ Subtype.ext (one_smul G q.1)
      mul_smul := fun g₁ g₂ q ↦ Subtype.ext (mul_smul g₁ g₂ q.1) }
  refine ⟨Q, hQo, hQd, hinv, ?_⟩
  intro instAct'
  rw [isLocallyFree_def]
  intro q
  have hstab : @MulAction.stabilizer G Q _ instAct' q = MulAction.stabilizer G q.1 := by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    exact (smul_eq_higherFrameDiffeoMap g q.1).symm.congr_left
  have hdisc1 := hdisc q.1 q.2
  rwa [hstab]

end LocalFreenessTheorem

/-! ### Section 12: Sharpness example showing `F^{n-1} M` cannot be replaced by `F^{n-2} M` -/

section SharpnessExample

/-- Charted space structure on `Multiplicative (EuclideanSpace ℝ (Fin n))` transferred along
`Multiplicative.toAdd`. -/
local instance instChartedSpaceMultiplicativeEuclid (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (Multiplicative (EuclideanSpace ℝ (Fin n))) where
  atlas :=
    {{ toPartialEquiv := Multiplicative.toAdd.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_univ
       continuousOn_toFun := continuous_id.continuousOn
       continuousOn_invFun := continuous_id.continuousOn }}
  chartAt _ :=
    { toPartialEquiv := Multiplicative.toAdd.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := continuous_id.continuousOn
      continuousOn_invFun := continuous_id.continuousOn }
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

/-- Smooth manifold structure on `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
local instance instIsManifoldMultiplicativeEuclid (n : ℕ) :
    IsManifold (𝓡 n) ∞ (Multiplicative (EuclideanSpace ℝ (Fin n))) := by
  have : HasGroupoid (Multiplicative (EuclideanSpace ℝ (Fin n))) (contDiffGroupoid ∞ (𝓡 n)) := by
    refine hasGroupoid_of_pregroupoid _ fun {e₁ e₂} he₁ he₂ ↦ ?_
    simp only [atlas] at he₁ he₂
    subst he₁; subst he₂
    exact contDiffOn_id
  exact IsManifold.mk' _ _ _

/-- Lie group structure on `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
local instance instLieGroupMultiplicativeEuclid (n : ℕ) :
    LieGroup (𝓡 n) ∞ (Multiplicative (EuclideanSpace ℝ (Fin n))) where
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨?_, fun x y ↦ ?_⟩
    · change Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.1 + p.2
      exact continuous_fst.add continuous_snd
    · change ContDiffOn ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) _
      exact (contDiff_fst.add contDiff_snd).contDiffOn
  contMDiff_inv := by
    rw [contMDiff_iff]
    refine ⟨?_, fun x y ↦ ?_⟩
    · change Continuous fun a : EuclideanSpace ℝ (Fin n) ↦ -a
      exact continuous_neg
    · change ContDiffOn ℝ ∞ (fun a : EuclideanSpace ℝ (Fin n) ↦ -a) _
      exact contDiff_neg.contDiffOn

/-- Polynomial shear action of `Multiplicative (EuclideanSpace ℝ (Fin n))` on
`EuclideanSpace ℝ (Fin 2)` given by `s • (x, y) = (x, y + ∑_{j=1}^n s_j x^j)`. -/
local instance instMulActionSharpness (n : ℕ) :
    MulAction (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2)) where
  smul s p := WithLp.toLp 2
    ![p 0, p 1 + ∑ j : Fin n, Multiplicative.toAdd s j * (p 0) ^ (j.1 + 1)]
  one_smul p := by
    ext i
    fin_cases i
    · rfl
    · change p 1 + ∑ j : Fin n, (0 : EuclideanSpace ℝ (Fin n)) j * (p 0) ^ (j.1 + 1) = p 1
      simp
  mul_smul s₁ s₂ p := by
    ext i
    fin_cases i
    · rfl
    · change p 1 + ∑ j : Fin n, (Multiplicative.toAdd s₁ j + Multiplicative.toAdd s₂ j) *
          (p 0) ^ (j.1 + 1) =
        (p 1 + ∑ j : Fin n, Multiplicative.toAdd s₂ j * (p 0) ^ (j.1 + 1)) +
          ∑ j : Fin n, Multiplicative.toAdd s₁ j * (p 0) ^ (j.1 + 1)
      simp only [add_mul, Finset.sum_add_distrib]
      ring

private lemma smul_sharpness (n : ℕ)
    (s : Multiplicative (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin 2)) :
    s • p = WithLp.toLp 2
      ![p 0, p 1 + ∑ j : Fin n, Multiplicative.toAdd s j * (p 0) ^ (j.1 + 1)] :=
  rfl

private lemma contMDiffSMul_sharpness (n : ℕ) :
    ContMDiffSMul (𝓡 n) (𝓡 2) ∞
      (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2)) where
  contMDiff_smul := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hpi : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
          ![q.2 0, q.2 1 + ∑ j : Fin n, q.1 j * (q.2 0) ^ (j.1 + 1)]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact p0.contDiff.comp contDiff_snd
      · refine (p1.contDiff.comp contDiff_snd).add ?_
        refine ContDiff.sum fun j _ ↦ ?_
        let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
        exact (pj.contDiff.comp contDiff_fst).mul
          ((p0.contDiff.comp contDiff_snd).pow (j.1 + 1))
    have hsm : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![q.2 0, q.2 1 + ∑ j : Fin n, q.1 j * (q.2 0) ^ (j.1 + 1)]) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi
    rw [contMDiff_iff]
    refine ⟨?_, fun _ _ ↦ ?_⟩
    · change Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![q.2 0, q.2 1 + ∑ j : Fin n, q.1 j * (q.2 0) ^ (j.1 + 1)]
      exact hsm.continuous
    · change ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![q.2 0, q.2 1 + ∑ j : Fin n, q.1 j * (q.2 0) ^ (j.1 + 1)]) _
      exact hsm.contDiffOn

private lemma isFixpointRare_sharpness (n : ℕ) :
    IsFixpointRare
      (Subgroup.connectedComponentOfOne (Multiplicative (EuclideanSpace ℝ (Fin n))))
      (EuclideanSpace ℝ (Fin 2)) := by
  rw [isFixpointRare_iff]
  intro s hs
  have hs1 : (s : Multiplicative (EuclideanSpace ℝ (Fin n))) ≠ 1 :=
    fun h ↦ hs (Subtype.ext h)
  let v : EuclideanSpace ℝ (Fin n) :=
    Multiplicative.toAdd (s : Multiplicative (EuclideanSpace ℝ (Fin n)))
  have hv0 : v ≠ 0 := hs1
  let P : Polynomial ℝ := ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ (j.1 + 1)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
      by_contra! hall
      exact hv0 (WithLp.ofLp_injective (p := 2) (funext hall))
    intro hP0
    have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff (j₀.1 + 1)) hP0
    have hcoeff_sum : ∀ s : Finset (Fin n),
        (∑ j ∈ s, Polynomial.C (v j) * Polynomial.X ^ (j.1 + 1)).coeff (j₀.1 + 1) =
          ∑ j ∈ s, (Polynomial.C (v j) * Polynomial.X ^ (j.1 + 1)).coeff (j₀.1 + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp only [P] at hcoeff
    rw [hcoeff_sum Finset.univ, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp [hj₀] at hcoeff
    · intro j _ hji
      have hne : j.1 + 1 ≠ j₀.1 + 1 := fun h ↦ hji (Fin.ext (by omega))
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h
      exact absurd h.symm hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hball_roots : Metric.ball (p 0) r ⊆ {t : ℝ | t ∈ P.roots} := by
    intro t ht
    let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, p 1]
    have hdist : dist pt p < r := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : dist (pt 0) (p 0) = |t - p 0| := Real.dist_eq t (p 0)
      have h1 : dist (pt 1) (p 1) = 0 := by simp [pt]
      rw [h0, h1]
      simpa [Real.sqrt_sq_eq_abs, Real.dist_eq] using ht
    have hfix : (s : Multiplicative (EuclideanSpace ℝ (Fin n))) • pt = pt := hr_sub hdist
    have h1eq : ((s : Multiplicative (EuclideanSpace ℝ (Fin n))) • pt) 1 = pt 1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hfix
    change p 1 + ∑ j : Fin n, v j * t ^ (j.1 + 1) = p 1 at h1eq
    have heval : Polynomial.eval t P = 0 := by
      have hsum0 : ∑ j : Fin n, v j * t ^ (j.1 + 1) = 0 :=
        add_left_cancel (h1eq.trans (add_zero (p 1)).symm)
      have heval_sum : ∀ s : Finset (Fin n),
          Polynomial.eval t (∑ j ∈ s, Polynomial.C (v j) * Polynomial.X ^ (j.1 + 1)) =
            ∑ j ∈ s, v j * t ^ (j.1 + 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]
      dsimp only [P]
      exact (heval_sum Finset.univ).trans hsum0
    change t ∈ P.roots
    exact (Polynomial.mem_roots hP_ne).mpr heval
  have hinf : (Metric.ball (p 0) r).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  exact hinf (P.roots.finite_toSet.subset hball_roots)

private lemma coordinateDeriv_replicate_zero_comp_proj0
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : ℝ → W) (a : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv (List.replicate a (0 : Fin 2)) (fun y ↦ h (y 0)) x =
      iteratedDeriv a h (x 0) := by
  induction a generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ a ih =>
    rw [List.replicate_succ, TauCeti.coordinateDeriv_cons]
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hfun : TauCeti.coordinateDeriv (List.replicate a (0 : Fin 2)) (fun y ↦ h (y 0)) =
        (iteratedDeriv a h) ∘ L0 :=
      funext fun y ↦ ih y
    rw [hfun]
    by_cases ha_diff : DifferentiableAt ℝ (iteratedDeriv a h) (x 0)
    · have hcomp := ha_diff.hasFDerivAt.comp x L0.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp [L0, iteratedDeriv_succ]
    · have hndiff : ¬ DifferentiableAt ℝ ((iteratedDeriv a h) ∘ L0) x := by
        intro hcomp_diff
        let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
          fun t ↦ x + (t - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        have hγ0 : γ (x 0) = x := by simp [γ]
        have hγ_diff : DifferentiableAt ℝ γ (x 0) :=
          ((differentiableAt_const x).add
            ((differentiableAt_id.sub (differentiableAt_const (x 0))).smul_const _))
        have hcomp_diff' : DifferentiableAt ℝ ((iteratedDeriv a h) ∘ L0) (γ (x 0)) := by
          rwa [hγ0]
        have hsec : DifferentiableAt ℝ (((iteratedDeriv a h) ∘ L0) ∘ γ) (x 0) :=
          hcomp_diff'.comp (x 0) hγ_diff
        have heq : (((iteratedDeriv a h) ∘ L0) ∘ γ) = iteratedDeriv a h := by
          ext t
          simp [γ, L0]
        rw [heq] at hsec
        exact ha_diff hsec
      rw [fderiv_zero_of_not_differentiableAt hndiff, zero_apply,
        iteratedDeriv_succ, deriv_zero_of_not_differentiableAt ha_diff]

private lemma coordinateDeriv_replicate_one_comp_proj0
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : ℝ → W) (b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv (List.replicate (b + 1) (1 : Fin 2)) (fun y ↦ h (y 0)) x = 0 := by
  induction b generalizing x with
  | zero =>
    rw [List.replicate_one, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    change fderiv ℝ (h ∘ L0) x (EuclideanSpace.single 1 1) = 0
    by_cases hdiff : DifferentiableAt ℝ h (x 0)
    · have hcomp := hdiff.hasFDerivAt.comp x L0.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp [L0]
    · have hndiff : ¬ DifferentiableAt ℝ (h ∘ L0) x := by
        intro hcomp_diff
        let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
          fun t ↦ x + (t - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        have hγ0 : γ (x 0) = x := by simp [γ]
        have hγ_diff : DifferentiableAt ℝ γ (x 0) :=
          ((differentiableAt_const x).add
            ((differentiableAt_id.sub (differentiableAt_const (x 0))).smul_const _))
        have hcomp_diff' : DifferentiableAt ℝ (h ∘ L0) (γ (x 0)) := by
          rwa [hγ0]
        have hsec : DifferentiableAt ℝ ((h ∘ L0) ∘ γ) (x 0) :=
          hcomp_diff'.comp (x 0) hγ_diff
        have heq : ((h ∘ L0) ∘ γ) = h := by
          ext t
          simp [γ, L0]
        rw [heq] at hsec
        exact hdiff hsec
      rw [fderiv_zero_of_not_differentiableAt hndiff, zero_apply]
  | succ b ih =>
    rw [List.replicate_succ, TauCeti.coordinateDeriv_cons]
    have hfun : TauCeti.coordinateDeriv (List.replicate (b + 1) (1 : Fin 2))
        (fun y ↦ h (y 0)) = 0 :=
      funext fun y ↦ ih y
    rw [hfun]
    simp

private lemma clm_comp_iteratedDeriv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℝ →L[ℝ] W) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hfun : iteratedDeriv k (L ∘ f) = L ∘ iteratedDeriv k f := funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hfk : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) x
    exact (L.hasFDerivAt.comp_hasDerivAt x hfk.hasDerivAt).deriv

private lemma multiIndexPartial_sharpness_perturbation
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (α : Fin 2 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    multiIndexPartial α
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, f (y 0)]) x =
      WithLp.toLp 2 ![0, if α 1 = 0 then iteratedDeriv (α 0) f (x 0) else 0] := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ f u • c₀
  have hg_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, f (y 0)]) =
      fun y ↦ h (y 0) := by
    funext y
    ext i
    fin_cases i <;> simp [h, c₀]
  rw [multiIndexPartial_def, hg_eq]
  have hword : multiIndexWord α =
      List.replicate (α 0) (0 : Fin 2) ++ List.replicate (α 1) (1 : Fin 2) := by
    rw [multiIndexWord_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp
  rw [hword, TauCeti.coordinateDeriv_append]
  by_cases h1 : α 1 = 0
  · simp only [h1, List.replicate_zero, ↓reduceIte]
    rw [TauCeti.coordinateDeriv_nil _, coordinateDeriv_replicate_zero_comp_proj0 h (α 0) x]
    have hit : iteratedDeriv (α 0) h (x 0) = (iteratedDeriv (α 0) f (x 0)) • c₀ := by
      have hlin : h = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c₀) ∘ f := by
        ext u i
        fin_cases i <;> simp [h, c₀]
      rw [hlin, clm_comp_iteratedDeriv _ hf]
      simp
    rw [hit]
    ext i
    fin_cases i <;> simp [c₀]
  · simp only [h1, ↓reduceIte]
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h1
    have hinner : TauCeti.coordinateDeriv (List.replicate (b + 1) (1 : Fin 2))
        (fun y ↦ h (y 0)) = 0 :=
      funext fun y ↦ coordinateDeriv_replicate_one_comp_proj0 h b y
    have hrep : List.replicate (α 1) (1 : Fin 2) = List.replicate (b + 1) 1 := by
      rw [hb]
    have hzero : ∀ (m : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
        TauCeti.coordinateDeriv (List.replicate m (0 : Fin 2))
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) z = 0 := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ihm =>
        intro z
        rw [List.replicate_succ, TauCeti.coordinateDeriv_cons, funext ihm]
        simp
    rw [hrep, hinner, hzero]
    ext i
    fin_cases i <;> simp

/-- **Sharpness Example (`main.tex` lines 1704–1775):** In Theorem 12.1, `F^{n-1} M`
cannot be replaced by `F^{n-2} M`. For any `n ≥ 2`, there exists a `C^∞` action of
`G = Multiplicative ℝ^n` on `M = ℝ^2` (namely
`(s_1, …, s_n) • (x, y) = (x, y + ∑_{j=1}^n s_j x^j)`) which is fixpoint-rare, yet for every
`q₀ ∈ F^{n-2}(ℝ^2)` the stabilizer `Stab_G(q₀)` is non-discrete; consequently, no nonempty
open (in particular no dense open) `G`-invariant subset of `F^{n-2}(ℝ^2)` has a locally free
`G`-action. -/
theorem example_not_locallyFree_higherFrameBundle_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ (_ : MulAction
        (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2)))
      (_ : ContMDiffSMul (𝓡 n) (𝓡 2) ∞
        (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2))),
    let _ : ContMDiffConstSMul (𝓡 2) ∞
        (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓡 n) (I' := 𝓡 2) (n := ∞) s⟩
    IsFixpointRare
      (Subgroup.connectedComponentOfOne (Multiplicative (EuclideanSpace ℝ (Fin n))))
      (EuclideanSpace ℝ (Fin 2)) ∧
    (∀ q₀ : HigherFrameBundle 2 (n - 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ¬ DiscreteTopology
        (MulAction.stabilizer (Multiplicative (EuclideanSpace ℝ (Fin n))) q₀)) ∧
    (∀ Q : Set (HigherFrameBundle 2 (n - 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2))),
      IsOpen Q → Q.Nonempty →
      (∀ (s : Multiplicative (EuclideanSpace ℝ (Fin n)))
        (q : HigherFrameBundle 2 (n - 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2))),
          q ∈ Q → s • q ∈ Q) →
      ¬ ∀ q ∈ Q, DiscreteTopology
        (MulAction.stabilizer (Multiplicative (EuclideanSpace ℝ (Fin n))) q)) := by
  let instSmul := contMDiffSMul_sharpness n
  refine ⟨instMulActionSharpness n, instSmul, ?_⟩
  let _ : ContMDiffConstSMul (𝓡 2) ∞
      (Multiplicative (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓡 n) (I' := 𝓡 2) (n := ∞) s⟩
  have hpoint : ∀ q₀ : HigherFrameBundle 2 (n - 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ¬ DiscreteTopology
        (MulAction.stabilizer (Multiplicative (EuclideanSpace ℝ (Fin n))) q₀) := by
    intro q₀ hdisc
    let p₀ : EuclideanSpace ℝ (Fin 2) := higherFrameProj q₀
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin (n - 1) ↦
          ∑ j : Fin n, v j * iteratedDeriv i.1 (fun x : ℝ ↦ x ^ (j.1 + 1)) (p₀ 0)
        map_add' := fun u v ↦ by
          ext i
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext i
          simp [mul_assoc, Finset.mul_sum] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
      have hsum := LinearMap.finrank_range_add_finrank_ker T
      have hrk : Module.finrank ℝ (LinearMap.range T) ≤ n - 1 := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range T)
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have : Nontrivial (LinearMap.ker T) := Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨v₀, hv₀_ker⟩, hv₀_ne⟩ := exists_ne (0 : LinearMap.ker T)
    have hv₀ : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
    have hstab : ∀ t : ℝ, Multiplicative.ofAdd (t • v₀) ∈
        MulAction.stabilizer (Multiplicative (EuclideanSpace ℝ (Fin n))) q₀ := by
      intro t
      rw [MulAction.mem_stabilizer_iff]
      have hag : AgreeToOrder (𝓡 2) (𝓡 2) (0 + (n - 2)) (higherFrameProj q₀)
          (Diffeomorph.constSmul (𝓡 2) ∞ (Multiplicative.ofAdd (t • v₀)))
          (Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞) := by
        have hcd_s := (contMDiffAt_iff_contDiffAt (n := ∞) (x := higherFrameProj q₀)).mp
          (Diffeomorph.constSmul (𝓡 2) ∞ (Multiplicative.ofAdd (t • v₀))).contMDiffAt
        have hcd_id := (contMDiffAt_iff_contDiffAt (n := ∞) (x := higherFrameProj q₀)).mp
          (Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).contMDiffAt
        rw [Nat.zero_add, agreeToOrder_normedSpace_iff,
          agreeToOrderEuclid_iff_multiIndexPartial
            (hcd_s.of_le (WithTop.coe_le_coe.mpr le_top))
            (hcd_id.of_le (WithTop.coe_le_coe.mpr le_top))]
        refine ⟨hcd_s, hcd_id, fun α ↦ ?_⟩
        let f : ℝ → ℝ := fun x ↦ ∑ j : Fin n, (t * v₀ j) * x ^ (j.1 + 1)
        have hf : ContDiff ℝ ∞ f :=
          ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (j.1 + 1))
        let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ WithLp.toLp 2 ![0, f (x 0)]
        let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
        have hg_cd : ContDiff ℝ ∞ g :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
            (contDiff_pi.mpr fun i ↦ by
              fin_cases i
              · exact contDiff_const
              · exact hf.comp p0.contDiff)
        have hdecomp :
            (⇑(Diffeomorph.constSmul (𝓡 2) ∞ (Multiplicative.ofAdd (t • v₀)))) =
              _root_.id + g := by
          funext x
          rw [Diffeomorph.constSmul_apply, smul_sharpness, Pi.add_apply]
          ext i
          fin_cases i
          · simp [g]
          · simp [g, f, mul_assoc]
        have hid_eq : (⇑(Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞)) = _root_.id := rfl
        rw [hdecomp, hid_eq, multiIndexPartial_add_apply α.1
          (contDiffAt_id.of_le (by exact_mod_cast le_top))
          (hg_cd.contDiffAt.of_le (by exact_mod_cast le_top))]
        have hpart0 : multiIndexPartial α.1 g p₀ = 0 := by
          rw [multiIndexPartial_sharpness_perturbation hf α.1 p₀]
          ext i
          fin_cases i
          · simp
          · simp only [PiLp.zero_apply]
            split_ifs with hα1
            · have hα0_lt : α.1 0 < n - 1 := by
                have hsum2 : α.1 0 + α.1 1 ≤ n - 2 := by
                  simpa [Fin.sum_univ_two] using α.2
                omega
              change iteratedDeriv (α.1 0)
                (fun x : ℝ ↦ ∑ j : Fin n, (t * v₀ j) * x ^ (j.1 + 1)) (p₀ 0) = 0
              rw [iteratedDeriv_fun_sum fun (j : Fin n) _ ↦
                (contDiff_const.mul (contDiff_fun_id.pow (j.1 + 1))).contDiffAt]
              have hTi : T v₀ ⟨α.1 0, hα0_lt⟩ = 0 :=
                congrArg (fun w : EuclideanSpace ℝ (Fin (n - 1)) ↦ w ⟨α.1 0, hα0_lt⟩) hv₀_ker
              calc
                ∑ j : Fin n,
                    iteratedDeriv (α.1 0) (fun x : ℝ ↦ (t * v₀ j) * x ^ (j.1 + 1)) (p₀ 0) =
                  ∑ j : Fin n,
                    (t * v₀ j) * iteratedDeriv (α.1 0) (fun x : ℝ ↦ x ^ (j.1 + 1)) (p₀ 0) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hsm : (fun x : ℝ ↦ (t * v₀ j) * x ^ (j.1 + 1)) =
                      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (t * v₀ j)) ∘
                        (fun x : ℝ ↦ x ^ (j.1 + 1)) := by
                    ext x
                    simp [mul_comm]
                  rw [hsm, clm_comp_iteratedDeriv _ (contDiff_fun_id.pow (j.1 + 1))]
                  simp [mul_comm]
                _ = t * ∑ j : Fin n,
                    v₀ j * iteratedDeriv (α.1 0) (fun x : ℝ ↦ x ^ (j.1 + 1)) (p₀ 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
                _ = t * 0 := by simpa [T] using congrArg (t * ·) hTi
                _ = 0 := mul_zero t
            · rfl
        rw [hpart0, add_zero]
      have hframe_ag := (agreeToOrder_diffeomorph_iff_higherFrameDiffeomorph
        (d := 2) (j := n - 2) (i := 0) (q := q₀)).1 hag
      have hact_eq := hframe_ag.apply_eq
      rw [higherFrameDiffeomorph_refl] at hact_eq
      exact hact_eq
    let γ : ℝ → MulAction.stabilizer (Multiplicative (EuclideanSpace ℝ (Fin n))) q₀ :=
      fun t ↦ ⟨Multiplicative.ofAdd (t • v₀), hstab t⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (continuous_ofAdd.comp (continuous_id.smul continuous_const)) _
    have hopen0 : IsOpen (γ ⁻¹' {γ 0}) := (isOpen_discrete {γ 0}).preimage hγ_cont
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhds_iff.mp
      (hopen0.mem_nhds (Set.mem_preimage.mpr rfl))
    have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε0)]
      exact half_lt_self hε0
    have heq0 : γ (ε / 2) = γ 0 := hε_sub hhalf
    have hv_zero : (ε / 2) • v₀ = 0 := by
      simpa [γ] using congrArg Subtype.val heq0
    exact smul_ne_zero (half_pos hε0).ne' hv₀ hv_zero
  exact ⟨isFixpointRare_sharpness n, hpoint,
    fun Q _ ⟨q₀, hq₀⟩ _ hnot ↦ hpoint q₀ (hnot q₀ hq₀)⟩

end SharpnessExample

end Papers.arxiv_1608_06595
