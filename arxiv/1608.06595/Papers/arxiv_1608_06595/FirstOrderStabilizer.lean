module

public import Papers.arxiv_1608_06595.Actions

import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation

/-!
# First-Order Stabilizers and Upper Semicontinuity of Stabilizer Dimensions

This module formalizes the first-order stabilizer $\mathrm{Stab}'_G(p)$, its Lie algebra
$\mathfrak{g}'_p$, and the upper semicontinuity of stabilizer dimensions from Section 2
(lines 350–364) of Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

- `Papers.arxiv_1608_06595.firstOrderStabilizer`: the subgroup $\mathrm{Stab}'_G(p)$ of group
  elements acting trivially on $T_p M$.
- `Papers.arxiv_1608_06595.isClosed_firstOrderStabilizer`: closedness of $\mathrm{Stab}'_G(p)$.
- `Papers.arxiv_1608_06595.firstOrderIsotropy`: the first-order isotropy Lie algebra
  $\mathfrak{g}'_p \le \mathfrak{g}_p$.
- `Papers.arxiv_1608_06595.isOpen_setOf_finrank_isotropy_lt` and
  `Papers.arxiv_1608_06595.isOpen_setOf_finrank_firstOrderIsotropy_lt`: upper semicontinuity
  of $p \mapsto \dim(\mathfrak{g}_p)$ and $p \mapsto \dim(\mathfrak{g}'_p)$.

## Main declarations

- `Papers.arxiv_1608_06595.firstOrderStabilizer`
- `Papers.arxiv_1608_06595.firstOrderStabilizer_def`
- `Papers.arxiv_1608_06595.firstOrderStabilizer_le_stabilizer`
- `Papers.arxiv_1608_06595.mem_firstOrderStabilizer_iff`
- `Papers.arxiv_1608_06595.isClosed_firstOrderStabilizer`
- `Papers.arxiv_1608_06595.firstOrderIsotropy`
- `Papers.arxiv_1608_06595.firstOrderIsotropy_def`
- `Papers.arxiv_1608_06595.mem_firstOrderIsotropy_iff`
- `Papers.arxiv_1608_06595.lieSubalgebraOfSubgroup_firstOrderStabilizer`
- `Papers.arxiv_1608_06595.firstOrderIsotropy_le_isotropy`
- `Papers.arxiv_1608_06595.isOpen_setOf_finrank_isotropy_lt`
- `Papers.arxiv_1608_06595.isOpen_setOf_finrank_firstOrderIsotropy_lt`

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 2 (lines 350–364):
    `Papers.arxiv_1608_06595.firstOrderStabilizer`,
    `Papers.arxiv_1608_06595.firstOrderIsotropy`,
    `Papers.arxiv_1608_06595.isOpen_setOf_finrank_isotropy_lt`,
    `Papers.arxiv_1608_06595.isOpen_setOf_finrank_firstOrderIsotropy_lt`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Module Set Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### Section 2: First-order stabilizer and upper semicontinuity of stabilizer dimensions -/

section FirstOrderStabilizer

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  [TopologicalSpace M] [ChartedSpace HM M]
  (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul IM 1 G M]

/-- The **first-order stabilizer** `Stab'_G(p)` of a point `p : M`: the subgroup of elements
`g : G` whose induced tangent map `T(g • ·)` fixes every tangent vector at `p`. -/
@[expose]
def firstOrderStabilizer (p : M) : Subgroup G where
  carrier := {g : G | ∀ v : TangentSpace IM p,
    tangentMap IM IM (fun x : M ↦ g • x) ⟨p, v⟩ = ⟨p, v⟩}
  one_mem' := by
    intro v
    have h1 : (fun x : M ↦ (1 : G) • x) = id := funext fun x ↦ one_smul G x
    rw [h1, tangentMap_id, id_eq]
  mul_mem' := by
    intro g₁ g₂ hg₁ hg₂ v
    have hcomp : (fun x : M ↦ (g₁ * g₂) • x) = (fun x : M ↦ g₁ • x) ∘ (fun x : M ↦ g₂ • x) :=
      funext fun x ↦ mul_smul g₁ g₂ x
    have h1 : MDifferentiableAt IM IM (fun x : M ↦ g₁ • x) (g₂ • p) :=
      (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g₁).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt IM IM (fun x : M ↦ g₂ • x) p :=
      (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g₂).mdifferentiableAt one_ne_zero
    rw [hcomp, tangentMap_comp_at ⟨p, v⟩ h1 h2, hg₂ v, hg₁ v]
  inv_mem' := by
    intro g hg v
    have hcomp : (fun x : M ↦ g⁻¹ • x) ∘ (fun x : M ↦ g • x) = id :=
      funext fun x ↦ inv_smul_smul g x
    have h1 : MDifferentiableAt IM IM (fun x : M ↦ g⁻¹ • x) (g • p) :=
      (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g⁻¹).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt IM IM (fun x : M ↦ g • x) p :=
      (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g).mdifferentiableAt one_ne_zero
    have hstep := tangentMap_comp_at (I := IM) (I' := IM) (I'' := IM)
      (f := fun x : M ↦ g • x) (g := fun x : M ↦ g⁻¹ • x) ⟨p, v⟩ h1 h2
    rw [hcomp, tangentMap_id, id_eq, hg v] at hstep
    exact hstep.symm

/-- Unfolding definition of `Papers.arxiv_1608_06595.firstOrderStabilizer`. -/
theorem firstOrderStabilizer_def (p : M) :
    (firstOrderStabilizer IM G p : Set G) =
      {g : G | ∀ v : TangentSpace IM p, tangentMap IM IM (fun x : M ↦ g • x) ⟨p, v⟩ = ⟨p, v⟩} :=
  rfl

variable {IM G}

/-- Every element of the first-order stabilizer fixes the base point `p`. -/
theorem firstOrderStabilizer_le_stabilizer (p : M) :
    firstOrderStabilizer IM G p ≤ MulAction.stabilizer G p := by
  intro g hg
  have h0 := congrArg Bundle.TotalSpace.proj (hg 0)
  simpa [tangentMap, MulAction.mem_stabilizer_iff] using h0

/-- An element `g : G` lies in `Stab'_G(p)` if and only if `g • p = p` and the differential
`mfderiv IM IM (g • ·) p` acts as the identity on `TangentSpace IM p`. -/
theorem mem_firstOrderStabilizer_iff {p : M} {g : G} :
    g ∈ firstOrderStabilizer IM G p ↔
      g • p = p ∧
        ∀ v : TangentSpace IM p,
          (mfderiv IM IM (fun x : M ↦ g • x) p v : EM) = (v : EM) := by
  constructor
  · intro hg
    have hgp : g • p = p := firstOrderStabilizer_le_stabilizer p hg
    refine ⟨hgp, fun v ↦ ?_⟩
    have hv : ((tangentMap IM IM (fun x : M ↦ g • x) ⟨p, v⟩).snd : EM) = (v : EM) :=
      congrArg (fun z : TangentBundle IM M ↦ (z.snd : EM)) (hg v)
    exact hv
  · rintro ⟨hgp, hmf⟩ v
    change (⟨g • p, mfderiv IM IM (fun x : M ↦ g • x) p v⟩ : TangentBundle IM M) = ⟨p, v⟩
    exact Bundle.TotalSpace.ext hgp (heq_of_eq (hmf v))

end FirstOrderStabilizer

private theorem isOpen_setOf_finrank_lt_of_continuousAt_rank_add
    {E M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : M → ℕ} (k : ℕ)
    (hlocal : ∀ p₀ : M, d p₀ < k →
      ∃ (L : M → (E →L[ℝ] F)), ContinuousAt L p₀ ∧
        ∀ᶠ p in 𝓝 p₀, Module.finrank ℝ (LinearMap.range (L p).toLinearMap) + d p =
          Module.finrank ℝ E) :
    IsOpen {p : M | d p < k} := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  obtain ⟨L, hL_cont, hrank_eq⟩ := hlocal p₀ hp₀
  set r₀ := Module.finrank ℝ E - d p₀
  have hr₀_mem : L p₀ ∈ {T : E →L[ℝ] F | (r₀ : Cardinal) ≤ (T : E →ₗ[ℝ] F).rank} := by
    have h0 := hrank_eq.self_of_nhds
    rw [Set.mem_ofPred_eq, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
    omega
  have hopen_rk : IsOpen {T : E →L[ℝ] F | (r₀ : Cardinal) ≤ (T : E →ₗ[ℝ] F).rank} :=
    isOpen_setOfPred_nat_le_rank r₀
  have hev_rk : ∀ᶠ p in 𝓝 p₀, r₀ ≤ Module.finrank ℝ (LinearMap.range (L p).toLinearMap) := by
    filter_upwards [hL_cont.preimage_mem_nhds (hopen_rk.mem_nhds hr₀_mem)] with p hp
    rw [Set.mem_preimage, Set.mem_ofPred_eq, LinearMap.rank, ← Module.finrank_eq_rank,
      Nat.cast_le] at hp
    exact hp
  filter_upwards [hev_rk, hrank_eq] with p hrk hsum
  have hp₀_lt : d p₀ < k := hp₀
  omega

section FirstOrderLieAlgebraAndSemicontinuity

variable {EG HG : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G]
  [MulAction G M] [ContMDiffSMul IG IM ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [IG.Boundaryless] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] [T2Space M] in
/-- The **first-order isotropy Lie algebra** `𝔤'_p` of a smooth Lie group action at `p : M`,
defined as the submodule of `GroupLieAlgebra IG G` corresponding to the Lie algebra of the closed
subgroup `Stab'_G(p)`. -/
@[expose]
noncomputable def firstOrderIsotropy (p : M) :
    Submodule ℝ (GroupLieAlgebra IG G) :=
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
    (firstOrderStabilizer IM G p)).toSubmodule).map e.toLinearEquiv.toLinearMap

omit [IG.Boundaryless] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] [T2Space M] in
/-- Unfolding characterization of `Papers.arxiv_1608_06595.firstOrderIsotropy`. -/
theorem firstOrderIsotropy_def (p : M) :
    firstOrderIsotropy IG IM G p =
      let _ : ContMDiffConstSMul IM 1 G M :=
        ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
          ENat.LEInfty.out⟩
      let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
        BoundarylessManifold.isInteriorPoint
      ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
        (firstOrderStabilizer IM G p)).toSubmodule).map e.toLinearEquiv.toLinearMap :=
  rfl

variable {IG IM G}

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] in
/-- The first-order stabilizer `Stab'_G(p)` is a closed subgroup of `G`. -/
theorem isClosed_firstOrderStabilizer (p : M) :
    IsClosed (@firstOrderStabilizer EM HM M _ _ _ IM _ _ G _ _
      ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
        ENat.LEInfty.out⟩ p : Set G) := by
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  have : IsManifold IG 1 G := .of_le ENat.LEInfty.out
  have : IsManifold IM 1 M := .of_le ENat.LEInfty.out
  have : ContMDiffSMul IG IM 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  have hstab_closed : IsClosed (MulAction.stabilizer G p : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  let hd : ∀ g ∈ MulAction.stabilizer G p, MDifferentiableAt IM IM (fun y : M ↦ g • y) p :=
    fun g _ ↦ (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g).mdifferentiableAt
      one_ne_zero
  have hcont : Continuous (TauCeti.tangentRepresentation (I := IM) hd) :=
    TauCeti.continuous_tangentRepresentation IG hd
  have hsub_closed : IsClosed
      {g : MulAction.stabilizer G p | TauCeti.tangentRepresentation (I := IM) hd g = 1} :=
    isClosed_singleton.preimage hcont
  have himg : (Subtype.val ''
      {g : MulAction.stabilizer G p | TauCeti.tangentRepresentation (I := IM) hd g = 1}) =
      (firstOrderStabilizer IM G p : Set G) := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, mem_firstOrderStabilizer_iff]
    constructor
    · rintro ⟨⟨g', hg'⟩, h1, rfl⟩
      refine ⟨hg', fun v ↦ ?_⟩
      have hv := DFunLike.congr_fun h1 v
      rw [TauCeti.tangentRepresentation_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply] at hv
      exact hv
    · rintro ⟨hgp, hmf⟩
      refine ⟨⟨g, hgp⟩, ?_, rfl⟩
      ext v
      rw [TauCeti.tangentRepresentation_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
      exact hmf v
  rw [← himg]
  exact hstab_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed

omit [IG.Boundaryless] [FiniteDimensional ℝ EM] [IM.Boundaryless] in
/-- Membership characterization of `Papers.arxiv_1608_06595.firstOrderIsotropy`: `ξ ∈ 𝔤'_p` if and
only if the
one-parameter subgroup `t ↦ exp (t ξ)` lies in `Stab'_G(p)`. -/
theorem mem_firstOrderIsotropy_iff {p : M} {ξ : GroupLieAlgebra IG G} :
    ξ ∈ firstOrderIsotropy IG IM G p ↔
      ∀ t : ℝ, (let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
          mulInvariantExp (I := IG) (t • ξ)) ∈
        @firstOrderStabilizer EM HM M _ _ _ IM _ _ G _ _
          ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
            ENat.LEInfty.out⟩ p := by
  let _ : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hcl : IsClosed (firstOrderStabilizer IM G p : Set G) :=
    isClosed_firstOrderStabilizer (IG := IG) (IM := IM) p
  change ξ ∈ ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
    (firstOrderStabilizer IM G p)).toSubmodule).map e.toLinearEquiv.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩ t
    have hXt : lieExp (I := IG) (t • X) ∈ firstOrderStabilizer IM G p :=
      (TauCeti.Lie.mem_lieSubalgebraOfSubgroup hcl).1 hX t
    rw [lieExp_eq_mulInvariantExp, map_smul] at hXt
    rw [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
    exact hXt
  · intro h
    refine ⟨e.symm ξ, ?_, e.apply_symm_apply ξ⟩
    rw [LieSubalgebra.mem_toSubmodule, TauCeti.Lie.mem_lieSubalgebraOfSubgroup hcl]
    intro t
    rw [lieExp_eq_mulInvariantExp, map_smul]
    have hEq : leftInvariantDerivationEquivGroupLieAlgebra
        (I := IG) (G := G) BoundarylessManifold.isInteriorPoint (e.symm ξ) = ξ :=
        by
      rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
      exact e.apply_symm_apply ξ
    rw [hEq]
    exact h t

omit [IG.Boundaryless] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] [T2Space M] in
/-- The Lie algebra of the closed subgroup `Stab'_G(p)` pulls back from `firstOrderIsotropy` under
the canonical derivation-to-tangent Lie equivalence. -/
theorem lieSubalgebraOfSubgroup_firstOrderStabilizer (p : M) :
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
      (@firstOrderStabilizer EM HM M _ _ _ IM _ _ G _ _
        ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
          ENat.LEInfty.out⟩ p)).toSubmodule =
      (firstOrderIsotropy IG IM G p).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap := by
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  ext X
  simp only [firstOrderIsotropy, Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hX
    exact ⟨X, hX, rfl⟩
  · rintro ⟨Y, hY, hYX⟩
    have hEq : Y = X := e.injective hYX
    rwa [← hEq]

omit [IG.Boundaryless] in
/-- The first-order isotropy space `𝔤'_p` is contained in the isotropy algebra `𝔤_p`. -/
theorem firstOrderIsotropy_le_isotropy (p : M) :
    firstOrderIsotropy IG IM G p ≤
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  have hmem := fun {ξ : GroupLieAlgebra IG G} ↦
    mem_firstOrderIsotropy_iff (IG := IG) (IM := IM) (G := G) (p := p) (ξ := ξ)
  intro ξ hξ
  rw [LieSubalgebra.mem_toSubmodule, TauCeti.Lie.mem_isotropy_fundamental_iff (I' := IM)]
  intro t
  exact firstOrderStabilizer_le_stabilizer p (hmem.1 hξ t)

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

omit [T2Space G] [T2Space M] in
/-- **Upper semicontinuity of stabilizer dimension.** For every `k : ℕ`, the set of points `p : M`
with `dim 𝔤_p < k` is open in `M`. -/
theorem isOpen_setOf_finrank_isotropy_lt (k : ℕ) :
    IsOpen {p : M |
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) < k} := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  refine isOpen_setOf_finrank_lt_of_continuousAt_rank_add (E := EG) (F := EM) k fun p₀ _ ↦ ?_
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM p₀
  let a : EG → EM → EM := fun u x ↦ ψ (φ.symm u • ψ.symm x)
  have hp₀src : p₀ ∈ ψ.source := mem_extChartAt_source p₀
  have ha_smooth : ContDiffAt ℝ ∞ (fun z : EG × EM ↦ a z.1 z.2) (φ 1, ψ p₀) :=
    contDiffAt_coordAction (IG := IG) (IM := IM) (G := G) hp₀src
  let L : EM → (EG →L[ℝ] EM) := fun x ↦ fderiv ℝ (fun u ↦ a u x) (φ 1)
  have hL_cont : ContinuousAt L (ψ p₀) := by
    have hswap : ContDiffAt ℝ ∞ (Function.uncurry fun x u ↦ a u x) (ψ p₀, φ 1) :=
      ContDiffAt.comp (g := fun z : EG × EM ↦ a z.1 z.2) (f := Prod.swap) (ψ p₀, φ 1)
        ha_smooth (ContinuousLinearEquiv.prodComm ℝ EM EG).contDiff.contDiffAt
    exact (hswap.fderiv (g := fun _ : EM ↦ φ 1) contDiffAt_const (by simp) :
      ContDiffAt ℝ 0 L (ψ p₀)).continuousAt
  refine ⟨L ∘ ψ, hL_cont.comp (continuousAt_extChartAt (I := IM) p₀), ?_⟩
  filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hp₀src] with p hp
  have hmf_orb : MDifferentiableAt IG IM (fun g : G ↦ g • p) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) p).mdifferentiableAt
      (by simp)
  have h1p : (1 : G) • p = p := one_smul G p
  have hchart_p : p ∈ (chartAt HM p₀).source := by rwa [← extChartAt_source IM]
  have hrank_p := TauCeti.mfderivRank_eq_finrank_range_fderivWithin (I := IG) (J := IM)
    (x₀ := (1 : G)) (y₀ := p₀) hmf_orb (mem_chart_source HG 1) (by rwa [h1p])
  rw [IG.range_eq_univ, fderivWithin_univ] at hrank_p
  have hfun_eq : (ψ ∘ (fun g : G ↦ g • p) ∘ φ.symm) = fun u ↦ a u (ψ p) := by
    funext u
    simp [a, ψ.left_inv hp]
  rw [hfun_eq] at hrank_p
  have hsum := finrank_sub_mfderivRank_orbitMap_one (IG := IG) (IM := IM) (G := G) p
  have hle := TauCeti.mfderivRank_le_finrank_source (I := IG) (J := IM)
    (f := fun g : G ↦ g • p) (x := (1 : G))
  change Module.finrank ℝ (LinearMap.range (L (ψ p)).toLinearMap) +
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) =
    Module.finrank ℝ EG
  rw [← hrank_p]
  omega

/-- Coordinate characterization of `firstOrderIsotropy`: in charts around `1 : G` and `p₀ : M`,
for every `p` in the chart source, an element `ξ ∈ 𝔤` lies in `𝔤'_p` if and only if both
`D_u a(φ 1, ψ p) ξ = 0` and `D_u (D_x a(·, ψ p))(φ 1) ξ = 0`. -/
private theorem mem_firstOrderIsotropy_iff_coord_ker
    {p₀ p : M} (hp : p ∈ (extChartAt IM p₀).source) (ξ : GroupLieAlgebra IG G) :
    ξ ∈ firstOrderIsotropy IG IM G p ↔
      fderiv ℝ (fun u ↦ extChartAt IM p₀
          ((extChartAt IG (1 : G)).symm u • (extChartAt IM p₀).symm (extChartAt IM p₀ p)))
        (extChartAt IG (1 : G) 1) (tangentSpaceCastModel IG (1 : G) ξ) = 0 ∧
      fderiv ℝ (fun u ↦ fderiv ℝ (fun x ↦ extChartAt IM p₀
          ((extChartAt IG (1 : G)).symm u • (extChartAt IM p₀).symm x)) (extChartAt IM p₀ p))
        (extChartAt IG (1 : G) 1) (tangentSpaceCastModel IG (1 : G) ξ) = 0 := by
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM p₀
  let a : EG → EM → EM := fun u x ↦ ψ (φ.symm u • ψ.symm x)
  let ξ₀ : EG := tangentSpaceCastModel IG (1 : G) ξ
  change ξ ∈ firstOrderIsotropy IG IM G p ↔
    fderiv ℝ (fun u ↦ a u (ψ p)) (φ 1) ξ₀ = 0 ∧
    fderiv ℝ (fun u ↦ fderiv ℝ (fun x ↦ a u x) (ψ p)) (φ 1) ξ₀ = 0
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have : IsManifold IG 1 G := .of_le ENat.LEInfty.out
  have : IsManifold IM 1 M := .of_le ENat.LEInfty.out
  let _ : ContMDiffConstSMul IM 1 G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g).of_le
      ENat.LEInfty.out⟩
  have hmem_iso := mem_firstOrderIsotropy_iff (IG := IG) (IM := IM) (G := G) (p := p) (ξ := ξ)
  have h1src : (1 : G) ∈ φ.source := mem_extChartAt_source (1 : G)
  have hptgt : ψ p ∈ ψ.target := ψ.map_source hp
  have h_base_iff : fderiv ℝ (fun u ↦ a u (ψ p)) (φ 1) ξ₀ = 0 ↔
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • ξ) • p = p := by
    rw [TauCeti.mulInvariantExp_smul_smul_eq_iff (I := IG) (I' := IM),
      TauCeti.fundamentalVectorField_apply]
    have hmf_orb : MDifferentiableAt IG IM (fun g : G ↦ g • p) 1 :=
      (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) p).mdifferentiableAt
        (by simp)
    have hchart_p : (1 : G) • p ∈ (chartAt HM p₀).source := by
      rw [one_smul, ← extChartAt_source IM]
      exact hp
    have hhas := hmf_orb.hasMFDerivAt.hasFDerivWithinAt_of_mem_source
      (mem_chart_source HG 1) hchart_p
    rw [IG.range_eq_univ, hasFDerivWithinAt_univ] at hhas
    have hfun_eq : (ψ ∘ (fun g : G ↦ g • p) ∘ φ.symm) = fun u ↦ a u (ψ p) := by
      funext u
      simp [a, ψ.left_inv hp]
    rw [hfun_eq] at hhas
    have hp' : (1 : G) • p ∈ (extChartAt IM p₀).source := by rwa [one_smul]
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := IM) hp'
    have hB_eq : mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← IG.range_eq_univ]
      exact mfderivWithin_range_extChartAt_symm (I := IG) (x := (1 : G))
    have hD_eq := DFunLike.congr_fun hhas.fderiv ξ₀
    have hval : fderiv ℝ (fun u ↦ a u (ψ p)) (φ 1) ξ₀ =
        tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))
          (A (mfderiv IG IM (fun g : G ↦ g • p) 1 ξ)) := by
      rw [hD_eq]
      have hBξ : mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1)
          ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm ξ₀) = ξ := by
        have h1 := DFunLike.congr_fun hB_eq ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm ξ₀)
        exact h1
      change tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))
        (mfderiv IM 𝓘(ℝ, EM) ψ ((1 : G) • p)
          (mfderiv IG IM (fun g : G ↦ g • p) 1
            (mfderivWithin 𝓘(ℝ, EG) IG φ.symm Set.univ (φ 1)
              ((tangentSpaceCastModel 𝓘(ℝ, EG) (φ 1)).symm ξ₀)))) = _
      rw [hBξ, ← hA]
      rfl
    rw [hval, (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ ((1 : G) • p))).map_eq_zero_iff]
    exact A.map_eq_zero_iff
  let c : ℝ → G := fun t ↦ mulInvariantExp (I := IG) (t • ξ)
  have hc_sm : ContMDiff 𝓘(ℝ, ℝ) IG ∞ c := contMDiff_mulInvariantExp_smul ξ
  have hc0 : c 0 = 1 := by simp [c]
  have hc_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) IG c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ξ) :=
    hasMFDerivAt_mulInvariantExp_smul_zero (I := IG) (G := G) ξ
  let γ : ℝ → EG := fun t ↦ φ (c t)
  have hγ_deriv : HasDerivAt γ ξ₀ 0 := by
    have hφ_has : HasMFDerivAt IG 𝓘(ℝ, EG) φ (c 0) (ContinuousLinearMap.id ℝ _) := by
      rw [hc0]
      exact TauCeti.hasMFDerivAt_extChartAt_self (I := IG) (1 : G)
    have hcomp_mf := hφ_has.comp 0 hc_deriv
    have hcomp_fderiv : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight ξ₀) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 hcomp_mf
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using
      hcomp_fderiv.hasDerivAt
  let F : EG → (EM →L[ℝ] EM) := fun u ↦ fderiv ℝ (fun x ↦ a u x) (ψ p)
  have ha_sm : ContDiffAt ℝ ∞ (fun z : EG × EM ↦ a z.1 z.2) (φ 1, ψ p) :=
    contDiffAt_coordAction (IG := IG) (IM := IM) (G := G) hp
  have hF_diff : DifferentiableAt ℝ F (φ 1) :=
    (ContDiffAt.fderiv (f := a) (g := fun _ : EG ↦ ψ p) ha_sm contDiffAt_const
      (by simp) : ContDiffAt ℝ 1 F (φ 1)).differentiableAt one_ne_zero
  obtain ⟨A₀, hA₀⟩ := isInvertible_mfderiv_extChartAt (I := IM) hp
  let A : TangentSpace IM p ≃L[ℝ] EM :=
    A₀.trans (tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p))
  have hA_apply : ∀ v : TangentSpace IM p,
      A v = tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p) (mfderiv IM 𝓘(ℝ, EM) ψ p v) := by
    intro v
    change tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p) (A₀ v) = _
    rw [← hA₀]
    rfl
  let hd : ∀ g ∈ MulAction.stabilizer G p, MDifferentiableAt IM IM (fun y : M ↦ g • y) p :=
    fun g _ ↦ (ContMDiffConstSMul.contMDiff_const_smul (I := IM) (n := 1) g).mdifferentiableAt
      one_ne_zero
  let τ := TauCeti.tangentRepresentation (I := IM) hd
  have hF_conj : ∀ (g : G) (hg : g ∈ φ.source) (hgp : g ∈ MulAction.stabilizer G p),
      F (φ g) = A.toContinuousLinearMap ∘L (τ ⟨g, hgp⟩) ∘L A.symm.toContinuousLinearMap := by
    intro g hg hgp
    have hgp_eq : g • p = p := hgp
    have hg_md : MDifferentiableAt IM IM (fun x : M ↦ g • x) p := hd g hgp
    have hchart_p : p ∈ (chartAt HM p₀).source := by rwa [← extChartAt_source IM]
    have hhas := hg_md.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hchart_p (by rwa [hgp_eq])
    have hcomp_id := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := IM) hp
    rw [IM.range_eq_univ, hasFDerivWithinAt_univ] at hhas
    have hfun : (ψ ∘ (fun x : M ↦ g • x) ∘ ψ.symm) = fun x ↦ a (φ g) x := by
      funext x
      simp [a, φ.left_inv hg]
    rw [hfun] at hhas
    have hA_inv_apply : ∀ w : EM,
        tangentSpaceCast IM (ψ.symm (ψ p)) p
          (mfderivWithin 𝓘(ℝ, EM) IM ψ.symm Set.univ (ψ p)
            ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)).symm w)) = A.symm w := by
      intro w
      rw [← IM.range_eq_univ]
      apply A.injective
      rw [A.apply_symm_apply]
      have h1 := DFunLike.congr_fun hcomp_id ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)).symm w)
      have hcast_eq : A (tangentSpaceCast IM (ψ.symm (ψ p)) p
          (mfderivWithin 𝓘(ℝ, EM) IM ψ.symm (Set.range IM) (ψ p)
            ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)).symm w))) =
          tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)
            ((mfderiv IM 𝓘(ℝ, EM) ψ p ∘L
              mfderivWithin 𝓘(ℝ, EM) IM ψ.symm (Set.range IM) (ψ p))
              ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)).symm w)) := by
        rw [hA_apply]
        rfl
      rw [hcast_eq, h1, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]
    have h_step : ∀ (y : M) (hy : y = p) (v : TangentSpace IM y),
        tangentSpaceCastModel 𝓘(ℝ, EM) (ψ y) (mfderiv IM 𝓘(ℝ, EM) ψ y v) =
          A (tangentSpaceCast IM y p v) := by
      rintro y rfl v
      have hself : tangentSpaceCast IM y y v = v := rfl
      rw [hself, hA_apply]
    ext w
    have hfderiv_w : F (φ g) w = fderiv ℝ (fun x ↦ a (φ g) x) (ψ p) w := rfl
    rw [hfderiv_w, hhas.fderiv]
    have h_lhs : (mfderiv IM 𝓘(ℝ, EM) ψ (g • p) ∘L mfderiv IM IM (fun x : M ↦ g • x) p ∘L
        mfderivWithin 𝓘(ℝ, EM) IM ψ.symm Set.univ (ψ p) : EM →L[ℝ] EM) w =
        tangentSpaceCastModel 𝓘(ℝ, EM) (ψ (g • p))
          (mfderiv IM 𝓘(ℝ, EM) ψ (g • p)
            (mfderiv IM IM (fun x : M ↦ g • x) p
              (tangentSpaceCast IM (ψ.symm (ψ p)) p
                (mfderivWithin 𝓘(ℝ, EM) IM ψ.symm Set.univ (ψ p)
                  ((tangentSpaceCastModel 𝓘(ℝ, EM) (ψ p)).symm w))))) := rfl
    have hcast_τ : tangentSpaceCast IM (g • p) p (mfderiv IM IM (fun x : M ↦ g • x) p (A.symm w)) =
        τ ⟨g, hgp⟩ (A.symm w) := by
      simp only [τ, TauCeti.tangentRepresentation_apply]
      rfl
    rw [h_lhs, hA_inv_apply w, h_step (g • p) hgp_eq, hcast_τ]
    rfl
  rw [hmem_iso]
  constructor
  · intro h
    have hstab : ∀ t : ℝ, c t ∈ MulAction.stabilizer G p :=
      fun t ↦ firstOrderStabilizer_le_stabilizer p (h t)
    refine ⟨h_base_iff.2 hstab, ?_⟩
    have hF_ev : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ ContinuousLinearMap.id ℝ EM := by
      have hopen0 : c ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
        hc_sm.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (1 : G)).mem_nhds (by rwa [hc0]))
      filter_upwards [hopen0] with t ht
      have hct := (mem_firstOrderStabilizer_iff (IM := IM)).1 (h t)
      have hτ1 : τ ⟨c t, hstab t⟩ = 1 := by
        ext v
        rw [TauCeti.tangentRepresentation_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply]
        exact hct.2 v
      rw [Function.comp_apply, hF_conj (c t) ht (hstab t), hτ1, ContinuousLinearMap.one_def]
      ext w
      simp
    have hderiv0 : HasDerivAt (F ∘ γ) (fderiv ℝ F (φ 1) ξ₀) 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F (φ 1)) (γ 0) := by
        simpa [γ, hc0] using hF_diff.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hγ_deriv
    have hderiv_const : HasDerivAt (F ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ EM)).congr_of_eventuallyEq hF_ev
    exact hderiv0.unique hderiv_const
  · rintro ⟨hbase, hlin⟩
    have hstab : ∀ t : ℝ, c t ∈ MulAction.stabilizer G p := h_base_iff.1 hbase
    let cg : ℝ → MulAction.stabilizer G p := fun t ↦ ⟨c t, hstab t⟩
    let ρ : ℝ → (EM →L[ℝ] EM) := fun t ↦
      A.toContinuousLinearMap ∘L (τ (cg t)) ∘L A.symm.toContinuousLinearMap
    have hcg0 : cg 0 = 1 := Subtype.ext hc0
    have hcg_add : ∀ s t : ℝ, cg (s + t) = cg s * cg t := fun s t ↦
      Subtype.ext (by simp only [cg, c, mulInvariantExp_add_smul, Subgroup.coe_mul])
    have hρ0 : ρ 0 = ContinuousLinearMap.id ℝ EM := by
      have hτ0 : τ (cg 0) = 1 := by rw [hcg0, map_one]
      ext w
      simp [ρ, hτ0, ContinuousLinearMap.one_def]
    have hρ_add : ∀ s t : ℝ, ρ (s + t) = (ρ s).comp (ρ t) := by
      intro s t
      have hτ_mul : τ (cg (s + t)) = (τ (cg s)) * (τ (cg t)) := by
        rw [hcg_add, map_mul]
      ext w
      simp [ρ, hτ_mul, ContinuousLinearMap.mul_def]
    have hρ_ev : ρ =ᶠ[𝓝 (0 : ℝ)] (F ∘ γ) := by
      have hopen0 : c ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
        hc_sm.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (1 : G)).mem_nhds (by rwa [hc0]))
      filter_upwards [hopen0] with t ht
      exact (hF_conj (c t) ht (hstab t)).symm
    have hρ_deriv0 : HasDerivAt ρ 0 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F (φ 1)) (γ 0) := by
        simpa [γ, hc0] using hF_diff.hasFDerivAt
      have h2 := (h1.comp_hasDerivAt 0 hγ_deriv).congr_of_eventuallyEq hρ_ev
      rwa [hlin] at h2
    have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ 0 t := by
      intro t
      let compL : (EM →L[ℝ] EM) →L[ℝ] (EM →L[ℝ] EM) :=
        ContinuousLinearMap.compL ℝ EM EM EM (ρ t)
      have h0_comp : HasDerivAt (compL ∘ ρ) 0 (t - t) := by
        rw [sub_self]
        simpa using compL.hasFDerivAt.comp_hasDerivAt 0 hρ_deriv0
      have hcomp := HasDerivAt.comp_sub_const (x := t) (a := t) h0_comp
      have hfun : (fun s : ℝ ↦ (compL ∘ ρ) (s - t)) = ρ := by
        funext s
        simp only [Function.comp_apply, compL, ContinuousLinearMap.compL_apply]
        rw [← hρ_add t (s - t), add_sub_cancel]
      rwa [hfun] at hcomp
    have hρ_const : ∀ t : ℝ, ρ t = ContinuousLinearMap.id ℝ EM := fun t ↦ by
      have h := is_const_of_deriv_eq_zero (fun s ↦ (hρ_deriv s).differentiableAt)
        (fun s ↦ (hρ_deriv s).deriv) t 0
      exact h.trans hρ0
    intro t
    rw [mem_firstOrderStabilizer_iff (IM := IM)]
    refine ⟨hstab t, fun v ↦ ?_⟩
    have h1 := DFunLike.congr_fun (hρ_const t) (A v)
    simp only [ρ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, A.symm_apply_apply] at h1
    have h2 : τ (cg t) v = v := A.injective h1
    rw [TauCeti.tangentRepresentation_apply] at h2
    exact h2

/-- **Upper semicontinuity of first-order stabilizer dimension.** For every `k : ℕ`, the set of
points `p : M` with `dim 𝔤'_p < k` is open in `M`. -/
theorem isOpen_setOf_finrank_firstOrderIsotropy_lt (k : ℕ) :
    IsOpen {p : M | Module.finrank ℝ (firstOrderIsotropy IG IM G p) < k} := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  refine isOpen_setOf_finrank_lt_of_continuousAt_rank_add
    (E := EG) (F := EM × (EM →L[ℝ] EM)) k fun p₀ _ ↦ ?_
  let φ := extChartAt IG (1 : G)
  let ψ := extChartAt IM p₀
  let a : EG → EM → EM := fun u x ↦ ψ (φ.symm u • ψ.symm x)
  have hp₀src : p₀ ∈ ψ.source := mem_extChartAt_source p₀
  have ha_smooth : ContDiffAt ℝ ∞ (fun z : EG × EM ↦ a z.1 z.2) (φ 1, ψ p₀) :=
    contDiffAt_coordAction (IG := IG) (IM := IM) (G := G) hp₀src
  let L₁ : EM → (EG →L[ℝ] EM) := fun x ↦ fderiv ℝ (fun u ↦ a u x) (φ 1)
  let b : EG × EM → (EM →L[ℝ] EM) := fun z ↦ fderiv ℝ (fun x ↦ a z.1 x) z.2
  let L₂ : EM → (EG →L[ℝ] (EM →L[ℝ] EM)) := fun x ↦ fderiv ℝ (fun u ↦ b (u, x)) (φ 1)
  let L : EM → (EG →L[ℝ] (EM × (EM →L[ℝ] EM))) := fun x ↦ (L₁ x).prod (L₂ x)
  have hL₁_cont : ContinuousAt L₁ (ψ p₀) := by
    have hswap : ContDiffAt ℝ ∞ (Function.uncurry fun x u ↦ a u x) (ψ p₀, φ 1) :=
      ContDiffAt.comp (g := fun z : EG × EM ↦ a z.1 z.2) (f := Prod.swap) (ψ p₀, φ 1)
        ha_smooth (ContinuousLinearEquiv.prodComm ℝ EM EG).contDiff.contDiffAt
    exact (hswap.fderiv (g := fun _ : EM ↦ φ 1) contDiffAt_const (by simp) :
      ContDiffAt ℝ 0 L₁ (ψ p₀)).continuousAt
  have hb_smooth : ContDiffAt ℝ ∞ b (φ 1, ψ p₀) := by
    have hproj : ContDiffAt ℝ ∞ (fun q : (EG × EM) × EM ↦ (q.1.1, q.2)) ((φ 1, ψ p₀), ψ p₀) :=
      (ContDiffAt.comp (g := Prod.fst) (f := Prod.fst) ((φ 1, ψ p₀), ψ p₀)
        contDiffAt_fst contDiffAt_fst).prodMk contDiffAt_snd
    have hcomp : ContDiffAt ℝ ∞ (Function.uncurry fun (z : EG × EM) (x : EM) ↦ a z.1 x)
        ((φ 1, ψ p₀), ψ p₀) :=
      ContDiffAt.comp (g := fun z : EG × EM ↦ a z.1 z.2) ((φ 1, ψ p₀), ψ p₀) ha_smooth hproj
    exact hcomp.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  have hL₂_cont : ContinuousAt L₂ (ψ p₀) := by
    have hswap : ContDiffAt ℝ ∞ (Function.uncurry fun x u ↦ b (u, x)) (ψ p₀, φ 1) :=
      ContDiffAt.comp (g := b) (f := Prod.swap) (ψ p₀, φ 1)
        hb_smooth (ContinuousLinearEquiv.prodComm ℝ EM EG).contDiff.contDiffAt
    exact (hswap.fderiv (g := fun _ : EM ↦ φ 1) contDiffAt_const (by simp) :
      ContDiffAt ℝ 0 L₂ (ψ p₀)).continuousAt
  have hL_cont : ContinuousAt L (ψ p₀) := by
    let prodCLE := ContinuousLinearMap.prodL ℝ (𝕜 := ℝ) (E := EG) (F := EM) (G := EM →L[ℝ] EM)
    exact prodCLE.continuous.continuousAt.comp (hL₁_cont.prodMk hL₂_cont)
  refine ⟨L ∘ ψ, hL_cont.comp (continuousAt_extChartAt (I := IM) p₀), ?_⟩
  filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hp₀src] with p hp
  let castE : GroupLieAlgebra IG G ≃ₗ[ℝ] EG := (tangentSpaceCastModel IG (1 : G)).toLinearEquiv
  have hcomap : LinearMap.ker (L (ψ p)).toLinearMap =
      (firstOrderIsotropy IG IM G p).map castE.toLinearMap := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨castE.symm v, ?_, castE.apply_symm_apply v⟩
      rw [mem_firstOrderIsotropy_iff_coord_ker (IG := IG) (IM := IM) hp (castE.symm v)]
      have hcv : tangentSpaceCastModel IG (1 : G) (castE.symm v) = v := castE.apply_symm_apply v
      rw [hcv]
      simpa only [L, L₁, L₂, b, a, φ, ψ, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] using hv
    · rintro ⟨ξ, hξ, rfl⟩
      rw [mem_firstOrderIsotropy_iff_coord_ker (IG := IG) (IM := IM) hp ξ] at hξ
      simpa only [castE, L, L₁, L₂, b, a, φ, ψ, ContinuousLinearMap.prod_apply,
        Prod.mk_eq_zero, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] using hξ
  have hsum := LinearMap.finrank_range_add_finrank_ker (L (ψ p)).toLinearMap
  rw [hcomap, LinearEquiv.finrank_map_eq castE (firstOrderIsotropy IG IM G p)] at hsum
  exact hsum

end FirstOrderLieAlgebraAndSemicontinuity

end Papers.arxiv_1608_06595
