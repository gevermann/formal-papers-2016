module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.RegularValue.Rank

import TauCeti.Geometry.Manifold.ConstantRank
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Smooth Group Actions, Constant-Rank Fibers, and Infinitesimal Stabilizers

This module formalizes the foundational sections on smooth group actions, constant-rank fibers,
orbit maps, and infinitesimal stabilizers from Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

1. **Action notions and dense-open quantifiers (Section 2)**:
   - `Papers.arxiv_1608_06595.EventuallyDenseOpen`: the dense-open quantifier `∀^\circ x ∈ X, P
     x`, together with
     monotonicity, finite conjunctions, and preservation under surjective open maps.
   - `Papers.arxiv_1608_06595.IsEffective` and `Papers.arxiv_1608_06595.IsFreeAction`: effective
     and free group actions, together
     with their stabilizer characterizations (`⋂ x, Stab_G(x) = {1}` and `∀ x, Stab_G(x) = {1}`).
   - `Papers.arxiv_1608_06595.IsFixpointRare`: fixpoint rarity (`∀ g ≠ 1, interior (fixedBy X g) =
     ∅`), with
     effectiveness on nonempty invariant open sets, restriction to invariant open subsets, and
     pullback along equivariant open maps.
   - `Papers.arxiv_1608_06595.IsLocallyFree`: local freeness (every point stabilizer is discrete).
   - `Papers.arxiv_1608_06595.HasConstantRank`: constant rank of a map between manifolds.
2. **Fibers of constant-rank maps (Section 3)**:
   For a smooth map `f : M → N` of constant rank `r` between finite-dimensional boundaryless real
   manifolds with `N` Hausdorff, each fiber `f ⁻¹' {q}` (for any `q : N`, and in particular
   `q ∈ Set.range f`) is closed, is a `C^∞` embedded submanifold of dimension `finrank ℝ E - r`,
   and has intrinsic tangent subspace `ker (mfderiv I J f a)` at every point `a ∈ f ⁻¹' {q}`.
3. **Orbits and stabilizers of smooth Lie group actions (Section 4)**:
   For a smooth action of a finite-dimensional real Lie group `G` on a finite-dimensional
   boundaryless Hausdorff real manifold `M`, each orbit map `g ↦ g • p` has constant rank; hence
   each left coset `a • Stab_G(p)` and the stabilizer `Stab_G(p)` itself are closed embedded
   submanifolds of dimension `finrank ℝ 𝔤_p` with tangent space `ker (d(g ↦ g • p)_a)`.
4. **Infinitesimal stabilizers and local freeness (Section 5)**:
   At the identity `1 : G`, the intrinsic tangent subspace of `Stab_G(p)` coincides with
   `ker (d(g ↦ g • p)_1)` and with the isotropy Lie algebra `𝔤_p`; when `Stab_G(p)` is discrete,
   the fundamental vector field evaluation `ξ ↦ ξ_M(p)` is injective.
5. **First-order stabilizers and upper semicontinuity (Section 2)**:
   The first-order stabilizer `Stab'_G(p)` of elements acting trivially on `T_p M`, its closedness,
   its Lie algebra `𝔤'_p = firstOrderIsotropy IG IM G p` identified with
   `TauCeti.Lie.lieSubalgebraOfSubgroup (firstOrderStabilizer IM G p)`, and upper semicontinuity
   of both `p ↦ finrank ℝ 𝔤_p` and `p ↦ finrank ℝ 𝔤'_p`.

## Main declarations

- `Papers.arxiv_1608_06595.EventuallyDenseOpen`,
  `Papers.arxiv_1608_06595.eventuallyDenseOpen_def`,
  `Papers.arxiv_1608_06595.eventuallyDenseOpen_iff`,
  `Papers.arxiv_1608_06595.EventuallyDenseOpen.mono`,
  `Papers.arxiv_1608_06595.EventuallyDenseOpen.and`,
  `Papers.arxiv_1608_06595.EventuallyDenseOpen.of_forall`,
  `Papers.arxiv_1608_06595.EventuallyDenseOpen.preimage_of_isOpenMap_surjective`,
  `Papers.arxiv_1608_06595.EventuallyDenseOpen.image_of_isOpenMap_surjective`.
- `Papers.arxiv_1608_06595.IsEffective`, `Papers.arxiv_1608_06595.isEffective_def`,
  `Papers.arxiv_1608_06595.isEffective_iff`,
  `Papers.arxiv_1608_06595.isEffective_iff_iInter_stabilizer`,
  `Papers.arxiv_1608_06595.IsFreeAction`,
  `Papers.arxiv_1608_06595.isFreeAction_def`, `Papers.arxiv_1608_06595.isFreeAction_iff`,
  `Papers.arxiv_1608_06595.isFreeAction_iff_stabilizer`.
- `Papers.arxiv_1608_06595.IsFixpointRare`, `Papers.arxiv_1608_06595.isFixpointRare_def`,
  `Papers.arxiv_1608_06595.isFixpointRare_iff`,
  `Papers.arxiv_1608_06595.IsFixpointRare.effective_on_open`,
  `Papers.arxiv_1608_06595.IsFixpointRare.restrict_open`,
  `Papers.arxiv_1608_06595.IsFixpointRare.of_isOpenMap_equivariant`.
- `Papers.arxiv_1608_06595.IsLocallyFree`, `Papers.arxiv_1608_06595.isLocallyFree_def`,
  `Papers.arxiv_1608_06595.isLocallyFree_iff`.
- `Papers.arxiv_1608_06595.HasConstantRank`, `Papers.arxiv_1608_06595.hasConstantRank_def`,
  `Papers.arxiv_1608_06595.hasConstantRank_iff`.
- `Papers.arxiv_1608_06595.isClosed_preimage_singleton_of_hasConstantRank`,
  `Papers.arxiv_1608_06595.isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank`,
  `Papers.arxiv_1608_06595.submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank`,
  `Papers.arxiv_1608_06595.const_rank_fiber_properties`.
- `Papers.arxiv_1608_06595.preimage_orbitMap_eq_leftCoset`,
  `Papers.arxiv_1608_06595.mfderivRank_orbitMap_eq`,
  `Papers.arxiv_1608_06595.orbitMap_hasConstantRank`,
  `Papers.arxiv_1608_06595.finrank_sub_mfderivRank_orbitMap_one`,
  `Papers.arxiv_1608_06595.leftCoset_stabilizer_properties`,
  `Papers.arxiv_1608_06595.stabilizer_submanifold_properties`.
- `Papers.arxiv_1608_06595.submanifoldTangentSubspace_stabilizer_one`,
  `Papers.arxiv_1608_06595.submanifoldTangentSubspace_stabilizer_one_eq_isotropy`,
  `Papers.arxiv_1608_06595.injective_fundamentalVectorField_of_discrete_stabilizer`.
- `Papers.arxiv_1608_06595.firstOrderStabilizer`,
  `Papers.arxiv_1608_06595.firstOrderStabilizer_def`,
  `Papers.arxiv_1608_06595.firstOrderStabilizer_le_stabilizer`,
  `Papers.arxiv_1608_06595.mem_firstOrderStabilizer_iff`,
  `Papers.arxiv_1608_06595.isClosed_firstOrderStabilizer`,
  `Papers.arxiv_1608_06595.firstOrderIsotropy`,
  `Papers.arxiv_1608_06595.firstOrderIsotropy_def`,
  `Papers.arxiv_1608_06595.mem_firstOrderIsotropy_iff`,
  `Papers.arxiv_1608_06595.firstOrderIsotropy_le_isotropy`,
  `Papers.arxiv_1608_06595.lieSubalgebraOfSubgroup_firstOrderStabilizer`,
  `Papers.arxiv_1608_06595.isOpen_setOf_finrank_isotropy_lt`,
  `Papers.arxiv_1608_06595.isOpen_setOf_finrank_firstOrderIsotropy_lt`.

## Source correspondence

- `main.tex` (arXiv:1608.06595, May 24, 2017 revision):
  - Section 2: `Papers.arxiv_1608_06595.EventuallyDenseOpen`,
    `Papers.arxiv_1608_06595.IsEffective`,
    `Papers.arxiv_1608_06595.isEffective_iff_iInter_stabilizer`,
    `Papers.arxiv_1608_06595.IsFreeAction`,
    `Papers.arxiv_1608_06595.isFreeAction_iff_stabilizer`,
    `Papers.arxiv_1608_06595.IsFixpointRare`, `Papers.arxiv_1608_06595.IsLocallyFree`,
    `Papers.arxiv_1608_06595.HasConstantRank`, `Papers.arxiv_1608_06595.firstOrderStabilizer`,
    `Papers.arxiv_1608_06595.firstOrderIsotropy`,
    `Papers.arxiv_1608_06595.isOpen_setOf_finrank_isotropy_lt`,
    `Papers.arxiv_1608_06595.isOpen_setOf_finrank_firstOrderIsotropy_lt`.
  - Lemma 3.1 (Section 3):
    `Papers.arxiv_1608_06595.isClosed_preimage_singleton_of_hasConstantRank`,
    `Papers.arxiv_1608_06595.isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank`,
    `Papers.arxiv_1608_06595.submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank`,
    `Papers.arxiv_1608_06595.const_rank_fiber_properties`.
  - Lemma 4.1 (Section 4): `Papers.arxiv_1608_06595.orbitMap_hasConstantRank`,
    `Papers.arxiv_1608_06595.leftCoset_stabilizer_properties`.
  - Corollary 4.2 (Section 4):
    `Papers.arxiv_1608_06595.stabilizer_submanifold_properties`.
  - Lemma 5.1 (Section 5):
    `Papers.arxiv_1608_06595.submanifoldTangentSubspace_stabilizer_one`,
    `Papers.arxiv_1608_06595.submanifoldTangentSubspace_stabilizer_one_eq_isotropy`.
  - Corollary 5.2 (Section 5):
    `Papers.arxiv_1608_06595.injective_fundamentalVectorField_of_discrete_stabilizer`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### Section 2: Dense-open quantifier, action notions, constant rank -/

section EventuallyDenseOpen

/-- A predicate `P` on a topological space `X` holds on a dense open subset (`∀^\circ x ∈ X`). -/
def EventuallyDenseOpen (X : Type*) [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding definition of `Papers.arxiv_1608_06595.EventuallyDenseOpen`. -/
theorem eventuallyDenseOpen_def (P : X → Prop) :
    EventuallyDenseOpen X P ↔ ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.EventuallyDenseOpen` in terms of a dense open
witness. -/
@[simp, grind =]
theorem eventuallyDenseOpen_iff (P : X → Prop) :
    EventuallyDenseOpen X P ↔ ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x :=
  Iff.rfl

/-- Monotonicity of `Papers.arxiv_1608_06595.EventuallyDenseOpen` with respect to pointwise
implication. -/
theorem EventuallyDenseOpen.mono {P Q : X → Prop} (hP : EventuallyDenseOpen X P)
    (hPQ : ∀ x, P x → Q x) :
    EventuallyDenseOpen X Q := by
  obtain ⟨U, hUo, hUd, hU⟩ := hP
  exact ⟨U, hUo, hUd, fun x hx ↦ hPQ x (hU x hx)⟩

/-- Conjunction of two dense-open predicates holds on a dense open set. -/
theorem EventuallyDenseOpen.and {P Q : X → Prop} (hP : EventuallyDenseOpen X P)
    (hQ : EventuallyDenseOpen X Q) :
    EventuallyDenseOpen X fun x ↦ P x ∧ Q x := by
  obtain ⟨U, hUo, hUd, hU⟩ := hP
  obtain ⟨V, hVo, hVd, hV⟩ := hQ
  exact ⟨U ∩ V, hUo.inter hVo, hUd.inter_of_isOpen_left hVd hUo,
    fun x hx ↦ ⟨hU x hx.1, hV x hx.2⟩⟩

/-- A predicate holding everywhere holds on a dense open set. -/
theorem EventuallyDenseOpen.of_forall {P : X → Prop} (hP : ∀ x : X, P x) :
    EventuallyDenseOpen X P :=
  ⟨Set.univ, isOpen_univ, dense_univ, fun x _ ↦ hP x⟩

/-- Pulling back a dense-open predicate along a continuous open map preserves it. -/
theorem EventuallyDenseOpen.preimage_of_isOpenMap_surjective {π : Y → X} (hcont : Continuous π)
    (hopen : IsOpenMap π) {P : X → Prop} (hP : EventuallyDenseOpen X P) :
    EventuallyDenseOpen Y fun y ↦ P (π y) := by
  obtain ⟨U, hUo, hUd, hU⟩ := hP
  refine ⟨π ⁻¹' U, hUo.preimage hcont, ?_, fun y hy ↦ hU (π y) hy⟩
  rw [dense_iff_inter_open]
  intro V hVo hVne
  obtain ⟨x, hxU, ⟨y, hyV, rfl⟩⟩ := hUd.exists_mem_open (hopen V hVo) (hVne.image π)
  exact ⟨y, hyV, hxU⟩

/-- Pushing forward a dense-open predicate along an open surjective map preserves it. -/
theorem EventuallyDenseOpen.image_of_isOpenMap_surjective {π : Y → X} (hcont : Continuous π)
    (hopen : IsOpenMap π) (hsurj : Surjective π) {P : Y → Prop} (hP : EventuallyDenseOpen Y P) :
    EventuallyDenseOpen X fun x ↦ ∃ y, π y = x ∧ P y := by
  obtain ⟨U, hUo, hUd, hU⟩ := hP
  refine ⟨π '' U, hopen U hUo, hsurj.denseRange.dense_image hcont hUd, ?_⟩
  rintro x ⟨y, hyU, rfl⟩
  exact ⟨y, rfl, hU y hyU⟩

end EventuallyDenseOpen

section EffectiveAndFree

/-- A left group action of `G` on `X` is **effective** if no nontrivial group element fixes every
point of `X`. -/
def IsEffective (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, g ≠ 1 → MulAction.fixedBy X g ≠ Set.univ

/-- Unfolding definition of `Papers.arxiv_1608_06595.IsEffective`. -/
theorem isEffective_def (G X : Type*) [Group G] [MulAction G X] :
    IsEffective G X ↔ ∀ g : G, g ≠ 1 → MulAction.fixedBy X g ≠ Set.univ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.IsEffective`. -/
@[simp, grind =]
theorem isEffective_iff (G X : Type*) [Group G] [MulAction G X] :
    IsEffective G X ↔ ∀ g : G, g ≠ 1 → MulAction.fixedBy X g ≠ Set.univ :=
  Iff.rfl

/-- A group action of `G` on `X` is effective if and only if the intersection of all point
stabilizers is the trivial subgroup `{1}`. -/
theorem isEffective_iff_iInter_stabilizer (G X : Type*) [Group G] [MulAction G X] :
    IsEffective G X ↔ (⋂ x : X, (MulAction.stabilizer G x : Set G)) = {1} := by
  constructor
  · intro h
    ext g
    simp only [mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun hg x ↦ by rw [hg, one_smul]⟩
    by_contra hg1
    exact h g hg1 (eq_univ_iff_forall.mpr hg)
  · intro h g hg hfix
    have hmem : g ∈ (⋂ x : X, (MulAction.stabilizer G x : Set G)) :=
      mem_iInter.mpr fun x ↦ eq_univ_iff_forall.mp hfix x
    rw [h, mem_singleton_iff] at hmem
    exact hg hmem

/-- A left group action of `G` on `X` is **free** if every nontrivial group element has empty
fixed-point set. -/
def IsFreeAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, g ≠ 1 → MulAction.fixedBy X g = ∅

/-- Unfolding definition of `Papers.arxiv_1608_06595.IsFreeAction`. -/
theorem isFreeAction_def (G X : Type*) [Group G] [MulAction G X] :
    IsFreeAction G X ↔ ∀ g : G, g ≠ 1 → MulAction.fixedBy X g = ∅ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.IsFreeAction`. -/
@[simp, grind =]
theorem isFreeAction_iff (G X : Type*) [Group G] [MulAction G X] :
    IsFreeAction G X ↔ ∀ g : G, g ≠ 1 → MulAction.fixedBy X g = ∅ :=
  Iff.rfl

/-- A group action of `G` on `X` is free if and only if every point stabilizer is `{1}`. -/
theorem isFreeAction_iff_stabilizer (G X : Type*) [Group G] [MulAction G X] :
    IsFreeAction G X ↔ ∀ x : X, (MulAction.stabilizer G x : Set G) = {1} := by
  constructor
  · intro h x
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, one_smul]⟩
    by_contra hg1
    have hemp := h g hg1
    have hmem : x ∈ MulAction.fixedBy X g := hg
    rw [hemp] at hmem
    exact hmem
  · intro h g hg
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : g ∈ (MulAction.stabilizer G x : Set G) := hx
    rw [h x, mem_singleton_iff] at hmem
    exact hg hmem

end EffectiveAndFree

section FixpointRare

/-- A left group action on a topological space is **fixpoint rare** if the fixed-point set of every
nontrivial group element has empty interior. -/
def IsFixpointRare (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] : Prop :=
  ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅

/-- Unfolding definition of `Papers.arxiv_1608_06595.IsFixpointRare`. -/
theorem isFixpointRare_def (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    IsFixpointRare G X ↔ ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.IsFixpointRare`. -/
@[simp, grind =]
theorem isFixpointRare_iff (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    IsFixpointRare G X ↔ ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅ :=
  Iff.rfl

/-- A fixpoint-rare action is effective on every nonempty open subset: no nontrivial group element
fixes every point of a nonempty open set. -/
theorem IsFixpointRare.effective_on_open {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (h : IsFixpointRare G X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty)
    {g : G} (hg : g ≠ 1) :
    ∃ x ∈ U, g • x ≠ x := by
  by_contra hfix
  push Not at hfix
  have hsub : U ⊆ interior (MulAction.fixedBy X g) :=
    interior_maximal (fun x hx ↦ hfix x hx) hUo
  rw [h g hg, subset_empty_iff] at hsub
  exact hUne.ne_empty hsub

/-- Restricting a fixpoint-rare action to a `G`-invariant open subset yields a fixpoint-rare action
on the subtype. -/
theorem IsFixpointRare.restrict_open {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    {U : Set X} [MulAction G U] (h : IsFixpointRare G X) (hUo : IsOpen U)
    (hsmul : ∀ (g : G) (y : U), ((g • y : U) : X) = g • (y : X)) :
    IsFixpointRare G U := by
  intro g hg
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  let V : Set X := Subtype.val '' interior (MulAction.fixedBy U g)
  have hVo : IsOpen V := hUo.isOpenMap_subtype_val _ isOpen_interior
  have hVsub : V ⊆ MulAction.fixedBy X g := by
    rintro _ ⟨z, hz, rfl⟩
    have hzfix : g • z = z := interior_subset hz
    change g • (z : X) = (z : X)
    rw [← hsmul g z, hzfix]
  have hmem : (y : X) ∈ interior (MulAction.fixedBy X g) :=
    interior_maximal hVsub hVo ⟨y, hy, rfl⟩
  rw [h g hg] at hmem
  exact hmem

/-- If `π : Y → X` is an open `G`-equivariant map and `G` acts fixpoint-rarely on `X`, then `G`
acts fixpoint-rarely on `Y`. -/
theorem IsFixpointRare.of_isOpenMap_equivariant {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y] {π : Y → X} (hopen : IsOpenMap π)
    (heq : ∀ (g : G) (y : Y), π (g • y) = g • π y) (hX : IsFixpointRare G X) :
    IsFixpointRare G Y := by
  intro g hg
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have himg_open : IsOpen (π '' interior (MulAction.fixedBy Y g)) := hopen _ isOpen_interior
  have himg_sub : π '' interior (MulAction.fixedBy Y g) ⊆ MulAction.fixedBy X g := by
    rintro _ ⟨z, hz, rfl⟩
    have hzfix : g • z = z := interior_subset hz
    change g • π z = π z
    rw [← heq g z, hzfix]
  have hmem : π y ∈ interior (MulAction.fixedBy X g) :=
    interior_maximal himg_sub himg_open ⟨y, hy, rfl⟩
  rw [hX g hg] at hmem
  exact hmem

end FixpointRare

section LocallyFreeAndConstantRank

/-- A group action of a topological group `G` on `X` is **locally free** if every point stabilizer
is discrete in `G`. -/
def IsLocallyFree (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X] : Prop :=
  ∀ x : X, DiscreteTopology (MulAction.stabilizer G x)

/-- Unfolding definition of `Papers.arxiv_1608_06595.IsLocallyFree`. -/
theorem isLocallyFree_def (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X] :
    IsLocallyFree G X ↔ ∀ x : X, DiscreteTopology (MulAction.stabilizer G x) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.IsLocallyFree`. -/
@[simp, grind =]
theorem isLocallyFree_iff (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X] :
    IsLocallyFree G X ↔ ∀ x : X, DiscreteTopology (MulAction.stabilizer G x) :=
  Iff.rfl

/-- A map `f : M → N` between manifolds **has constant rank** if the rank of its manifold
derivative `mfderiv I J f x` takes the same value at every point `x : M`. -/
def HasConstantRank {𝕜 E H M F G N : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G)
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) : Prop :=
  ∃ r : ℕ, ∀ x : M, TauCeti.mfderivRank I J f x = r

/-- Unfolding definition of `Papers.arxiv_1608_06595.HasConstantRank`. -/
theorem hasConstantRank_def {𝕜 E H M F G N : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G)
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) :
    HasConstantRank I J f ↔ ∃ r : ℕ, ∀ x : M, TauCeti.mfderivRank I J f x = r :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1608_06595.HasConstantRank`. -/
@[simp, grind =]
theorem hasConstantRank_iff {𝕜 E H M F G N : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G)
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) :
    HasConstantRank I J f ↔ ∃ r : ℕ, ∀ x : M, TauCeti.mfderivRank I J f x = r :=
  Iff.rfl

end LocallyFreeAndConstantRank

/-! ### Section 3: Fibers of constant-rank maps -/

section ClosedPreimage

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- Any fiber of a smooth map into a Hausdorff manifold is closed. -/
theorem isClosed_preimage_singleton_of_hasConstantRank [T2Space N] {f : M → N}
    (hf : ContMDiff I J ∞ f) (q : N) :
    IsClosed (f ⁻¹' {q}) :=
  isClosed_singleton.preimage hf.continuous

end ClosedPreimage

section ConstantRankFibers

private theorem exists_linearEquiv_ker_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (d : ℕ) (hd : Module.finrank ℝ K = d) :
    ∃ L : E ≃L[ℝ] ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
      ∀ v : E, v ∈ K ↔ (L v).2 = 0 := by
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  have hsum : Module.finrank ℝ K + Module.finrank ℝ C = Module.finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hKC
  have hC : Module.finrank ℝ C = Module.finrank ℝ E - d := by omega
  let eProd : (K × C) ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl K C hKC
  let eK : K ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofFinrankEq K (Fin d → ℝ) (by rw [hd, Module.finrank_fin_fun])
  let eC : C ≃ₗ[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    LinearEquiv.ofFinrankEq C (Fin (Module.finrank ℝ E - d) → ℝ)
      (by rw [hC, Module.finrank_fin_fun])
  let L : E ≃L[ℝ] ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    (eProd.symm.trans (eK.prodCongr eC)).toContinuousLinearEquiv
  refine ⟨L, fun v ↦ ?_⟩
  change v ∈ K ↔ eC (eProd.symm v).2 = 0
  rw [eC.map_eq_zero_iff]
  exact (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (p := K) (q := C) hKC (x := v)).symm

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private theorem constRank_sliceChart_at {f : M → N} (hf : ContMDiff I J ∞ f) {r : ℕ}
    (hr : ∀ x, TauCeti.mfderivRank I J f x = r) {q : N} {a : M} (ha : a ∈ f ⁻¹' {q}) :
    let d := Module.finrank ℝ E - r
    ∃ e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
      a ∈ e.source ∧
      TauCeti.IsSliceChart e
        (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) (f ⁻¹' {q}) ∧
      ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I ∞ e.symm e.target ∧
      LinearMap.ker ((ContinuousLinearMap.snd ℝ (Fin d → ℝ)
          (Fin (Module.finrank ℝ E - d) → ℝ)).comp
        (mfderiv I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) e a)).toLinearMap =
        LinearMap.ker (mfderiv I J f a).toLinearMap := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have haq : f a = q := ha
  obtain ⟨φ, ψ, hrest⟩ :=
    hf.contMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp isOpen_univ (mem_univ a)
      (by simp) (fun y _ ↦ by rw [hr y, hr a])
  obtain ⟨haφ, -, -, hφ, hφi, hψa, hψ, hψi, hmap, hlin⟩ := hrest
  have hker_dim : Module.finrank ℝ (mfderiv I J f a).ker = Module.finrank ℝ E - r := by
    have hsum := TauCeti.finrank_ker_mfderiv_add_mfderivRank (I := I) (J := J) (f := f) (x := a)
    rw [hr a] at hsum
    omega
  set d := Module.finrank ℝ E - r
  let K : Submodule ℝ E :=
    (mfderiv I J f a).ker.comap (tangentSpaceCastModel I a).symm.toLinearMap
  have hK_dim : Module.finrank ℝ K = d := by
    let eK : K ≃ₗ[ℝ] (mfderiv I J f a).ker :=
      { toFun := fun v ↦ ⟨(tangentSpaceCastModel I a).symm v.1, v.2⟩
        invFun := fun w ↦ ⟨tangentSpaceCastModel I a w.1, by
          rw [Submodule.mem_comap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
            ContinuousLinearEquiv.symm_apply_apply]
          exact w.2⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun w ↦ Subtype.ext (by simp)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    rw [eK.finrank_eq, hker_dim]
  obtain ⟨L, hL⟩ := exists_linearEquiv_ker_split K d hK_dim
  let e : OpenPartialHomeomorph M ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    φ.transHomeomorph L.toHomeomorph
  have hae : a ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.transHomeomorph_source] using haφ
  have he_sm : ContMDiffOn I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) ∞
      e e.source := by
    have hfun : (⇑e : M → _) = L ∘ φ := funext fun z ↦ rfl
    rw [hfun, OpenPartialHomeomorph.transHomeomorph_source]
    exact L.contDiff.contMDiff.comp_contMDiffOn hφ
  have hei_sm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) I ∞
      e.symm e.target := by
    have hfun : (⇑e.symm : _ → M) = φ.symm ∘ L.symm := funext fun w ↦ rfl
    rw [hfun]
    exact hφi.comp L.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ by
      change L.toHomeomorph.symm w ∈ φ.target
      simpa only [e, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage] using hw
  have hslice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))) (f ⁻¹' {q}) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    have hzφ : z ∈ φ.source := by
      simpa only [e, OpenPartialHomeomorph.transHomeomorph_source] using hz
    change f z = q ↔ L (φ z) ∈ Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))
    simp only [mem_prod, mem_univ, true_and, mem_singleton_iff, ← hL (φ z)]
    change f z = q ↔ (tangentSpaceCastModel I a).symm (φ z) ∈ (mfderiv I J f a).ker
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← haq]
    have hzero : tangentSpaceCastModel J (f a)
        (mfderiv I J f a ((tangentSpaceCastModel I a).symm (φ z))) = 0 ↔
        mfderiv I J f a ((tangentSpaceCastModel I a).symm (φ z)) = 0 :=
      (tangentSpaceCastModel J (f a)).map_eq_zero_iff
    rw [← hzero, ← hlin z hzφ, ← hψa]
    exact (ψ.injOn.eq_iff (hmap hzφ) (hmap haφ)).symm
  have hker_eq : LinearMap.ker ((ContinuousLinearMap.snd ℝ (Fin d → ℝ)
      (Fin (Module.finrank ℝ E - d) → ℝ)).comp
      (mfderiv I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) e a)).toLinearMap =
      LinearMap.ker (mfderiv I J f a).toLinearMap := by
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ a :=
      (hφ.contMDiffAt (φ.open_source.mem_nhds haφ)).mdifferentiableAt (by simp)
    have hψ_md : MDifferentiableAt J 𝓘(ℝ, F) ψ (f a) :=
      (hψ.contMDiffAt (ψ.open_source.mem_nhds (hmap haφ))).mdifferentiableAt (by simp)
    have hψi_md : MDifferentiableAt 𝓘(ℝ, F) J ψ.symm (ψ (f a)) :=
      (hψi.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source (hmap haφ)))).mdifferentiableAt
        (by simp)
    have hψ_inj : Function.Injective (mfderiv J 𝓘(ℝ, F) ψ (f a)) := by
      have hEq : ψ.symm ∘ ψ =ᶠ[𝓝 (f a)] id :=
        Filter.eventually_of_mem (ψ.open_source.mem_nhds (hmap haφ)) fun w hw ↦ ψ.left_inv hw
      have hid := hEq.mfderiv_eq (I := J) (I' := J)
      rw [mfderiv_comp (I := J) (I' := 𝓘(ℝ, F)) (I'' := J) (f a) hψi_md hψ_md,
        mfderiv_id (I := J)] at hid
      intro v₁ v₂ hv
      have hcomp := congrArg (mfderiv 𝓘(ℝ, F) J ψ.symm (ψ (f a))) hv
      have h1 := DFunLike.congr_fun hid v₁
      have h2 := DFunLike.congr_fun hid v₂
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe] at h1 h2
      rw [h1, h2] at hcomp
      exact (tangentSpaceCast J (f a) (ψ.symm (ψ (f a)))).injective hcomp
    have hlin_ev : (ψ ∘ f) =ᶠ[𝓝 a]
        ((tangentSpaceCastModel J (f a)).toContinuousLinearMap ∘L mfderiv I J f a ∘L
          (tangentSpaceCastModel I a).symm.toContinuousLinearMap) ∘ φ :=
      Filter.eventually_of_mem (φ.open_source.mem_nhds haφ) fun z hz ↦ hlin z hz
    have hmf_eq := hlin_ev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
    rw [mfderiv_comp (I := I) (I' := J) (I'' := 𝓘(ℝ, F)) a hψ_md
        ((hf a).mdifferentiableAt (by simp)),
      mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, F)) a
        (ContinuousLinearMap.mdifferentiableAt _) hφ_md,
      ContinuousLinearMap.mfderiv_eq] at hmf_eq
    have he_mf_apply : ∀ v : TangentSpace I a,
        ((mfderiv I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) e a) v).2 =
          (L (tangentSpaceCastModel 𝓘(ℝ, E) (φ a) (mfderiv I 𝓘(ℝ, E) φ a v))).2 := by
      intro v
      have hfun : (⇑e : M → _) = L.toContinuousLinearMap ∘ φ := funext fun z ↦ rfl
      have hcomp := (L.toContinuousLinearMap.hasMFDerivAt.comp a hφ_md.hasMFDerivAt).mfderiv
      rw [← hfun] at hcomp
      exact congrArg Prod.snd (DFunLike.congr_fun hcomp v)
    ext v
    have hmem_lhs : v ∈ LinearMap.ker ((ContinuousLinearMap.snd ℝ (Fin d → ℝ)
        (Fin (Module.finrank ℝ E - d) → ℝ)).comp
        (mfderiv I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) e a)).toLinearMap ↔
        ((mfderiv I 𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) e a) v).2 = 0 := Iff.rfl
    rw [hmem_lhs, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [he_mf_apply v,
      ← hL (tangentSpaceCastModel 𝓘(ℝ, E) (φ a) (mfderiv I 𝓘(ℝ, E) φ a v))]
    let u : E := tangentSpaceCastModel 𝓘(ℝ, E) (φ a) (mfderiv I 𝓘(ℝ, E) φ a v)
    change (tangentSpaceCastModel I a).symm u ∈ (mfderiv I J f a).ker ↔ mfderiv I J f a v = 0
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have h1 := DFunLike.congr_fun hmf_eq v
    let y₁ : F :=
      ((tangentSpaceCastModel J (f a)).toContinuousLinearMap ∘L mfderiv I J f a ∘L
        (tangentSpaceCastModel I a).symm.toContinuousLinearMap) (φ a)
    let y₂ : F := ψ (f a)
    have h1' : mfderiv J 𝓘(ℝ, F) ψ (f a) (mfderiv I J f a v) =
        tangentSpaceCast 𝓘(ℝ, F) y₁ y₂
          ((tangentSpaceCastModel 𝓘(ℝ, F) y₁).symm
            (tangentSpaceCastModel J (f a)
              (mfderiv I J f a ((tangentSpaceCastModel I a).symm u)))) := h1
    constructor
    · intro hv
      have h2 : mfderiv J 𝓘(ℝ, F) ψ (f a) (mfderiv I J f a v) = 0 := by
        rw [h1', hv, map_zero, map_zero, map_zero]
      exact hψ_inj (h2.trans (map_zero _).symm)
    · intro hv
      have h2 : tangentSpaceCast 𝓘(ℝ, F) y₁ y₂
          ((tangentSpaceCastModel 𝓘(ℝ, F) y₁).symm
            (tangentSpaceCastModel J (f a)
              (mfderiv I J f a ((tangentSpaceCastModel I a).symm u)))) = 0 := by
        rw [← h1', hv, map_zero]
      exact (tangentSpaceCastModel J (f a)).map_eq_zero_iff.1
        ((tangentSpaceCastModel 𝓘(ℝ, F) y₁).symm.map_eq_zero_iff.1
          ((tangentSpaceCast 𝓘(ℝ, F) y₁ y₂).map_eq_zero_iff.1 h2))
  exact ⟨e, hae, hslice, he_sm, hei_sm, hker_eq⟩

/-- **Constant-rank fiber is an embedded submanifold.** For a smooth map `f : M → N` of constant
rank `r` between finite-dimensional boundaryless real manifolds, every fiber `f ⁻¹' {q}` is a
`C^∞` embedded submanifold of dimension `finrank ℝ E - r`. -/
theorem isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank {f : M → N}
    (hf : ContMDiff I J ∞ f) {r : ℕ} (hr : ∀ x, TauCeti.mfderivRank I J f x = r) (q : N) :
    IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - r) (f ⁻¹' {q}) := by
  rw [isEmbeddedSubmanifold_def]
  refine ⟨Nat.sub_le _ _, fun a ha ↦ ?_⟩
  obtain ⟨e, hae, hslice, he, hei, -⟩ := constRank_sliceChart_at hf hr ha
  exact ⟨e, hae, hslice, he, hei⟩

/-- **Tangent space of a constant-rank fiber.** At every point `a` in a fiber `f ⁻¹' {q}` of a
smooth constant-rank map `f : M → N` between finite-dimensional boundaryless real manifolds, the
intrinsic tangent subspace of `f ⁻¹' {q}` equals `ker (mfderiv I J f a)`. -/
theorem submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank {f : M → N}
    (hf : ContMDiff I J ∞ f) {r : ℕ} (hr : ∀ x, TauCeti.mfderivRank I J f x = r) {q : N} {a : M}
    (ha : a ∈ f ⁻¹' {q}) :
    submanifoldTangentSubspace I (f ⁻¹' {q}) a = LinearMap.ker (mfderiv I J f a).toLinearMap := by
  obtain ⟨e, hae, hslice, he, hei, hker⟩ := constRank_sliceChart_at hf hr ha
  rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv (by simp) hae ha hslice he hei, hker]

/-- **Fibers of constant-rank maps.** Let `f : M → N` be a smooth map of constant rank between
finite-dimensional boundaryless real manifolds with `N` Hausdorff. For any `q : N` (and in
particular `q ∈ Set.range f`), `A := f ⁻¹' {q}` is closed, is a `C^∞` embedded submanifold of
dimension `finrank ℝ E - r` (for the constant rank `r`), and satisfies `T_a A = ker (df_a)` for
every `a ∈ A`. -/
theorem const_rank_fiber_properties [T2Space N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hcr : HasConstantRank I J f) (q : N) :
    let A := f ⁻¹' {q}
    IsClosed A ∧
      (∃ d : ℕ, IsEmbeddedSubmanifold I ∞ d A) ∧
      ∀ a ∈ A, submanifoldTangentSubspace I A a = LinearMap.ker (mfderiv I J f a).toLinearMap := by
  obtain ⟨r, hr⟩ := hcr
  exact ⟨isClosed_preimage_singleton_of_hasConstantRank (I := I) (J := J) hf q,
    ⟨Module.finrank ℝ E - r, isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank hf hr q⟩,
    fun a ha ↦ submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank hf hr ha⟩

end ConstantRankFibers

/-! ### Sections 4 and 5: Orbits, stabilizers, and infinitesimal stabilizers -/

section OrbitCosetSet

/-- The fiber of the orbit map `g ↦ g • p` over `a • p` is the left coset `a • Stab_G(p)`. -/
theorem preimage_orbitMap_eq_leftCoset {G M : Type*} [Group G] [MulAction G M] (p : M) (a : G) :
    (fun g : G ↦ g • p) ⁻¹' {a • p} = a • (MulAction.stabilizer G p : Set G) := by
  ext g
  simp only [mem_preimage, mem_singleton_iff, Set.mem_smul_set, SetLike.mem_coe,
    MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    refine ⟨a⁻¹ * g, ?_, mul_inv_cancel_left a g⟩
    rw [mul_smul, hg, inv_smul_smul]
  · rintro ⟨h, hh, rfl⟩
    rw [smul_eq_mul, mul_smul, hh]

end OrbitCosetSet

section OrbitAndStabilizer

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

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] in
/-- The orbit map `g ↦ g • p` of a smooth Lie group action has constant rank, equal at every
`g : G` to its rank at the identity `1 : G`. -/
theorem mfderivRank_orbitMap_eq (p : M) (g : G) :
    TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) g =
      TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) 1 := by
  let Lg : G ≃ₘ^∞⟮IG, IG⟯ G := Diffeomorph.constSmul IG ∞ g
  let Sg : M ≃ₘ^∞⟮IM, IM⟯ M := Diffeomorph.smul IG IM ∞ g
  have hcomp : (fun h : G ↦ h • p) ∘ Lg = Sg ∘ (fun h : G ↦ h • p) := by
    funext h
    simp only [Function.comp_apply, Lg, Sg, Diffeomorph.constSmul_apply, Diffeomorph.smul_apply,
      smul_eq_mul, mul_smul]
  have h1 : TauCeti.mfderivRank IG IM ((fun h : G ↦ h • p) ∘ Lg) 1 =
      TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) g := by
    have h := Lg.mfderivRank_comp_diffeomorph (J := IM) (by simp) (fun h : G ↦ h • p) 1
    simpa only [Lg, Diffeomorph.constSmul_apply, smul_eq_mul, mul_one] using h
  have h2 : TauCeti.mfderivRank IG IM (Sg ∘ (fun h : G ↦ h • p)) 1 =
      TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) 1 :=
    Sg.mfderivRank_diffeomorph_comp (by simp) (fun h : G ↦ h • p) 1
  rw [← h1, hcomp, h2]

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] in
/-- Every orbit map `g ↦ g • p` of a smooth Lie group action has constant rank. -/
theorem orbitMap_hasConstantRank (p : M) :
    HasConstantRank IG IM (fun g : G ↦ g • p) :=
  ⟨TauCeti.mfderivRank IG IM (fun g : G ↦ g • p) 1, mfderivRank_orbitMap_eq p⟩

omit [IG.Boundaryless] [T2Space G] [IM.Boundaryless] [T2Space M] in
/-- The codimension of the orbit map rank at `p` equals the dimension of the isotropy Lie algebra
`𝔤_p`. -/
theorem finrank_sub_mfderivRank_orbitMap_one (p : M) :
    Module.finrank ℝ EG - TauCeti.mfderivRank IG IM (fun g : G ↦ g • p) 1 =
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have hsum := TauCeti.finrank_ker_mfderiv_add_mfderivRank (I := IG) (J := IM)
    (f := fun g : G ↦ g • p) (x := (1 : G))
  have hker : (mfderiv IG IM (fun g : G ↦ g • p) 1).ker =
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule := by
    ext ξ
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LieSubalgebra.mem_toSubmodule,
      TauCeti.InfinitesimalAction.mem_isotropy_iff, TauCeti.InfinitesimalAction.fundamental_apply,
      TauCeti.fundamentalVectorField_apply]
    rfl
  have hfin : Module.finrank ℝ (mfderiv IG IM (fun g : G ↦ g • p) 1).ker =
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p) := by
    rw [hker]
    rfl
  omega

omit [T2Space G] in
/-- **Left cosets of stabilizers as embedded submanifolds.** For a smooth action of a
finite-dimensional real Lie group `G` on a finite-dimensional boundaryless Hausdorff real manifold
`M`, and any `p : M`, `a : G`, the fiber `S = (fun g ↦ g • p) ⁻¹' {a • p} = a • Stab_G(p)` is
closed, is a `C^∞` embedded submanifold of dimension `finrank ℝ 𝔤_p`, and has intrinsic tangent
subspace `ker (d(g ↦ g • p)_a)` at `a`. -/
theorem leftCoset_stabilizer_properties (p : M) (a : G) :
    let S : Set G := (fun g : G ↦ g • p) ⁻¹' {a • p}
    S = a • (MulAction.stabilizer G p : Set G) ∧
      IsClosed S ∧
      IsEmbeddedSubmanifold IG ∞
        (Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p)) S ∧
      submanifoldTangentSubspace IG S a =
        LinearMap.ker (mfderiv IG IM (fun g : G ↦ g • p) a).toLinearMap := by
  have hf : ContMDiff IG IM ∞ (fun g : G ↦ g • p) := ContMDiffSMul.contMDiff_smul_const p
  have hr : ∀ g : G, TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) g =
      TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) 1 :=
    mfderivRank_orbitMap_eq p
  refine ⟨preimage_orbitMap_eq_leftCoset p a,
    isClosed_preimage_singleton_of_hasConstantRank hf (a • p), ?_, ?_⟩
  · rw [← finrank_sub_mfderivRank_orbitMap_one (IG := IG) (IM := IM) p]
    exact isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank hf hr (a • p)
  · exact submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank hf hr rfl

omit [T2Space G] in
/-- **Stabilizers as embedded submanifolds.** For a smooth action of a finite-dimensional real Lie
group `G` on a finite-dimensional boundaryless Hausdorff real manifold `M`, the stabilizer
`Stab_G(p)` is a closed `C^∞` embedded submanifold of `G` of dimension `finrank ℝ 𝔤_p`, and for
every `a ∈ Stab_G(p)` its intrinsic tangent subspace at `a` equals `ker (d(g ↦ g • p)_a)`. -/
theorem stabilizer_submanifold_properties (p : M) :
    IsClosed (MulAction.stabilizer G p : Set G) ∧
      IsEmbeddedSubmanifold IG ∞
        (Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p))
        (MulAction.stabilizer G p : Set G) ∧
      ∀ a ∈ MulAction.stabilizer G p,
        submanifoldTangentSubspace IG (MulAction.stabilizer G p : Set G) a =
          LinearMap.ker (mfderiv IG IM (fun g : G ↦ g • p) a).toLinearMap := by
  have hS : ((fun g : G ↦ g • p) ⁻¹' {(1 : G) • p}) = (MulAction.stabilizer G p : Set G) := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  have hf : ContMDiff IG IM ∞ (fun g : G ↦ g • p) := ContMDiffSMul.contMDiff_smul_const p
  have hr : ∀ g : G, TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) g =
      TauCeti.mfderivRank IG IM (fun h : G ↦ h • p) 1 :=
    mfderivRank_orbitMap_eq p
  refine ⟨hS ▸ isClosed_preimage_singleton_of_hasConstantRank hf ((1 : G) • p), ?_, ?_⟩
  · rw [← hS, ← finrank_sub_mfderivRank_orbitMap_one (IG := IG) (IM := IM) p]
    exact isEmbeddedSubmanifold_preimage_singleton_of_hasConstantRank hf hr ((1 : G) • p)
  · intro a ha
    rw [← hS]
    have ha' : a ∈ (fun g : G ↦ g • p) ⁻¹' {(1 : G) • p} := by
      rwa [hS]
    exact submanifoldTangentSubspace_preimage_singleton_of_hasConstantRank hf hr ha'

omit [T2Space G] in
/-- **Infinitesimal stabilizer at the identity.** The intrinsic tangent subspace of `Stab_G(p)` at
`1 : G` equals the kernel of the derivative of the orbit map at `1`. -/
theorem submanifoldTangentSubspace_stabilizer_one (p : M) :
    submanifoldTangentSubspace IG (MulAction.stabilizer G p : Set G) 1 =
      LinearMap.ker (mfderiv IG IM (fun g : G ↦ g • p) 1).toLinearMap :=
  (stabilizer_submanifold_properties (IG := IG) (IM := IM) p).2.2 1 (one_mem _)

omit [T2Space G] in
/-- The intrinsic tangent subspace of `Stab_G(p)` at `1 : G` equals the isotropy Lie algebra
`𝔤_p` as a submodule of `GroupLieAlgebra IG G`. -/
theorem submanifoldTangentSubspace_stabilizer_one_eq_isotropy (p : M) :
    submanifoldTangentSubspace IG (MulAction.stabilizer G p : Set G) 1 =
      ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p).toSubmodule := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  rw [submanifoldTangentSubspace_stabilizer_one (IG := IG) (IM := IM) p]
  ext ξ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LieSubalgebra.mem_toSubmodule,
    TauCeti.InfinitesimalAction.mem_isotropy_iff, TauCeti.InfinitesimalAction.fundamental_apply,
    TauCeti.fundamentalVectorField_apply]
  rfl

omit [IG.Boundaryless] in
/-- **Injectivity of the infinitesimal action at locally free points.** If the stabilizer
`Stab_G(p)` is discrete, then the fundamental vector field evaluation `ξ ↦ ξ_M(p)` is injective. -/
theorem injective_fundamentalVectorField_of_discrete_stabilizer (p : M)
    (hdisc : DiscreteTopology (MulAction.stabilizer G p)) :
    Injective (fun ξ : GroupLieAlgebra IG G ↦ TauCeti.fundamentalVectorField IM ξ p) := by
  have : CompleteSpace EM := FiniteDimensional.completeSpace ℝ EM
  have hbot : (TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy p = ⊥ :=
    (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := IG) (I' := IM)).1 hdisc
  have hinj := ((TauCeti.InfinitesimalAction.fundamental IG G IM M).isotropy_eq_bot_iff p).1 hbot
  intro ξ η hξη
  exact hinj (by simpa [TauCeti.InfinitesimalAction.eval_apply] using hξη)

end OrbitAndStabilizer


end Papers.arxiv_1608_06595
