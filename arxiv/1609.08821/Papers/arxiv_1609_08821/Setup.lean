module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cédric Herzet, Patrick Héas, Angélique Drémeau, "Model Reduction from Partial Observations",
arXiv:1609.08821 (v3), https://arxiv.org/abs/1609.08821. Original paper copyright (c) 2017 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.ENat.Basic

import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov

/-!
# Worst-Case Optimal Model Reduction from Partial Observations: Setup and Posterior Manifold

This module formalizes Section 3 and the degenerate-ellipsoid prior constructions of Section 4.1
and Section 6 of Cédric Herzet, Patrick Héas, and Angélique Drémeau, *Model Reduction from Partial
Observations* (`arXiv:1609.08821v3`), together with the extended (`ℝ≥0∞`-valued) worst-case
approximation error and Kolmogorov $i$-width needed to handle both bounded subsets and unbounded
degenerate-ellipsoid slabs
$\mathcal{M}_{\mathrm{prior}} = \{h \in \mathcal{H} : \mathrm{dist}(h, V) \le \hat{\epsilon}\}$.

## Main declarations

* `Papers.arxiv_1609_08821.obsFiber`: the observation-compatible affine fiber
  $H_h = \{h' \in \mathcal{H} : P_W h' = P_W h\} = \{h + w^\perp : w^\perp \in W^\perp\}$.
* `Papers.arxiv_1609_08821.mem_obsFiber_iff`,
  `Papers.arxiv_1609_08821.mem_obsFiber_iff_exists_orthogonal`,
  `Papers.arxiv_1609_08821.mem_obsFiber_iff_forall_orthonormalBasis`: equivalent characterizations
  of $H_h$ via orthogonal projection, orthogonal shifts, and inner products against an orthonormal
  basis of $W$.
* `Papers.arxiv_1609_08821.IsFeasibleManifold`, `Papers.arxiv_1609_08821.feasibleManifoldSet`: the
  feasible set $\Xi_{\mathrm{feas}}$ of subsets $\tilde{\mathcal{M}} \subseteq
  \mathcal{M}_{\mathrm{prior}}$ reproducing the same observation image as $\mathcal{M}$.
* `Papers.arxiv_1609_08821.posteriorManifold`: the posterior manifold
  $\mathcal{M}_{\mathrm{post}} = \mathcal{M}_{\mathrm{prior}} \cap \bigcup_{h \in \mathcal{M}} H_h$.
* `Papers.arxiv_1609_08821.posteriorManifold_mem_feasibleManifoldSet`,
  `Papers.arxiv_1609_08821.subset_posteriorManifold_of_mem_feasibleManifoldSet`,
  `Papers.arxiv_1609_08821.posteriorManifold_isGreatest_feasibleManifoldSet`: feasibility and
  maximality of $\mathcal{M}_{\mathrm{post}}$ in $\Xi_{\mathrm{feas}}$ (Lemma 1).
* `Papers.arxiv_1609_08821.eworstApproxError`, `Papers.arxiv_1609_08821.ekolmogorovWidth`:
  extended-real (`ℝ≥0∞`) worst-case approximation error and Kolmogorov $i$-width.
* `Papers.arxiv_1609_08821.degenerateEllipsoid`,
  `Papers.arxiv_1609_08821.degenerateEllipsoidIntersection`: single and intersected
  degenerate-ellipsoid prior manifolds (Equations (15) and (22)).
* `Papers.arxiv_1609_08821.iSup_feasible_eworstApproxError_eq`,
  `Papers.arxiv_1609_08821.ekolmogorovWidth_le_eworstApproxError_le_ekolmogorovWidth_posterior`,
  `Papers.arxiv_1609_08821.ekolmogorovWidth_degenerateEllipsoid`: worst-case optimality sandwich
  (Equations (12)–(14)) and exact Kolmogorov $i$-width of a degenerate ellipsoid
  (Equations (45) and (48)).

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Equation (3), Section 3.1 affine fiber $H_h$, Equation (70):
  `obsFiber`, `mem_obsFiber_iff`, `self_mem_obsFiber`, `mem_obsFiber_iff_exists_orthogonal`,
  `mem_obsFiber_iff_forall_orthonormalBasis`.
* Equations (2), (5)–(7):
  `IsFeasibleManifold`, `image_starProjection_eq_iff_image_inner_eq`, `feasibleManifoldSet`,
  `self_mem_feasibleManifoldSet`.
* Equation (4), Section 4 fiber-union decomposition, Equations (8)–(9), Lemma 1,
  Equations (50)–(52):
  `posteriorManifold`, `posteriorManifold_eq_biUnion_inter`, `posteriorManifold_subset_prior`,
  `subset_posteriorManifold`, `posteriorManifold_mono`,
  `subset_biUnion_obsFiber_of_mem_feasibleManifoldSet`, `mem_feasibleManifoldSet_of_subset`,
  `subset_posteriorManifold_of_mem_feasibleManifoldSet`,
  `posteriorManifold_mem_feasibleManifoldSet`,
  `posteriorManifold_isGreatest_feasibleManifoldSet`.
* Equations (10), (12)–(14), Section 3.2 prior-only worst-case identity, Equation (49):
  `eworstApproxError`, `eworstApproxError_eq_biSup_norm_orthogonal_starProjection`,
  `ekolmogorovWidth`, `ekolmogorovWidth_le_eworstApproxError_of_subset`,
  `ekolmogorovWidth_eq_iInf_rank_eq`, `iSup_feasible_eworstApproxError_eq`,
  `ekolmogorovWidth_le_eworstApproxError_le_ekolmogorovWidth_posterior`,
  `iInf_iSup_subset_eworstApproxError_eq`.
* Equations (15), (19), (22), (70), Appendix A.3 ball-sum decomposition, Equations (45), (48), (58)
  (noting that Equations (45) and (48) implicitly consider $i < \dim(\mathcal{H})$ as made explicit
  in Equations (42)–(43), whereas for $i \ge \dim(\mathcal{H})$ the ambient space gives width $0$):
  `degenerateEllipsoid`, `mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection`,
  `mem_degenerateEllipsoid_iff_exists_add_closedBall`, `coe_subset_degenerateEllipsoid`,
  `degenerateEllipsoidIntersection`, `subset_degenerateEllipsoidIntersection_of_relax`,
  `eworstApproxError_degenerateEllipsoid_eq_top_of_rank_lt`,
  `ekolmogorovWidth_degenerateEllipsoid`, `ekolmogorovWidth_degenerateEllipsoid_le`.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_1609_08821

section ObsFiberAndPosterior

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The observation-compatible affine fiber $H_h = \{h' \in H : P_W h' = P_W h\}$ associated to an
observation subspace `W` admitting an orthogonal projection and an element `h : H`. -/
@[expose]
def obsFiber (W : Submodule ℝ H) [W.HasOrthogonalProjection] (h : H) : Set H :=
  {h' : H | W.starProjection h' = W.starProjection h}

/-- Definitional formula for `Papers.arxiv_1609_08821.obsFiber`. -/
theorem obsFiber_def (W : Submodule ℝ H) [W.HasOrthogonalProjection] (h : H) :
    obsFiber W h = {h' : H | W.starProjection h' = W.starProjection h} := rfl

@[simp, grind =]
theorem mem_obsFiber_iff (W : Submodule ℝ H) [W.HasOrthogonalProjection] (h h' : H) :
    h' ∈ obsFiber W h ↔ W.starProjection h' = W.starProjection h := Iff.rfl

/-- Every element `h : H` belongs to its own observation fiber `obsFiber W h`. -/
theorem self_mem_obsFiber (W : Submodule ℝ H) [W.HasOrthogonalProjection] (h : H) :
    h ∈ obsFiber W h := rfl

/-- Characterization of the observation fiber as the affine translate $h + W^\perp$:
$h' \in H_h \iff \exists w^\perp \in W^\perp,\, h' = h + w^\perp$. -/
theorem mem_obsFiber_iff_exists_orthogonal (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (h h' : H) :
    h' ∈ obsFiber W h ↔ ∃ w : H, w ∈ Wᗮ ∧ h' = h + w := by
  rw [mem_obsFiber_iff]
  constructor
  · intro hproj
    refine ⟨h' - h, ?_, by abel⟩
    rw [← Submodule.starProjection_apply_eq_zero_iff W, map_sub, hproj, sub_self]
  · rintro ⟨w, hw, rfl⟩
    rw [map_add, (Submodule.starProjection_apply_eq_zero_iff W).mpr hw, add_zero]

/-- Characterization of the observation fiber via inner products against an orthonormal basis of
`W`: $h' \in H_h \iff \forall j,\, \langle w_j, h' \rangle = \langle w_j, h \rangle$. -/
theorem mem_obsFiber_iff_forall_orthonormalBasis {ι : Type*} [Fintype ι]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (w : OrthonormalBasis ι ℝ W) (h h' : H) :
    h' ∈ obsFiber W h ↔ ∀ j : ι, ⟪(w j : H), h'⟫_ℝ = ⟪(w j : H), h⟫_ℝ := by
  rw [mem_obsFiber_iff]
  constructor
  · intro hproj j
    have hwj : (w j : H) ∈ W := (w j).2
    calc
      ⟪(w j : H), h'⟫_ℝ = ⟪W.starProjection (w j : H), h'⟫_ℝ := by
        rw [Submodule.starProjection_eq_self_iff.mpr hwj]
      _ = ⟪(w j : H), W.starProjection h'⟫_ℝ :=
        Submodule.inner_starProjection_left_eq_right W (w j : H) h'
      _ = ⟪(w j : H), W.starProjection h⟫_ℝ := by rw [hproj]
      _ = ⟪W.starProjection (w j : H), h⟫_ℝ :=
        (Submodule.inner_starProjection_left_eq_right W (w j : H) h).symm
      _ = ⟪(w j : H), h⟫_ℝ := by
        rw [Submodule.starProjection_eq_self_iff.mpr hwj]
  · intro hinner
    have hdiff : h' - h ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_repr : u = ∑ j : ι, ⟪w j, (⟨u, hu⟩ : W)⟫_ℝ • (w j : H) := by
        have hsum := w.sum_repr' ⟨u, hu⟩
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum.symm
      rw [hu_repr, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_sub_right, hinner j, sub_self, mul_zero]
    have h0 : W.starProjection (h' - h) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W).mpr hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0

/-- A subset `M'` is feasible relative to prior manifold `Mprior`, target manifold `M`, and
observation subspace `W` when `M' ⊆ Mprior` and `P_W '' M' = P_W '' M`. -/
@[expose]
def IsFeasibleManifold (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M M' : Set H) : Prop :=
  M' ⊆ Mprior ∧ W.starProjection '' M' = W.starProjection '' M

/-- Definitional formula for `Papers.arxiv_1609_08821.IsFeasibleManifold`. -/
theorem isFeasibleManifold_def (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M M' : Set H) :
    IsFeasibleManifold W Mprior M M' =
      (M' ⊆ Mprior ∧ W.starProjection '' M' = W.starProjection '' M) := rfl

@[simp, grind =]
theorem isFeasibleManifold_iff (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M M' : Set H) :
    IsFeasibleManifold W Mprior M M' ↔
      M' ⊆ Mprior ∧ W.starProjection '' M' = W.starProjection '' M := Iff.rfl

/-- For any orthonormal basis `w` of `W`, two subsets `M'` and `M` have equal orthogonal-projection
images onto `W` if and only if they have equal images under the coordinate map
`h ↦ (fun j ↦ ⟪(w j : H), h⟫_ℝ)`. -/
theorem image_starProjection_eq_iff_image_inner_eq {ι : Type*} [Fintype ι]
    (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (w : OrthonormalBasis ι ℝ W) (M M' : Set H) :
    W.starProjection '' M' = W.starProjection '' M ↔
      (fun h : H ↦ fun j : ι ↦ ⟪(w j : H), h⟫_ℝ) '' M' =
        (fun h : H ↦ fun j : ι ↦ ⟪(w j : H), h⟫_ℝ) '' M := by
  have hiff (x y : H) :
      W.starProjection x = W.starProjection y ↔
        (fun j : ι ↦ ⟪(w j : H), x⟫_ℝ) = (fun j : ι ↦ ⟪(w j : H), y⟫_ℝ) := by
    rw [← mem_obsFiber_iff, mem_obsFiber_iff_forall_orthonormalBasis W w, funext_iff]
  constructor
  · intro hEq
    ext f
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : W.starProjection x ∈ W.starProjection '' M := hEq ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact ⟨y, hy, ((hiff y x).mp hyx)⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : W.starProjection y ∈ W.starProjection '' M' := hEq.symm ▸ ⟨y, hy, rfl⟩
      rcases hy' with ⟨x, hx, hxy⟩
      exact ⟨x, hx, ((hiff x y).mp hxy)⟩
  · intro hEq
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (fun j : ι ↦ ⟪(w j : H), x⟫_ℝ) ∈
          (fun h : H ↦ fun j : ι ↦ ⟪(w j : H), h⟫_ℝ) '' M := hEq ▸ ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact ⟨y, hy, (hiff y x).mpr hyx⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : (fun j : ι ↦ ⟪(w j : H), y⟫_ℝ) ∈
          (fun h : H ↦ fun j : ι ↦ ⟪(w j : H), h⟫_ℝ) '' M' := hEq.symm ▸ ⟨y, hy, rfl⟩
      rcases hy' with ⟨x, hx, hxy⟩
      exact ⟨x, hx, (hiff x y).mpr hxy⟩

/-- The set $\Xi_{\mathrm{feas}}$ of all subsets feasible with respect to prior manifold `Mprior`,
target manifold `M`, and observation subspace `W`. -/
@[expose]
def feasibleManifoldSet (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) : Set (Set H) :=
  {M' : Set H | IsFeasibleManifold W Mprior M M'}

/-- Definitional formula for `Papers.arxiv_1609_08821.feasibleManifoldSet`. -/
theorem feasibleManifoldSet_def (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) :
    feasibleManifoldSet W Mprior M = {M' : Set H | IsFeasibleManifold W Mprior M M'} := rfl

@[simp, grind =]
theorem mem_feasibleManifoldSet_iff (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M M' : Set H) :
    M' ∈ feasibleManifoldSet W Mprior M ↔ IsFeasibleManifold W Mprior M M' := Iff.rfl

/-- The target manifold `M` is itself feasible whenever `M ⊆ Mprior`. -/
theorem self_mem_feasibleManifoldSet (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior M : Set H} (hM : M ⊆ Mprior) :
    M ∈ feasibleManifoldSet W Mprior M :=
  ⟨hM, rfl⟩

/-- The posterior manifold $\mathcal{M}_{\mathrm{post}} = \mathcal{M}_{\mathrm{prior}} \cap
\bigcup_{h \in \mathcal{M}} H_h$ combining the prior manifold `Mprior` with the observation fibers
of `M` along `W`. -/
@[expose]
def posteriorManifold (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) : Set H :=
  Mprior ∩ ⋃ h ∈ M, obsFiber W h

/-- Definitional formula for `Papers.arxiv_1609_08821.posteriorManifold`. -/
theorem posteriorManifold_def (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) :
    posteriorManifold W Mprior M = Mprior ∩ ⋃ h ∈ M, obsFiber W h := rfl

@[simp, grind =]
theorem mem_posteriorManifold_iff (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) (x : H) :
    x ∈ posteriorManifold W Mprior M ↔
      x ∈ Mprior ∧ ∃ h ∈ M, W.starProjection x = W.starProjection h := by
  simp [posteriorManifold_def, mem_obsFiber_iff]

/-- Decomposition of the posterior manifold as the union of fiber slices:
$\mathcal{M}_{\mathrm{post}} = \bigcup_{h \in \mathcal{M}} (\mathcal{M}_{\mathrm{prior}} \cap
H_h)$. -/
theorem posteriorManifold_eq_biUnion_inter (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) :
    posteriorManifold W Mprior M = ⋃ h ∈ M, (Mprior ∩ obsFiber W h) := by
  ext x
  simp [posteriorManifold_def]

/-- Inclusion $\mathcal{M}_{\mathrm{post}} \subseteq \mathcal{M}_{\mathrm{prior}}$. -/
theorem posteriorManifold_subset_prior (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (Mprior M : Set H) :
    posteriorManifold W Mprior M ⊆ Mprior :=
  Set.inter_subset_left

/-- Inclusion $\mathcal{M} \subseteq \mathcal{M}_{\mathrm{post}}$ under $\mathcal{M} \subseteq
\mathcal{M}_{\mathrm{prior}}$. -/
theorem subset_posteriorManifold (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior M : Set H} (hM : M ⊆ Mprior) :
    M ⊆ posteriorManifold W Mprior M := fun h hh ↦
  ⟨hM hh, Set.mem_biUnion hh (self_mem_obsFiber W h)⟩

/-- Monotonicity of `posteriorManifold` in both `Mprior` and `M`. -/
theorem posteriorManifold_mono (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior₁ Mprior₂ M₁ M₂ : Set H} (hprior : Mprior₁ ⊆ Mprior₂) (hM : M₁ ⊆ M₂) :
    posteriorManifold W Mprior₁ M₁ ⊆ posteriorManifold W Mprior₂ M₂ := by
  intro x hx
  rw [mem_posteriorManifold_iff] at hx ⊢
  rcases hx with ⟨hxp, h, hh, hproj⟩
  exact ⟨hprior hxp, h, hM hh, hproj⟩

/-- Every feasible manifold is contained in the union $\bigcup_{h \in \mathcal{M}} H_h$ of
observation fibers over `M`. -/
theorem subset_biUnion_obsFiber_of_mem_feasibleManifoldSet (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] {Mprior M M' : Set H}
    (hM' : M' ∈ feasibleManifoldSet W Mprior M) :
    M' ⊆ ⋃ h ∈ M, obsFiber W h := by
  intro x hx
  have hximg : W.starProjection x ∈ W.starProjection '' M := hM'.2 ▸ ⟨x, hx, rfl⟩
  rcases hximg with ⟨h, hh, hproj⟩
  exact Set.mem_biUnion hh hproj.symm

/-- Any subset `M'` satisfying `M' ⊆ Mprior`, `M' ⊆ ⋃ h ∈ M, obsFiber W h`, and `M ⊆ M'` belongs
to `feasibleManifoldSet W Mprior M`. -/
theorem mem_feasibleManifoldSet_of_subset (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior M M' : Set H} (hprior : M' ⊆ Mprior) (hunion : M' ⊆ ⋃ h ∈ M, obsFiber W h)
    (hsub : M ⊆ M') :
    M' ∈ feasibleManifoldSet W Mprior M := by
  refine ⟨hprior, Set.Subset.antisymm ?_ (Set.image_mono hsub)⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h, hh, hproj⟩ := Set.mem_iUnion₂.mp (hunion hx)
  exact ⟨h, hh, hproj.symm⟩

/-- Every feasible manifold is a subset of `posteriorManifold W Mprior M`. -/
theorem subset_posteriorManifold_of_mem_feasibleManifoldSet (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] {Mprior M M' : Set H}
    (hM' : M' ∈ feasibleManifoldSet W Mprior M) :
    M' ⊆ posteriorManifold W Mprior M :=
  Set.subset_inter hM'.1 (subset_biUnion_obsFiber_of_mem_feasibleManifoldSet W hM')

/-- The posterior manifold belongs to `feasibleManifoldSet W Mprior M` whenever `M ⊆ Mprior`. -/
theorem posteriorManifold_mem_feasibleManifoldSet (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior M : Set H} (hM : M ⊆ Mprior) :
    posteriorManifold W Mprior M ∈ feasibleManifoldSet W Mprior M :=
  mem_feasibleManifoldSet_of_subset W Set.inter_subset_left Set.inter_subset_right
    (subset_posteriorManifold W hM)

/-- Under the inclusion `M ⊆ Mprior`, the posterior manifold `posteriorManifold W Mprior M` is
the greatest element of `feasibleManifoldSet W Mprior M` with respect to subset inclusion. -/
theorem posteriorManifold_isGreatest_feasibleManifoldSet (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] {Mprior M : Set H} (hM : M ⊆ Mprior) :
    IsGreatest (feasibleManifoldSet W Mprior M) (posteriorManifold W Mprior M) :=
  ⟨posteriorManifold_mem_feasibleManifoldSet W hM,
    fun _ hM' ↦ subset_posteriorManifold_of_mem_feasibleManifoldSet W hM'⟩

end ObsFiberAndPosterior

/-! ### Extended-Real Worst-Case Error and Kolmogorov $i$-Width -/

section ExtendedKolmogorovWidth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real (`ℝ≥0∞`) worst-case approximation error of a subset `S : Set H` by a subspace
`V : Submodule ℝ H`, defined as $\sup_{h \in S} \mathrm{dist}(h, V)$ in `ℝ≥0∞`. Unlike a
real-valued `sSup`, this returns `⊤` on unbounded slices rather than `0`. -/
@[expose]
def eworstApproxError (S : Set H) (V : Submodule ℝ H) : ℝ≥0∞ :=
  ⨆ h ∈ S, ENNReal.ofReal (Metric.infDist h (V : Set H))

/-- Definitional formula for `Papers.arxiv_1609_08821.eworstApproxError`. -/
theorem eworstApproxError_def (S : Set H) (V : Submodule ℝ H) :
    eworstApproxError S V = ⨆ h ∈ S, ENNReal.ofReal (Metric.infDist h (V : Set H)) := rfl

/-- The extended worst-case approximation error `eworstApproxError S V` is at most `r` if and only
if every element `h ∈ S` has extended distance at most `r` to `V`. -/
theorem eworstApproxError_le_iff {S : Set H} {V : Submodule ℝ H} {r : ℝ≥0∞} :
    eworstApproxError S V ≤ r ↔ ∀ h ∈ S, ENNReal.ofReal (Metric.infDist h (V : Set H)) ≤ r := by
  simp [eworstApproxError_def]

/-- For `0 ≤ r`, the extended worst-case approximation error `eworstApproxError S V` is at most
`ENNReal.ofReal r` if and only if every `h ∈ S` satisfies `Metric.infDist h V ≤ r`. -/
theorem eworstApproxError_le_ofReal_iff {S : Set H} {V : Submodule ℝ H} {r : ℝ} (hr : 0 ≤ r) :
    eworstApproxError S V ≤ ENNReal.ofReal r ↔
      ∀ h ∈ S, Metric.infDist h (V : Set H) ≤ r := by
  rw [eworstApproxError_le_iff]
  refine forall₂_congr fun h _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal_iff hr

/-- For every element `h ∈ S`, the extended distance from `h` to `V` is bounded above by
`eworstApproxError S V`. -/
theorem infDist_le_eworstApproxError {S : Set H} {V : Submodule ℝ H} {h : H} (hh : h ∈ S) :
    ENNReal.ofReal (Metric.infDist h (V : Set H)) ≤ eworstApproxError S V :=
  le_biSup (fun x ↦ ENNReal.ofReal (Metric.infDist x (V : Set H))) hh

@[simp]
theorem eworstApproxError_empty (V : Submodule ℝ H) :
    eworstApproxError (∅ : Set H) V = 0 := by
  simp [eworstApproxError_def]

/-- Monotonicity of `eworstApproxError` in the approximated set `S` (no boundedness needed). -/
theorem eworstApproxError_mono_set {S₁ S₂ : Set H} {V : Submodule ℝ H} (hsub : S₁ ⊆ S₂) :
    eworstApproxError S₁ V ≤ eworstApproxError S₂ V :=
  eworstApproxError_le_iff.mpr fun _ hh ↦ infDist_le_eworstApproxError (hsub hh)

/-- Antitonicity of `eworstApproxError` in the approximating subspace `V`. -/
theorem eworstApproxError_anti_subspace {S : Set H} {V₁ V₂ : Submodule ℝ H} (hV : V₁ ≤ V₂) :
    eworstApproxError S V₂ ≤ eworstApproxError S V₁ :=
  eworstApproxError_le_iff.mpr fun _ hh ↦
    (ENNReal.ofReal_le_ofReal
      (Metric.infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩)).trans
      (infDist_le_eworstApproxError hh)

private lemma infDist_eq_norm_orthogonal_starProjection (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (h : H) :
    Metric.infDist h (V : Set H) = ‖Vᗮ.starProjection h‖ := by
  rw [← V.dist_starProjection_eq_infDist h, dist_eq_norm, V.starProjection_orthogonal_val]

/-- On any subspace `V` admitting an orthogonal projection, the extended worst-case error equals
$\sup_{h \in S} \|P_{V^\perp} h\|$ in `ℝ≥0∞`. -/
theorem eworstApproxError_eq_biSup_norm_orthogonal_starProjection (S : Set H) (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] :
    eworstApproxError S V = ⨆ h ∈ S, ENNReal.ofReal ‖Vᗮ.starProjection h‖ := by
  simp_rw [eworstApproxError_def, infDist_eq_norm_orthogonal_starProjection]

/-- Extended-real (`ℝ≥0∞`) Kolmogorov $i$-width of a subset `S : Set H`:
$$\kappa_i(S) = \inf_{\dim(V) \le i} \sup_{h \in S} \mathrm{dist}(h, V) \in [0, \infty].$$
Note that allowing $\dim(V) \le i$ coincides with $\dim(V) = i$ whenever $i \le \dim(H)$ by
antitonicity of `eworstApproxError`, and stays well-defined even when $i > \dim(H)$. -/
@[expose]
def ekolmogorovWidth (S : Set H) (i : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule ℝ H) (_ : Module.rank ℝ V ≤ i), eworstApproxError S V

/-- Definitional formula for `Papers.arxiv_1609_08821.ekolmogorovWidth`. -/
theorem ekolmogorovWidth_def (S : Set H) (i : ℕ) :
    ekolmogorovWidth S i =
      ⨅ (V : Submodule ℝ H) (_ : Module.rank ℝ V ≤ i), eworstApproxError S V := rfl

/-- Any subspace `V` of rank at most `i` yields an upper bound `eworstApproxError S V` on
`ekolmogorovWidth S i`. -/
theorem ekolmogorovWidth_le_eworstApproxError {S : Set H} {i : ℕ} {V : Submodule ℝ H}
    (hV : Module.rank ℝ V ≤ i) :
    ekolmogorovWidth S i ≤ eworstApproxError S V :=
  iInf₂_le V hV

/-- A value `r : ℝ≥0∞` bounds `ekolmogorovWidth S i` from below if and only if `r` bounds
`eworstApproxError S V` from below for every subspace `V` of rank at most `i`. -/
theorem le_ekolmogorovWidth_iff {S : Set H} {i : ℕ} {r : ℝ≥0∞} :
    r ≤ ekolmogorovWidth S i ↔
      ∀ V : Submodule ℝ H, Module.rank ℝ V ≤ i → r ≤ eworstApproxError S V := by
  simp [ekolmogorovWidth_def]

/-- For any superset `S' ⊇ S` and any subspace `V` of rank at most `i`,
`ekolmogorovWidth S i ≤ eworstApproxError S' V`. -/
theorem ekolmogorovWidth_le_eworstApproxError_of_subset {S S' : Set H} {i : ℕ} {V : Submodule ℝ H}
    (hsub : S ⊆ S') (hV : Module.rank ℝ V ≤ i) :
    ekolmogorovWidth S i ≤ eworstApproxError S' V :=
  (ekolmogorovWidth_le_eworstApproxError hV).trans (eworstApproxError_mono_set hsub)

/-- Upper bound on `ekolmogorovWidth S i` from a uniform distance bound on a subspace of dimension
at most `i`. -/
theorem ekolmogorovWidth_le_ofReal_of_forall_infDist_le {S : Set H} {i : ℕ} {V : Submodule ℝ H}
    (hV : Module.rank ℝ V ≤ i) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ h ∈ S, Metric.infDist h (V : Set H) ≤ r) :
    ekolmogorovWidth S i ≤ ENNReal.ofReal r :=
  (ekolmogorovWidth_le_eworstApproxError hV).trans
    ((eworstApproxError_le_ofReal_iff hr).mpr hdist)

/-- Monotonicity of `ekolmogorovWidth` in the approximated set `S`. -/
theorem ekolmogorovWidth_mono_set {S₁ S₂ : Set H} (hsub : S₁ ⊆ S₂) (i : ℕ) :
    ekolmogorovWidth S₁ i ≤ ekolmogorovWidth S₂ i :=
  le_ekolmogorovWidth_iff.mpr fun _ hV ↦
    (ekolmogorovWidth_le_eworstApproxError hV).trans (eworstApproxError_mono_set hsub)

/-- Antitonicity of `ekolmogorovWidth` in the dimension parameter `i`. -/
theorem ekolmogorovWidth_antitone (S : Set H) : Antitone (ekolmogorovWidth S) := by
  intro i j hij
  refine le_ekolmogorovWidth_iff.mpr fun _ hV ↦ ?_
  exact ekolmogorovWidth_le_eworstApproxError (hV.trans (by exact_mod_cast hij))

/-- Every submodule `V` of rank at most `i` in a space of rank at least `i` can be extended to a
submodule `W ≥ V` of rank exactly `i`. -/
private theorem exists_submodule_ge_rank_eq (V : Submodule ℝ H) {i : ℕ}
    (hV : Module.rank ℝ V ≤ i) (hi : (i : Cardinal) ≤ Module.rank ℝ H) :
    ∃ W : Submodule ℝ H, V ≤ W ∧ Module.rank ℝ W = i := by
  have hlt_aleph : Module.rank ℝ V < Cardinal.aleph0 :=
    hV.trans_lt (Cardinal.natCast_lt_aleph0 (n := i))
  have hVfin : Module.Finite ℝ V :=
    Module.finite_of_rank_eq_nat (n := Module.finrank ℝ V)
      (Cardinal.cast_toNat_of_lt_aleph0 hlt_aleph).symm
  have hfinle : Module.finrank ℝ V ≤ i := by
    have : (Module.finrank ℝ V : Cardinal) ≤ i := by
      rwa [Module.finrank_eq_rank]
    exact_mod_cast this
  -- Induct on `k = i - Module.finrank ℝ V`.
  suffices ∀ (k : ℕ) (U : Submodule ℝ H) [Module.Finite ℝ U],
      ((Module.finrank ℝ U + k : ℕ) : Cardinal) ≤ Module.rank ℝ H →
      ∃ W : Submodule ℝ H, U ≤ W ∧ Module.rank ℝ W = (Module.finrank ℝ U + k : ℕ) by
    obtain ⟨W, hVW, hW⟩ := this (i - Module.finrank ℝ V) V (by
      rwa [Nat.add_sub_of_le hfinle])
    rw [Nat.add_sub_of_le hfinle] at hW
    exact ⟨W, hVW, hW⟩
  intro k
  induction k with
  | zero =>
    intro U _ _
    exact ⟨U, le_rfl, by simp [Module.finrank_eq_rank]⟩
  | succ k ih =>
    intro U hU hk
    have hUlt : Module.rank ℝ U < Module.rank ℝ H := by
      rw [← Module.finrank_eq_rank]
      have h1 : (Module.finrank ℝ U : Cardinal) <
          ((Module.finrank ℝ U + (k + 1) : ℕ) : Cardinal) := by
        exact_mod_cast Nat.lt_add_of_pos_right (Nat.succ_pos k)
      exact h1.trans_le hk
    have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
      rw [htop, rank_top] at hUlt
      exact hUlt.false
    have hnotle : ¬ (⊤ : Submodule ℝ H) ≤ U := fun hle ↦ hU_ne_top (top_unique hle)
    obtain ⟨x, -, hxU⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    let U' : Submodule ℝ H := U ⊔ Submodule.span ℝ {x}
    have hU'fin : Module.Finite ℝ U' := inferInstance
    have hdisj : Disjoint U (Submodule.span ℝ {x}) :=
      Submodule.disjoint_span_singleton.mpr fun hx ↦ (hxU hx).elim
    have hx0 : x ≠ 0 := fun h0 ↦ hxU (h0 ▸ U.zero_mem)
    have hU'dim : Module.finrank ℝ U' = Module.finrank ℝ U + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {x})
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx0] at hsum
      exact hsum
    have hk' : ((Module.finrank ℝ U' + k : ℕ) : Cardinal) ≤ Module.rank ℝ H := by
      rw [hU'dim, show Module.finrank ℝ U + 1 + k = Module.finrank ℝ U + (k + 1) by omega]
      exact hk
    obtain ⟨W, hU'W, hW⟩ := ih U' hk'
    refine ⟨W, le_sup_left.trans hU'W, ?_⟩
    rw [hW, hU'dim, show Module.finrank ℝ U + 1 + k = Module.finrank ℝ U + (k + 1) by omega]

/-- Exact equality of `ekolmogorovWidth` over subspaces of dimension `= i` and dimension `≤ i`
whenever `(i : Cardinal) ≤ Module.rank ℝ H`. -/
theorem ekolmogorovWidth_eq_iInf_rank_eq (S : Set H) {i : ℕ}
    (hi : (i : Cardinal) ≤ Module.rank ℝ H) :
    ekolmogorovWidth S i =
      ⨅ (V : Submodule ℝ H) (_ : Module.rank ℝ V = i), eworstApproxError S V := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun V hV ↦ ekolmogorovWidth_le_eworstApproxError hV.le
  · refine le_ekolmogorovWidth_iff.mpr fun V hV ↦ ?_
    obtain ⟨W, hVW, hWrank⟩ := exists_submodule_ge_rank_eq V hV hi
    exact (iInf₂_le W hWrank).trans (eworstApproxError_anti_subspace hVW)

/-- For every subspace `S` and inclusion `M ⊆ Mprior`, the supremum of `eworstApproxError M' S`
over all feasible manifolds `M' ∈ feasibleManifoldSet W Mprior M` equals the extended worst-case
error `eworstApproxError (posteriorManifold W Mprior M) S` on the posterior manifold. -/
theorem iSup_feasible_eworstApproxError_eq (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Mprior M : Set H} (hM : M ⊆ Mprior) (S : Submodule ℝ H) :
    (⨆ M' ∈ feasibleManifoldSet W Mprior M, eworstApproxError M' S) =
      eworstApproxError (posteriorManifold W Mprior M) S := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun M' hM' ↦ ?_
    exact eworstApproxError_mono_set
      (subset_posteriorManifold_of_mem_feasibleManifoldSet W hM')
  · exact le_biSup (fun M' ↦ eworstApproxError M' S)
      (posteriorManifold_mem_feasibleManifoldSet W hM)

/-- For `M ⊆ Mprior` and any subspace `Spost` of rank at most `i` attaining the extended
Kolmogorov `i`-width of `posteriorManifold W Mprior M`, the target approximation error
`eworstApproxError M Spost` lies between `ekolmogorovWidth M i` and
`ekolmogorovWidth (posteriorManifold W Mprior M) i`, which in turn is at most
`ekolmogorovWidth Mprior i`. -/
theorem ekolmogorovWidth_le_eworstApproxError_le_ekolmogorovWidth_posterior
    (W : Submodule ℝ H) [W.HasOrthogonalProjection] {Mprior M : Set H} (hM : M ⊆ Mprior)
    {i : ℕ} {Spost : Submodule ℝ H} (hdim : Module.rank ℝ Spost ≤ i)
    (hopt : eworstApproxError (posteriorManifold W Mprior M) Spost =
      ekolmogorovWidth (posteriorManifold W Mprior M) i) :
    ekolmogorovWidth M i ≤ eworstApproxError M Spost ∧
      eworstApproxError M Spost ≤ ekolmogorovWidth (posteriorManifold W Mprior M) i ∧
      ekolmogorovWidth (posteriorManifold W Mprior M) i ≤ ekolmogorovWidth Mprior i := by
  refine ⟨ekolmogorovWidth_le_eworstApproxError hdim, ?_, ?_⟩
  · rw [← hopt]
    exact eworstApproxError_mono_set (subset_posteriorManifold W hM)
  · exact ekolmogorovWidth_mono_set (posteriorManifold_subset_prior W Mprior M) i

/-- Minimizing the worst-case approximation error over all subsets `M' ⊆ Mprior` across subspaces
of rank at most `i` recovers `ekolmogorovWidth Mprior i`. -/
theorem iInf_iSup_subset_eworstApproxError_eq (Mprior : Set H) (i : ℕ) :
    (⨅ (S : Submodule ℝ H) (_ : Module.rank ℝ S ≤ i),
        ⨆ (M' : Set H) (_ : M' ⊆ Mprior), eworstApproxError M' S) =
      ekolmogorovWidth Mprior i := by
  rw [ekolmogorovWidth_def]
  refine iInf_congr fun S ↦ iInf_congr fun _ ↦ ?_
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun _ hsub ↦ eworstApproxError_mono_set hsub
  · exact le_iSup₂ (f := fun (M' : Set H) (_ : M' ⊆ Mprior) ↦ eworstApproxError M' S)
      Mprior Set.Subset.rfl

end ExtendedKolmogorovWidth

/-! ### Degenerate Ellipsoids and Their Exact Kolmogorov Widths -/

section DegenerateEllipsoids

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The degenerate ellipsoid (slab) around a subspace `V` of half-width `ε`, consisting of all
`h : H` with `Metric.infDist h V ≤ ε`. -/
@[expose]
def degenerateEllipsoid (V : Submodule ℝ H) (ε : ℝ) : Set H :=
  {h : H | Metric.infDist h (V : Set H) ≤ ε}

/-- Definitional formula for `Papers.arxiv_1609_08821.degenerateEllipsoid`. -/
theorem degenerateEllipsoid_def (V : Submodule ℝ H) (ε : ℝ) :
    degenerateEllipsoid V ε = {h : H | Metric.infDist h (V : Set H) ≤ ε} := rfl

@[simp, grind =]
theorem mem_degenerateEllipsoid_iff (V : Submodule ℝ H) (ε : ℝ) (h : H) :
    h ∈ degenerateEllipsoid V ε ↔ Metric.infDist h (V : Set H) ≤ ε := Iff.rfl

/-- Orthogonal-projection characterization of membership in a degenerate ellipsoid around a
subspace `V` admitting an orthogonal projection:
$h \in \{x : \mathrm{dist}(x, V) \le \epsilon\} \iff \|P_{V^\perp} h\| \le \epsilon$. -/
theorem mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (ε : ℝ) (h : H) :
    h ∈ degenerateEllipsoid V ε ↔ ‖Vᗮ.starProjection h‖ ≤ ε := by
  rw [mem_degenerateEllipsoid_iff, infDist_eq_norm_orthogonal_starProjection]

/-- Decomposition of a degenerate ellipsoid as $V + B_\epsilon$:
for $V$ admitting an orthogonal projection and any $\epsilon \in \mathbb{R}$,
$h \in \mathrm{degenerateEllipsoid}\, V\, \epsilon \iff \exists u \in V,\, \exists z \in
\overline{B}(0, \epsilon),\, h = u + z$. -/
theorem mem_degenerateEllipsoid_iff_exists_add_closedBall (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (ε : ℝ) (h : H) :
    h ∈ degenerateEllipsoid V ε ↔
      ∃ u ∈ V, ∃ z ∈ Metric.closedBall (0 : H) ε, h = u + z := by
  rw [mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection]
  constructor
  · intro hle
    refine ⟨V.starProjection h, V.starProjection_apply_mem h, Vᗮ.starProjection h, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hle
    · rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  · rintro ⟨u, hu, z, hz, rfl⟩
    rw [map_add, (Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr
      (Submodule.le_orthogonal_orthogonal V hu), zero_add]
    exact (Vᗮ.norm_starProjection_apply_le z).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Every element of `V` lies in `degenerateEllipsoid V ε` whenever `0 ≤ ε`. -/
theorem coe_subset_degenerateEllipsoid (V : Submodule ℝ H) {ε : ℝ} (hε : 0 ≤ ε) :
    (V : Set H) ⊆ degenerateEllipsoid V ε := fun _ hv ↦ by
  rw [mem_degenerateEllipsoid_iff, Metric.infDist_zero_of_mem hv]
  exact hε

/-- Intersection of an indexed family of degenerate ellipsoids
$\bigcap_j \{h \in H : \mathrm{dist}(h, V_j) \le \epsilon_j\}$. -/
@[expose]
def degenerateEllipsoidIntersection {ι : Type*} (V : ι → Submodule ℝ H) (ε : ι → ℝ) : Set H :=
  ⋂ j, degenerateEllipsoid (V j) (ε j)

/-- Definitional formula for `Papers.arxiv_1609_08821.degenerateEllipsoidIntersection`. -/
theorem degenerateEllipsoidIntersection_def {ι : Type*} (V : ι → Submodule ℝ H) (ε : ι → ℝ) :
    degenerateEllipsoidIntersection V ε = ⋂ j, degenerateEllipsoid (V j) (ε j) := rfl

@[simp, grind =]
theorem mem_degenerateEllipsoidIntersection_iff {ι : Type*} (V : ι → Submodule ℝ H) (ε : ι → ℝ)
    (h : H) :
    h ∈ degenerateEllipsoidIntersection V ε ↔ ∀ j, Metric.infDist h (V j : Set H) ≤ ε j := by
  simp [degenerateEllipsoidIntersection_def]

/-- If `M ⊆ Mrelax` and every index `j` satisfies `Mrelax ⊆ degenerateEllipsoid (V j) (ε j)`, then
`M ⊆ degenerateEllipsoidIntersection V ε`. -/
theorem subset_degenerateEllipsoidIntersection_of_relax {ι : Type*}
    {M Mrelax : Set H} {V : ι → Submodule ℝ H} {ε : ι → ℝ}
    (hsub : M ⊆ Mrelax) (hV : ∀ j, Mrelax ⊆ degenerateEllipsoid (V j) (ε j)) :
    M ⊆ degenerateEllipsoidIntersection V ε := by
  intro h hh
  rw [mem_degenerateEllipsoidIntersection_iff]
  intro j
  exact hV j (hsub hh)

private lemma infDist_smul_submodule_le (c : ℝ) (x : H) (S : Submodule ℝ H) :
    Metric.infDist (c • x) (S : Set H) ≤ ‖c‖ * Metric.infDist x (S : Set H) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infDist_zero_of_mem S.zero_mem]
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    conv_rhs => rw [Metric.infDist_eq_iInf]
    have : Nonempty S := ⟨⟨0, S.zero_mem⟩⟩
    rw [← div_le_iff₀' hcnorm]
    refine le_ciInf fun v ↦ ?_
    rw [div_le_iff₀' hcnorm]
    calc
      Metric.infDist (c • x) (S : Set H)
          ≤ dist (c • x) (c • (v : H)) :=
            Metric.infDist_le_dist_of_mem (S.smul_mem c v.2)
      _ = ‖c‖ * dist x (v : H) := by
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]

private lemma infDist_smul_submodule (c : ℝ) (x : H) (S : Submodule ℝ H) :
    Metric.infDist (c • x) (S : Set H) = ‖c‖ * Metric.infDist x (S : Set H) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infDist_zero_of_mem S.zero_mem]
  · refine le_antisymm (infDist_smul_submodule_le c x S) ?_
    have hinv := infDist_smul_submodule_le c⁻¹ (c • x) S
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc
      ‖c‖ * Metric.infDist x (S : Set H)
          ≤ ‖c‖ * (‖c‖⁻¹ * Metric.infDist (c • x) (S : Set H)) :=
            mul_le_mul_of_nonneg_left hinv hcnorm.le
      _ = Metric.infDist (c • x) (S : Set H) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

/-- If a subspace `S` has strictly smaller rank than a finite-dimensional subspace `V`, then `V`
contains a vector not in `S`, so `eworstApproxError (degenerateEllipsoid V ε) S = ⊤` for `0 ≤ ε`. -/
theorem eworstApproxError_degenerateEllipsoid_eq_top_of_rank_lt
    (V S : Submodule ℝ H) [FiniteDimensional ℝ V] {ε : ℝ} (hε : 0 ≤ ε)
    (hdim : Module.rank ℝ S < Module.rank ℝ V) :
    eworstApproxError (degenerateEllipsoid V ε) S = ⊤ := by
  have hnotle : ¬ V ≤ S := fun hle ↦ (Submodule.rank_mono hle).not_gt hdim
  obtain ⟨v, hvV, hvS⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hSfin : FiniteDimensional ℝ S :=
    Module.finite_of_rank_eq_nat (n := Module.finrank ℝ S) (by
      have hVlt : Module.rank ℝ V < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ V
      exact (Cardinal.cast_toNat_of_lt_aleph0 (hdim.trans hVlt)).symm)
  have hSclosed : IsClosed (S : Set H) := Submodule.isClosed_of_finiteDimensional S
  have hdpos : 0 < Metric.infDist v (S : Set H) := by
    rw [lt_iff_le_and_ne]
    refine ⟨Metric.infDist_nonneg, fun h0 ↦ hvS ?_⟩
    have hmem : v ∈ closure (S : Set H) :=
      (Metric.mem_closure_iff_infDist_zero ⟨0, S.zero_mem⟩).mpr h0.symm
    rwa [hSclosed.closure_eq] at hmem
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_ne_top : c ≠ ⊤ := hc.ne
  let r : ℝ := c.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hc_eq : c = ENNReal.ofReal r := (ENNReal.ofReal_toReal hc_ne_top).symm
  rw [hc_eq]
  let t : ℝ := (r + 1) / Metric.infDist v (S : Set H)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdpos.le
  have htv_mem : t • v ∈ degenerateEllipsoid V ε :=
    coe_subset_degenerateEllipsoid V hε (V.smul_mem t hvV)
  have hdist : Metric.infDist (t • v) (S : Set H) = r + 1 := by
    rw [infDist_smul_submodule, Real.norm_of_nonneg ht0,
      div_mul_cancel₀ _ hdpos.ne']
  calc
    ENNReal.ofReal r ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (Metric.infDist (t • v) (S : Set H)) := by rw [hdist]
    _ ≤ eworstApproxError (degenerateEllipsoid V ε) S :=
      infDist_le_eworstApproxError htv_mem

/-- For `0 ≤ ε` and `(i : Cardinal) < Module.rank ℝ H`, the extended Kolmogorov `i`-width of the
closed ball `Metric.closedBall (0 : H) ε` is at least `ENNReal.ofReal ε`. -/
private lemma ofReal_le_ekolmogorovWidth_closedBall {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ}
    (hltH : (i : Cardinal) < Module.rank ℝ H) :
    ENNReal.ofReal ε ≤ ekolmogorovWidth (Metric.closedBall (0 : H) ε) i := by
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  · refine le_ekolmogorovWidth_iff.mpr fun S hS ↦ ?_
    have h1_le : (1 : ℝ) ≤ ‖S.mkQL‖ := by
      have hkid := ContinuousLinearMap.kolmogorovNumber_id (𝕜 := ℝ) (X := H) i
      have hkle : ((ContinuousLinearMap.id ℝ H).kolmogorovNumber i : ℝ) ≤
          ‖S.mkQL ∘L ContinuousLinearMap.id ℝ H‖ := by
        exact_mod_cast (ContinuousLinearMap.id ℝ H).kolmogorovNumber_le hS
      rw [hkid, ite_eq_left hltH] at hkle
      simpa using hkle
    by_contra hlt
    push Not at hlt
    have hne : eworstApproxError (Metric.closedBall (0 : H) ε) S ≠ ⊤ :=
      ne_top_of_lt hlt
    have hr_lt : (eworstApproxError (Metric.closedBall (0 : H) ε) S).toReal < ε := by
      have h := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal hεpos.le] at h
    let r : ℝ := ((eworstApproxError (Metric.closedBall (0 : H) ε) S).toReal + ε) / 2
    have hr_gt : (eworstApproxError (Metric.closedBall (0 : H) ε) S).toReal < r := by
      dsimp [r]; linarith
    have hr_lt_ε : r < ε := by dsimp [r]; linarith
    have hr_nonneg : 0 ≤ r := by
      have : 0 ≤ (eworstApproxError (Metric.closedBall (0 : H) ε) S).toReal :=
        ENNReal.toReal_nonneg
      dsimp [r]; linarith
    have hnot : ¬ ∀ y : H, ‖S.mkQL y‖ ≤ (r / ε) * ‖y‖ := by
      intro hbound
      have hop : ‖S.mkQL‖ ≤ r / ε :=
        ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr_nonneg hεpos.le) hbound
      have hdiv_lt : r / ε < 1 := (div_lt_one hεpos).mpr hr_lt_ε
      linarith
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    have hy_pos : 0 < ‖y‖ := by
      by_contra hy0
      have hy_eq : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
      have hsy_le : ‖S.mkQL y‖ ≤ 0 := by simpa [hy_eq] using S.mkQL.le_opNorm y
      have hpos : 0 < ‖S.mkQL y‖ :=
        lt_of_le_of_lt (mul_nonneg (div_nonneg hr_nonneg hεpos.le) (norm_nonneg y)) hy
      linarith
    set x : H := (ε / ‖y‖) • y
    have hx_mem : x ∈ Metric.closedBall (0 : H) ε := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hεpos.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
    have hx_dist : r < Metric.infDist x (S : Set H) := by
      rw [← S.norm_mkQL_apply x, map_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hεpos.le hy_pos.le)]
      calc
        r = (ε / ‖y‖) * ((r / ε) * ‖y‖) := by field_simp [hεpos.ne', hy_pos.ne']
        _ < (ε / ‖y‖) * ‖S.mkQL y‖ :=
          mul_lt_mul_of_pos_left hy (div_pos hεpos hy_pos)
    have hle_err := infDist_le_eworstApproxError (V := S) hx_mem
    have hle_toReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).mpr hle_err
    rw [ENNReal.toReal_ofReal Metric.infDist_nonneg] at hle_toReal
    linarith

/-- Exact extended Kolmogorov `i`-width of `degenerateEllipsoid V ε` for a finite-dimensional
subspace `V` and `0 ≤ ε`:
* if `i < Module.finrank ℝ V`, the width is `⊤`;
* if `Module.finrank ℝ V ≤ i` and `(i : Cardinal) < Module.rank ℝ H`, the width is
  `ENNReal.ofReal ε`;
* if `Module.rank ℝ H ≤ i`, the ambient space itself has rank at most `i` and the width is `0`. -/
theorem ekolmogorovWidth_degenerateEllipsoid (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) :
    ekolmogorovWidth (degenerateEllipsoid V ε) i =
      if i < Module.finrank ℝ V then ⊤
      else if (i : Cardinal) < Module.rank ℝ H then ENNReal.ofReal ε
      else 0 := by
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  split_ifs with hlt hltH
  · -- Case `i < dim V`: every subspace of rank `≤ i` has rank `< rank V`.
    rw [eq_top_iff, le_ekolmogorovWidth_iff]
    intro S hS
    have hSlt : Module.rank ℝ S < Module.rank ℝ V := by
      rw [← Module.finrank_eq_rank (R := ℝ) (M := V)]
      exact hS.trans_lt (by exact_mod_cast hlt)
    rw [eworstApproxError_degenerateEllipsoid_eq_top_of_rank_lt V S hε hSlt]
  · -- Case `dim V ≤ i < dim H`: upper bound `ε` from `V`, lower bound `ε` from the ball `B_ε`.
    push Not at hlt
    refine le_antisymm ?_ ?_
    · have hVrank : Module.rank ℝ V ≤ i := by
        rw [← Module.finrank_eq_rank (R := ℝ) (M := V)]
        exact_mod_cast hlt
      exact ekolmogorovWidth_le_ofReal_of_forall_infDist_le hVrank hε fun _ hh ↦ hh
    · -- `Metric.closedBall 0 ε ⊆ degenerateEllipsoid V ε` since `0 ∈ V`.
      have hball_sub : Metric.closedBall (0 : H) ε ⊆ degenerateEllipsoid V ε := by
        intro x hx
        rw [mem_degenerateEllipsoid_iff]
        calc
          Metric.infDist x (V : Set H) ≤ dist x 0 := Metric.infDist_le_dist_of_mem V.zero_mem
          _ ≤ ε := by simpa [Metric.mem_closedBall] using hx
      calc
        ENNReal.ofReal ε
            ≤ ekolmogorovWidth (Metric.closedBall (0 : H) ε) i :=
          ofReal_le_ekolmogorovWidth_closedBall hε hltH
        _ ≤ ekolmogorovWidth (degenerateEllipsoid V ε) i :=
          ekolmogorovWidth_mono_set hball_sub i
  · -- Case `dim H ≤ i`: `S = ⊤` has rank `≤ i` and error `0`.
    push Not at hltH
    have htop : Module.rank ℝ (⊤ : Submodule ℝ H) ≤ i := by
      rwa [rank_top]
    refine le_antisymm ?_ zero_le
    calc
      ekolmogorovWidth (degenerateEllipsoid V ε) i
          ≤ eworstApproxError (degenerateEllipsoid V ε) (⊤ : Submodule ℝ H) :=
        ekolmogorovWidth_le_eworstApproxError htop
      _ ≤ ENNReal.ofReal 0 := by
        rw [eworstApproxError_le_ofReal_iff le_rfl]
        intro h _
        simp [Metric.infDist_zero_of_mem]
      _ = 0 := ENNReal.ofReal_zero

/-- Upper bound `ekolmogorovWidth (degenerateEllipsoid V ε) i ≤ ENNReal.ofReal ε` whenever
`Module.finrank ℝ V ≤ i` (valid regardless of `dim H`). -/
theorem ekolmogorovWidth_degenerateEllipsoid_le (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ} (hi : Module.finrank ℝ V ≤ i) :
    ekolmogorovWidth (degenerateEllipsoid V ε) i ≤ ENNReal.ofReal ε := by
  rw [ekolmogorovWidth_degenerateEllipsoid V hε i, ite_eq_right (not_lt.mpr hi)]
  split_ifs
  · exact le_rfl
  · exact zero_le

end DegenerateEllipsoids

end Papers.arxiv_1609_08821
