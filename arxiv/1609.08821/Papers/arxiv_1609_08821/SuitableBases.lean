module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cédric Herzet, Patrick Héas, Angélique Drémeau, "Model Reduction from Partial Observations",
arXiv:1609.08821 (v3), https://arxiv.org/abs/1609.08821. Original paper copyright (c) 2017 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Suitable Representation Bases and Four-Way Orthogonal Decomposition

This module formalizes Section 4.2, Section 4.5 (line 850), Appendix A.1, and Appendix C of
Cédric Herzet, Patrick Héas, and Angélique Drémeau, *Model Reduction from Partial Observations*
(`arXiv:1609.08821v3`).

Given finite-dimensional subspaces $V$ (dimension $n$) and $W$ (dimension $m$) of an arbitrary
real Hilbert space $\mathcal{H}$, we establish:
1. **Lemma 2**: $Y = P_Y(X) \oplus (Y \cap X^\perp)$ for finite-dimensional $X$
   (`ortho_decomposition_eq_sup`), the general Hilbert-space closure form
   $Y = \overline{P_Y(X)} \oplus (Y \cap X^\perp)$
   (`ortho_decomposition_eq_topologicalClosure_sup`), and $\mathcal{H} = P_W(V) \oplus
   (W \cap V^\perp) \oplus P_{W^\perp}(V) \oplus (W^\perp \cap V^\perp)$ (Equation (64)).
2. **Cross-projection SVD (Section 4.2)**: singular values
   $1 \ge \lambda_0 \ge \dots \ge \lambda_{\min(m,n)-1} \ge 0$ (0-indexed) of $T_{V,W} = P_W|_V$,
   agreement with the Gram matrix $G_{ij} = \langle w_i, v_j \rangle$, SVD bases $\{v_j^*\}$,
   $\{w_j^*\}$ with $\langle w_i^*, v_j^* \rangle = \delta_{ij} \lambda_i$ (Equation (20)),
   and dimension identities $p = \dim(W \cap V)$, $q = \dim(P_W(V))$,
   $n - q = \dim(W^\perp \cap V)$.
3. **Subspace ONBs & expansion (Appendix A.1, Appendix C, Section 4.5)**:
   projection formulas (Equations (66) and (69)), explicit orthonormal bases and spans for
   $P_W(V)$, $W \cap V^\perp$, $P_{W^\perp}(V)$, $P_{V^\perp}(W)$, and
   $(V^\perp \cap W^\perp)^\perp$, and the four-way expansion (Equation (71)).

## Main declarations

* `Papers.arxiv_1609_08821.ortho_decomposition_eq_sup`,
  `Papers.arxiv_1609_08821.isOrtho_map_starProjection_inf_orthogonal`,
  `Papers.arxiv_1609_08821.ortho_decomposition_eq_topologicalClosure_sup`,
  `Papers.arxiv_1609_08821.isOrtho_topologicalClosure_map_starProjection_inf_orthogonal`: Lemma 2.
* `Papers.arxiv_1609_08821.four_way_orthogonal_decomposition`,
  `Papers.arxiv_1609_08821.orthogonal_prior_decomposition`,
  `Papers.arxiv_1609_08821.hasOrthogonalProjection_inf_orthogonal`,
  `Papers.arxiv_1609_08821.instHasOrthogonalProjectionInfOrthogonal`: four-way subspace
  decomposition.
* `Papers.arxiv_1609_08821.crossProjOp`, `Papers.arxiv_1609_08821.crossGramMatrix`,
  `Papers.arxiv_1609_08821.singularValues_crossGramMatrix_eq_crossProjOp`,
  `Papers.arxiv_1609_08821.crossSingularValue`, `Papers.arxiv_1609_08821.unitSVCount`,
  `Papers.arxiv_1609_08821.posSVCount`, `Papers.arxiv_1609_08821.unitSVCount_eq_finrank_inf`,
  `Papers.arxiv_1609_08821.posSVCount_eq_finrank_map_starProjection`,
  `Papers.arxiv_1609_08821.finrank_sub_posSVCount_eq_finrank_inf_orthogonal`: cross-projection SVD.
* `Papers.arxiv_1609_08821.suitableRightBasis`, `Papers.arxiv_1609_08821.suitableLeftBasis`,
  `Papers.arxiv_1609_08821.ellipsoidAxis`, `Papers.arxiv_1609_08821.dualEllipsoidAxis`: SVD bases
  and principal axes.
* `Papers.arxiv_1609_08821.mapProjBasisVec`,
  `Papers.arxiv_1609_08821.orthonormal_mapProjBasisVec`,
  `Papers.arxiv_1609_08821.span_mapProjBasisVec`,
  `Papers.arxiv_1609_08821.infOrthogonalLeftBasisVec`,
  `Papers.arxiv_1609_08821.orthonormal_infOrthogonalLeftBasisVec`,
  `Papers.arxiv_1609_08821.span_infOrthogonalLeftBasisVec`: ONBs of $P_W(V)$ and $W \cap V^\perp$.
* `Papers.arxiv_1609_08821.mapOrthogonalRightBasisVec`,
  `Papers.arxiv_1609_08821.orthonormal_mapOrthogonalRightBasisVec`,
  `Papers.arxiv_1609_08821.span_mapOrthogonalRightBasisVec`,
  `Papers.arxiv_1609_08821.mapOrthogonalLeftBasisVec`,
  `Papers.arxiv_1609_08821.orthonormal_mapOrthogonalLeftBasisVec`,
  `Papers.arxiv_1609_08821.span_mapOrthogonalLeftBasisVec`: ONBs of $P_{W^\perp}(V)$ and
  $P_{V^\perp}(W)$.
* `Papers.arxiv_1609_08821.orthogonalInfOrthogonalBasisVec`,
  `Papers.arxiv_1609_08821.orthonormal_orthogonalInfOrthogonalBasisVec`,
  `Papers.arxiv_1609_08821.span_orthogonalInfOrthogonalBasisVec`: ONB of
  $(V^\perp \cap W^\perp)^\perp$.
* `Papers.arxiv_1609_08821.starProjection_map_orthogonal_eq_sum`,
  `Papers.arxiv_1609_08821.four_way_vector_decomposition`,
  `Papers.arxiv_1609_08821.norm_sq_four_way_combination`: four-way vector expansion and Pythagoras
  identity.

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Section 4.2 (Equations (20)–(21)): `crossProjOp`, `crossGramMatrix`, `crossSingularValue`,
  `unitSVCount`, `posSVCount`, `suitableRightBasis`, `suitableLeftBasis`, `ellipsoidAxis`.
* Section 4.5 (line 850): `orthogonalInfOrthogonalBasisVec`,
  `orthonormal_orthogonalInfOrthogonalBasisVec`, `span_orthogonalInfOrthogonalBasisVec`.
* Appendix A.1 (Lemma 2, Equations (63)–(64), (66), (69), Remark A, Remark B) and Appendix C:
  `ortho_decomposition_eq_sup`, `ortho_decomposition_eq_topologicalClosure_sup`,
  `four_way_orthogonal_decomposition`, `orthogonal_prior_decomposition`,
  `starProjection_orthogonal_suitableRightBasis`, `starProjection_orthogonal_suitableLeftBasis`,
  `mapProjBasisVec`, `infOrthogonalLeftBasisVec`, `mapOrthogonalRightBasisVec`,
  `dualEllipsoidAxis`, `mapOrthogonalLeftBasisVec`, `starProjection_map_orthogonal_eq_sum`.
* Appendix A.2 (Equation (71)): `four_way_vector_decomposition`, `norm_sq_four_way_combination`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_1609_08821

/-! ### Orthogonal Subspace Decomposition -/

section OrthoDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For any subspaces `X` and `Y` of `H` where `Y` admits an orthogonal projection, the projected
subspace `X.map Y.starProjection.toLinearMap` and `Y ⊓ Xᗮ` are orthogonal. -/
theorem isOrtho_map_starProjection_inf_orthogonal (X Y : Submodule ℝ H)
    [Y.HasOrthogonalProjection] :
    (X.map Y.starProjection.toLinearMap) ⟂ (Y ⊓ Xᗮ) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, hx, rfl⟩ y ⟨hyY, hyX⟩
  calc
    ⟪Y.starProjection x, y⟫_ℝ = ⟪x, Y.starProjection y⟫_ℝ :=
      Submodule.inner_starProjection_left_eq_right Y x y
    _ = ⟪x, y⟫_ℝ := by rw [Submodule.starProjection_eq_self_iff.mpr hyY]
    _ = 0 := Submodule.inner_right_of_mem_orthogonal hx hyX

/-- For any subspaces `X` and `Y` of `H` where `Y` admits an orthogonal projection, the topological
closure of `X.map Y.starProjection.toLinearMap` is orthogonal to `Y ⊓ Xᗮ`. -/
theorem isOrtho_topologicalClosure_map_starProjection_inf_orthogonal (X Y : Submodule ℝ H)
    [Y.HasOrthogonalProjection] :
    (X.map Y.starProjection.toLinearMap).topologicalClosure ⟂ (Y ⊓ Xᗮ) :=
  Submodule.isOrtho_iff_le.mpr <|
    Submodule.topologicalClosure_minimal _
      (Submodule.isOrtho_iff_le.mp (isOrtho_map_starProjection_inf_orthogonal X Y))
      (Submodule.isClosed_orthogonal (Y ⊓ Xᗮ))

private theorem eq_sup_inf_orthogonal_of_le (X Y P : Submodule ℝ H)
    [Y.HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (hPY : P ≤ Y) (hXP : X.map Y.starProjection.toLinearMap ≤ P) :
    Y = P ⊔ (Y ⊓ Xᗮ) := by
  refine le_antisymm ?_ (sup_le hPY inf_le_left)
  intro y hy
  have hsplit : y = P.starProjection y + Pᗮ.starProjection y := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  rw [hsplit]
  have hPy : Pᗮ.starProjection y ∈ Y := by
    rw [P.starProjection_orthogonal_val]
    exact Y.sub_mem hy (hPY (P.starProjection_apply_mem y))
  refine Submodule.add_mem_sup (P.starProjection_apply_mem y) ⟨hPy, ?_⟩
  change Pᗮ.starProjection y ∈ Xᗮ
  rw [Submodule.mem_orthogonal]
  intro x hx
  calc
    ⟪x, Pᗮ.starProjection y⟫_ℝ = ⟪x, Y.starProjection (Pᗮ.starProjection y)⟫_ℝ := by
      rw [Submodule.starProjection_eq_self_iff.mpr hPy]
    _ = ⟪Y.starProjection x, Pᗮ.starProjection y⟫_ℝ :=
      (Submodule.inner_starProjection_left_eq_right Y x _).symm
    _ = 0 := Submodule.inner_right_of_mem_orthogonal (hXP ⟨x, hx, rfl⟩)
        (Pᗮ.starProjection_apply_mem y)

private theorem ortho_decomposition_eq_sup_of_hasOrthogonalProjection (X Y : Submodule ℝ H)
    [Y.HasOrthogonalProjection] [(X.map Y.starProjection.toLinearMap).HasOrthogonalProjection] :
    Y = (X.map Y.starProjection.toLinearMap) ⊔ (Y ⊓ Xᗮ) :=
  eq_sup_inf_orthogonal_of_le X Y (X.map Y.starProjection.toLinearMap)
    (by rintro _ ⟨x, -, rfl⟩; exact Y.starProjection_apply_mem x) le_rfl

/-- For any finite-dimensional subspace `X` and any subspace `Y` admitting an orthogonal
projection, `Y` decomposes as the supremum of `X.map Y.starProjection.toLinearMap` and `Y ⊓ Xᗮ`. -/
theorem ortho_decomposition_eq_sup (X Y : Submodule ℝ H)
    [FiniteDimensional ℝ X] [Y.HasOrthogonalProjection] :
    Y = (X.map Y.starProjection.toLinearMap) ⊔ (Y ⊓ Xᗮ) := by
  have : FiniteDimensional ℝ ↥(X.map Y.starProjection.toLinearMap) := Module.Finite.map X _
  have : (X.map Y.starProjection.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  exact ortho_decomposition_eq_sup_of_hasOrthogonalProjection X Y

/-- In a complete real inner product space, any subspace `Y` admitting an orthogonal projection
decomposes as the supremum of `(X.map Y.starProjection.toLinearMap).topologicalClosure` and
`Y ⊓ Xᗮ` for any subspace `X`. -/
theorem ortho_decomposition_eq_topologicalClosure_sup [CompleteSpace H] (X Y : Submodule ℝ H)
    [Y.HasOrthogonalProjection] :
    Y = (X.map Y.starProjection.toLinearMap).topologicalClosure ⊔ (Y ⊓ Xᗮ) := by
  set P := (X.map Y.starProjection.toLinearMap).topologicalClosure
  have hY_closed : IsClosed (Y : Set H) := by
    convert isClosed_eq Y.starProjection.continuous continuous_id using 1
    ext y; exact Submodule.starProjection_eq_self_iff.symm
  have hPY : P ≤ Y := Submodule.topologicalClosure_minimal _
    (by rintro _ ⟨x, -, rfl⟩; exact Y.starProjection_apply_mem x) hY_closed
  have : CompleteSpace ↥P :=
    (X.map Y.starProjection.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
  have : P.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace P
  exact eq_sup_inf_orthogonal_of_le X Y P hPY (Submodule.le_topologicalClosure _)

/-- For finite-dimensional subspaces `V` and `W` of a complete real inner product space `H`,
$$W = P_W(V) \oplus (W \cap V^\perp), \qquad
  W^\perp = P_{W^\perp}(V) \oplus (W^\perp \cap V^\perp),$$
and `H` is the orthogonal direct sum of these four subspaces. -/
theorem four_way_orthogonal_decomposition [CompleteSpace H] (V W : Submodule ℝ H)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    W = (V.map W.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ) ∧
      Wᗮ = (V.map Wᗮ.starProjection.toLinearMap) ⊔ (Wᗮ ⊓ Vᗮ) ∧
      (V.map W.starProjection.toLinearMap) ⟂ (W ⊓ Vᗮ) ∧
      (V.map Wᗮ.starProjection.toLinearMap) ⟂ (Wᗮ ⊓ Vᗮ) ∧
      ⊤ = ((V.map W.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ)) ⊔
          ((V.map Wᗮ.starProjection.toLinearMap) ⊔ (Wᗮ ⊓ Vᗮ)) := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : Wᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Wᗮ
  have hW := ortho_decomposition_eq_sup V W
  have hWp := ortho_decomposition_eq_sup V Wᗮ
  refine ⟨hW, hWp, isOrtho_map_starProjection_inf_orthogonal V W,
    isOrtho_map_starProjection_inf_orthogonal V Wᗮ, ?_⟩
  rw [← hW, ← hWp]
  exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)).symm

/-- Decomposition of `Vᗮ` into orthogonal summands
$V^\perp = P_{V^\perp}(W) \oplus (W^\perp \cap V^\perp)$ for finite-dimensional subspaces `V` and
`W` of a complete real inner product space. -/
theorem orthogonal_prior_decomposition [CompleteSpace H] (V W : Submodule ℝ H)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    Vᗮ = (W.map Vᗮ.starProjection.toLinearMap) ⊔ (Wᗮ ⊓ Vᗮ) ∧
      (W.map Vᗮ.starProjection.toLinearMap) ⟂ (Wᗮ ⊓ Vᗮ) := by
  have : Vᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vᗮ
  simpa [inf_comm] using
    ⟨ortho_decomposition_eq_sup W Vᗮ, isOrtho_map_starProjection_inf_orthogonal W Vᗮ⟩

/-- `Wᗮ ⊓ Vᗮ` is closed (and hence complete and admits an orthogonal projection) in a complete
real inner product space. -/
theorem hasOrthogonalProjection_inf_orthogonal [CompleteSpace H] (V W : Submodule ℝ H) :
    (Wᗮ ⊓ Vᗮ).HasOrthogonalProjection := by
  have hclosed : IsClosed ((Wᗮ ⊓ Vᗮ : Submodule ℝ H) : Set H) :=
    (Submodule.isClosed_orthogonal W).inter (Submodule.isClosed_orthogonal V)
  have : CompleteSpace ↥(Wᗮ ⊓ Vᗮ) := hclosed.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (Wᗮ ⊓ Vᗮ)

/-- Orthogonal projection instance on `Wᗮ ⊓ Vᗮ` in a complete real inner product space. -/
scoped instance instHasOrthogonalProjectionInfOrthogonal [CompleteSpace H] (V W : Submodule ℝ H) :
    (Wᗮ ⊓ Vᗮ).HasOrthogonalProjection :=
  hasOrthogonalProjection_inf_orthogonal V W

private theorem inner_normalized_sub_eq_ite {u₁ v₁ u₂ v₂ : H} {l₁ l₂ : ℝ} {p : Prop}
    [Decidable p] (hu : ⟪u₁, u₂⟫_ℝ = if p then 1 else 0) (hv : ⟪v₁, v₂⟫_ℝ = if p then 1 else 0)
    (huv : ⟪u₁, v₂⟫_ℝ = if p then l₂ else 0) (hvu : ⟪v₁, u₂⟫_ℝ = if p then l₁ else 0)
    (hl : p → l₁ = l₂) (hpos : p → 0 < 1 - l₁ ^ 2) :
    ⟪(Real.sqrt (1 - l₁ ^ 2))⁻¹ • (u₁ - l₁ • v₁),
      (Real.sqrt (1 - l₂ ^ 2))⁻¹ • (u₂ - l₂ • v₂)⟫_ℝ = if p then 1 else 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hu, hv, huv, hvu]
  by_cases hp : p
  · rw [← hl hp]; simp only [hp, ↓reduceIte]
    have hp0 := hpos hp
    have hsq : Real.sqrt (1 - l₁ ^ 2) ^ 2 = 1 - l₁ ^ 2 := Real.sq_sqrt hp0.le
    calc
      (Real.sqrt (1 - l₁ ^ 2))⁻¹ * ((Real.sqrt (1 - l₁ ^ 2))⁻¹ *
          (1 - l₁ * l₁ - (l₁ * l₁ - l₁ * (l₁ * 1))))
          = (1 - l₁ ^ 2) / Real.sqrt (1 - l₁ ^ 2) ^ 2 := by ring
      _ = (1 - l₁ ^ 2) / (1 - l₁ ^ 2) := by rw [hsq]
      _ = 1 := div_self hp0.ne'
  · simp [hp]

private theorem norm_sq_sum_smul_of_inner_ite {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (e : ι → H) (he : ∀ i ∈ s, ∀ j ∈ s, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, he i hi i hi, ite_eq_left rfl]; ring
  · intro j hj hne
    rw [real_inner_smul_left, real_inner_smul_right, he i hi j hj, ite_eq_right hne.symm]; ring
  · intro hnot; exact absurd hi hnot

end OrthoDecomposition

/-! ### Cross-Projection Operator, Singular Values, and Suitable Bases -/

section CrossGramMatrixDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H)

/-- The Gram matrix $G \in \mathbb{R}^{m \times n}$ with entries
$g_{ij} = \langle w_i, v_j \rangle$ for orthonormal bases `w` of `W` and `v` of `V`. -/
@[expose]
def crossGramMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : OrthonormalBasis ι ℝ W) (v : OrthonormalBasis κ ℝ V) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ⟪(w i : H), (v j : H)⟫_ℝ

theorem crossGramMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : OrthonormalBasis ι ℝ W) (v : OrthonormalBasis κ ℝ V) :
    crossGramMatrix V W w v = Matrix.of fun i j ↦ ⟪(w i : H), (v j : H)⟫_ℝ := rfl

@[simp, grind =]
theorem crossGramMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : OrthonormalBasis ι ℝ W) (v : OrthonormalBasis κ ℝ V) (i : ι) (j : κ) :
    crossGramMatrix V W w v i j = ⟪(w i : H), (v j : H)⟫_ℝ := rfl

end CrossGramMatrixDef

section CrossProjOpBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ W]

/-- The cross-projection operator $T_{V,W} = P_W|_V : V \to W$, whose matrix in arbitrary
orthonormal bases of $V$ and $W$ is the Gram matrix $G_{ij} = \langle w_i, v_j \rangle$. -/
@[expose]
def crossProjOp : ↥V →ₗ[ℝ] ↥W :=
  W.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype

/-- Definitional formula for `Papers.arxiv_1609_08821.crossProjOp`. -/
theorem crossProjOp_def :
    crossProjOp V W = W.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype := rfl

@[simp, grind =]
theorem coe_crossProjOp_apply (v : V) :
    ((crossProjOp V W v : W) : H) = W.starProjection (v : H) := by
  simp [crossProjOp_def]

/-- `crossProjOp V W` is a contraction: `‖crossProjOp V W v‖ ≤ ‖v‖`. -/
theorem norm_crossProjOp_le (v : V) : ‖crossProjOp V W v‖ ≤ ‖v‖ := by
  change ‖((crossProjOp V W v : W) : H)‖ ≤ ‖(v : H)‖
  rw [coe_crossProjOp_apply]
  exact W.norm_starProjection_apply_le (v : H)

/-- The matrix of `crossProjOp V W` in orthonormal bases `v` of `V` and `w` of `W` is precisely
`crossGramMatrix V W w v`. -/
theorem toMatrix_crossProjOp_eq_crossGramMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : OrthonormalBasis ι ℝ W) (v : OrthonormalBasis κ ℝ V) :
    LinearMap.toMatrix v.toBasis w.toBasis (crossProjOp V W) = crossGramMatrix V W w v := by
  ext i j
  rw [LinearMap.toMatrix_apply, w.coe_toBasis_repr_apply, w.repr_apply_apply,
    crossGramMatrix_apply]
  change ⟪(w i : H), ((crossProjOp V W (v j) : W) : H)⟫_ℝ = ⟪(w i : H), (v j : H)⟫_ℝ
  rw [coe_crossProjOp_apply, ← Submodule.inner_starProjection_left_eq_right W,
    Submodule.starProjection_eq_self_iff.mpr (w i).2]

/-- The number $q = \dim(P_W(V))$ of strictly positive singular values. -/
@[expose]
def posSVCount : ℕ :=
  Module.finrank ℝ (LinearMap.range (crossProjOp V W))

theorem posSVCount_def :
    posSVCount V W = Module.finrank ℝ (LinearMap.range (crossProjOp V W)) := rfl

/-- The count `posSVCount V W` does not exceed `Module.finrank ℝ W`. -/
theorem posSVCount_le_finrank_right : posSVCount V W ≤ Module.finrank ℝ W :=
  Submodule.finrank_le (LinearMap.range (crossProjOp V W))

/-- Dimension identity for `posSVCount`: $q = \dim(P_W(V))$. -/
theorem posSVCount_eq_finrank_map_starProjection :
    posSVCount V W =
      Module.finrank ℝ ↥(V.map W.starProjection.toLinearMap) := by
  rw [posSVCount_def]
  have hmap : (LinearMap.range (crossProjOp V W)).map W.subtype =
      V.map W.starProjection.toLinearMap := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v.1, v.2, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨crossProjOp V W ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, coe_crossProjOp_apply V W ⟨v, hv⟩⟩
  rw [← hmap, Submodule.finrank_map_subtype_eq]

end CrossProjOpBasic

section SuitableBases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The adjoint of `crossProjOp V W` is `crossProjOp W V`. -/
@[simp]
theorem adjoint_crossProjOp : LinearMap.adjoint (crossProjOp V W) = crossProjOp W V := by
  refine ((LinearMap.eq_adjoint_iff (crossProjOp W V) (crossProjOp V W)).2 (fun w v ↦ by
    change ⟪((crossProjOp W V w : V) : H), (v : H)⟫_ℝ =
      ⟪(w : H), ((crossProjOp V W v : W) : H)⟫_ℝ
    rw [coe_crossProjOp_apply, coe_crossProjOp_apply]
    calc
      ⟪V.starProjection (w : H), (v : H)⟫_ℝ = ⟪(w : H), V.starProjection (v : H)⟫_ℝ :=
        Submodule.inner_starProjection_left_eq_right V (w : H) (v : H)
      _ = ⟪(w : H), (v : H)⟫_ℝ := by rw [Submodule.starProjection_eq_self_iff.mpr v.2]
      _ = ⟪W.starProjection (w : H), (v : H)⟫_ℝ := by
        rw [Submodule.starProjection_eq_self_iff.mpr w.2]
      _ = ⟪(w : H), W.starProjection (v : H)⟫_ℝ :=
        Submodule.inner_starProjection_left_eq_right W (w : H) (v : H))).symm

/-- The singular values of `crossGramMatrix V W w v` (as a Euclidean linear map) coincide with the
singular values of the basis-independent operator `crossProjOp V W`. -/
theorem singularValues_crossGramMatrix_eq_crossProjOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : OrthonormalBasis ι ℝ W) (v : OrthonormalBasis κ ℝ V) :
    (Matrix.toEuclideanLin (crossGramMatrix V W w v)).singularValues =
      (crossProjOp V W).singularValues := by
  classical
  have hcomp :
      Matrix.toEuclideanLin (crossGramMatrix V W w v) =
        (w.repr.toLinearIsometry.toLinearMap) ∘ₗ crossProjOp V W ∘ₗ
          (v.repr.symm.toLinearIsometry.toLinearMap) := by
    apply LinearMap.ext_on (EuclideanSpace.basisFun κ ℝ).toBasis.span_eq
    intro x hx
    rcases Set.mem_range.mp hx with ⟨j, rfl⟩
    apply (EuclideanSpace.basisFun ι ℝ).repr.injective
    ext i
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      EuclideanSpace.basisFun_repr]
    have hvj : v.repr.symm ((EuclideanSpace.basisFun κ ℝ).toBasis j) = v j := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hvj]
    have hmul :
        ((Matrix.toEuclideanLin (crossGramMatrix V W w v))
            ((EuclideanSpace.basisFun κ ℝ).toBasis j)).ofLp i =
          crossGramMatrix V W w v i j := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.toLin_self (EuclideanSpace.basisFun κ ℝ).toBasis
          (EuclideanSpace.basisFun ι ℝ).toBasis]
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hmul, crossGramMatrix_apply, w.repr_apply_apply]
    change ⟪(w i : H), (v j : H)⟫_ℝ = ⟪(w i : H), ((crossProjOp V W (v j) : W) : H)⟫_ℝ
    rw [coe_crossProjOp_apply, ← Submodule.inner_starProjection_left_eq_right W,
      Submodule.starProjection_eq_self_iff.mpr (w i).2]
  rw [hcomp]
  have h1 := LinearMap.singularValues_linearIsometry_comp w.repr.toLinearIsometry
    (crossProjOp V W ∘ₗ v.repr.symm.toLinearIsometry.toLinearMap)
  have h2 := LinearMap.singularValues_comp_linearIsometryEquiv (crossProjOp V W) v.repr.symm
  have hcoe : v.repr.symm.toLinearIsometry.toLinearMap =
      (v.repr.symm : EuclideanSpace ℝ κ →ₗ[ℝ] ↥V) := rfl
  rw [h1, hcoe, h2]

/-- The $j$-th singular value $\lambda_j$ of the cross-projection $P_W|_V$ (0-indexed), sorted in
nonincreasing order and zero for $j \ge \min(\dim V, \dim W)$. -/
@[expose]
def crossSingularValue (j : ℕ) : ℝ :=
  (crossProjOp V W).singularValues j

theorem crossSingularValue_def (j : ℕ) :
    crossSingularValue V W j = (crossProjOp V W).singularValues j := rfl

/-- Every singular value of the cross-projection is nonnegative. -/
theorem crossSingularValue_nonneg (j : ℕ) : 0 ≤ crossSingularValue V W j :=
  LinearMap.singularValues_nonneg _ j

/-- Every singular value of the cross-projection is at most `1`. -/
theorem crossSingularValue_le_one (j : ℕ) : crossSingularValue V W j ≤ 1 :=
  LinearMap.singularValues_le_of_norm_apply_le zero_le_one
    (fun v ↦ by simpa using norm_crossProjOp_le V W v) j

/-- The singular values `crossSingularValue V W` are sorted in nonincreasing order. -/
theorem crossSingularValue_antitone : Antitone (crossSingularValue V W) :=
  LinearMap.singularValues_antitone _

/-- Symmetry of the cross-projection singular values under swapping `V` and `W`. -/
theorem crossSingularValue_comm (j : ℕ) :
    crossSingularValue V W j = crossSingularValue W V j := by
  rw [crossSingularValue_def, crossSingularValue_def, ← adjoint_crossProjOp V W,
    LinearMap.singularValues_adjoint]

/-- Singular values vanish at indices `j ≥ Module.finrank ℝ V`. -/
theorem crossSingularValue_eq_zero_of_finrank_le_left {j : ℕ} (hj : Module.finrank ℝ V ≤ j) :
    crossSingularValue V W j = 0 :=
  LinearMap.singularValues_of_finrank_le _ hj

/-- Singular values vanish at indices `j ≥ Module.finrank ℝ W`. -/
theorem crossSingularValue_eq_zero_of_finrank_le_right {j : ℕ} (hj : Module.finrank ℝ W ≤ j) :
    crossSingularValue V W j = 0 :=
  LinearMap.singularValues_of_finrank_le_right _ hj

/-- Singular values vanish at indices `j ≥ min (Module.finrank ℝ W) (Module.finrank ℝ V)`. -/
theorem crossSingularValue_eq_zero_of_min_le {j : ℕ}
    (hj : min (Module.finrank ℝ W) (Module.finrank ℝ V) ≤ j) :
    crossSingularValue V W j = 0 := by
  rcases min_cases (Module.finrank ℝ W) (Module.finrank ℝ V) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hj
    exact crossSingularValue_eq_zero_of_finrank_le_right V W hj
  · rw [hmin] at hj
    exact crossSingularValue_eq_zero_of_finrank_le_left V W hj

/-- The number $p = |\{j : \lambda_j = 1\}|$ of singular values equal to `1`. -/
@[expose]
def unitSVCount : ℕ :=
  {j : ℕ | crossSingularValue V W j = 1}.ncard

theorem unitSVCount_def : unitSVCount V W = {j : ℕ | crossSingularValue V W j = 1}.ncard := rfl

/-- Vanishing characterization of singular values via `posSVCount`:
`crossSingularValue V W j = 0 ↔ posSVCount V W ≤ j`. -/
theorem crossSingularValue_eq_zero_iff {j : ℕ} :
    crossSingularValue V W j = 0 ↔ posSVCount V W ≤ j :=
  LinearMap.singularValues_eq_zero_iff_le_finrank_range (crossProjOp V W)

/-- Strict positivity characterization of singular values via `posSVCount`:
`0 < crossSingularValue V W j ↔ j < posSVCount V W`. -/
theorem crossSingularValue_pos_iff {j : ℕ} :
    0 < crossSingularValue V W j ↔ j < posSVCount V W := by
  rw [← not_le (a := posSVCount V W), ← crossSingularValue_eq_zero_iff V W]
  exact (crossSingularValue_nonneg V W j).lt_iff_ne'

/-- `posSVCount V W` equals the cardinality of `{j : ℕ | 0 < crossSingularValue V W j}`. -/
theorem posSVCount_eq_ncard_pos :
    posSVCount V W = {j : ℕ | 0 < crossSingularValue V W j}.ncard := by
  have hset : {j : ℕ | 0 < crossSingularValue V W j} = (Finset.range (posSVCount V W) : Set ℕ) := by
    ext j; simp [crossSingularValue_pos_iff]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- The count `posSVCount V W` does not exceed `Module.finrank ℝ V`. -/
theorem posSVCount_le_finrank_left : posSVCount V W ≤ Module.finrank ℝ V :=
  LinearMap.finrank_range_le (crossProjOp V W)

/-- The count `posSVCount V W` does not exceed `min (Module.finrank ℝ W) (Module.finrank ℝ V)`. -/
theorem posSVCount_le_min :
    posSVCount V W ≤ min (Module.finrank ℝ W) (Module.finrank ℝ V) :=
  le_min (posSVCount_le_finrank_right V W) (posSVCount_le_finrank_left V W)

/-- Characterization of unit singular values via `unitSVCount`:
`crossSingularValue V W j = 1 ↔ j < unitSVCount V W`. -/
theorem crossSingularValue_eq_one_iff {j : ℕ} :
    crossSingularValue V W j = 1 ↔ j < unitSVCount V W := by
  have hfin : {i : ℕ | crossSingularValue V W i = 1}.Finite :=
    (Set.finite_Iio (Module.finrank ℝ V)).subset fun i hi ↦ by
      by_contra hge
      have h0 := crossSingularValue_eq_zero_of_finrank_le_left V W (Nat.le_of_not_lt hge)
      have h1 : crossSingularValue V W i = 1 := hi
      linarith
  have hset : {i : ℕ | crossSingularValue V W i = 1} =
      (Finset.range (unitSVCount V W) : Set ℕ) := by
    by_cases hemp : {i : ℕ | crossSingularValue V W i = 1} = ∅
    · rw [unitSVCount_def, hemp, Set.ncard_empty, Finset.range_zero, Finset.coe_empty]
    · obtain ⟨m, hm_mem, hm_max⟩ := hfin.exists_maximal (Set.nonempty_iff_ne_empty.mpr hemp)
      have hrng : {i : ℕ | crossSingularValue V W i = 1} = (Finset.range (m + 1) : Set ℕ) := by
        ext k; simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
        refine ⟨fun hk ↦ by_contra fun hge ↦ ?_, fun hk ↦ le_antisymm
          (crossSingularValue_le_one V W k)
          (hm_mem ▸ crossSingularValue_antitone V W (Nat.lt_succ_iff.mp hk))⟩
        have hlt : m < k := Nat.lt_of_succ_le (Nat.le_of_not_lt hge)
        exact hlt.not_ge (hm_max hk hlt.le)
      rw [unitSVCount_def, hrng, Set.ncard_coe_finset, Finset.card_range]
  simpa using Set.ext_iff.mp hset j

/-- Every unit singular value is strictly positive, so `unitSVCount V W ≤ posSVCount V W`. -/
theorem unitSVCount_le_posSVCount : unitSVCount V W ≤ posSVCount V W := by
  by_contra hlt; push Not at hlt
  linarith [(crossSingularValue_eq_one_iff V W).mpr hlt,
    (crossSingularValue_eq_zero_iff V W).mpr le_rfl]

/-- Characterization of singular values strictly less than `1` via `unitSVCount`. -/
theorem crossSingularValue_lt_one_iff {j : ℕ} :
    crossSingularValue V W j < 1 ↔ unitSVCount V W ≤ j := by
  rw [← not_lt, ← crossSingularValue_eq_one_iff V W]
  exact (crossSingularValue_le_one V W j).lt_iff_ne

/-- Dimension identity for `unitSVCount`: $p = \dim(W \cap V)$. -/
theorem unitSVCount_eq_finrank_inf :
    unitSVCount V W = Module.finrank ℝ ↥(W ⊓ V) := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hset_eq : {j : ℕ | crossSingularValue V W j = 1} =
      {j : ℕ | (crossProjOp V W).singularValues j = 1} := rfl
  rw [unitSVCount_def, hset_eq,
    LinearMap.ncard_ofPred_singularValues_eq (crossProjOp V W) one_pos,
    RCLike.ofReal_real_eq_id, id_eq, one_pow]
  have heig : Module.End.eigenspace
      (LinearMap.adjoint (crossProjOp V W) ∘ₗ crossProjOp V W) (1 : ℝ) =
      (W ⊓ V).comap V.subtype := by
    ext v
    rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_inf, and_iff_left v.2]
    refine ⟨fun hv ↦ ?_, fun hvW ↦ Subtype.ext ?_⟩
    · have hnorm : ‖crossProjOp V W v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
          hv, real_inner_self_eq_norm_sq]
      have hnormH : ‖W.starProjection (v : H)‖ ^ 2 = ‖(v : H)‖ ^ 2 := by
        rw [← coe_crossProjOp_apply]; exact hnorm
      have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection (v : H) W
      have h0 : Wᗮ.starProjection (v : H) = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (Wᗮ.starProjection (v : H))])
      rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h0
      exact Submodule.starProjection_eq_self_iff.mp h0.symm
    · change ((LinearMap.adjoint (crossProjOp V W) (crossProjOp V W v) : V) : H) = (v : H)
      rw [adjoint_crossProjOp, coe_crossProjOp_apply, coe_crossProjOp_apply,
        Submodule.starProjection_eq_self_iff.mpr hvW, Submodule.starProjection_eq_self_iff.mpr v.2]
  have hmap : ((W ⊓ V).comap V.subtype).map V.subtype = W ⊓ V := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
    exact inf_eq_left.mpr inf_le_right
  rw [heig, ← Submodule.finrank_map_subtype_eq V, hmap]

/-- Dimension identity for the nullity count: $\dim(V) - q = \dim(W^\perp \cap V)$. -/
theorem finrank_sub_posSVCount_eq_finrank_inf_orthogonal :
    Module.finrank ℝ V - posSVCount V W = Module.finrank ℝ ↥(Wᗮ ⊓ V) := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hrank := (crossProjOp V W).finrank_range_add_finrank_ker
  have hker : LinearMap.ker (crossProjOp V W) = (Wᗮ ⊓ V).comap V.subtype := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      and_iff_left v.2, ← Submodule.starProjection_apply_eq_zero_iff W, ← Subtype.coe_inj,
      Submodule.coe_zero, coe_crossProjOp_apply]
  have hmap : ((Wᗮ ⊓ V).comap V.subtype).map V.subtype = Wᗮ ⊓ V := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
    exact inf_eq_left.mpr inf_le_right
  have hker_dim : Module.finrank ℝ (LinearMap.ker (crossProjOp V W)) =
      Module.finrank ℝ ↥(Wᗮ ⊓ V) := by
    rw [hker, ← Submodule.finrank_map_subtype_eq V, hmap]
  rw [posSVCount_def]; omega

/-- The right singular orthonormal basis $\{v_j^*\}_{j=0}^{n-1}$ of `V` for `crossProjOp V W`. -/
@[expose]
def suitableRightBasis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ ↥V :=
  (crossProjOp V W).rightSingularBasis

theorem suitableRightBasis_def :
    suitableRightBasis V W = (crossProjOp V W).rightSingularBasis := rfl

/-- The left singular orthonormal basis $\{w_j^*\}_{j=0}^{m-1}$ of `W`, extending the normalized
left singular vectors of `crossProjOp V W`. -/
@[expose]
def suitableLeftBasis : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ ↥W :=
  (crossProjOp V W).exists_orthonormalBasis_apply_eq_leftSingularVector.choose

theorem suitableLeftBasis_def :
    suitableLeftBasis V W =
      (crossProjOp V W).exists_orthonormalBasis_apply_eq_leftSingularVector.choose := rfl

private theorem orthonormal_coe_suitableRightBasis :
    Orthonormal ℝ (fun j ↦ ((suitableRightBasis V W j : V) : H)) :=
  V.subtypeₗᵢ.orthonormal_comp_iff.mpr (suitableRightBasis V W).orthonormal

private theorem orthonormal_coe_suitableLeftBasis :
    Orthonormal ℝ (fun i ↦ ((suitableLeftBasis V W i : W) : H)) :=
  W.subtypeₗᵢ.orthonormal_comp_iff.mpr (suitableLeftBasis V W).orthonormal

/-- On indices with nonzero singular value, `suitableLeftBasis V W` agrees with the normalized left
singular vector of `crossProjOp V W`. -/
theorem suitableLeftBasis_eq_leftSingularVector
    (i : Fin (Module.finrank ℝ V)) (j : Fin (Module.finrank ℝ W))
    (hij : (i : ℕ) = j) (hi : crossSingularValue V W i ≠ 0) :
    suitableLeftBasis V W j = (crossProjOp V W).leftSingularVector i :=
  (crossProjOp V W).exists_orthonormalBasis_apply_eq_leftSingularVector.choose_spec i j hij hi

/-- Projection of `suitableRightBasis V W j` onto `W`:
$P_W v_j^* = \lambda_j w_j^*$ for $j < m$, and $P_W v_j^* = 0$ for $j \ge m$. -/
theorem starProjection_suitableRightBasis (j : Fin (Module.finrank ℝ V)) :
    W.starProjection ((suitableRightBasis V W j : V) : H) =
      if hj : (j : ℕ) < Module.finrank ℝ W then
        crossSingularValue V W j • ((suitableLeftBasis V W ⟨j, hj⟩ : W) : H)
      else 0 := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  rw [← coe_crossProjOp_apply V W (suitableRightBasis V W j)]
  have happly : crossProjOp V W (suitableRightBasis V W j) =
      crossSingularValue V W j • (crossProjOp V W).leftSingularVector j := by
    simpa [suitableRightBasis, crossSingularValue_def] using
      (crossProjOp V W).apply_rightSingularBasis j
  rw [happly, Submodule.coe_smul]
  split_ifs with hj
  · by_cases h0 : crossSingularValue V W j = 0
    · simp [h0]
    · rw [suitableLeftBasis_eq_leftSingularVector V W j ⟨j, hj⟩ rfl h0]
  · push Not at hj
    have h0 : crossSingularValue V W j = 0 :=
      crossSingularValue_eq_zero_of_finrank_le_right V W hj
    simp [h0]

/-- Projection of `suitableLeftBasis V W i` onto `V`:
$P_V w_i^* = \lambda_i v_i^*$ for $i < n$, and $P_V w_i^* = 0$ for $i \ge n$. -/
theorem starProjection_suitableLeftBasis (i : Fin (Module.finrank ℝ W)) :
    V.starProjection ((suitableLeftBasis V W i : W) : H) =
      if hi : (i : ℕ) < Module.finrank ℝ V then
        crossSingularValue V W i • ((suitableRightBasis V W ⟨i, hi⟩ : V) : H)
      else 0 := by
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  rw [← coe_crossProjOp_apply W V (suitableLeftBasis V W i), ← adjoint_crossProjOp V W]
  by_cases hi : (i : ℕ) < posSVCount V W
  · have hiV : (i : ℕ) < Module.finrank ℝ V := hi.trans_le (posSVCount_le_finrank_left V W)
    have hpos : crossSingularValue V W i ≠ 0 := ((crossSingularValue_pos_iff V W).mpr hi).ne'
    rw [dite_eq_left hiV, suitableLeftBasis_eq_leftSingularVector V W ⟨i, hiV⟩ i rfl hpos]
    simpa [suitableRightBasis, crossSingularValue_def] using
      congrArg Subtype.val ((crossProjOp V W).adjoint_leftSingularVector ⟨i, hiV⟩)
  · push Not at hi
    have h0 : crossSingularValue V W i = 0 := (crossSingularValue_eq_zero_iff V W).mpr hi
    have hzero : LinearMap.adjoint (crossProjOp V W) (suitableLeftBasis V W i) = 0 := by
      refine (suitableRightBasis V W).repr.injective (by
        ext k
        rw [map_zero, PiLp.zero_apply, OrthonormalBasis.repr_apply_apply,
          LinearMap.adjoint_inner_right]
        change ⟪crossProjOp V W (suitableRightBasis V W k), suitableLeftBasis V W i⟫_ℝ = 0
        by_cases hk : (k : ℕ) < posSVCount V W
        · have hkW : (k : ℕ) < Module.finrank ℝ W := hk.trans_le (posSVCount_le_finrank_right V W)
          have happ : crossProjOp V W (suitableRightBasis V W k) =
              crossSingularValue V W k • suitableLeftBasis V W ⟨k, hkW⟩ := by
            rw [suitableLeftBasis_eq_leftSingularVector V W k ⟨k, hkW⟩ rfl
              ((crossSingularValue_pos_iff V W).mpr hk).ne']
            simpa [suitableRightBasis, crossSingularValue_def] using
              (crossProjOp V W).apply_rightSingularBasis k
          have hne : (⟨k, hkW⟩ : Fin (Module.finrank ℝ W)) ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [happ, real_inner_smul_left,
            orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal, ite_eq_right hne, mul_zero]
        · have hk0 : (crossProjOp V W).singularValues k = 0 :=
            (crossSingularValue_eq_zero_iff V W).mpr (Nat.le_of_not_lt hk)
          have hzk : crossProjOp V W (suitableRightBasis V W k) = 0 := by
            simpa [suitableRightBasis] using
              (crossProjOp V W).apply_rightSingularBasis_eq_zero_iff.mpr hk0
          rw [hzk, inner_zero_left])
    rw [hzero, Submodule.coe_zero]; split_ifs <;> simp [h0]

/-- Biorthogonal inner-product identity between `suitableLeftBasis` and `suitableRightBasis`:
$\langle w_i^*, v_j^* \rangle = \lambda_i$ if $i = j$ and $0$ if $i \neq j$. -/
theorem inner_suitableLeftBasis_suitableRightBasis
    (i : Fin (Module.finrank ℝ W)) (j : Fin (Module.finrank ℝ V)) :
    ⟪((suitableLeftBasis V W i : W) : H), ((suitableRightBasis V W j : V) : H)⟫_ℝ =
      if (i : ℕ) = j then crossSingularValue V W i else 0 := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  rw [← Submodule.starProjection_eq_self_iff.mpr (suitableLeftBasis V W i).2,
    Submodule.inner_starProjection_left_eq_right W, starProjection_suitableRightBasis V W j]
  split_ifs with hj hij hij
  · have hfin : i = ⟨j, hj⟩ := Fin.ext hij
    rw [real_inner_smul_right, hfin,
      (orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) _ _).trans (ite_eq_left rfl),
      mul_one]
  · have hne : i ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
    rw [real_inner_smul_right,
      (orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) _ _).trans (ite_eq_right hne),
      mul_zero]
  · omega
  · rw [inner_zero_right]

/-- Whenever $j < p$ (equivalently $\lambda_j = 1$), the left and right singular vectors coincide:
$w_j^* = v_j^*$. -/
theorem suitableLeftBasis_eq_suitableRightBasis_of_lt_unitSVCount
    {j : ℕ} (hj : j < unitSVCount V W) :
    ((suitableLeftBasis V W
        ⟨j, hj.trans_le ((unitSVCount_le_posSVCount V W).trans
          (posSVCount_le_finrank_right V W))⟩ : W) : H) =
      ((suitableRightBasis V W
        ⟨j, hj.trans_le ((unitSVCount_le_posSVCount V W).trans
          (posSVCount_le_finrank_left V W))⟩ : V) : H) := by
  set hjW : j < Module.finrank ℝ W :=
    hj.trans_le ((unitSVCount_le_posSVCount V W).trans (posSVCount_le_finrank_right V W))
  set hjV : j < Module.finrank ℝ V :=
    hj.trans_le ((unitSVCount_le_posSVCount V W).trans (posSVCount_le_finrank_left V W))
  have hinner : ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H),
      ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)⟫_ℝ = 1 := by
    simpa [(crossSingularValue_eq_one_iff V W).mpr hj] using
      inner_suitableLeftBasis_suitableRightBasis V W ⟨j, hjW⟩ ⟨j, hjV⟩
  have hsq : ‖((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H) -
      ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, (orthonormal_coe_suitableLeftBasis V W).1 ⟨j, hjW⟩,
      (orthonormal_coe_suitableRightBasis V W).1 ⟨j, hjV⟩, hinner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The normalized principal-axis vector
$\phi_j = (1 - \lambda_j^2)^{-1/2} (v_j^* - \lambda_j w_j^*)$ for $p \le j < q$, defaulting to `0`
outside $p \le j < q$. -/
@[expose]
def ellipsoidAxis (j : ℕ) : H :=
  if h : unitSVCount V W ≤ j ∧ j < posSVCount V W then
    (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
      (((suitableRightBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H) -
        crossSingularValue V W j •
          ((suitableLeftBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H))
  else 0

theorem ellipsoidAxis_def (j : ℕ) :
    ellipsoidAxis V W j =
      if h : unitSVCount V W ≤ j ∧ j < posSVCount V W then
        (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
          (((suitableRightBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H) -
            crossSingularValue V W j •
              ((suitableLeftBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H))
      else 0 := rfl

/-- Formula for `Papers.arxiv_1609_08821.ellipsoidAxis` on the active index range $p \le j < q$. -/
theorem ellipsoidAxis_eq {j : ℕ} (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    ellipsoidAxis V W j =
      (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
        (((suitableRightBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H) -
          crossSingularValue V W j •
            ((suitableLeftBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H)) :=
  dite_eq_left ⟨hp, hq⟩

/-- On the index range $p \le j$, $0 < 1 - \lambda_j^2$ and hence $0 < \sqrt{1 - \lambda_j^2}$. -/
theorem one_sub_crossSingularValue_sq_pos {j : ℕ} (hp : unitSVCount V W ≤ j) :
    0 < 1 - crossSingularValue V W j ^ 2 := by
  have hlt : crossSingularValue V W j < 1 := (crossSingularValue_lt_one_iff V W).mpr hp
  have h0 : 0 ≤ crossSingularValue V W j := crossSingularValue_nonneg V W j
  nlinarith

/-- Orthogonal projection of $v_j^*$ onto $W^\perp$:
* $0$ if $j < p$,
* $\sqrt{1 - \lambda_j^2}\,\phi_j = v_j^* - \lambda_j w_j^*$ if $p \le j < q$,
* $v_j^*$ if $q \le j < n$. -/
theorem starProjection_orthogonal_suitableRightBasis (j : Fin (Module.finrank ℝ V)) :
    Wᗮ.starProjection ((suitableRightBasis V W j : V) : H) =
      if (j : ℕ) < unitSVCount V W then 0
      else if (j : ℕ) < posSVCount V W then
        Real.sqrt (1 - crossSingularValue V W j ^ 2) • ellipsoidAxis V W j
      else ((suitableRightBasis V W j : V) : H) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_suitableRightBasis V W j]
  by_cases hp : (j : ℕ) < unitSVCount V W
  · have hjW : (j : ℕ) < Module.finrank ℝ W :=
      hp.trans_le ((unitSVCount_le_posSVCount V W).trans (posSVCount_le_finrank_right V W))
    rw [dite_eq_left hjW, ite_eq_left hp, (crossSingularValue_eq_one_iff V W).mpr hp, one_smul,
      ← suitableLeftBasis_eq_suitableRightBasis_of_lt_unitSVCount V W hp, sub_self]
  · rw [ite_eq_right hp]
    have hp_ge := Nat.le_of_not_lt hp
    by_cases hq : (j : ℕ) < posSVCount V W
    · rw [dite_eq_left (hq.trans_le (posSVCount_le_finrank_right V W)), ite_eq_left hq,
        ellipsoidAxis_eq V W hp_ge hq, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (one_sub_crossSingularValue_sq_pos V W hp_ge)).ne',
        one_smul]
    · rw [ite_eq_right hq]
      have h0 := (crossSingularValue_eq_zero_iff V W).mpr (Nat.le_of_not_lt hq)
      split_ifs <;> simp [h0]

/-- Orthogonal projection of $w_j^*$ onto $V^\perp$:
* $0$ if $j < p$,
* $w_j^* - \lambda_j v_j^*$ if $p \le j < q$,
* $w_j^*$ if $q \le j < m$. -/
theorem starProjection_orthogonal_suitableLeftBasis (j : Fin (Module.finrank ℝ W)) :
    Vᗮ.starProjection ((suitableLeftBasis V W j : W) : H) =
      if (j : ℕ) < unitSVCount V W then 0
      else if hq : (j : ℕ) < posSVCount V W then
        ((suitableLeftBasis V W j : W) : H) -
          crossSingularValue V W j •
            ((suitableRightBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
      else ((suitableLeftBasis V W j : W) : H) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_suitableLeftBasis V W j]
  by_cases hp : (j : ℕ) < unitSVCount V W
  · have hjV : (j : ℕ) < Module.finrank ℝ V :=
      hp.trans_le ((unitSVCount_le_posSVCount V W).trans (posSVCount_le_finrank_left V W))
    rw [dite_eq_left hjV, ite_eq_left hp, (crossSingularValue_eq_one_iff V W).mpr hp, one_smul,
      suitableLeftBasis_eq_suitableRightBasis_of_lt_unitSVCount V W hp, sub_self]
  · rw [ite_eq_right hp]
    by_cases hq : (j : ℕ) < posSVCount V W
    · rw [dite_eq_left (hq.trans_le (posSVCount_le_finrank_left V W)), dite_eq_left hq]
    · rw [dite_eq_right hq]
      have h0 := (crossSingularValue_eq_zero_iff V W).mpr (Nat.le_of_not_lt hq)
      split_ifs <;> simp [h0]

/-- Each $\phi_j$ ($p \le j < q$) lies in $P_{W^\perp}(V) \subseteq W^\perp$. -/
theorem ellipsoidAxis_mem_map_starProjection_orthogonal {j : ℕ}
    (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    ellipsoidAxis V W j ∈ V.map Wᗮ.starProjection.toLinearMap := by
  have hjV : j < Module.finrank ℝ V := hq.trans_le (posSVCount_le_finrank_left V W)
  have hproj := starProjection_orthogonal_suitableRightBasis V W ⟨j, hjV⟩
  rw [ite_eq_right (not_lt.mpr hp), ite_eq_left hq] at hproj
  have heq : ellipsoidAxis V W j = (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
      Wᗮ.starProjection ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H) := by
    rw [hproj, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (one_sub_crossSingularValue_sq_pos V W hp)).ne', one_smul]
  rw [heq]; exact Submodule.smul_mem _ _ ⟨_, (suitableRightBasis V W ⟨j, hjV⟩).2, rfl⟩

/-- Each $\phi_j$ ($p \le j < q$) belongs to `Wᗮ`. -/
theorem ellipsoidAxis_mem_orthogonal {j : ℕ}
    (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    ellipsoidAxis V W j ∈ Wᗮ := by
  rcases ellipsoidAxis_mem_map_starProjection_orthogonal V W hp hq with ⟨v, -, hv⟩
  exact hv ▸ Wᗮ.starProjection_apply_mem v

/-- For $q \le j < n$, $v_j^* \in W^\perp$ (hence $v_j^* = P_{W^\perp}(v_j^*) \in
P_{W^\perp}(V)$). -/
theorem suitableRightBasis_mem_orthogonal_of_posSVCount_le
    {j : Fin (Module.finrank ℝ V)} (hj : posSVCount V W ≤ j) :
    ((suitableRightBasis V W j : V) : H) ∈ Wᗮ := by
  have hproj := starProjection_orthogonal_suitableRightBasis V W j
  rw [ite_eq_right (not_lt.mpr ((unitSVCount_le_posSVCount V W).trans hj)),
    ite_eq_right (not_lt.mpr hj)] at hproj
  exact hproj ▸ Wᗮ.starProjection_apply_mem _

/-- For $q \le j < m$, $w_j^* \in V^\perp$ (hence $w_j^* \in W \cap V^\perp$). -/
theorem suitableLeftBasis_mem_orthogonal_of_posSVCount_le
    {j : Fin (Module.finrank ℝ W)} (hj : posSVCount V W ≤ j) :
    ((suitableLeftBasis V W j : W) : H) ∈ Vᗮ := by
  have hproj := starProjection_orthogonal_suitableLeftBasis V W j
  rw [ite_eq_right (not_lt.mpr ((unitSVCount_le_posSVCount V W).trans hj)),
    dite_eq_right (not_lt.mpr hj)] at hproj
  exact hproj ▸ Vᗮ.starProjection_apply_mem _

/-- Orthonormality of $\{\phi_j\}_{p \le j < q}$:
$\langle \phi_i, \phi_j \rangle = \delta_{ij}$. -/
theorem inner_ellipsoidAxis_ellipsoidAxis {i j : ℕ}
    (hpi : unitSVCount V W ≤ i) (hqi : i < posSVCount V W)
    (hpj : unitSVCount V W ≤ j) (hqj : j < posSVCount V W) :
    ⟪ellipsoidAxis V W i, ellipsoidAxis V W j⟫_ℝ = if i = j then 1 else 0 := by
  rw [ellipsoidAxis_eq V W hpi hqi, ellipsoidAxis_eq V W hpj hqj]
  refine inner_normalized_sub_eq_ite
    (by simpa [Fin.ext_iff] using
      orthonormal_iff_ite.mp (orthonormal_coe_suitableRightBasis V W) _ _)
    (by simpa [Fin.ext_iff] using
      orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) _ _)
    (by rw [real_inner_comm, inner_suitableLeftBasis_suitableRightBasis]; simp [eq_comm])
    (inner_suitableLeftBasis_suitableRightBasis V W _ _)
    (fun h ↦ h ▸ rfl) (fun _ ↦ one_sub_crossSingularValue_sq_pos V W hpi)

/-- Orthogonality between $\phi_i$ ($p \le i < q$) and $w_j^*$ ($0 \le j < m$). -/
theorem inner_ellipsoidAxis_suitableLeftBasis {i : ℕ}
    (hpi : unitSVCount V W ≤ i) (hqi : i < posSVCount V W)
    (j : Fin (Module.finrank ℝ W)) :
    ⟪ellipsoidAxis V W i, ((suitableLeftBasis V W j : W) : H)⟫_ℝ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (suitableLeftBasis V W j).2
    (ellipsoidAxis_mem_orthogonal V W hpi hqi)

/-- Inner product of $\phi_i$ ($p \le i < q$) with $v_j^*$ ($0 \le j < n$):
equals $\sqrt{1 - \lambda_i^2}$ when $i = j$, and $0$ otherwise. -/
theorem inner_ellipsoidAxis_suitableRightBasis {i : ℕ}
    (hpi : unitSVCount V W ≤ i) (hqi : i < posSVCount V W)
    (j : Fin (Module.finrank ℝ V)) :
    ⟪ellipsoidAxis V W i, ((suitableRightBasis V W j : V) : H)⟫_ℝ =
      if i = (j : ℕ) then Real.sqrt (1 - crossSingularValue V W i ^ 2) else 0 := by
  rw [ellipsoidAxis_eq V W hpi hqi, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have hvv : ⟪((suitableRightBasis V W ⟨i, hqi.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H),
      ((suitableRightBasis V W j : V) : H)⟫_ℝ = if i = (j : ℕ) then 1 else 0 := by
    simpa [Fin.ext_iff] using
      orthonormal_iff_ite.mp (orthonormal_coe_suitableRightBasis V W) _ j
  rw [hvv, inner_suitableLeftBasis_suitableRightBasis V W _ j]
  split_ifs with hij
  · have hpos := one_sub_crossSingularValue_sq_pos V W hpi
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    rw [Real.sq_sqrt hpos.le]
  · ring

/-- Orthogonality between $\phi_i$ ($p \le i < q$) and $v_j^*$ ($q \le j < n$). -/
theorem inner_ellipsoidAxis_suitableRightBasis_of_posSVCount_le {i : ℕ}
    (hpi : unitSVCount V W ≤ i) (hqi : i < posSVCount V W)
    {j : Fin (Module.finrank ℝ V)} (hj : posSVCount V W ≤ j) :
    ⟪ellipsoidAxis V W i, ((suitableRightBasis V W j : V) : H)⟫_ℝ = 0 := by
  rw [inner_ellipsoidAxis_suitableRightBasis V W hpi hqi j, ite_eq_right (by omega)]

/-! ### Explicit Orthonormal Bases of the Decomposed Subspaces -/

/-- Orthogonal projection instance on the finite-dimensional image
`V.map Wᗮ.starProjection.toLinearMap`. -/
scoped instance instHasOrthogonalProjectionMapOrthogonal :
    (V.map Wᗮ.starProjection.toLinearMap).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ ↥(V.map Wᗮ.starProjection.toLinearMap) := Module.Finite.map V _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem unitSVCount_comm : unitSVCount V W = unitSVCount W V := by
  simp only [unitSVCount_def, crossSingularValue_comm V W]

private theorem finrank_map_starProjection_orthogonal :
    Module.finrank ℝ ↥(V.map Wᗮ.starProjection.toLinearMap) =
      Module.finrank ℝ V - unitSVCount V W := by
  set f : ↥V →ₗ[ℝ] H := Wᗮ.starProjection.toLinearMap.comp V.subtype
  have hker : LinearMap.ker f = (W ⊓ V).comap V.subtype := by
    ext v
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val, sub_eq_zero,
      Submodule.mem_comap, Submodule.mem_inf, and_iff_left v.2]
    rw [eq_comm, Submodule.starProjection_eq_self_iff]
  have hmap : ((W ⊓ V).comap V.subtype).map V.subtype = W ⊓ V := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
    exact inf_eq_left.mpr inf_le_right
  have hrank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, hker,
    ← Submodule.finrank_map_subtype_eq V, hmap, ← unitSVCount_eq_finrank_inf] at hrank
  omega

/-- The `j`-th left singular vector ($j < q$), forming an orthonormal basis of
`V.map W.starProjection.toLinearMap`. -/
@[expose]
def mapProjBasisVec (j : Fin (posSVCount V W)) : H :=
  ((suitableLeftBasis V W ⟨j, j.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H)

theorem mapProjBasisVec_def (j : Fin (posSVCount V W)) :
    mapProjBasisVec V W j =
      ((suitableLeftBasis V W ⟨j, j.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H) := rfl

/-- The family `mapProjBasisVec V W` is orthonormal in `H`. -/
theorem orthonormal_mapProjBasisVec : Orthonormal ℝ (mapProjBasisVec V W) :=
  orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [mapProjBasisVec_def, Fin.ext_iff] using
      orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal
        ⟨i, i.2.trans_le (posSVCount_le_finrank_right V W)⟩
        ⟨j, j.2.trans_le (posSVCount_le_finrank_right V W)⟩

/-- The family `mapProjBasisVec V W` spans `V.map W.starProjection.toLinearMap`. -/
theorem span_mapProjBasisVec :
    Submodule.span ℝ (Set.range (mapProjBasisVec V W)) = V.map W.starProjection.toLinearMap := by
  have : FiniteDimensional ℝ ↥(V.map W.starProjection.toLinearMap) := Module.Finite.map V _
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]; intro j
    have hjV : (j : ℕ) < Module.finrank ℝ V := j.2.trans_le (posSVCount_le_finrank_left V W)
    have hjW : (j : ℕ) < Module.finrank ℝ W := j.2.trans_le (posSVCount_le_finrank_right V W)
    have hproj := starProjection_suitableRightBasis V W ⟨j, hjV⟩
    rw [dite_eq_left hjW] at hproj
    refine ⟨(crossSingularValue V W j)⁻¹ • ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H),
      V.smul_mem _ (suitableRightBasis V W ⟨j, hjV⟩).2, ?_⟩
    change W.starProjection _ = mapProjBasisVec V W j
    rw [map_smul, hproj, smul_smul, inv_mul_cancel₀ ((crossSingularValue_pos_iff V W).mpr j.2).ne',
      one_smul]; rfl
  · rw [finrank_span_eq_card (orthonormal_mapProjBasisVec V W).linearIndependent,
      Fintype.card_fin, posSVCount_eq_finrank_map_starProjection]

/-- The `(q + k)`-th left singular vector, forming an orthonormal basis of `W ⊓ Vᗮ`. -/
@[expose]
def infOrthogonalLeftBasisVec (k : Fin (Module.finrank ℝ W - posSVCount V W)) : H :=
  ((suitableLeftBasis V W ⟨posSVCount V W + k, by omega⟩ : W) : H)

theorem infOrthogonalLeftBasisVec_def (k : Fin (Module.finrank ℝ W - posSVCount V W)) :
    infOrthogonalLeftBasisVec V W k =
      ((suitableLeftBasis V W ⟨posSVCount V W + k, by omega⟩ : W) : H) := rfl

/-- The family `infOrthogonalLeftBasisVec V W` is orthonormal in `H`. -/
theorem orthonormal_infOrthogonalLeftBasisVec : Orthonormal ℝ (infOrthogonalLeftBasisVec V W) :=
  orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [infOrthogonalLeftBasisVec_def, Fin.ext_iff] using
      orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal
        ⟨posSVCount V W + i, by omega⟩ ⟨posSVCount V W + j, by omega⟩

/-- The family `infOrthogonalLeftBasisVec V W` spans `W ⊓ Vᗮ`. -/
theorem span_infOrthogonalLeftBasisVec :
    Submodule.span ℝ (Set.range (infOrthogonalLeftBasisVec V W)) = W ⊓ Vᗮ := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : FiniteDimensional ℝ ↥(V.map W.starProjection.toLinearMap) := Module.Finite.map V _
  have : FiniteDimensional ℝ ↥(W ⊓ Vᗮ) := Submodule.finiteDimensional_inf_left W Vᗮ
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ⟨(suitableLeftBasis V W _).2,
      suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_add_right _ _)⟩)) ?_
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (V.map W.starProjection.toLinearMap) (W ⊓ Vᗮ)
  rw [← ortho_decomposition_eq_sup V W,
    (isOrtho_map_starProjection_inf_orthogonal V W).disjoint.eq_bot, finrank_bot, add_zero,
    ← posSVCount_eq_finrank_map_starProjection] at hsup
  rw [finrank_span_eq_card (orthonormal_infOrthogonalLeftBasisVec V W).linearIndependent,
    Fintype.card_fin]; omega

/-- Combined family of normalized principal-axis vectors $\phi_{p+k}$ ($k < q - p$) and trailing
right singular vectors $v_{q+k}^*$ ($k < n - q$), forming an orthonormal basis of
`V.map Wᗮ.starProjection.toLinearMap`. -/
@[expose]
def mapOrthogonalRightBasisVec :
    Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ V - posSVCount V W) → H
  | Sum.inl k => ellipsoidAxis V W (unitSVCount V W + k)
  | Sum.inr k => ((suitableRightBasis V W ⟨posSVCount V W + k, by omega⟩ : V) : H)

theorem mapOrthogonalRightBasisVec_def
    (x : Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ V - posSVCount V W)) :
    mapOrthogonalRightBasisVec V W x = match x with
      | Sum.inl k => ellipsoidAxis V W (unitSVCount V W + k)
      | Sum.inr k => ((suitableRightBasis V W ⟨posSVCount V W + k, by omega⟩ : V) : H) := by
  cases x <;> rfl

@[simp, grind =]
theorem mapOrthogonalRightBasisVec_inl (k : Fin (posSVCount V W - unitSVCount V W)) :
    mapOrthogonalRightBasisVec V W (Sum.inl k) = ellipsoidAxis V W (unitSVCount V W + k) := rfl

@[simp, grind =]
theorem mapOrthogonalRightBasisVec_inr (k : Fin (Module.finrank ℝ V - posSVCount V W)) :
    mapOrthogonalRightBasisVec V W (Sum.inr k) =
      ((suitableRightBasis V W ⟨posSVCount V W + k, by omega⟩ : V) : H) := rfl

/-- The family `mapOrthogonalRightBasisVec V W` is orthonormal in `H`. -/
theorem orthonormal_mapOrthogonalRightBasisVec :
    Orthonormal ℝ (mapOrthogonalRightBasisVec V W) := by
  rw [orthonormal_iff_ite]; rintro (k₁ | k₁) (k₂ | k₂)
  · simpa [Fin.ext_iff] using inner_ellipsoidAxis_ellipsoidAxis V W
      (Nat.le_add_right _ k₁) (by omega) (Nat.le_add_right _ k₂) (by omega)
  · simpa using inner_ellipsoidAxis_suitableRightBasis_of_posSVCount_le V W
      (Nat.le_add_right _ k₁) (by omega) (j := ⟨posSVCount V W + k₂, by omega⟩)
      (Nat.le_add_right _ k₂)
  · rw [mapOrthogonalRightBasisVec_inr, mapOrthogonalRightBasisVec_inl, real_inner_comm]
    simpa using inner_ellipsoidAxis_suitableRightBasis_of_posSVCount_le V W
      (Nat.le_add_right _ k₂) (by omega) (j := ⟨posSVCount V W + k₁, by omega⟩)
      (Nat.le_add_right _ k₁)
  · simpa [Fin.ext_iff] using orthonormal_iff_ite.mp (suitableRightBasis V W).orthonormal
      ⟨posSVCount V W + k₁, by omega⟩ ⟨posSVCount V W + k₂, by omega⟩

/-- The family `mapOrthogonalRightBasisVec V W` spans `V.map Wᗮ.starProjection.toLinearMap`. -/
theorem span_mapOrthogonalRightBasisVec :
    Submodule.span ℝ (Set.range (mapOrthogonalRightBasisVec V W)) =
      V.map Wᗮ.starProjection.toLinearMap := by
  have : FiniteDimensional ℝ ↥(V.map Wᗮ.starProjection.toLinearMap) := Module.Finite.map V _
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]; rintro (k | k)
    · exact ellipsoidAxis_mem_map_starProjection_orthogonal V W (Nat.le_add_right _ k) (by omega)
    · exact ⟨_, (suitableRightBasis V W ⟨posSVCount V W + k, by omega⟩).2,
        Submodule.starProjection_eq_self_iff.mpr
          (suitableRightBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_add_right _ k))⟩
  · have hpq := unitSVCount_le_posSVCount V W
    have hqn := posSVCount_le_finrank_left V W
    rw [finrank_span_eq_card (orthonormal_mapOrthogonalRightBasisVec V W).linearIndependent,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_map_starProjection_orthogonal]
    omega

/-- The dual normalized principal-axis vector
$\psi'_j = (1 - \lambda_j^2)^{-1/2} (w_j^* - \lambda_j v_j^*)$ for $p \le j < q$, defaulting to `0`
outside $p \le j < q$. -/
@[expose]
def dualEllipsoidAxis (j : ℕ) : H :=
  if h : unitSVCount V W ≤ j ∧ j < posSVCount V W then
    (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
      (((suitableLeftBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H) -
        crossSingularValue V W j •
          ((suitableRightBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H))
  else 0

theorem dualEllipsoidAxis_def (j : ℕ) :
    dualEllipsoidAxis V W j =
      if h : unitSVCount V W ≤ j ∧ j < posSVCount V W then
        (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
          (((suitableLeftBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H) -
            crossSingularValue V W j •
              ((suitableRightBasis V W ⟨j, h.2.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H))
      else 0 := rfl

/-- Formula for `Papers.arxiv_1609_08821.dualEllipsoidAxis` on the active index range
$p \le j < q$. -/
theorem dualEllipsoidAxis_eq {j : ℕ} (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    dualEllipsoidAxis V W j =
      (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹ •
        (((suitableLeftBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H) -
          crossSingularValue V W j •
            ((suitableRightBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)) :=
  dite_eq_left ⟨hp, hq⟩

private theorem dualEllipsoidAxis_mem_map_starProjection_orthogonal {j : ℕ}
    (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    dualEllipsoidAxis V W j ∈ W.map Vᗮ.starProjection.toLinearMap := by
  have hjW : j < Module.finrank ℝ W := hq.trans_le (posSVCount_le_finrank_right V W)
  have hproj := starProjection_orthogonal_suitableLeftBasis V W ⟨j, hjW⟩
  rw [ite_eq_right (not_lt.mpr hp), dite_eq_left hq] at hproj
  rw [dualEllipsoidAxis_eq V W hp hq, ← hproj]
  exact Submodule.smul_mem _ _ ⟨_, (suitableLeftBasis V W ⟨j, hjW⟩).2, rfl⟩

/-- Combined family of dual normalized principal-axis vectors $\psi'_{p+k}$ ($k < q - p$) and
trailing left singular vectors $w_{q+k}^*$ ($k < m - q$), forming an orthonormal basis of
`W.map Vᗮ.starProjection.toLinearMap`. -/
@[expose]
def mapOrthogonalLeftBasisVec :
    Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ W - posSVCount V W) → H
  | Sum.inl k => dualEllipsoidAxis V W (unitSVCount V W + k)
  | Sum.inr k => infOrthogonalLeftBasisVec V W k

theorem mapOrthogonalLeftBasisVec_def
    (x : Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ W - posSVCount V W)) :
    mapOrthogonalLeftBasisVec V W x = match x with
      | Sum.inl k => dualEllipsoidAxis V W (unitSVCount V W + k)
      | Sum.inr k => infOrthogonalLeftBasisVec V W k := by
  cases x <;> rfl

@[simp, grind =]
theorem mapOrthogonalLeftBasisVec_inl (k : Fin (posSVCount V W - unitSVCount V W)) :
    mapOrthogonalLeftBasisVec V W (Sum.inl k) = dualEllipsoidAxis V W (unitSVCount V W + k) := rfl

@[simp, grind =]
theorem mapOrthogonalLeftBasisVec_inr (k : Fin (Module.finrank ℝ W - posSVCount V W)) :
    mapOrthogonalLeftBasisVec V W (Sum.inr k) = infOrthogonalLeftBasisVec V W k := rfl

/-- The family `mapOrthogonalLeftBasisVec V W` is orthonormal in `H`. -/
theorem orthonormal_mapOrthogonalLeftBasisVec :
    Orthonormal ℝ (mapOrthogonalLeftBasisVec V W) := by
  have hdual : ∀ {i j : ℕ} (hpi : unitSVCount V W ≤ i) (hqi : i < posSVCount V W)
      (hpj : unitSVCount V W ≤ j) (hqj : j < posSVCount V W),
      ⟪dualEllipsoidAxis V W i, dualEllipsoidAxis V W j⟫_ℝ = if i = j then 1 else 0 :=
    fun {i j} hpi hqi hpj hqj ↦ by
      rw [dualEllipsoidAxis_eq V W hpi hqi, dualEllipsoidAxis_eq V W hpj hqj]
      refine inner_normalized_sub_eq_ite
        (by simpa [Fin.ext_iff] using
          orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) _ _)
        (by simpa [Fin.ext_iff] using
          orthonormal_iff_ite.mp (orthonormal_coe_suitableRightBasis V W) _ _)
        (by rw [inner_suitableLeftBasis_suitableRightBasis]; dsimp
            exact if_ctx_congr Iff.rfl (fun h ↦ h ▸ rfl) (fun _ ↦ rfl))
        (by rw [real_inner_comm, inner_suitableLeftBasis_suitableRightBasis]; dsimp
            exact if_ctx_congr eq_comm (fun h ↦ h ▸ rfl) (fun _ ↦ rfl))
        (fun h ↦ h ▸ rfl) (fun _ ↦ one_sub_crossSingularValue_sq_pos V W hpi)
  have hcross : ∀ (k₁ : Fin (posSVCount V W - unitSVCount V W))
      (k₂ : Fin (Module.finrank ℝ W - posSVCount V W)),
      ⟪dualEllipsoidAxis V W (unitSVCount V W + k₁), infOrthogonalLeftBasisVec V W k₂⟫_ℝ = 0 :=
    fun k₁ k₂ ↦ by
      have hqi : unitSVCount V W + k₁ < posSVCount V W := by omega
      have hne : (⟨unitSVCount V W + k₁, hqi.trans_le (posSVCount_le_finrank_right V W)⟩ :
          Fin (Module.finrank ℝ W)) ≠ ⟨posSVCount V W + k₂, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [dualEllipsoidAxis_eq V W (Nat.le_add_right _ _) hqi, infOrthogonalLeftBasisVec_def,
        real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        (orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) _ _).trans
          (ite_eq_right hne),
        Submodule.inner_right_of_mem_orthogonal (suitableRightBasis V W _).2
          (suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W
            (j := ⟨posSVCount V W + k₂, by omega⟩) (Nat.le_add_right _ _))]
      ring
  rw [orthonormal_iff_ite]; rintro (k₁ | k₁) (k₂ | k₂)
  · simpa [Fin.ext_iff] using hdual (Nat.le_add_right _ k₁) (by omega)
      (Nat.le_add_right _ k₂) (by omega)
  · simpa using hcross k₁ k₂
  · rw [mapOrthogonalLeftBasisVec_inr, mapOrthogonalLeftBasisVec_inl, real_inner_comm]
    simpa using hcross k₂ k₁
  · simpa using orthonormal_iff_ite.mp (orthonormal_infOrthogonalLeftBasisVec V W) k₁ k₂

/-- The family `mapOrthogonalLeftBasisVec V W` spans `W.map Vᗮ.starProjection.toLinearMap`. -/
theorem span_mapOrthogonalLeftBasisVec :
    Submodule.span ℝ (Set.range (mapOrthogonalLeftBasisVec V W)) =
      W.map Vᗮ.starProjection.toLinearMap := by
  have : FiniteDimensional ℝ ↥(W.map Vᗮ.starProjection.toLinearMap) := Module.Finite.map W _
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]; rintro (k | k)
    · exact dualEllipsoidAxis_mem_map_starProjection_orthogonal V W
        (Nat.le_add_right _ k) (by omega)
    · exact ⟨_, (suitableLeftBasis V W ⟨posSVCount V W + k, by omega⟩).2,
        Submodule.starProjection_eq_self_iff.mpr
          (suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_add_right _ k))⟩
  · have hpq := unitSVCount_le_posSVCount V W
    have hqm := posSVCount_le_finrank_right V W
    rw [finrank_span_eq_card (orthonormal_mapOrthogonalLeftBasisVec V W).linearIndependent,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      finrank_map_starProjection_orthogonal W V, ← unitSVCount_comm V W]
    omega

/-- Combined family $\{w_j^*\}_{j < m} \cup \{\phi_{p+k}\}_{k < q-p} \cup \{v_{q+k}^*\}_{k < n-q}$,
forming an orthonormal basis of `(Vᗮ ⊓ Wᗮ)ᗮ`. -/
@[expose]
def orthogonalInfOrthogonalBasisVec :
    Fin (Module.finrank ℝ W) ⊕
      (Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ V - posSVCount V W)) → H
  | Sum.inl j => ((suitableLeftBasis V W j : W) : H)
  | Sum.inr x => mapOrthogonalRightBasisVec V W x

theorem orthogonalInfOrthogonalBasisVec_def
    (z : Fin (Module.finrank ℝ W) ⊕
      (Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ V - posSVCount V W))) :
    orthogonalInfOrthogonalBasisVec V W z = match z with
      | Sum.inl j => ((suitableLeftBasis V W j : W) : H)
      | Sum.inr x => mapOrthogonalRightBasisVec V W x := by
  cases z <;> rfl

@[simp, grind =]
theorem orthogonalInfOrthogonalBasisVec_inl (j : Fin (Module.finrank ℝ W)) :
    orthogonalInfOrthogonalBasisVec V W (Sum.inl j) = ((suitableLeftBasis V W j : W) : H) := rfl

@[simp, grind =]
theorem orthogonalInfOrthogonalBasisVec_inr
    (x : Fin (posSVCount V W - unitSVCount V W) ⊕ Fin (Module.finrank ℝ V - posSVCount V W)) :
    orthogonalInfOrthogonalBasisVec V W (Sum.inr x) = mapOrthogonalRightBasisVec V W x := rfl

/-- The family `orthogonalInfOrthogonalBasisVec V W` is orthonormal in `H`. -/
theorem orthonormal_orthogonalInfOrthogonalBasisVec :
    Orthonormal ℝ (orthogonalInfOrthogonalBasisVec V W) := by
  have hmem : ∀ x, mapOrthogonalRightBasisVec V W x ∈ Wᗮ := by
    rintro (k | k)
    · exact ellipsoidAxis_mem_orthogonal V W (Nat.le_add_right _ k) (by omega)
    · exact suitableRightBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_add_right _ k)
  rw [orthonormal_iff_ite]
  rintro (j₁ | x₁) (j₂ | x₂)
  · simpa using orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal j₁ j₂
  · simpa using Submodule.inner_right_of_mem_orthogonal (suitableLeftBasis V W j₁).2 (hmem x₂)
  · simpa using Submodule.inner_left_of_mem_orthogonal (suitableLeftBasis V W j₂).2 (hmem x₁)
  · simpa using orthonormal_iff_ite.mp (orthonormal_mapOrthogonalRightBasisVec V W) x₁ x₂

/-- In a complete real inner product space, `orthogonalInfOrthogonalBasisVec V W` spans
`(Vᗮ ⊓ Wᗮ)ᗮ`. -/
theorem span_orthogonalInfOrthogonalBasisVec [CompleteSpace H] :
    Submodule.span ℝ (Set.range (orthogonalInfOrthogonalBasisVec V W)) = (Vᗮ ⊓ Wᗮ)ᗮ := by
  set K := V.map Wᗮ.starProjection.toLinearMap
  set S := W ⊔ K
  have : FiniteDimensional ℝ ↥K := Module.Finite.map V _
  have : FiniteDimensional ℝ ↥S := Submodule.finiteDimensional_sup W K
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hspanW : Submodule.span ℝ
      (Set.range (fun j : Fin (Module.finrank ℝ W) ↦ ((suitableLeftBasis V W j : W) : H))) = W :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (suitableLeftBasis V W j).2))
      ((finrank_span_eq_card (orthonormal_coe_suitableLeftBasis V W).linearIndependent).trans
        (Fintype.card_fin _))
  have hspanS : Submodule.span ℝ (Set.range (orthogonalInfOrthogonalBasisVec V W)) = S := by
    have hrange : Set.range (orthogonalInfOrthogonalBasisVec V W) =
        Set.range (fun j : Fin (Module.finrank ℝ W) ↦ ((suitableLeftBasis V W j : W) : H)) ∪
          Set.range (mapOrthogonalRightBasisVec V W) := by
      ext x; simp [Sum.exists]
    rw [hrange, Submodule.span_union, hspanW, span_mapOrthogonalRightBasisVec]
  have hS_orth : Sᗮ = Vᗮ ⊓ Wᗮ := by
    have hdecomp := four_way_orthogonal_decomposition V W
    have hWp : Wᗮ = K ⊔ (Wᗮ ⊓ Vᗮ) := hdecomp.2.1
    have hK_orth : (Wᗮ ⊓ Vᗮ) ≤ Kᗮ := Submodule.isOrtho_iff_le.mp hdecomp.2.2.2.1.symm
    refine le_antisymm (fun x hx ↦ ?_) (fun x ⟨hxV, hxW⟩ u hu ↦ ?_)
    · have hxW : x ∈ Wᗮ := fun w hw ↦ hx w (Submodule.mem_sup_left hw)
      have hxK : x ∈ Kᗮ := fun k hk ↦ hx k (Submodule.mem_sup_right hk)
      rcases Submodule.mem_sup.mp (hWp ▸ hxW) with ⟨k, hk, z, hz, rfl⟩
      have hk0 : k = 0 := Submodule.disjoint_def.mp K.isOrtho_orthogonal_right.disjoint k hk
        (by simpa using Kᗮ.sub_mem hxK (hK_orth hz))
      simpa [hk0, inf_comm] using hz
    · rcases Submodule.mem_sup.mp hu with ⟨w, hw, k, hk, rfl⟩
      rw [inner_add_left, hxW w hw, hK_orth ⟨hxW, hxV⟩ k hk, add_zero]
  rw [hspanS, ← hS_orth, Submodule.orthogonal_orthogonal]

/-! ### Orthogonal Projection Expansions and Four-Way Vector Decomposition -/

/-- Orthogonal projection onto `V.map Wᗮ.starProjection.toLinearMap` in terms of `ellipsoidAxis`
and `suitableRightBasis`: for every $x \in H$,
$$P_{P_{W^\perp}(V)}(x) = \sum_{j = p}^{q-1} \langle \phi_j, x \rangle \phi_j +
\sum_{j = q}^{n-1} \langle v_j^*, x \rangle v_j^*.$$ -/
theorem starProjection_map_orthogonal_eq_sum (x : H) :
    (V.map Wᗮ.starProjection.toLinearMap).starProjection x =
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          ⟪ellipsoidAxis V W j, x⟫_ℝ • ellipsoidAxis V W j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableRightBasis V W j : V) : H), x⟫_ℝ •
            ((suitableRightBasis V W j : V) : H)) := by
  classical
  set K := V.map Wᗮ.starProjection.toLinearMap
  set b := mapOrthogonalRightBasisVec V W
  set y : H := ∑ idx, ⟪b idx, x⟫_ℝ • b idx
  have hspanK : K = Submodule.span ℝ (Set.range b) := (span_mapOrthogonalRightBasisVec V W).symm
  have hy_mem : y ∈ K := Submodule.sum_mem K fun idx _ ↦ K.smul_mem _ <| by
    rw [hspanK]; exact Submodule.subset_span ⟨idx, rfl⟩
  have hxy_orth : x - y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz; rw [hspanK] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨idx, rfl⟩
      have hsum : ⟪b idx, y⟫_ℝ = ⟪b idx, x⟫_ℝ := by
        simp only [y, inner_sum, real_inner_smul_right]
        rw [Finset.sum_eq_single idx]
        · rw [(orthonormal_iff_ite.mp (orthonormal_mapOrthogonalRightBasisVec V W) idx idx).trans
            (ite_eq_left rfl), mul_one]
        · intro idx' _ hne
          rw [(orthonormal_iff_ite.mp (orthonormal_mapOrthogonalRightBasisVec V W) idx idx').trans
            (ite_eq_right (Ne.symm hne)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ idx) hnot
      rw [inner_sub_right, hsum, sub_self]
    | zero => rw [inner_zero_left]
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c u _ ih => rw [real_inner_smul_left, ih, mul_zero]
  have hproj_eq : K.starProjection x = y := by
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp K.isOrtho_orthogonal_right.disjoint _
      (K.sub_mem (K.starProjection_apply_mem x) hy_mem) ?_)
    have heq : K.starProjection x - y = (x - y) - Kᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val]; abel
    rw [heq]; exact Kᗮ.sub_mem hxy_orth (Kᗮ.starProjection_apply_mem x)
  rw [hproj_eq]
  simp only [y, b, Fintype.sum_sum_type, mapOrthogonalRightBasisVec_inl,
    mapOrthogonalRightBasisVec_inr]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ unitSVCount V W + k)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      (fun k₁ _ k₂ _ h ↦ by ext; omega)
      (fun j hj ↦ ⟨⟨j - unitSVCount V W, by rw [Finset.mem_Ico] at hj; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Ico] at hj; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij
      (fun k _ ↦ (⟨posSVCount V W + k, by omega⟩ : Fin (Module.finrank ℝ V)))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
      (fun k₁ _ k₂ _ h ↦ by have := congrArg Fin.val h; dsimp at this; ext; omega)
      (fun j hj ↦ ⟨⟨(j : ℕ) - posSVCount V W, by rw [Finset.mem_filter] at hj; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_filter] at hj; ext; dsimp; omega⟩)
      (fun _ _ ↦ rfl)

/-- Four-way orthogonal vector decomposition in a complete real inner product space: for every
$x \in H$,
$$x = \sum_{j=0}^{m-1} \langle w_j^*, x \rangle w_j^* +
  \sum_{j=p}^{q-1} \langle \phi_j, x \rangle \phi_j +
  P_{W^\perp \cap V^\perp}(x) +
  \sum_{j=q}^{n-1} \langle v_j^*, x \rangle v_j^*.$$ -/
theorem four_way_vector_decomposition [CompleteSpace H] (x : H) :
    x = (∑ j : Fin (Module.finrank ℝ W),
            ⟪((suitableLeftBasis V W j : W) : H), x⟫_ℝ •
              ((suitableLeftBasis V W j : W) : H)) +
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            ⟪ellipsoidAxis V W j, x⟫_ℝ • ellipsoidAxis V W j) +
        (Wᗮ ⊓ Vᗮ).starProjection x +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
            ⟪((suitableRightBasis V W j : V) : H), x⟫_ℝ •
              ((suitableRightBasis V W j : V) : H)) := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : Wᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Wᗮ
  set K := V.map Wᗮ.starProjection.toLinearMap
  set Z := Wᗮ ⊓ Vᗮ
  have hPW : W.starProjection x =
      ∑ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), x⟫_ℝ • ((suitableLeftBasis V W j : W) : H) := by
    have hval : W.starProjection x =
        ∑ j : Fin (Module.finrank ℝ W),
          ⟪suitableLeftBasis V W j, W.orthogonalProjectionOnto x⟫_ℝ •
            ((suitableLeftBasis V W j : W) : H) := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val ((suitableLeftBasis V W).sum_repr' (W.orthogonalProjectionOnto x)).symm
    rw [hval]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_
    change ⟪((suitableLeftBasis V W j : W) : H), W.starProjection x⟫_ℝ = _
    rw [← Submodule.inner_starProjection_left_eq_right W,
      Submodule.starProjection_eq_self_iff.mpr (suitableLeftBasis V W j).2]
  have hWp_decomp : Wᗮ = K ⊔ Z := (four_way_orthogonal_decomposition V W).2.1
  have hK_orth : K ⟂ Z := (four_way_orthogonal_decomposition V W).2.2.2.1
  have hPWp : Wᗮ.starProjection x = K.starProjection x + Z.starProjection x := by
    have hmemWp : K.starProjection x + Z.starProjection x ∈ Wᗮ :=
      hWp_decomp ▸ Submodule.add_mem_sup (K.starProjection_apply_mem x)
        (Z.starProjection_apply_mem x)
    have horth : x - (K.starProjection x + Z.starProjection x) ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_sup.mp (hWp_decomp ▸ hu) with ⟨u1, hu1, u2, hu2, rfl⟩
      have h11 : ⟪u1, K.starProjection x⟫_ℝ = ⟪u1, x⟫_ℝ := by
        rw [← Submodule.inner_starProjection_left_eq_right K,
          Submodule.starProjection_eq_self_iff.mpr hu1]
      have h12 : ⟪u1, Z.starProjection x⟫_ℝ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp hK_orth) u1 hu1 _ (Z.starProjection_apply_mem x)
      have h21 : ⟪u2, K.starProjection x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.isOrtho_iff_inner_eq.mp hK_orth) _ (K.starProjection_apply_mem x) u2 hu2
      have h22 : ⟪u2, Z.starProjection x⟫_ℝ = ⟪u2, x⟫_ℝ := by
        rw [← Submodule.inner_starProjection_left_eq_right Z,
          Submodule.starProjection_eq_self_iff.mpr hu2]
      rw [inner_add_left, inner_sub_right, inner_sub_right, inner_add_right, inner_add_right]
      linarith
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp Wᗮ.isOrtho_orthogonal_right.disjoint _
      (Wᗮ.sub_mem (Wᗮ.starProjection_apply_mem x) hmemWp) ?_)
    have heq : Wᗮ.starProjection x - (K.starProjection x + Z.starProjection x) =
        (x - (K.starProjection x + Z.starProjection x)) - Wᗮᗮ.starProjection x := by
      rw [(Wᗮ).starProjection_orthogonal_val x]; abel
    rw [heq]; exact Wᗮᗮ.sub_mem horth (Wᗮᗮ.starProjection_apply_mem x)
  calc
    x = W.starProjection x + Wᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    _ = _ := by rw [hPWp, hPW, starProjection_map_orthogonal_eq_sum V W x]; abel

/-- Squared-norm Pythagorean identity for any linear combination of the four-way orthogonal system:
for any coefficients `a : Fin m → ℝ`, `b : ℕ → ℝ`, `d : Fin n → ℝ`, and `z ∈ Wᗮ ⊓ Vᗮ`,
$$\left\|\sum_{j=0}^{m-1} a_j w_j^* + \sum_{j=p}^{q-1} b_j \phi_j + z +
\sum_{j=q}^{n-1} d_j v_j^*\right\|^2 =
\sum_{j=0}^{m-1} a_j^2 + \sum_{j=p}^{q-1} b_j^2 + \|z\|^2 + \sum_{j=q}^{n-1} d_j^2.$$ -/
theorem norm_sq_four_way_combination
    (a : Fin (Module.finrank ℝ W) → ℝ) (b : ℕ → ℝ) (z : H) (hz : z ∈ Wᗮ ⊓ Vᗮ)
    (d : Fin (Module.finrank ℝ V) → ℝ) :
    ‖(∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)) +
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j • ellipsoidAxis V W j) +
      z +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        d j • ((suitableRightBasis V W j : V) : H))‖ ^ 2 =
      (∑ j : Fin (Module.finrank ℝ W), a j ^ 2) +
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) +
      ‖z‖ ^ 2 +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        d j ^ 2) := by
  set S1 : H := ∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)
  set S2 : H := ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j • ellipsoidAxis V W j
  set S4 : H := ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦
      posSVCount V W ≤ (j : ℕ)), d j • ((suitableRightBasis V W j : V) : H)
  have hS1W : S1 ∈ W := Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (suitableLeftBasis V W j).2
  have hS2Wp : S2 ∈ Wᗮ := Submodule.sum_mem Wᗮ fun j hj ↦
    Wᗮ.smul_mem _ (ellipsoidAxis_mem_orthogonal V W (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2)
  have hS4Wp : S4 ∈ Wᗮ := Submodule.sum_mem Wᗮ fun j hj ↦
    Wᗮ.smul_mem _ (suitableRightBasis_mem_orthogonal_of_posSVCount_le V W
      (Finset.mem_filter.mp hj).2)
  have hS2V_W : S2 ∈ V ⊔ W := Submodule.sum_mem (V ⊔ W) fun j hj ↦ by
    rw [ellipsoidAxis_eq V W (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]
    exact Submodule.smul_mem (V ⊔ W) _ (Submodule.smul_mem (V ⊔ W) _
      (Submodule.sub_mem (V ⊔ W) (Submodule.mem_sup_left (suitableRightBasis V W _).2)
        (Submodule.mem_sup_right (W.smul_mem _ (suitableLeftBasis V W _).2))))
  have hS4V : S4 ∈ V := Submodule.sum_mem V fun j _ ↦ V.smul_mem _ (suitableRightBasis V W j).2
  have h12 : ⟪S1, S2⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hS1W hS2Wp
  have h1z : ⟪S1, z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hS1W hz.1
  have h14 : ⟪S1, S4⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hS1W hS4Wp
  have h2z : ⟪S2, z⟫_ℝ = 0 := by
    refine Submodule.inner_right_of_mem_orthogonal hS2V_W
      ((Submodule.mem_orthogonal (V ⊔ W) z).mpr fun u hu ↦ ?_)
    rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hu1 hz.2,
      Submodule.inner_right_of_mem_orthogonal hu2 hz.1, add_zero]
  have hz4 : ⟪z, S4⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hS4V hz.2
  have h24 : ⟪S2, S4⟫_ℝ = 0 := by
    simp only [S2, S4, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_ellipsoidAxis_suitableRightBasis_of_posSVCount_le V W
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 (Finset.mem_filter.mp hi).2]
    ring
  have hsplit : ‖S1 + S2 + z + S4‖ ^ 2 = ‖S1‖ ^ 2 + ‖S2‖ ^ 2 + ‖z‖ ^ 2 + ‖S4‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, h12, h1z, h14, h2z, h24, hz4]
    ring
  rw [hsplit]
  dsimp only [S1, S2, S4]
  rw [norm_sq_sum_smul_of_inner_ite _ a _
      (fun i _ j _ ↦ orthonormal_iff_ite.mp (orthonormal_coe_suitableLeftBasis V W) i j),
    norm_sq_sum_smul_of_inner_ite _ b _ (fun i hi j hj ↦
      inner_ellipsoidAxis_ellipsoidAxis V W (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
        (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2),
    norm_sq_sum_smul_of_inner_ite _ d _
      (fun i _ j _ ↦ orthonormal_iff_ite.mp (orthonormal_coe_suitableRightBasis V W) i j)]

end SuitableBases

end Papers.arxiv_1609_08821
