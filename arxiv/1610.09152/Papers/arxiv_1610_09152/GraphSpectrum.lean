module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Fracastoro, Sophie Marie Fosson,
   Enrico Magli, "Steerable Discrete Cosine Transform", arXiv:1610.09152 (v2),
   https://arxiv.org/abs/1610.09152, DOI: https://doi.org/10.1109/TIP.2016.2623489. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Graph Laplacian Spectrum and Eigenbasis Non-Uniqueness for Square Grid Graphs

Formalization of Section 2.1 and Section 2.2 of Fracastoro, Fosson, and Magli,
*Steerable Discrete Cosine Transform* (`arXiv:1610.09152v2`).

## Main declarations

- `graphFourierTransform` / `invGraphFourierTransform`: forward and inverse graph Fourier
  transforms $c = U^T f$ and $f = U c$ for an orthogonal eigenvector matrix $U$.
- `dct1DUnnorm` / `dct1DBasis` / `pathEigenvalue`: 1D-DCT-II basis vectors and path-graph
  Laplacian eigenvalues $\lambda_k = 4 \sin^2(\pi k / (2n))$ of $L(\mathcal{P}_n)$, together
  with simplicity of the path-graph Laplacian spectrum and sign-uniqueness of its eigenbasis.
- `boxProdLaplacian_eigenvector` / `kronecker_eigenvector_boxProd`: Merris's product-graph
  Laplacian eigenvalue and Kronecker-product eigenvector theorem (Theorem 1).
- `gridGraph` / `dct2DBasis` / `gridEigenvalue`: square grid graph $\mathcal{P}_n \times
  \mathcal{P}_n$, 2D-DCT orthonormal eigenbasis, and eigenvalues $\lambda_{k,l} = \lambda_k +
  \lambda_l$, including symmetry $\lambda_{k,l} = \lambda_{l,k}$ and anti-diagonal multiplicity
  $\lambda_{k,n-k} = 4$.
- `dct2D_not_unique_eigenbasis`: proof that for $n \ge 2$ the 2D-DCT is not the unique
  orthonormal eigenbasis of $L(\mathcal{P}_n \times \mathcal{P}_n)$ (Section 2.2, Proposition 1).

## Source correspondence

- `predef.tex` lines 130–202 (Section 2, Definition 1,
  Equations (1)–(3), Theorem 1, Proposition 1).
-/

public section

namespace Papers.arxiv_1610_09152

open Matrix SimpleGraph

section GraphFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward graph Fourier transform `c = Uᵀ *ᵥ f` associated with an eigenbasis matrix `U`. -/
noncomputable def graphFourierTransform (U : Matrix ι ι ℝ) (f : ι → ℝ) : ι → ℝ :=
  Uᵀ *ᵥ f

/-- Inverse graph Fourier transform `f = U *ᵥ c` associated with an eigenbasis matrix `U`. -/
noncomputable def invGraphFourierTransform (U : Matrix ι ι ℝ) (c : ι → ℝ) : ι → ℝ :=
  U *ᵥ c

/-- Inversion identity `U *ᵥ (Uᵀ *ᵥ f) = f` whenever the eigenbasis matrix `U` has orthonormal
columns (`U * Uᵀ = 1`). -/
theorem invGraphFourierTransform_graphFourierTransform {U : Matrix ι ι ℝ}
    (hU : U * Uᵀ = 1) (f : ι → ℝ) :
    invGraphFourierTransform U (graphFourierTransform U f) = f := by
  simp [invGraphFourierTransform, graphFourierTransform, Matrix.mulVec_mulVec, hU]

/-- Forward-after-inverse identity `Uᵀ *ᵥ (U *ᵥ c) = c` when `Uᵀ * U = 1`. -/
theorem graphFourierTransform_invGraphFourierTransform {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (c : ι → ℝ) :
    graphFourierTransform U (invGraphFourierTransform U c) = c := by
  simp [invGraphFourierTransform, graphFourierTransform, Matrix.mulVec_mulVec, hU]

end GraphFourier

section PathDCT1D

/-- Unnormalized 1D-DCT-II basis vectors `v^{(k)}_j = cos(π k (j + 1/2) / n)` on `Fin n`. -/
noncomputable def dct1DUnnorm (n : ℕ) (k j : Fin n) : ℝ :=
  Real.cos (Real.pi * (k : ℝ) / (n : ℝ) * ((j : ℝ) + 1 / 2))

/-- Path-graph Laplacian eigenvalues `λ_k = 4 sin²(π k / (2n))`. -/
noncomputable def pathEigenvalue (n k : ℕ) : ℝ :=
  SimpleGraph.pathLaplacianEigenvalue n k

/-- Definitional formula `pathEigenvalue n k = 4 * sin²(π k / (2n))`. -/
theorem pathEigenvalue_def (n k : ℕ) :
    pathEigenvalue n k = 4 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ))) ^ 2 :=
  SimpleGraph.pathLaplacianEigenvalue_def n k

/-- Orthonormal 1D-DCT-II eigenbasis of `(pathGraph n).lapMatrix ℝ`. -/
noncomputable def dct1DBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  SimpleGraph.pathLaplacianBasis n

/-- Each 1D-DCT basis vector is an eigenvector of `L(𝒫_n)` with eigenvalue `pathEigenvalue n k`. -/
theorem lapMatrix_mulVec_dct1DBasis (n : ℕ) (k : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ ⇑(dct1DBasis n k) =
      pathEigenvalue n k • ⇑(dct1DBasis n k) :=
  SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis n k

private noncomputable def dct1DScale (n : ℕ) (k : Fin n) : ℝ :=
  if k.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)

private lemma dct1DUnnorm_eq_scale_mul_dct1DBasis {n : ℕ} (hn : 0 < n) (k j : Fin n) :
    dct1DUnnorm n k j = dct1DScale n k * dct1DBasis n k j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  simp only [dct1DUnnorm, dct1DScale, dct1DBasis, SimpleGraph.pathLaplacianBasis_apply]
  split_ifs with hk
  · rw [hk]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero, one_div]
    exact (mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos)).symm
  · have harg :
        Real.pi * (k : ℝ) / (n : ℝ) * ((j : ℝ) + 1 / 2) =
          Real.pi * (k : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) := by
      field_simp
    have hsqrt : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 / (n : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp
      rw [h1, Real.sqrt_one]
    rw [harg, ← mul_assoc, hsqrt, one_mul]

/-- The unnormalized 1D-DCT-II vectors `v^{(k)}` satisfy `L(𝒫_n) v^{(k)} = λ_k v^{(k)}`. -/
theorem lapMatrix_mulVec_dct1DUnnorm {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ dct1DUnnorm n k =
      pathEigenvalue n k • dct1DUnnorm n k := by
  have hvec : dct1DUnnorm n k = dct1DScale n k • ⇑(dct1DBasis n k) := by
    ext j
    simp [dct1DUnnorm_eq_scale_mul_dct1DBasis hn k j]
  rw [hvec, Matrix.mulVec_smul, lapMatrix_mulVec_dct1DBasis, smul_comm]

/-- Distinct mode indices `k₁, k₂ ∈ Fin n` produce strictly distinct eigenvalues of `L(𝒫_n)`. -/
theorem pathEigenvalue_strictMono_fin (n : ℕ) :
    StrictMono (fun k : Fin n ↦ pathEigenvalue n k.val) := by
  intro k₁ k₂ hk
  dsimp only
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 k₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [pathEigenvalue_def, pathEigenvalue_def]
  have hθ₁_nonneg : 0 ≤ Real.pi * (k₁ : ℝ) / (2 * (n : ℝ)) := by positivity
  have hθ₂_lt : Real.pi * (k₂ : ℝ) / (2 * (n : ℝ)) < Real.pi / 2 := by
    have hk2 : (k₂ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k₂.isLt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_lt :
      Real.pi * (k₁ : ℝ) / (2 * (n : ℝ)) < Real.pi * (k₂ : ℝ) / (2 * (n : ℝ)) := by
    have hk12 : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hk12 Real.pi_pos) (by positivity)
  have hsin_lt :
      Real.sin (Real.pi * (k₁ : ℝ) / (2 * (n : ℝ))) <
        Real.sin (Real.pi * (k₂ : ℝ) / (2 * (n : ℝ))) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hθ₂_lt.le hθ_lt
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (k₁ : ℝ) / (2 * (n : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nonneg (by linarith [Real.pi_pos])
  have hsq :
      Real.sin (Real.pi * (k₁ : ℝ) / (2 * (n : ℝ))) ^ 2 <
        Real.sin (Real.pi * (k₂ : ℝ) / (2 * (n : ℝ))) ^ 2 := by
    nlinarith
  linarith

/-- Every eigenvalue of `L(𝒫_n)` has multiplicity 1: `λ_{k₁} = λ_{k₂} ↔ k₁ = k₂`. -/
theorem pathEigenvalue_fin_inj (n : ℕ) {k₁ k₂ : Fin n} :
    pathEigenvalue n k₁.val = pathEigenvalue n k₂.val ↔ k₁ = k₂ :=
  (pathEigenvalue_strictMono_fin n).injective.eq_iff

/-- Uniqueness of the 1D-DCT eigenbasis up to sign: any unit vector `w` with eigenvalue
`pathEigenvalue n k` equals `± dct1DBasis n k`. -/
theorem eq_or_eq_neg_dct1DBasis_of_eigenvector (n : ℕ) (k : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) (hw_norm : ‖w‖ = 1)
    (hw_eig : (pathGraph n).lapMatrix ℝ *ᵥ ⇑w = pathEigenvalue n k • ⇑w) :
    w = dct1DBasis n k ∨ w = -dct1DBasis n k := by
  have hcoeff : ∀ j : Fin n, j ≠ k → inner ℝ (dct1DBasis n j) w = 0 := by
    intro j hjk
    have hsymm : ((pathGraph n).lapMatrix ℝ).IsSymm :=
      SimpleGraph.isSymm_lapMatrix ℝ (pathGraph n)
    have h1 :
        dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ ⇑(dct1DBasis n j)) ⇑w =
          pathEigenvalue n j.val * dotProduct ⇑(dct1DBasis n j) ⇑w := by
      rw [lapMatrix_mulVec_dct1DBasis, smul_dotProduct, smul_eq_mul]
    have h2 :
        dotProduct ⇑(dct1DBasis n j) ((pathGraph n).lapMatrix ℝ *ᵥ ⇑w) =
          pathEigenvalue n k.val * dotProduct ⇑(dct1DBasis n j) ⇑w := by
      rw [hw_eig, dotProduct_smul, smul_eq_mul]
    have h12 :
        dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ ⇑(dct1DBasis n j)) ⇑w =
          dotProduct ⇑(dct1DBasis n j) ((pathGraph n).lapMatrix ℝ *ᵥ ⇑w) := by
      calc
        dotProduct ((pathGraph n).lapMatrix ℝ *ᵥ ⇑(dct1DBasis n j)) ⇑w
            = dotProduct ⇑w ((pathGraph n).lapMatrix ℝ *ᵥ ⇑(dct1DBasis n j)) := dotProduct_comm _ _
        _ = dotProduct (⇑w ᵥ* (pathGraph n).lapMatrix ℝ) ⇑(dct1DBasis n j) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (((pathGraph n).lapMatrix ℝ)ᵀ *ᵥ ⇑w) ⇑(dct1DBasis n j) := by
            rw [Matrix.mulVec_transpose]
        _ = dotProduct ⇑(dct1DBasis n j) ((pathGraph n).lapMatrix ℝ *ᵥ ⇑w) := by
            rw [hsymm.eq, dotProduct_comm]
    have hdiff :
        (pathEigenvalue n j.val - pathEigenvalue n k.val) *
          dotProduct ⇑(dct1DBasis n j) ⇑w = 0 := by
      linarith
    have hne : pathEigenvalue n j.val - pathEigenvalue n k.val ≠ 0 :=
      sub_ne_zero.mpr (mt (pathEigenvalue_fin_inj n).mp hjk)
    have hdot0 : dotProduct ⇑(dct1DBasis n j) ⇑w = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa [dotProduct_comm] using hdot0
  have hw_eq : w = inner ℝ (dct1DBasis n k) w • dct1DBasis n k := by
    have hrepr : ∀ j : Fin n, ((dct1DBasis n).repr w).ofLp j = inner ℝ (dct1DBasis n j) w :=
      fun j ↦ OrthonormalBasis.repr_apply_apply (dct1DBasis n) w j
    conv_lhs => rw [← (dct1DBasis n).sum_repr w]
    simp_rw [hrepr]
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
    simp [hcoeff j hjk]
  have habs : |inner ℝ (dct1DBasis n k) w| = 1 := by
    have hnorm := congrArg norm hw_eq
    rw [hw_norm, norm_smul, Real.norm_eq_abs, (dct1DBasis n).orthonormal.1 k, mul_one] at hnorm
    exact hnorm.symm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hpos | hneg
  · left; rw [hw_eq, hpos, one_smul]
  · right; rw [hw_eq, hneg, neg_one_smul]

end PathDCT1D

section ProductLaplacian

/-- Merris's product-graph Laplacian theorem (Theorem 1): for orthonormal
eigenbases `b₁` of `L(G₁)` with eigenvalues `lam₁` and `b₂` of `L(G₂)` with eigenvalues `lam₂`,
the tensor-product basis vector `boxProdOrthonormalBasis b₁ b₂ (i, j)` is an eigenvector of
`L(G₁ □ G₂)` with eigenvalue `lam₁ i + lam₂ j`. -/
theorem boxProdLaplacian_eigenvector {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁)} {lam₁ : ι₁ → ℝ}
    {b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)} {lam₂ : ι₂ → ℝ}
    (hb₁ : ∀ i, G₁.lapMatrix ℝ *ᵥ ⇑(b₁ i) = lam₁ i • ⇑(b₁ i))
    (hb₂ : ∀ j, G₂.lapMatrix ℝ *ᵥ ⇑(b₂ j) = lam₂ j • ⇑(b₂ j))
    (i : ι₁) (j : ι₂) :
    (G₁.boxProd G₂).lapMatrix ℝ *ᵥ ⇑(SimpleGraph.boxProdOrthonormalBasis b₁ b₂ (i, j)) =
      (lam₁ i + lam₂ j) • ⇑(SimpleGraph.boxProdOrthonormalBasis b₁ b₂ (i, j)) :=
  SimpleGraph.lapMatrix_mulVec_boxProdOrthonormalBasis hb₁ hb₂ (i, j)

private lemma lapMatrix_mulVec_sum_ite {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W → ℝ) (w : W) :
    (H.lapMatrix ℝ *ᵥ u) w = ∑ z : W, if H.Adj w z then (u w - u z) else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  simp

/-- Kronecker-product formulation of Theorem 1: if `v₁` is an
eigenvector of `L(G₁)` with eigenvalue `μ₁` and `v₂` is an eigenvector of `L(G₂)` with eigenvalue
`μ₂`, then their Kronecker product `x ↦ v₁ x.1 * v₂ x.2` (corresponding to the column of
`Matrix.replicateCol Unit v₁ ⊗ₖ Matrix.replicateCol Unit v₂`) is an eigenvector of
`L(G₁ □ G₂)` with eigenvalue `μ₁ + μ₂`. -/
theorem kronecker_eigenvector_boxProd {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {v₁ : V₁ → ℝ} {v₂ : V₂ → ℝ} {μ₁ μ₂ : ℝ}
    (hv₁ : G₁.lapMatrix ℝ *ᵥ v₁ = μ₁ • v₁)
    (hv₂ : G₂.lapMatrix ℝ *ᵥ v₂ = μ₂ • v₂) :
    (G₁.boxProd G₂).lapMatrix ℝ *ᵥ
        (fun x : V₁ × V₂ ↦
          Matrix.kronecker (Matrix.replicateCol Unit v₁) (Matrix.replicateCol Unit v₂) x
            ((default : Unit), (default : Unit))) =
      (μ₁ + μ₂) •
        (fun x : V₁ × V₂ ↦
          Matrix.kronecker (Matrix.replicateCol Unit v₁) (Matrix.replicateCol Unit v₂) x
            ((default : Unit), (default : Unit))) := by
  have hkron : ∀ x : V₁ × V₂,
      Matrix.kronecker (Matrix.replicateCol Unit v₁) (Matrix.replicateCol Unit v₂) x
        ((default : Unit), (default : Unit)) = v₁ x.1 * v₂ x.2 := by
    rintro ⟨a, b⟩
    simp
  simp_rw [hkron]
  ext ⟨x₁, x₂⟩
  have h_adj : ∀ y₁ y₂,
      (G₁.boxProd G₂).Adj (x₁, x₂) (y₁, y₂) ↔
        (G₁.Adj x₁ y₁ ∧ x₂ = y₂) ∨ (x₁ = y₁ ∧ G₂.Adj x₂ y₂) :=
    fun _ _ ↦ SimpleGraph.boxProd_adj.trans (or_congr_right and_comm)
  rw [lapMatrix_mulVec_sum_ite]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsplit :
      (∑ y : V₁ × V₂,
        if (G₁.boxProd G₂).Adj (x₁, x₂) y then (v₁ x₁ * v₂ x₂ - v₁ y.1 * v₂ y.2) else 0) =
      (∑ y₁ : V₁, if G₁.Adj x₁ y₁ then (v₁ x₁ * v₂ x₂ - v₁ y₁ * v₂ x₂) else 0) +
      (∑ y₂ : V₂, if G₂.Adj x₂ y₂ then (v₁ x₁ * v₂ x₂ - v₁ x₁ * v₂ y₂) else 0) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ y₁ : V₁,
        (∑ y₂ : V₂, if (G₁.boxProd G₂).Adj (x₁, x₂) (y₁, y₂)
          then (v₁ x₁ * v₂ x₂ - v₁ y₁ * v₂ y₂) else 0) =
        (if G₁.Adj x₁ y₁ then (v₁ x₁ * v₂ x₂ - v₁ y₁ * v₂ x₂) else 0) +
        (if x₁ = y₁ then ∑ y₂ : V₂, if G₂.Adj x₂ y₂ then (v₁ x₁ * v₂ x₂ - v₁ x₁ * v₂ y₂) else 0
          else 0) := by
      intro y₁
      by_cases hxy₁ : x₁ = y₁
      · subst hxy₁
        have hnadj : ¬ G₁.Adj x₁ x₁ := G₁.loopless.irrefl x₁
        simp only [hnadj, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        simp
      · simp only [hxy₁, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single x₂]
        · simp [hxy₁]
        · intro y₂ _ hy₂
          have hne2 : x₂ ≠ y₂ := hy₂.symm
          simp [hxy₁, hne2]
        · intro hx₂; exact False.elim (hx₂ (Finset.mem_univ x₂))
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x₁]
    · simp
    · intro y₁ _ hy₁; simp [hy₁.symm]
    · intro hx₁; exact False.elim (hx₁ (Finset.mem_univ x₁))
  rw [hsplit]
  have h1 :
      (∑ y₁ : V₁, if G₁.Adj x₁ y₁ then (v₁ x₁ * v₂ x₂ - v₁ y₁ * v₂ x₂) else 0) =
        μ₁ * v₁ x₁ * v₂ x₂ := by
    calc
      (∑ y₁ : V₁, if G₁.Adj x₁ y₁ then (v₁ x₁ * v₂ x₂ - v₁ y₁ * v₂ x₂) else 0)
          = (∑ y₁ : V₁, if G₁.Adj x₁ y₁ then (v₁ x₁ - v₁ y₁) else 0) * v₂ x₂ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            split_ifs <;> ring
      _ = (G₁.lapMatrix ℝ *ᵥ v₁) x₁ * v₂ x₂ := by
            rw [lapMatrix_mulVec_sum_ite]
      _ = μ₁ * v₁ x₁ * v₂ x₂ := by rw [hv₁]; rfl
  have h2 :
      (∑ y₂ : V₂, if G₂.Adj x₂ y₂ then (v₁ x₁ * v₂ x₂ - v₁ x₁ * v₂ y₂) else 0) =
        v₁ x₁ * (μ₂ * v₂ x₂) := by
    calc
      (∑ y₂ : V₂, if G₂.Adj x₂ y₂ then (v₁ x₁ * v₂ x₂ - v₁ x₁ * v₂ y₂) else 0)
          = v₁ x₁ * ∑ y₂ : V₂, if G₂.Adj x₂ y₂ then (v₂ x₂ - v₂ y₂) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            split_ifs <;> ring
      _ = v₁ x₁ * (G₂.lapMatrix ℝ *ᵥ v₂) x₂ := by
            rw [lapMatrix_mulVec_sum_ite]
      _ = v₁ x₁ * (μ₂ * v₂ x₂) := by rw [hv₂]; rfl
  rw [h1, h2]
  ring

end ProductLaplacian

section SquareGridSpectrum

/-- Square grid graph `𝒫_n × 𝒫_n` on `Fin n × Fin n` vertices. -/
abbrev gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (pathGraph n).boxProd (pathGraph n)

/-- 2D-DCT orthonormal eigenbasis of `L(𝒫_n × 𝒫_n)` indexed by `(k, l) : Fin n × Fin n`. -/
noncomputable def dct2DBasis (n : ℕ) :
    OrthonormalBasis (Fin n × Fin n) ℝ (EuclideanSpace ℝ (Fin n × Fin n)) :=
  SimpleGraph.boxProdOrthonormalBasis (dct1DBasis n) (dct1DBasis n)

/-- Coordinate formula `(dct2DBasis n (k, l)) (x, y) = dct1DBasis n k x * dct1DBasis n l y`. -/
@[simp, grind =]
theorem dct2DBasis_apply (n : ℕ) (k l x y : Fin n) :
    dct2DBasis n (k, l) (x, y) =
      (dct1DBasis n k : Fin n → ℝ) x * (dct1DBasis n l : Fin n → ℝ) y :=
  SimpleGraph.boxProdOrthonormalBasis_apply (dct1DBasis n) (dct1DBasis n) (k, l) (x, y)

/-- Laplacian eigenvalues `λ_{k,l} = λ_k + λ_l` of `L(𝒫_n × 𝒫_n)`. -/
noncomputable def gridEigenvalue (n k l : ℕ) : ℝ :=
  pathEigenvalue n k + pathEigenvalue n l

/-- Each 2D-DCT basis vector `v^{(k,l)}` is an eigenvector of `L(𝒫_n × 𝒫_n)` with eigenvalue
`λ_{k,l} = λ_k + λ_l`. -/
theorem lapMatrix_mulVec_dct2DBasis (n : ℕ) (k l : Fin n) :
    (gridGraph n).lapMatrix ℝ *ᵥ ⇑(dct2DBasis n (k, l)) =
      gridEigenvalue n k.val l.val • ⇑(dct2DBasis n (k, l)) :=
  boxProdLaplacian_eigenvector (lapMatrix_mulVec_dct1DBasis n) (lapMatrix_mulVec_dct1DBasis n) k l

/-- Symmetry of the 2D grid eigenvalues: `λ_{k,l} = λ_{l,k}`. -/
theorem gridEigenvalue_symm (n k l : ℕ) :
    gridEigenvalue n k l = gridEigenvalue n l k :=
  add_comm _ _

/-- Anti-diagonal multiplicity identity (`predef.tex:199`): for `1 ≤ n` and `k ≤ n`,
`λ_{k, n-k} = 4`. -/
theorem gridEigenvalue_antiDiag {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    gridEigenvalue n k (n - k) = 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [gridEigenvalue, pathEigenvalue_def, pathEigenvalue_def]
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hangle :
      Real.pi * ((n - k : ℕ) : ℝ) / (2 * (n : ℝ)) =
        Real.pi / 2 - Real.pi * (k : ℝ) / (2 * (n : ℝ)) := by
    rw [hcast]
    field_simp
  rw [hangle, Real.sin_pi_div_two_sub]
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (2 * (n : ℝ)))
  linarith

/-- Diagonal eigenvalues `λ_{k,k}` are injective in `k ∈ Fin n`. -/
theorem gridEigenvalue_diag_fin_inj (n : ℕ) {k₁ k₂ : Fin n} :
    gridEigenvalue n k₁.val k₁.val = gridEigenvalue n k₂.val k₂.val ↔ k₁ = k₂ := by
  simp only [gridEigenvalue]
  constructor
  · intro h
    have h1 : pathEigenvalue n k₁.val = pathEigenvalue n k₂.val := by linarith
    exact (pathEigenvalue_fin_inj n).mp h1
  · intro h; rw [h]

/-- A diagonal eigenvalue `λ_{k,k}` equals `4` if and only if `2 * k = n` (occurring iff `n` is
even, at `k = n / 2`). -/
theorem gridEigenvalue_diag_eq_four_iff {n : ℕ} (hn : 0 < n) (k : Fin n) :
    gridEigenvalue n k.val k.val = 4 ↔ 2 * k.val = n := by
  rcases k with ⟨k, hk⟩
  dsimp only
  constructor
  · intro h
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp [gridEigenvalue, pathEigenvalue_def] at h
    by_contra hne
    by_cases hlt : k < n - k
    · have h1 : pathEigenvalue n k < pathEigenvalue n (n - k) :=
        pathEigenvalue_strictMono_fin n (a := ⟨k, hk⟩) (b := ⟨n - k, by omega⟩)
          (Fin.mk_lt_mk.mpr hlt)
      have h2 := gridEigenvalue_antiDiag (n := n) (k := k) (by omega) (by omega)
      simp only [gridEigenvalue] at h h2
      linarith
    · have hgt : n - k < k := by omega
      have h1 : pathEigenvalue n (n - k) < pathEigenvalue n k :=
        pathEigenvalue_strictMono_fin n (a := ⟨n - k, by omega⟩) (b := ⟨k, hk⟩)
          (Fin.mk_lt_mk.mpr hgt)
      have h2 := gridEigenvalue_antiDiag (n := n) (k := k) (by omega) (by omega)
      simp only [gridEigenvalue] at h h2
      linarith
  · intro h2k
    have hk_eq : n - k = k := by omega
    have hanti := gridEigenvalue_antiDiag (n := n) (k := k) (by omega) (by omega)
    simpa [hk_eq] using hanti

/-- Auxiliary rotated basis of `EuclideanSpace ℝ (Fin n × Fin n)` obtained by rotating the pair
`(v^{(0,1)}, v^{(1,0)})` by `π / 4` and fixing all other 2D-DCT basis vectors. -/
private noncomputable def rotatedPiFourthBasis {n : ℕ} (hn : 2 ≤ n) :
    OrthonormalBasis (Fin n × Fin n) ℝ (EuclideanSpace ℝ (Fin n × Fin n)) := by
  let p01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let c : ℝ := Real.sqrt 2 / 2
  let f : (Fin n × Fin n) → EuclideanSpace ℝ (Fin n × Fin n) := fun p ↦
    if p = p01 then c • dct2DBasis n p01 + c • dct2DBasis n p10
    else if p = p10 then (-c) • dct2DBasis n p01 + c • dct2DBasis n p10
    else dct2DBasis n p
  have hpne : p01 ≠ p10 := by
    intro h
    have := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h
    simp [p01, p10] at this
  have hc2 : c * c = 1 / 2 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hortho : Orthonormal ℝ f := by
    have hb := (dct2DBasis n).orthonormal
    rw [orthonormal_iff_ite] at hb ⊢
    intro p q
    by_cases hp1 : p = p01
    · have hfp : f p = c • dct2DBasis n p01 + c • dct2DBasis n p10 := by simp [f, hp1]
      by_cases hq1 : q = p01
      · have hfq : f q = c • dct2DBasis n p01 + c • dct2DBasis n p10 := by simp [f, hq1]
        have hpq : p = q := hp1.trans hq1.symm
        rw [hfp, hfq, hpq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hb, hpne, hpne.symm, ↓reduceIte]
        linarith
      · by_cases hq2 : q = p10
        · have hfq : f q = (-c) • dct2DBasis n p01 + c • dct2DBasis n p10 := by
            simp [f, hq2, hpne.symm]
          have hpq : p ≠ q := by rw [hp1, hq2]; exact hpne
          rw [hfp, hfq]
          simp only [hpq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hb, hpne, hpne.symm, ↓reduceIte]
          linarith
        · have hfq : f q = dct2DBasis n q := by simp [f, hq1, hq2]
          have hpq : p ≠ q := by rw [hp1]; exact Ne.symm hq1
          rw [hfp, hfq]
          simp only [hpq, inner_add_left, inner_smul_left, RCLike.conj_to_real, hb,
            Ne.symm hq1, Ne.symm hq2, ↓reduceIte]
          ring
    · by_cases hp2 : p = p10
      · have hfp : f p = (-c) • dct2DBasis n p01 + c • dct2DBasis n p10 := by
          simp [f, hp2, hpne.symm]
        by_cases hq1 : q = p01
        · have hfq : f q = c • dct2DBasis n p01 + c • dct2DBasis n p10 := by simp [f, hq1]
          have hpq : p ≠ q := by rw [hp2, hq1]; exact hpne.symm
          rw [hfp, hfq]
          simp only [hpq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hb, hpne, hpne.symm, ↓reduceIte]
          linarith
        · by_cases hq2 : q = p10
          · have hfq : f q = (-c) • dct2DBasis n p01 + c • dct2DBasis n p10 := by
              simp [f, hq2, hpne.symm]
            have hpq : p = q := hp2.trans hq2.symm
            rw [hfp, hfq, hpq]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hb, hpne, hpne.symm, ↓reduceIte]
            linarith
          · have hfq : f q = dct2DBasis n q := by simp [f, hq1, hq2]
            have hpq : p ≠ q := by rw [hp2]; exact Ne.symm hq2
            rw [hfp, hfq]
            simp only [hpq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              hb, Ne.symm hq1, Ne.symm hq2, ↓reduceIte]
            ring
      · have hfp : f p = dct2DBasis n p := by simp [f, hp1, hp2]
        by_cases hq1 : q = p01
        · have hfq : f q = c • dct2DBasis n p01 + c • dct2DBasis n p10 := by simp [f, hq1]
          have hpq : p ≠ q := by rw [hq1]; exact hp1
          rw [hfp, hfq]
          simp only [hpq, inner_add_right, inner_smul_right, hb, hp1, hp2, ↓reduceIte]
          ring
        · by_cases hq2 : q = p10
          · have hfq : f q = (-c) • dct2DBasis n p01 + c • dct2DBasis n p10 := by
              simp [f, hq2, hpne.symm]
            have hpq : p ≠ q := by rw [hq2]; exact hp2
            rw [hfp, hfq]
            simp only [hpq, inner_add_right, inner_smul_right, hb, hp1, hp2, ↓reduceIte]
            ring
          · have hfq : f q = dct2DBasis n q := by simp [f, hq1, hq2]
            rw [hfp, hfq, hb]
  exact OrthonormalBasis.mk hortho
    (hortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- **Proposition 1 (Section 2.2)** (`predef.tex:201-202`): for any `n ≥ 2`, the 2D-DCT is not the
unique orthonormal eigenbasis of the Laplacian `L(𝒫_n × 𝒫_n)`. Specifically, there exists an
orthonormal eigenbasis `b'` of `L(𝒫_n × 𝒫_n)` whose first rotated vector `b' (0, 1)` is not a
scalar multiple of any 2D-DCT basis vector `dct2DBasis n q`. -/
theorem dct2D_not_unique_eigenbasis {n : ℕ} (hn : 2 ≤ n) :
    ∃ (b' : OrthonormalBasis (Fin n × Fin n) ℝ (EuclideanSpace ℝ (Fin n × Fin n)))
      (μ : Fin n × Fin n → ℝ),
      (∀ p, (gridGraph n).lapMatrix ℝ *ᵥ ⇑(b' p) = μ p • ⇑(b' p)) ∧
      (∀ (q : Fin n × Fin n) (s : ℝ),
        b' (⟨0, by omega⟩, ⟨1, by omega⟩) ≠ s • dct2DBasis n q) := by
  let p01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let b' := rotatedPiFourthBasis hn
  refine ⟨b', fun p ↦ gridEigenvalue n p.1.val p.2.val, ?_, ?_⟩
  · intro p
    have hb'_apply :
        b' p =
          if p = p01 then (Real.sqrt 2 / 2) • dct2DBasis n p01 +
              (Real.sqrt 2 / 2) • dct2DBasis n p10
          else if p = p10 then (-(Real.sqrt 2 / 2)) • dct2DBasis n p01 +
              (Real.sqrt 2 / 2) • dct2DBasis n p10
          else dct2DBasis n p := by
      simp [b', rotatedPiFourthBasis, OrthonormalBasis.coe_mk, p01, p10]
    rw [hb'_apply]
    split_ifs with hp1 hp2
    · subst hp1
      have heig01 := lapMatrix_mulVec_dct2DBasis n p01.1 p01.2
      have heig10 := lapMatrix_mulVec_dct2DBasis n p10.1 p10.2
      have hlam : gridEigenvalue n p10.1.val p10.2.val = gridEigenvalue n p01.1.val p01.2.val :=
        gridEigenvalue_symm n 1 0
      rw [hlam] at heig10
      ext x
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        heig01, heig10, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · subst hp2
      have heig01 := lapMatrix_mulVec_dct2DBasis n p01.1 p01.2
      have heig10 := lapMatrix_mulVec_dct2DBasis n p10.1 p10.2
      have hlam : gridEigenvalue n p01.1.val p01.2.val = gridEigenvalue n p10.1.val p10.2.val :=
        gridEigenvalue_symm n 0 1
      rw [hlam] at heig01
      ext x
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        heig01, heig10, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · exact lapMatrix_mulVec_dct2DBasis n p.1 p.2
  · intro q s h
    have hb01 :
        b' p01 = (Real.sqrt 2 / 2) • dct2DBasis n p01 +
          (Real.sqrt 2 / 2) • dct2DBasis n p10 := by
      simp only [b', rotatedPiFourthBasis, OrthonormalBasis.coe_mk]
      rfl
    have hpne : p01 ≠ p10 := by
      intro heq
      have := congrArg (fun r : Fin n × Fin n ↦ r.1.val) heq
      simp [p01, p10] at this
    have hb := (dct2DBasis n).orthonormal
    rw [orthonormal_iff_ite] at hb
    have hinner1 := congrArg (inner ℝ (dct2DBasis n p01)) (hb01.symm.trans h)
    have hinner2 := congrArg (inner ℝ (dct2DBasis n p10)) (hb01.symm.trans h)
    simp only [inner_add_right, inner_smul_right, hb, hpne, hpne.symm, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at hinner1 hinner2
    have hc_pos : 0 < Real.sqrt 2 / 2 := by positivity
    by_cases hq1 : p01 = q
    · subst hq1
      simp only [hpne.symm, ↓reduceIte, mul_zero] at hinner2
      linarith
    · simp only [hq1, ↓reduceIte, mul_zero] at hinner1
      linarith

end SquareGridSpectrum

end Papers.arxiv_1610_09152
