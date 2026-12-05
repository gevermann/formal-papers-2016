module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Frame for Alternating Minimization Algorithms (Sections 1–2)

Formalizes the two-block composite model Eq. (1), properties and quadratic/matrix examples of the
Bregman distance (Proposition 1), the Bregman alternating minimization frame (Algorithm 1), and its
exact reductions to Alternating Minimization (`AM`), Proximal Linearized Alternating Minimization
(`PLAM`), Augmented Alternating Minimization (`AAM`), and hybrid `AM-PLAM` (Section 1).

## Main declarations

- `Papers.arxiv_1605_08290.twoBlockCompositeObj`: objective
  $\Phi(y, z) = f(y) + H(y, z) + g(z)$ on `WithLp 2 (E₁ × E₂)`.
- `Papers.arxiv_1605_08290.bregmanDivergence_nonneg_of_convexOn`,
  `Papers.arxiv_1605_08290.convexOn_bregmanDivergence`,
  `Papers.arxiv_1605_08290.bregmanDivergence_ge_half_mul_norm_sq_of_strongConvexOn`:
  Proposition 1 (nonnegativity, vanishing on the diagonal, first-argument convexity, and
  strong-convexity quadratic lower bound).
- `Papers.arxiv_1605_08290.bregmanDivergence_norm_sq`,
  `Papers.arxiv_1605_08290.bregmanDivergence_quadForm_euclidean`,
  `Papers.arxiv_1605_08290.exists_sqrt_bregmanDivergence_quadForm_euclidean`:
  Euclidean squared-norm and positive semidefinite quadratic-form Bregman identities.
- `Papers.arxiv_1605_08290.IsBregmanAMSeq`, `Papers.arxiv_1605_08290.IsAMSeq`,
  `Papers.arxiv_1605_08290.IsPLAMSeq`, `Papers.arxiv_1605_08290.IsAAMSeq`,
  `Papers.arxiv_1605_08290.IsAMPLAMSeq`: Bregman frame and classical/hybrid schemes.
- `Papers.arxiv_1605_08290.isBregmanAMSeq_zero_iff_isAMSeq`,
  `Papers.arxiv_1605_08290.isBregmanAMSeq_plam_iff_isPLAMSeq`,
  `Papers.arxiv_1605_08290.isBregmanAMSeq_aam_iff_isAAMSeq`,
  `Papers.arxiv_1605_08290.isBregmanAMSeq_amplam_iff_isAMPLAMSeq`:
  unification theorems and convexity/Lipschitz-gradient verification for `PLAM` kernels.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Sections 1–2):
  - Eq. (1) (lines 37–40): `twoBlockCompositeObj`.
  - `AM`, `PLAM`, `AAM`, and hybrid `AM-PLAM` (lines 42–66):
    `IsAMSeq`, `IsPLAMSeq`, `IsAAMSeq`, `IsAMPLAMSeq`.
  - Bregman distance and quadratic/PSD examples (Eq. (3), lines 75–78):
    `bregmanDivergence_eq_sub_inner_gradient`, `bregmanDivergence_norm_sq`,
    `bregmanDivergence_quadForm_euclidean`, `exists_sqrt_bregmanDivergence_quadForm_euclidean`.
  - Proposition 1 (lines 79–87): `bregmanDivergence_nonneg_of_convexOn`,
    `Optimization.bregmanDivergence_self`, `convexOn_bregmanDivergence`,
    `bregmanDivergence_ge_half_mul_norm_sq_of_strongConvexOn`.
  - Algorithm 1 (lines 98–134) and reductions:
    `IsBregmanAMSeq`, `isBregmanAMSeq_zero_iff_isAMSeq`, `strongConvexOn_plamKernel`,
    `convexOn_plamKernel`, `lipschitz_gradient_plamKernel`, `isBregmanAMSeq_plam_iff_isPLAMSeq`,
    `isBregmanAMSeq_aam_iff_isAAMSeq`, `isBregmanAMSeq_amplam_iff_isAMPLAMSeq`.

## Formalization notes

None for the definitions and propositions in Sections 1–2; minor notation typos in the source
(e.g., $\nabla\phi^k$ misprinted as $\psi^k/\phi^k$ in line 120, $g(y)$ for $g(z)$ in line 129,
and missing parentheses/subscript in lines 90, 94) are rendered cleanly in the formal statements.
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

namespace TauCeti
export PaperLib.Optimization (omegaLimitSet mem_omegaLimitSet_iff_exists_subseq
  mem_omegaLimitSet_of_tendsto summable_norm_sub_and_tendsto_of_kl_descent)
end TauCeti

open Filter Matrix Optimization Set
open scoped InnerProductSpace Matrix

/-! ### Two-Block Composite Objective (Eq. (1)) -/

section CompositeModel

variable {E₁ E₂ : Type*}

/-- Two-block composite objective $\Phi(y, z) = f(y) + H(y, z) + g(z)$ on `WithLp 2 (E₁ × E₂)`.
-/
noncomputable def twoBlockCompositeObj (f : E₁ → EReal) (H : E₁ × E₂ → ℝ) (g : E₂ → EReal)
    (p : WithLp 2 (E₁ × E₂)) : EReal :=
  f p.fst + (H (p.fst, p.snd) : EReal) + g p.snd

/-- Definitional unfolding of `twoBlockCompositeObj`. -/
theorem twoBlockCompositeObj_def (f : E₁ → EReal) (H : E₁ × E₂ → ℝ) (g : E₂ → EReal)
    (p : WithLp 2 (E₁ × E₂)) :
    twoBlockCompositeObj f H g p = f p.fst + (H (p.fst, p.snd) : EReal) + g p.snd := rfl

/-- Evaluation formula for `twoBlockCompositeObj`. -/
@[simp, grind =]
theorem twoBlockCompositeObj_apply (f : E₁ → EReal) (H : E₁ × E₂ → ℝ) (g : E₂ → EReal)
    (y : E₁) (z : E₂) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y, z)) = f y + (H (y, z) : EReal) + g z := rfl

/-- If `f` and `g` never take `⊥`, then `twoBlockCompositeObj f H g` never takes `⊥`. -/
theorem twoBlockCompositeObj_ne_bot {f : E₁ → EReal} {H : E₁ × E₂ → ℝ} {g : E₂ → EReal}
    (hf : ∀ y, f y ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (p : WithLp 2 (E₁ × E₂)) :
    twoBlockCompositeObj f H g p ≠ ⊥ := by
  rw [twoBlockCompositeObj_def]
  exact EReal.add_ne_bot_iff.2
    ⟨EReal.add_ne_bot_iff.2 ⟨hf p.fst, EReal.coe_ne_bot _⟩, hg p.snd⟩

/-- Finiteness characterization for `twoBlockCompositeObj` when `f` and `g` never take `⊥`. -/
theorem twoBlockCompositeObj_ne_top_iff {f : E₁ → EReal} {H : E₁ × E₂ → ℝ} {g : E₂ → EReal}
    (hf : ∀ y, f y ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (p : WithLp 2 (E₁ × E₂)) :
    twoBlockCompositeObj f H g p ≠ ⊤ ↔ f p.fst ≠ ⊤ ∧ g p.snd ≠ ⊤ := by
  rw [twoBlockCompositeObj_def]
  constructor
  · intro htop
    refine ⟨fun hft ↦ htop ?_, fun hgt ↦ htop ?_⟩
    · rw [hft, EReal.top_add_coe, EReal.top_add_of_ne_bot (hg p.snd)]
    · rw [hgt, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hf p.fst, EReal.coe_ne_bot _⟩)]
  · rintro ⟨hft, hgt⟩
    exact EReal.add_ne_top (EReal.add_ne_top hft (EReal.coe_ne_top _)) hgt

end CompositeModel

/-! ### Bregman Distance Properties and Quadratic Examples (Section 2, Proposition 1) -/

section BregmanProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product gradient formula
$B_\phi(x, y) = \phi(x) - \phi(y) - \langle\nabla\phi(y), x - y\rangle$
at a point `y` of differentiability. -/
theorem bregmanDivergence_eq_sub_inner_gradient [CompleteSpace E] {φ : E → ℝ} {y : E}
    (hφ : DifferentiableAt ℝ φ y) (x : E) :
    bregmanDivergence φ x y = φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ := by
  rw [hφ.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]

/-- If `φ` is convex on `s` and Fréchet differentiable at `y ∈ s`, then
`0 ≤ bregmanDivergence φ x y` for all `x ∈ s`. -/
theorem bregmanDivergence_nonneg_of_convexOn {s : Set E} {φ : E → ℝ} {x y : E}
    (hφ : ConvexOn ℝ s φ) (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ φ y) :
    0 ≤ bregmanDivergence φ x y := by
  have hsc : StrongConvexOn s 0 φ := strongConvexOn_zero.mpr hφ
  have hge := bregmanDivergence_ge_half_mul_norm_sq hsc hx hy hdiff
  linarith

/-- For any fixed anchor `y`, if `φ` is convex on `s`, then `x ↦ bregmanDivergence φ x y` is
convex on `s`. -/
theorem convexOn_bregmanDivergence {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) (y : E) :
    ConvexOn ℝ s (fun x ↦ bregmanDivergence φ x y) := by
  have hconst : ConvexOn ℝ s (fun _ : E ↦ -φ y + (fderiv ℝ φ y) y) :=
    convexOn_const (-φ y + (fderiv ℝ φ y) y) hφ.1
  have hlin : ConvexOn ℝ s (fun x : E ↦ -(fderiv ℝ φ y) x) :=
    ConcaveOn.neg (LinearMap.concaveOn (fderiv ℝ φ y).toLinearMap hφ.1)
  have heq : (fun x ↦ bregmanDivergence φ x y) =
      fun x ↦ (φ x + (-φ y + (fderiv ℝ φ y) y)) + (-(fderiv ℝ φ y) x) := by
    ext x
    rw [bregmanDivergence_def, map_sub]
    ring
  rw [heq]
  exact (hφ.add hconst).add hlin

/-- If `φ` is `δ`-strongly convex on `s` and Fréchet differentiable at `y ∈ s`, then
`(δ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y` for all `x ∈ s`. -/
theorem bregmanDivergence_ge_half_mul_norm_sq_of_strongConvexOn {s : Set E} {φ : E → ℝ}
    {δ : ℝ} {x y : E} (hφ : StrongConvexOn s δ φ) (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : DifferentiableAt ℝ φ y) :
    δ / 2 * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y :=
  bregmanDivergence_ge_half_mul_norm_sq hφ hx hy hdiff

/-- Example: for $\phi(x) = \|x\|_2^2$, the Bregman distance is $B_\phi(x, y) = \|x - y\|_2^2$. -/
theorem bregmanDivergence_norm_sq (x y : E) :
    bregmanDivergence (fun z : E ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2 := by
  have heq : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
  ring

/-- Fréchet derivative of the Euclidean quadratic form `x ↦ dotProduct x (M *ᵥ x)` for a
symmetric real matrix `M`. -/
theorem hasFDerivAt_quadForm_euclidean {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (y : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct z.ofLp (M *ᵥ z.ofLp))
      (2 • innerSL ℝ (WithLp.toLp 2 (M *ᵥ y.ofLp))) y := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.mk
      { toFun := fun z ↦ WithLp.toLp 2 (M *ᵥ z.ofLp)
        map_add' := fun u v ↦ by ext i; simp [mulVec_add]
        map_smul' := fun c u ↦ by ext i; simp [mulVec_smul] }
      (LinearMap.continuous_of_finiteDimensional _)
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin N), ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := fun u v ↦ by
    have hdot : dotProduct u.ofLp (M *ᵥ v.ofLp) = dotProduct (M *ᵥ u.ofLp) v.ofLp := by
      rw [dotProduct_mulVec]
      nth_rw 1 [← hM.eq]
      rw [vecMul_transpose, dotProduct_comm]
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, dotProduct, mul_comm] using hdot
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct z.ofLp (M *ᵥ z.ofLp)) =
      fun z ↦ ⟪z, L z⟫_ℝ := by
    ext z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L]
    rw [dotProduct_comm]
    rfl
  rw [hfun]
  have hf := (hasFDerivAt_id y).inner ℝ (L.hasFDerivAt (x := y))
  have hclm : fderivInnerCLM ℝ (y, L y) ∘SL
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod L) =
      2 • innerSL ℝ (WithLp.toLp 2 (M *ᵥ y.ofLp)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat]
    change ⟪y, L v⟫_ℝ + ⟪v, L y⟫_ℝ = 2 * ⟪L y, v⟫_ℝ
    rw [hsym y v, real_inner_comm v (L y)]
    ring
  simpa [hclm] using hf

/-- Matrix quadratic-form Bregman distance: for a symmetric real matrix `M`,
$B_\phi(x, y) = (x - y)^\top M (x - y)$ when $\phi(x) = x^\top M x$. -/
theorem bregmanDivergence_quadForm_euclidean {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin N)) :
    bregmanDivergence (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct z.ofLp (M *ᵥ z.ofLp)) x y =
      dotProduct (x.ofLp - y.ofLp) (M *ᵥ (x.ofLp - y.ofLp)) := by
  rw [(hasFDerivAt_quadForm_euclidean hM y).bregmanDivergence_eq]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsym : dotProduct y.ofLp (M *ᵥ x.ofLp) = dotProduct x.ofLp (M *ᵥ y.ofLp) := by
    rw [dotProduct_mulVec]
    nth_rw 1 [← hM.eq]
    rw [vecMul_transpose, dotProduct_comm]
  have hsub : dotProduct (x.ofLp - y.ofLp) (M *ᵥ (x.ofLp - y.ofLp)) =
      dotProduct x.ofLp (M *ᵥ x.ofLp) + dotProduct y.ofLp (M *ᵥ y.ofLp) -
        dotProduct x.ofLp (M *ᵥ y.ofLp) - dotProduct y.ofLp (M *ᵥ x.ofLp) := by
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
  have hinner : ∑ i : Fin N, (x i - y i) * (M *ᵥ y.ofLp) i =
      dotProduct x.ofLp (M *ᵥ y.ofLp) - dotProduct y.ofLp (M *ᵥ y.ofLp) := by
    simp only [sub_mul, Finset.sum_sub_distrib, dotProduct]
  change dotProduct x.ofLp (M *ᵥ x.ofLp) - dotProduct y.ofLp (M *ᵥ y.ofLp) -
      2 * ∑ i : Fin N, (x i - y i) * (M *ᵥ y.ofLp) i = _
  rw [hinner, hsub, hsym]
  ring

/-- Positive semidefinite square-root form: if `M : Matrix (Fin N) (Fin N) ℝ` is `PosSemidef`,
there exists a symmetric matrix `R` with `R * R = M` such that
$B_\phi(x, y) = \|R(x - y)\|_2^2 = (x - y)^\top M (x - y)$. -/
theorem exists_sqrt_bregmanDivergence_quadForm_euclidean {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, R.IsSymm ∧ R * R = M ∧
      ∀ x y : EuclideanSpace ℝ (Fin N),
        bregmanDivergence (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct z.ofLp (M *ᵥ z.ofLp)) x y =
          ‖WithLp.toLp 2 (R *ᵥ (x.ofLp - y.ofLp))‖ ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let D : Matrix (Fin N) (Fin N) ℝ := diagonal fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  let R : Matrix (Fin N) (Fin N) ℝ := U * D * Uᵀ
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hD_symm : D.IsSymm := isSymm_diagonal _
  have hR_symm : R.IsSymm := by
    dsimp [R, Matrix.IsSymm]
    rw [transpose_mul, transpose_mul, transpose_transpose, hD_symm.eq, mul_assoc]
  have hR_sq : R * R = M := by
    calc R * R = U * (D * (Uᵀ * U) * D) * Uᵀ := by
          dsimp [R]; simp only [mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hU_mul, mul_one]
      _ = U * diagonal hM.isHermitian.eigenvalues * Uᵀ := by
          congr 2
          rw [diagonal_mul_diagonal]
          congr 1; ext i
          exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
      _ = M := by
          have hspec := hM.isHermitian.spectral_theorem
          simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hspec.symm
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine ⟨R, hR_symm, hR_sq, fun x y ↦ ?_⟩
  rw [bregmanDivergence_quadForm_euclidean hM_symm, PiLp.norm_sq_eq_of_L2]
  have hnorm : ∑ i : Fin N, ‖(R *ᵥ (x.ofLp - y.ofLp)) i‖ ^ 2 =
      dotProduct (R *ᵥ (x.ofLp - y.ofLp)) (R *ᵥ (x.ofLp - y.ofLp)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm, dotProduct_mulVec, dotProduct_mulVec, ← vecMul_transpose, hR_symm.eq, vecMul_vecMul,
    hR_sq]

end BregmanProperties

/-! ### Algorithm 1 (Bregman Frame) and Classical / Hybrid Reductions -/

section BasicAlgorithms

variable {E₁ E₂ : Type*}

/-- Classical Alternating Minimization (`AM`) sequence. -/
def IsAMSeq (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1))

/-- Definitional unfolding of `IsAMSeq`. -/
theorem isAMSeq_def (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (y : ℕ → E₁) (z : ℕ → E₂) :
    IsAMSeq H f g y z =
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsAMSeq`. -/
@[simp, grind =]
theorem isAMSeq_iff {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {y : ℕ → E₁} {z : ℕ → E₂} :
    IsAMSeq H f g y z ↔
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1)) := Iff.rfl

section NormedSchemes

variable [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Augmented Alternating Minimization (`AAM`) sequence. -/
def IsAAMSeq (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal) (α β : ℕ → ℝ)
    (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + ((α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal))
      Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v + ((β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal))
      Set.univ (z (k + 1))

/-- Definitional unfolding of `IsAAMSeq`. -/
theorem isAAMSeq_def (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal) (α β : ℕ → ℝ)
    (y : ℕ → E₁) (z : ℕ → E₂) :
    IsAAMSeq H f g α β y z =
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + ((α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal))
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v + ((β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsAAMSeq`. -/
@[simp, grind =]
theorem isAAMSeq_iff {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal} {α β : ℕ → ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂} :
    IsAAMSeq H f g α β y z ↔
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + ((α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal))
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v + ((β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)) := Iff.rfl

end NormedSchemes

section HybridScheme

variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Hybrid `AM-PLAM` sequence: exact minimization in the first block and linearized proximal
minimization in the second block. -/
def IsAMPLAMSeq (H : E₁ × E₂ → ℝ) (g₂ : E₁ × E₂ → E₂) (f : E₁ → EReal) (g : E₂ → EReal)
    (β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦
        ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
      Set.univ (z (k + 1))

/-- Definitional unfolding of `IsAMPLAMSeq`. -/
theorem isAMPLAMSeq_def (H : E₁ × E₂ → ℝ) (g₂ : E₁ × E₂ → E₂) (f : E₁ → EReal) (g : E₂ → EReal)
    (β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) :
    IsAMPLAMSeq H g₂ f g β y z =
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦
            ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
          Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsAMPLAMSeq`. -/
@[simp, grind =]
theorem isAMPLAMSeq_iff {H : E₁ × E₂ → ℝ} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {β : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂} :
    IsAMPLAMSeq H g₂ f g β y z ↔
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u) Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦
            ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
          Set.univ (z (k + 1)) := Iff.rfl

end HybridScheme

end BasicAlgorithms

section Algorithms

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Two-block Bregman alternating minimization sequence `{y k, z k}` with Bregman kernels `φ k`
and `ψ k`. -/
def IsBregmanAMSeq (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (φ : ℕ → E₁ → ℝ) (ψ : ℕ → E₂ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal))
      Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal))
      Set.univ (z (k + 1))

/-- Definitional unfolding of `IsBregmanAMSeq`. -/
theorem isBregmanAMSeq_def (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (φ : ℕ → E₁ → ℝ) (ψ : ℕ → E₂ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) :
    IsBregmanAMSeq H f g φ ψ y z =
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal))
          Set.univ (y (k + 1)) ∧
        IsMinOn
          (fun v ↦ (H (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal))
          Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsBregmanAMSeq`. -/
@[simp, grind =]
theorem isBregmanAMSeq_iff {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂} :
    IsBregmanAMSeq H f g φ ψ y z ↔
      ∀ k : ℕ,
        IsMinOn (fun u ↦ (H (u, z k) : EReal) + f u + (bregmanDivergence (φ k) u (y k) : EReal))
          Set.univ (y (k + 1)) ∧
        IsMinOn
          (fun v ↦ (H (y (k + 1), v) : EReal) + g v + (bregmanDivergence (ψ k) v (z k) : EReal))
          Set.univ (z (k + 1)) := Iff.rfl

/-- Proximal Linearized Alternating Minimization (`PLAM`) sequence. -/
def IsPLAMSeq (g₁ : E₁ × E₂ → E₁) (g₂ : E₁ × E₂ → E₂) (f : E₁ → EReal) (g : E₂ → EReal)
    (α β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
      Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦
        ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
      Set.univ (z (k + 1))

/-- Definitional unfolding of `IsPLAMSeq`. -/
theorem isPLAMSeq_def (g₁ : E₁ × E₂ → E₁) (g₂ : E₁ × E₂ → E₂) (f : E₁ → EReal) (g : E₂ → EReal)
    (α β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) :
    IsPLAMSeq g₁ g₂ f g α β y z =
      ∀ k : ℕ,
        IsMinOn (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦
            ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
          Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsPLAMSeq`. -/
@[simp, grind =]
theorem isPLAMSeq_iff {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {α β : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂} :
    IsPLAMSeq g₁ g₂ f g α β y z ↔
      ∀ k : ℕ,
        IsMinOn (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦
            ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + g v)
          Set.univ (z (k + 1)) := Iff.rfl

private lemma bregmanDivergence_zero (x y : E₁) :
    bregmanDivergence (fun _ : E₁ ↦ (0 : ℝ)) x y = 0 := by
  simp [bregmanDivergence_def]

private lemma bregmanDivergence_scaled_half_norm_sq (c : ℝ) (x y : E₁) :
    bregmanDivergence (fun u : E₁ ↦ c / 2 * ‖u‖ ^ 2) x y = c / 2 * ‖x - y‖ ^ 2 := by
  have heq : (fun u : E₁ ↦ c / 2 * ‖u‖ ^ 2) = fun u : E₁ ↦ c * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by
    ext u; ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
  ring

private lemma isMinOn_add_const_iff {α : Type*} (φ : α → EReal) (c : ℝ) (s : Set α) (x : α) :
    IsMinOn (fun u ↦ φ u + (c : EReal)) s x ↔ IsMinOn φ s x := by
  refine forall₂_congr fun u _ ↦ ?_
  constructor
  · intro h
    change φ x + (c : EReal) ≤ φ u + (c : EReal) at h
    have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
    simp only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h'
    exact h'
  · intro h
    exact add_le_add h (le_refl (c : EReal))

/-- Setting $\phi^k \equiv 0$ and $\psi^k \equiv 0$ in `IsBregmanAMSeq` recovers `IsAMSeq`. -/
theorem isBregmanAMSeq_zero_iff_isAMSeq (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (y : ℕ → E₁) (z : ℕ → E₂) :
    IsBregmanAMSeq H f g (fun _ _ ↦ 0) (fun _ _ ↦ 0) y z ↔ IsAMSeq H f g y z := by
  simp [IsBregmanAMSeq, IsAMSeq, bregmanDivergence_zero]

/-- Setting $\phi^k(y) = \frac{\alpha_k}{2}\|y\|^2$ and $\psi^k(z) = \frac{\beta_k}{2}\|z\|^2$
in `IsBregmanAMSeq` recovers `IsAAMSeq`. -/
theorem isBregmanAMSeq_aam_iff_isAAMSeq (H : E₁ × E₂ → ℝ) (f : E₁ → EReal) (g : E₂ → EReal)
    (α β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) :
    IsBregmanAMSeq H f g (fun k u ↦ α k / 2 * ‖u‖ ^ 2) (fun k v ↦ β k / 2 * ‖v‖ ^ 2) y z ↔
      IsAAMSeq H f g α β y z := by
  simp [IsBregmanAMSeq, IsAAMSeq, bregmanDivergence_scaled_half_norm_sq]

/-- Strong convexity of the `PLAM` Bregman kernel $\phi(u) = \frac{\alpha}{2}\|u\|^2 - h(u)$ with
modulus `α - L` when `h` has `L`-Lipschitz gradient. -/
theorem strongConvexOn_plamKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {gh : E → E} {L α : ℝ} (hh : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u)
    (hlip : ∀ u₁ u₂, ‖gh u₁ - gh u₂‖ ≤ L * ‖u₁ - u₂‖) :
    StrongConvexOn Set.univ (α - L) (fun u ↦ α / 2 * ‖u‖ ^ 2 - h u) := by
  have hderiv : ∀ u ∈ (Set.univ : Set E),
      HasFDerivWithinAt (fun w ↦ α / 2 * ‖w‖ ^ 2 - h w)
        (innerSL ℝ (α • u - gh u)) Set.univ u := fun u _ ↦ by
    have hq : HasFDerivAt (fun w : E ↦ α * ((1 / 2 : ℝ) * ‖w‖ ^ 2)) (α • innerSL ℝ u) u :=
      (hasFDerivAt_half_norm_sq u).const_smul α
    have hq' : HasFDerivAt (fun w : E ↦ α / 2 * ‖w‖ ^ 2) (innerSL ℝ (α • u)) u := by
      convert hq using 1
      · ext w; ring
      · ext v; simp [innerSL_apply_apply]
    have hsub : innerSL ℝ (α • u) - innerSL ℝ (gh u) = innerSL ℝ (α • u - gh u) := by
      ext v; simp [innerSL_apply_apply]
    rw [← hsub]
    exact (hq'.sub (hh u)).hasFDerivWithinAt
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ hderiv]
  intro u₁ _ u₂ _
  simp only [sub_apply, innerSL_apply_apply]
  have hmono_norm : ⟪α • u₁ - α • u₂, u₁ - u₂⟫_ℝ = α * ‖u₁ - u₂‖ ^ 2 := by
    rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hlip_inner : ⟪gh u₁ - gh u₂, u₁ - u₂⟫_ℝ ≤ L * ‖u₁ - u₂‖ ^ 2 := by
    calc ⟪gh u₁ - gh u₂, u₁ - u₂⟫_ℝ
        ≤ ‖gh u₁ - gh u₂‖ * ‖u₁ - u₂‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖u₁ - u₂‖) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hlip u₁ u₂) (norm_nonneg _)
      _ = L * ‖u₁ - u₂‖ ^ 2 := by ring
  have halg : ⟪α • u₁ - gh u₁, u₁ - u₂⟫_ℝ - ⟪α • u₂ - gh u₂, u₁ - u₂⟫_ℝ =
      ⟪α • u₁ - α • u₂, u₁ - u₂⟫_ℝ - ⟪gh u₁ - gh u₂, u₁ - u₂⟫_ℝ := by
    simp only [inner_sub_left]; ring
  rw [halg, hmono_norm]
  linarith

/-- Convexity of the `PLAM` Bregman kernel $\phi(u) = \frac{\alpha}{2}\|u\|^2 - h(u)$ for `L ≤ α`.
-/
theorem convexOn_plamKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {gh : E → E} {L α : ℝ} (hh : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u)
    (hlip : ∀ u₁ u₂, ‖gh u₁ - gh u₂‖ ≤ L * ‖u₁ - u₂‖) (hα : L ≤ α) :
    ConvexOn ℝ Set.univ (fun u ↦ α / 2 * ‖u‖ ^ 2 - h u) :=
  strongConvexOn_zero.mp ((strongConvexOn_plamKernel hh hlip).mono (sub_nonneg.mpr hα))

/-- Gradient Lipschitzness of the `PLAM` Bregman kernel $\phi(u) = \frac{\alpha}{2}\|u\|^2 - h(u)$
with constant `|α| + L`. -/
theorem lipschitz_gradient_plamKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gh : E → E} {L α : ℝ}
    (hlip : ∀ u₁ u₂, ‖gh u₁ - gh u₂‖ ≤ L * ‖u₁ - u₂‖) :
    ∀ u₁ u₂ : E,
      ‖(α • u₁ - gh u₁) - (α • u₂ - gh u₂)‖ ≤ (|α| + L) * ‖u₁ - u₂‖ := by
  intro u₁ u₂
  have hsplit : (α • u₁ - gh u₁) - (α • u₂ - gh u₂) = α • (u₁ - u₂) - (gh u₁ - gh u₂) := by
    module
  rw [hsplit]
  calc ‖α • (u₁ - u₂) - (gh u₁ - gh u₂)‖
      ≤ ‖α • (u₁ - u₂)‖ + ‖gh u₁ - gh u₂‖ := norm_sub_le _ _
    _ ≤ |α| * ‖u₁ - u₂‖ + L * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (hlip u₁ u₂)
    _ = (|α| + L) * ‖u₁ - u₂‖ := by ring

private lemma plam_bregman_obj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {gh : E → E} (hh : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u) (α : ℝ) (y u : E) :
    h u + bregmanDivergence (fun w ↦ α / 2 * ‖w‖ ^ 2 - h w) u y =
      h y + (⟪gh y, u - y⟫_ℝ + α / 2 * ‖u - y‖ ^ 2) := by
  have hq : HasFDerivAt (fun w : E ↦ α / 2 * ‖w‖ ^ 2) (innerSL ℝ (α • y)) y := by
    have h1 := (hasFDerivAt_half_norm_sq y).const_smul α
    convert h1 using 1
    · ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp [innerSL_apply_apply]
  have hk : HasFDerivAt (fun w : E ↦ α / 2 * ‖w‖ ^ 2 - h w)
      (innerSL ℝ (α • y) - innerSL ℝ (gh y)) y := hq.sub (hh y)
  rw [hk.bregmanDivergence_eq u, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
    real_inner_smul_left, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u y]
  ring

/-- Setting $\phi^k(y) = \frac{\alpha_k}{2}\|y\|^2 - H(y, z^k)$ and
$\psi^k(z) = \frac{\beta_k}{2}\|z\|^2 - H(y^{k+1}, z)$ in `IsBregmanAMSeq` recovers `IsPLAMSeq`. -/
theorem isBregmanAMSeq_plam_iff_isPLAMSeq {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁}
    {g₂ : E₁ × E₂ → E₂} (f : E₁ → EReal) (g : E₂ → EReal) (α β : ℕ → ℝ) (y : ℕ → E₁)
    (z : ℕ → E₂)
    (hH₁ : ∀ w u, HasFDerivAt (fun x ↦ H (x, w)) (innerSL ℝ (g₁ (u, w))) u)
    (hH₂ : ∀ u w, HasFDerivAt (fun x ↦ H (u, x)) (innerSL ℝ (g₂ (u, w))) w) :
    IsBregmanAMSeq H f g
        (fun k u ↦ α k / 2 * ‖u‖ ^ 2 - H (u, z k))
        (fun k v ↦ β k / 2 * ‖v‖ ^ 2 - H (y (k + 1), v)) y z ↔
      IsPLAMSeq g₁ g₂ f g α β y z := by
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · have hobj : (fun u ↦ (H (u, z k) : EReal) + f u +
        (bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : EReal)) =
        fun u ↦ (((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u) +
          (H (y k, z k) : EReal) := by
      ext u
      have heq := plam_bregman_obj_eq (hH₁ (z k)) (α k) (y k) u
      calc (H (u, z k) : EReal) + f u +
            (bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : EReal)
          = f u + ((H (u, z k) +
              bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : ℝ) : EReal) :=
            by rw [EReal.coe_add]; ac_rfl
        _ = f u + ((H (y k, z k) +
              (⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2) : ℝ) : EReal) := by
              rw [heq]
        _ = _ := by rw [EReal.coe_add]; ac_rfl
    rw [hobj, isMinOn_add_const_iff]
  · have hobj : (fun v ↦ (H (y (k + 1), v) : EReal) + g v +
        (bregmanDivergence (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : EReal)) =
        fun v ↦ (((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) +
          g v) + (H (y (k + 1), z k) : EReal) := by
      ext v
      have heq := plam_bregman_obj_eq (hH₂ (y (k + 1))) (β k) (z k) v
      calc (H (y (k + 1), v) : EReal) + g v +
            (bregmanDivergence
              (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : EReal)
          = g v + ((H (y (k + 1), v) + bregmanDivergence
              (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : ℝ) : EReal) :=
            by rw [EReal.coe_add]; ac_rfl
        _ = g v + ((H (y (k + 1), z k) +
              (⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2) : ℝ) : EReal) := by
              rw [heq]
        _ = _ := by rw [EReal.coe_add]; ac_rfl
    rw [hobj, isMinOn_add_const_iff]

/-- Setting $\phi^k \equiv 0$ and $\psi^k(z) = \frac{\beta_k}{2}\|z\|^2 - H(y^{k+1}, z)$ in
`IsBregmanAMSeq` recovers `IsAMPLAMSeq`. -/
theorem isBregmanAMSeq_amplam_iff_isAMPLAMSeq {H : E₁ × E₂ → ℝ} {g₂ : E₁ × E₂ → E₂}
    (f : E₁ → EReal) (g : E₂ → EReal) (β : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂)
    (hH₂ : ∀ u w, HasFDerivAt (fun x ↦ H (u, x)) (innerSL ℝ (g₂ (u, w))) w) :
    IsBregmanAMSeq H f g (fun _ _ ↦ 0)
        (fun k v ↦ β k / 2 * ‖v‖ ^ 2 - H (y (k + 1), v)) y z ↔
      IsAMPLAMSeq H g₂ f g β y z := by
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · simp [bregmanDivergence_zero]
  · have hobj : (fun v ↦ (H (y (k + 1), v) : EReal) + g v +
        (bregmanDivergence (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : EReal)) =
        fun v ↦ (((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) +
          g v) + (H (y (k + 1), z k) : EReal) := by
      ext v
      have heq := plam_bregman_obj_eq (hH₂ (y (k + 1))) (β k) (z k) v
      calc (H (y (k + 1), v) : EReal) + g v +
            (bregmanDivergence
              (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : EReal)
          = g v + ((H (y (k + 1), v) + bregmanDivergence
              (fun w ↦ β k / 2 * ‖w‖ ^ 2 - H (y (k + 1), w)) v (z k) : ℝ) : EReal) :=
            by rw [EReal.coe_add]; ac_rfl
        _ = g v + ((H (y (k + 1), z k) +
              (⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + β k / 2 * ‖v - z k‖ ^ 2) : ℝ) : EReal) := by
              rw [heq]
        _ = _ := by rw [EReal.coe_add]; ac_rfl
    rw [hobj, isMinOn_add_const_iff]

end Algorithms

end Papers.arxiv_1605_08290
