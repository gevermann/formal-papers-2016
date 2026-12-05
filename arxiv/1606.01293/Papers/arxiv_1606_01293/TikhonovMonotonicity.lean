module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1606_01293.PhysicalModel

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Tikhonov Regularization under Linear Constraints: Monotonicity and Discrepancy Principle

Formalization of Sections 3.1, 3.2, and 3.3 of `RobustMethods.tex` (`arXiv:1606.01293v2`):

1. **Existence, uniqueness, and KKT conditions (Equations (3.1), (3.3)–(3.6))**: existence for all
   `γ ≥ 0` via the Frank–Wolfe quadratic attainment theorem, uniqueness for `γ > 0` via positive
   definiteness of `Kᵀ K + γ I`, and exact KKT characterization.
2. **Necessary conditions for strict monotonicity (Section 3.1)**: the 4-case complementary
   slackness sign lemma, the KKT difference norm-monotonicity identity (Equation (3.8)), the
   residual difference identity (Equation (3.9)), Lemma 3.1 (strictly increasing residual under
   pairwise distinct regularized solutions, including `β = 0`), and Remark 3.2 (constancy on
   constant-residual plateaus for `β > 0`).
3. **Sufficient conditions and generalized nonnegativity constraints (Section 3.2)**: minimum-norm
   solution `n_∞ = 0` (Equation (3.2)), Assumption 3.3, strict residual inequality vs. nonvanishing
   equivalence, and Theorem 3.5 (generalized to arbitrary conical constraints `-C n ≤ 0`).
4. **Discrepancy principle bijection and Cholesky reduction (Section 3.3)**: continuity of the
   residual curve on `[0, ∞)`, asymptotic convergence `n_γ → n_∞` (both for general `C n ≤ b` and
   `n_γ → 0`, `‖K n_γ - r‖₂ → ‖r‖₂` for conical `-C n ≤ 0`), Theorem 3.6 (unique `γ ∈ [0, ∞)` for
   every `τ ∈ [r₀, r_∞)`), the Cholesky reduction for generalized Tikhonov priors `nᵀ R n`
   (Remark 3.7), and a concrete nontrivial `Fin 2` intended-domain witness satisfying all
   hypotheses simultaneously.

## Main declarations

- `tikhonovHessian_posSemidef`, `tikhonovHessian_posDef`, `exists_tikhonovSol`,
  `existsUnique_tikhonovSol`, `tikhonovKKT_of_isQPPrimalOpt`.
- `comp_slackness_inner_nonneg`, `kkt_diff_norm_sq_identity`, `norm_sq_strict_anti_of_ne`,
  `residual_diff_identity`, `residual_strictMono_of_pairwise_ne`, `eq_of_residual_eq`.
- `minNormSol_conical_eq_zero`, `residual_le_norm_r`, `residual_lt_of_noise_assumption`,
  `residual_lt_iff_ne_zero`, `ne_zero_forall_of_exists`, `residual_lt_iff_ne_zero_forall`,
  `pairwise_ne_of_conical_ne_zero`, `pairwise_ne_of_conical_residual_lt`.
- `continuousOn_tikhonovResidual`, `tendsto_tikhonovSol_atTop`,
  `tendsto_tikhonovSol_atTop_general`, `discrepancy_principle_bijection`,
  `generalized_tikhonov_cholesky_reduction`, `exists_discrepancy_principle_witness_fin2`.

## Source correspondence

- Section 3 (Equations (3.1)–(3.2)).
- Section 3.1 (Lemma 3.1, Equations (3.3)–(3.9), Remark 3.2).
- Section 3.2 (Assumption 3.3, Remark 3.4, Theorem 3.5, Equations (3.10)–(3.12)).
- Section 3.3 (Theorem 3.6, Remark 3.7).
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Topology InnerProductSpace

namespace Papers.arxiv_1606_01293

/-! ### 1. Existence, Uniqueness, and KKT Conditions for Constrained Tikhonov QP -/

section HessianProperties

variable {ι ι_l : Type*} [Fintype ι_l]

/-- Positive semidefiniteness of `tikhonovHessian K γ` for `γ ≥ 0`. -/
theorem tikhonovHessian_posSemidef [Finite ι] [DecidableEq ι] (K : Matrix ι_l ι ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) : (tikhonovHessian K γ).PosSemidef := by
  rw [tikhonovHessian_def]
  have h1 : (Kᵀ * K).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self K
  exact h1.add (Matrix.PosSemidef.one.smul hγ)

/-- Positive definiteness of `tikhonovHessian K γ` for `γ > 0`. -/
theorem tikhonovHessian_posDef [Finite ι] [DecidableEq ι] (K : Matrix ι_l ι ℝ) {γ : ℝ}
    (hγ : 0 < γ) : (tikhonovHessian K γ).PosDef := by
  rw [tikhonovHessian_def]
  have h1 : (Kᵀ * K).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self K
  exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hγ)

private lemma tikhonovHessian_isSymm [DecidableEq ι] (K : Matrix ι_l ι ℝ) (γ : ℝ) :
    (tikhonovHessian K γ).IsSymm := by
  ext i j
  simp only [tikhonovHessian_def, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j) (b := i)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end HessianProperties

section QPFoundations

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

private lemma euclidean_norm_sq_toLp (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

private lemma transpose_mulVec_dotProduct' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- Nonnegativity of `tikhonovObj K r γ` for `γ ≥ 0`. -/
theorem tikhonovObj_nonneg (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (n : ι → ℝ) : 0 ≤ tikhonovObj K r γ n := by
  rw [tikhonovObj_def]
  positivity

/-- Existence of a constrained Tikhonov minimizer (Equation (3.1)) for every `γ ≥ 0`
(including `γ = 0`) whenever the feasible polyhedron is nonempty. -/
theorem exists_tikhonovSol [DecidableEq ι] [Finite κ] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (C : Matrix κ ι ℝ) (b : κ → ℝ)
    (hfeas : ∃ n₀, Optimization.IsQPFeasible C b n₀) :
    ∃ n, Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n := by
  refine Optimization.exists_isQPPrimalOpt_of_bddBelow (tikhonovHessian K γ) (tikhonovGrad K r)
    C b hfeas ⟨-(1 / 2 : ℝ) * ‖WithLp.toLp 2 r‖ ^ 2, ?_⟩
  rintro _ ⟨n, _, rfl⟩
  have h0 := tikhonovObj_nonneg K r hγ n
  rw [tikhonovObj_eq_qpObj_add] at h0
  linarith

/-- Existence and uniqueness of the constrained Tikhonov minimizer (Equation (3.1)) for `γ > 0`
whenever the feasible polyhedron is nonempty. -/
theorem existsUnique_tikhonovSol [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (C : Matrix κ ι ℝ) (b : κ → ℝ)
    (hfeas : ∃ n₀, Optimization.IsQPFeasible C b n₀) :
    ∃! n, Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n :=
  Optimization.existsUnique_isQPPrimalOpt_of_posDef (tikhonovHessian_posDef K hγ)
    (tikhonovGrad K r) C b hfeas

/-- Every minimizer of Equation (3.1) at `γ = 0` produces the exact same residual vector
`K n - r` and residual norm. -/
theorem mulVec_eq_of_isQPPrimalOpt_zero [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₁ n₂ : ι → ℝ}
    (h₁ : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₁)
    (h₂ : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₂) :
    K *ᵥ n₁ = K *ᵥ n₂ := by
  have hm_feas : Optimization.IsQPFeasible C b ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) :=
    Optimization.convex_qpFeasibleSet C b h₁.feasible h₂.feasible (by norm_num) (by norm_num)
      (by norm_num)
  have h1' := (tikhonov_isQPPrimalOpt_iff K r 0 C b n₁).mp h₁
  have h2' := (tikhonov_isQPPrimalOpt_iff K r 0 C b n₂).mp h₂
  have heq : tikhonovObj K r 0 n₁ = tikhonovObj K r 0 n₂ :=
    le_antisymm (h1'.2 n₂ h₂.feasible) (h2'.2 n₁ h₁.feasible)
  have hmid : tikhonovObj K r 0 n₁ ≤ tikhonovObj K r 0 ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) :=
    h1'.2 _ hm_feas
  simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at heq hmid
  have hdiff : K *ᵥ ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) - r =
      (1 / 2 : ℝ) • (K *ᵥ n₁ - r) + (1 / 2 : ℝ) • (K *ᵥ n₂ - r) := by
    ext i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hpar : (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n₁ - r)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n₂ - r)‖ ^ 2 -
      ‖WithLp.toLp 2 (K *ᵥ ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) - r)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ (n₁ - n₂))‖ ^ 2 := by
    have h12 : WithLp.toLp 2 (K *ᵥ ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) - r) =
        (1 / 2 : ℝ) • WithLp.toLp 2 (K *ᵥ n₁ - r) +
          (1 / 2 : ℝ) • WithLp.toLp 2 (K *ᵥ n₂ - r) := by
      ext i
      simpa using congrFun hdiff i
    have hsub : WithLp.toLp 2 (K *ᵥ (n₁ - n₂)) =
        WithLp.toLp 2 (K *ᵥ n₁ - r) - WithLp.toLp 2 (K *ᵥ n₂ - r) := by
      ext i; simp [mulVec_sub]
    rw [h12, hsub]
    set u := WithLp.toLp 2 (K *ᵥ n₁ - r)
    set v := WithLp.toLp 2 (K *ᵥ n₂ - r)
    have hid : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 -
        ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num), inner_smul_left, inner_smul_right, conj_trivial]
      ring
    exact hid
  have hle0 : ‖WithLp.toLp 2 (K *ᵥ (n₁ - n₂))‖ ^ 2 ≤ 0 := by linarith
  have h0 : WithLp.toLp 2 (K *ᵥ (n₁ - n₂)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  have hmv : K *ᵥ (n₁ - n₂) = 0 := funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι_l ↦ x i) h0
  rw [mulVec_sub] at hmv
  exact sub_eq_zero.mp hmv

/-- KKT optimality conditions (3.3)–(3.6) for Equation (3.1). -/
theorem tikhonovKKT_of_isQPPrimalOpt [DecidableEq ι] [Fintype κ] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {γ : ℝ} {C : Matrix κ ι ℝ} {b : κ → ℝ} {n : ι → ℝ}
    (hn : Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n) :
    ∃ q : κ → ℝ,
      (Kᵀ * K) *ᵥ n - Kᵀ *ᵥ r + γ • n + Cᵀ *ᵥ q = 0 ∧
        (∀ i, (C *ᵥ n) i ≤ b i) ∧
        (∀ i, q i * ((C *ᵥ n) i - b i) = 0) ∧
        (∀ i, 0 ≤ q i) := by
  obtain ⟨q, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt (tikhonovHessian_isSymm K γ) hn
  refine ⟨q, ?_, hkkt.feasible, hkkt.comp_slack, hkkt.lam_nonneg⟩
  have hstat := hkkt.stationarity
  rw [tikhonovGrad_def, tikhonovHessian_def, add_mulVec, smul_mulVec, one_mulVec] at hstat
  rw [← hstat]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Variational inequality for Equation (3.1): if `n` minimizes the Tikhonov functional at
parameter `γ` over `C m ≤ b` and `m` is feasible, then
`0 ≤ (m - n) ⬝ᵥ ((Kᵀ * K) *ᵥ n - Kᵀ *ᵥ r + γ • n)`. -/
theorem variational_ineq_tikhonov [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) {C : Matrix κ ι ℝ} {b : κ → ℝ} {n m : ι → ℝ}
    (hn : Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b n)
    (hm : Optimization.IsQPFeasible C b m) :
    0 ≤ (m - n) ⬝ᵥ ((Kᵀ * K) *ᵥ n - Kᵀ *ᵥ r + γ • n) := by
  have hn' := (tikhonov_isQPPrimalOpt_iff K r γ C b n).mp hn
  by_contra hlt; push Not at hlt
  set d := m - n
  set g := (Kᵀ * K) *ᵥ n - Kᵀ *ᵥ r + γ • n
  have hgd : g ⬝ᵥ d < 0 := by rwa [dotProduct_comm]
  have hquad : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      tikhonovObj K r γ (n + t • d) - tikhonovObj K r γ n =
        t * (g ⬝ᵥ d) + (1 / 2 : ℝ) * t ^ 2 *
          (d ⬝ᵥ ((Kᵀ * K) *ᵥ d) + γ * (d ⬝ᵥ d)) := fun t _ ↦ by
    rw [tikhonovObj_eq_qpObj_add, tikhonovObj_eq_qpObj_add,
      Optimization.qpObj_add (tikhonovHessian_isSymm K γ) (tikhonovGrad K r) n (t • d)]
    have hgrad : tikhonovGrad K r + tikhonovHessian K γ *ᵥ n = g := by
      rw [tikhonovGrad_def, tikhonovHessian_def, add_mulVec, smul_mulVec, one_mulVec]
      ext i; simp [g]; ring
    rw [hgrad, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      tikhonovHessian_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  set A := d ⬝ᵥ ((Kᵀ * K) *ᵥ d) + γ * (d ⬝ᵥ d)
  have hA_nn : 0 ≤ A := by
    have h1 : 0 ≤ d ⬝ᵥ ((Kᵀ * K) *ᵥ d) := by
      have : d ⬝ᵥ ((Kᵀ * K) *ᵥ d) = (K *ᵥ d) ⬝ᵥ (K *ᵥ d) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm]
      rw [this]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact add_nonneg h1 (mul_nonneg hγ h2)
  let t := min (1 : ℝ) (-(g ⬝ᵥ d) / (A + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hgd) (by linarith))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hm_feas : Optimization.IsQPFeasible C b (n + t • d) := by
    have heq : n + t • d = (1 - t) • n + t • m := by
      ext i; simp [d]; ring
    rw [heq]
    exact Optimization.convex_qpFeasibleSet C b hn.feasible hm (by linarith) ht_pos.le (by ring)
  have hopt := hn'.2 _ hm_feas
  have hdiff := hquad t ⟨ht_pos.le, ht_le1⟩
  have hbound : t * (A + 1) ≤ -(g ⬝ᵥ d) :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hneg : t * (g ⬝ᵥ d) + (1 / 2 : ℝ) * t ^ 2 * A < 0 := by
    have h1 : t * A ≤ t * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h2 : (1 / 2 : ℝ) * t ^ 2 * A = (1 / 2 : ℝ) * t * (t * A) := by ring
    nlinarith
  linarith

end QPFoundations

/-! ### 2. Necessary Conditions for Strict Monotonicity (Section 3.1) -/

section NecessaryConditions

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

/-- Complementary-slackness sign inequality (Section 3.1, 4-case table): for any two KKT points
`(n_β, q_β)` and `(n_α, q_α)` satisfying Equations (3.4)–(3.6),
`0 ≤ (C (n_β - n_α)) ⬝ᵥ (q_β - q_α)`. -/
theorem comp_slackness_inner_nonneg [Fintype κ] {C : Matrix κ ι ℝ} {b : κ → ℝ}
    {nβ nα : ι → ℝ} {qβ qα : κ → ℝ}
    (hfβ : ∀ i, (C *ᵥ nβ) i ≤ b i) (hfα : ∀ i, (C *ᵥ nα) i ≤ b i)
    (hcsβ : ∀ i, qβ i * ((C *ᵥ nβ) i - b i) = 0)
    (hcsα : ∀ i, qα i * ((C *ᵥ nα) i - b i) = 0)
    (hqβ : ∀ i, 0 ≤ qβ i) (hqα : ∀ i, 0 ≤ qα i) :
    0 ≤ (C *ᵥ (nβ - nα)) ⬝ᵥ (qβ - qα) := by
  rw [dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
  have h1 : 0 ≤ -(qβ i * ((C *ᵥ nα) i - b i)) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hqβ i) (sub_nonpos.mpr (hfα i)))
  have h2 : 0 ≤ -(qα i * ((C *ᵥ nβ) i - b i)) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hqα i) (sub_nonpos.mpr (hfβ i)))
  have hid : ((C *ᵥ nβ) i - (C *ᵥ nα) i) * (qβ i - qα i) =
      qβ i * ((C *ᵥ nβ) i - b i) - qβ i * ((C *ᵥ nα) i - b i) -
        qα i * ((C *ᵥ nβ) i - b i) + qα i * ((C *ᵥ nα) i - b i) := by ring
  rw [hid, hcsβ i, hcsα i]
  linarith

/-- Key KKT difference identity (Equation (3.8)):
`(α - β) (n_β ⬝ᵥ n_β - n_α ⬝ᵥ n_α) =
  (n_β - n_α) ⬝ᵥ ((2 (Kᵀ K) + (α + β) I) (n_β - n_α)) + 2 (C (n_β - n_α)) ⬝ᵥ (q_β - q_α)`. -/
theorem kkt_diff_norm_sq_identity [DecidableEq ι] [Fintype κ] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {α β : ℝ} {nα nβ : ι → ℝ} {qα qβ : κ → ℝ}
    (hkktα : (Kᵀ * K) *ᵥ nα - Kᵀ *ᵥ r + α • nα + Cᵀ *ᵥ qα = 0)
    (hkktβ : (Kᵀ * K) *ᵥ nβ - Kᵀ *ᵥ r + β • nβ + Cᵀ *ᵥ qβ = 0) :
    (α - β) * (nβ ⬝ᵥ nβ - nα ⬝ᵥ nα) =
      (nβ - nα) ⬝ᵥ (((2 : ℝ) • (Kᵀ * K) + (α + β) • (1 : Matrix ι ι ℝ)) *ᵥ (nβ - nα)) +
        2 * ((C *ᵥ (nβ - nα)) ⬝ᵥ (qβ - qα)) := by
  let x := nβ - nα
  have hdiff : (Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα) = 0 := by
    have hsub := congrArg₂ (· - ·) hkktβ hkktα
    rw [sub_self] at hsub
    rw [← hsub]
    ext i
    simp [x, mulVec_sub]
    ring
  have hna : nα ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) = 0 := by
    rw [hdiff, dotProduct_zero]
  have hnb : nβ ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) = 0 := by
    rw [hdiff, dotProduct_zero]
  have hsub_na_nb : nβ ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) -
      nα ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) = 0 := by linarith
  have hC : x ⬝ᵥ (Cᵀ *ᵥ (qβ - qα)) = (C *ᵥ x) ⬝ᵥ (qβ - qα) := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct', dotProduct_comm]
  have hKK : nβ ⬝ᵥ ((Kᵀ * K) *ᵥ x) - nα ⬝ᵥ ((Kᵀ * K) *ᵥ x) = x ⬝ᵥ ((Kᵀ * K) *ᵥ x) := by
    rw [← sub_dotProduct]
  have hlin : (nβ - nα) ⬝ᵥ (β • nβ - α • nα) =
      (1 / 2 : ℝ) * ((α + β) * (x ⬝ᵥ x) - (α - β) * (nβ ⬝ᵥ nβ - nα ⬝ᵥ nα)) := by
    simp only [x, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm nβ nα]
    ring
  have hrhs_expand : x ⬝ᵥ (((2 : ℝ) • (Kᵀ * K) + (α + β) • (1 : Matrix ι ι ℝ)) *ᵥ x) =
      2 * (x ⬝ᵥ ((Kᵀ * K) *ᵥ x)) + (α + β) * (x ⬝ᵥ x) := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hmain : x ⬝ᵥ ((Kᵀ * K) *ᵥ x) +
      (1 / 2 : ℝ) * ((α + β) * (x ⬝ᵥ x) - (α - β) * (nβ ⬝ᵥ nβ - nα ⬝ᵥ nα)) +
      (C *ᵥ x) ⬝ᵥ (qβ - qα) = 0 := by
    rw [← hlin, ← hC, ← hKK]
    have hsplit : nβ ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) -
        nα ⬝ᵥ ((Kᵀ * K) *ᵥ x + β • nβ - α • nα + Cᵀ *ᵥ (qβ - qα)) =
        (nβ ⬝ᵥ ((Kᵀ * K) *ᵥ x) - nα ⬝ᵥ ((Kᵀ * K) *ᵥ x)) +
          (nβ - nα) ⬝ᵥ (β • nβ - α • nα) +
          x ⬝ᵥ (Cᵀ *ᵥ (qβ - qα)) := by
      simp only [x, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    linarith
  rw [hrhs_expand]
  linarith

/-- If `α > β ≥ 0` and `n_α ≠ n_β`, then `‖n_α‖₂ < ‖n_β‖₂` (Section 3.1, proof of Lemma 3.1). -/
theorem norm_sq_strict_anti_of_ne [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {nα nβ : ι → ℝ}
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hoptβ : Optimization.IsQPPrimalOpt (tikhonovHessian K β) (tikhonovGrad K r) C b nβ)
    (hne : nα ≠ nβ) :
    ‖WithLp.toLp 2 nα‖ < ‖WithLp.toLp 2 nβ‖ := by
  let _ := Fintype.ofFinite κ
  obtain ⟨qα, hkktα, hfα, hcsα, hqα⟩ := tikhonovKKT_of_isQPPrimalOpt hoptα
  obtain ⟨qβ, hkktβ, hfβ, hcsβ, hqβ⟩ := tikhonovKKT_of_isQPPrimalOpt hoptβ
  have hid := kkt_diff_norm_sq_identity hkktα hkktβ
  have hC_nn : 0 ≤ (C *ᵥ (nβ - nα)) ⬝ᵥ (qβ - qα) :=
    comp_slackness_inner_nonneg hfβ hfα hcsβ hcsα hqβ hqα
  have hx_ne : nβ - nα ≠ 0 := sub_ne_zero.mpr hne.symm
  have hx_pos : 0 < (nβ - nα) ⬝ᵥ (nβ - nα) := by
    rw [← euclidean_norm_sq_toLp]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
      hx_ne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0))
  have hK_nn : 0 ≤ (nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (nβ - nα)) := by
    have : (nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (nβ - nα)) = (K *ᵥ (nβ - nα)) ⬝ᵥ (K *ᵥ (nβ - nα)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm]
    rw [this]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hquad_pos :
      0 < (nβ - nα) ⬝ᵥ (((2 : ℝ) • (Kᵀ * K) + (α + β) • (1 : Matrix ι ι ℝ)) *ᵥ (nβ - nα)) := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hαβ : 0 < α + β := by linarith
    nlinarith
  have hdiff_pos : 0 < (α - β) * (nβ ⬝ᵥ nβ - nα ⬝ᵥ nα) := by linarith
  have hdot_lt : nα ⬝ᵥ nα < nβ ⬝ᵥ nβ := by
    have hsub : 0 < nβ ⬝ᵥ nβ - nα ⬝ᵥ nα := pos_of_mul_pos_right hdiff_pos (by linarith)
    linarith
  rw [← euclidean_norm_sq_toLp, ← euclidean_norm_sq_toLp] at hdot_lt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdot_lt

/-- Residual-difference identity (Equation (3.9)). -/
theorem residual_diff_identity (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) (β : ℝ) (nα nβ : ι → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ ^ 2 - ‖WithLp.toLp 2 (K *ᵥ nβ - r)‖ ^ 2 =
      (nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (nβ - nα)) +
        2 * (-(nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ nβ - Kᵀ *ᵥ r + β • nβ)) +
        2 * β * ((nβ - nα) ⬝ᵥ nβ) := by
  rw [euclidean_norm_sq_toLp, euclidean_norm_sq_toLp]
  have hna : (K *ᵥ nα - r) ⬝ᵥ (K *ᵥ nα - r) =
      nα ⬝ᵥ ((Kᵀ * K) *ᵥ nα) - 2 * (nα ⬝ᵥ (Kᵀ *ᵥ r)) + r ⬝ᵥ r := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have h1 : (K *ᵥ nα) ⬝ᵥ (K *ᵥ nα) = nα ⬝ᵥ ((Kᵀ * K) *ᵥ nα) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]
    have h2 : r ⬝ᵥ (K *ᵥ nα) = nα ⬝ᵥ (Kᵀ *ᵥ r) := by
      rw [← transpose_mulVec_dotProduct', dotProduct_comm]
    have h3 : (K *ᵥ nα) ⬝ᵥ r = nα ⬝ᵥ (Kᵀ *ᵥ r) := by rw [dotProduct_comm, h2]
    rw [h1, h2, h3]; ring
  have hnb : (K *ᵥ nβ - r) ⬝ᵥ (K *ᵥ nβ - r) =
      nβ ⬝ᵥ ((Kᵀ * K) *ᵥ nβ) - 2 * (nβ ⬝ᵥ (Kᵀ *ᵥ r)) + r ⬝ᵥ r := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have h1 : (K *ᵥ nβ) ⬝ᵥ (K *ᵥ nβ) = nβ ⬝ᵥ ((Kᵀ * K) *ᵥ nβ) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]
    have h2 : r ⬝ᵥ (K *ᵥ nβ) = nβ ⬝ᵥ (Kᵀ *ᵥ r) := by
      rw [← transpose_mulVec_dotProduct', dotProduct_comm]
    have h3 : (K *ᵥ nβ) ⬝ᵥ r = nβ ⬝ᵥ (Kᵀ *ᵥ r) := by rw [dotProduct_comm, h2]
    rw [h1, h2, h3]; ring
  have hsymm : nα ⬝ᵥ ((Kᵀ * K) *ᵥ nβ) = nβ ⬝ᵥ ((Kᵀ * K) *ᵥ nα) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose, dotProduct_comm]
  rw [hna, hnb]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, mulVec_sub,
    neg_dotProduct, smul_eq_mul]
  rw [hsymm]
  ring

private lemma residual_lt_of_pos_of_ne [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {nα nβ : ι → ℝ}
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hoptβ : Optimization.IsQPPrimalOpt (tikhonovHessian K β) (tikhonovGrad K r) C b nβ)
    (hne : nα ≠ nβ) :
    ‖WithLp.toLp 2 (K *ᵥ nβ - r)‖ < ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ := by
  have hnorm_lt := norm_sq_strict_anti_of_ne hβ.le hβα hoptα hoptβ hne
  have hvi : 0 ≤ -(nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ nβ - Kᵀ *ᵥ r + β • nβ) := by
    have h1 := variational_ineq_tikhonov hβ.le hoptβ hoptα.feasible
    have heq : -(nβ - nα) = nα - nβ := by ext i; simp
    rwa [heq]
  have hK_nn : 0 ≤ (nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (nβ - nα)) := by
    have : (nβ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (nβ - nα)) = (K *ᵥ (nβ - nα)) ⬝ᵥ (K *ᵥ (nβ - nα)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm]
    rw [this]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hinner_pos : 0 < (nβ - nα) ⬝ᵥ nβ := by
    rw [sub_dotProduct]
    have hcs : WithLp.toLp 2 nα ⬝ᵥ WithLp.toLp 2 nβ ≤ ‖WithLp.toLp 2 nα‖ * ‖WithLp.toLp 2 nβ‖ := by
      have hre := real_inner_le_norm (WithLp.toLp 2 nα) (WithLp.toLp 2 nβ)
      have heq : ⟪WithLp.toLp 2 nα, WithLp.toLp 2 nβ⟫_ℝ = nα ⬝ᵥ nβ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rwa [heq] at hre
    have hnb_pos : 0 < ‖WithLp.toLp 2 nβ‖ := (norm_nonneg _).trans_lt hnorm_lt
    have hsq1 : ‖WithLp.toLp 2 nα‖ * ‖WithLp.toLp 2 nβ‖ < ‖WithLp.toLp 2 nβ‖ ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_right hnorm_lt hnb_pos
    have hnb_sq : nβ ⬝ᵥ nβ = ‖WithLp.toLp 2 nβ‖ ^ 2 := (euclidean_norm_sq_toLp nβ).symm
    have hdot_le : nα ⬝ᵥ nβ ≤ ‖WithLp.toLp 2 nα‖ * ‖WithLp.toLp 2 nβ‖ := hcs
    linarith
  have hdiff := residual_diff_identity K r β nα nβ
  have hsq_lt : ‖WithLp.toLp 2 (K *ᵥ nβ - r)‖ ^ 2 < ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ ^ 2 := by
    have h3 : 0 < 2 * β * ((nβ - nα) ⬝ᵥ nβ) := by positivity
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- **Lemma 3.1**: if `n_γ` solves Equation (3.1) for every
`γ ≥ 0` and `n_α ≠ n_β` for all `α > β ≥ 0`, then the residual `‖K n_γ - r‖₂` is strictly
increasing in `γ` on `[0, ∞)` (including at `β = 0`). -/
theorem residual_strictMono_of_pairwise_ne [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {b : κ → ℝ} (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b (n γ))
    (hne : ∀ α β, 0 ≤ β → β < α → n α ≠ n β) :
    StrictMonoOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ici 0) := by
  intro β hβ α hα hβα
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · let γ := α / 2
    have hγ_pos : 0 < γ := half_pos hβα
    have hγα : γ < α := half_lt_self hβα
    have hmid_lt : ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ < ‖WithLp.toLp 2 (K *ᵥ n α - r)‖ :=
      residual_lt_of_pos_of_ne hγ_pos hγα (hopt α hα) (hopt γ hγ_pos.le) (hne α γ hγ_pos.le hγα)
    have h0_le : ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖ ≤ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ := by
      have h0' := (tikhonov_isQPPrimalOpt_iff K r 0 C b (n 0)).mp (hopt 0 le_rfl)
      have hmin := h0'.2 (n γ) (hopt γ hγ_pos.le).feasible
      simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at hmin
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    exact h0_le.trans_lt hmid_lt
  · exact residual_lt_of_pos_of_ne hβ_pos hβα (hopt α hα) (hopt β hβ) (hne α β hβ hβα)

/-- **Remark 3.2**: for `0 < β ≤ α`, if `n_α` and `n_β` yield the
same residual norm `‖K n_α - r‖₂ = ‖K n_β - r‖₂`, then `n_α = n_β`. -/
theorem eq_of_residual_eq [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) {nα nβ : ι → ℝ}
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hoptβ : Optimization.IsQPPrimalOpt (tikhonovHessian K β) (tikhonovGrad K r) C b nβ)
    (hres : ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ = ‖WithLp.toLp 2 (K *ᵥ nβ - r)‖) :
    nα = nβ := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact Optimization.eq_of_isQPPrimalOpt_of_posDef (tikhonovHessian_posDef K hβ) hoptα hoptβ
  · by_contra hne
    exact (residual_lt_of_pos_of_ne hβ hlt hoptα hoptβ hne).ne' hres

end NecessaryConditions

/-! ### 3. Sufficient Conditions for Generalized Nonnegativity Constraints (Section 3.2) -/

section SufficientConditions

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

/-- Under generalized nonnegativity constraints `-C n ≤ 0`, the unique minimum-norm element
`n_∞` (Equation (3.2)) is `0`. -/
theorem minNormSol_conical_eq_zero [DecidableEq ι] (C : Matrix κ ι ℝ) (n : ι → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix ι ι ℝ) 0 (-C) 0 n ↔ n = 0 := by
  rw [Optimization.isQPPrimalOpt_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
    have hle := hmin 0 h0_feas
    simp only [Optimization.qpObj_def, zero_dotProduct, one_mulVec, zero_add, dotProduct_zero,
      mul_zero] at hle
    have hnn : 0 ≤ n ⬝ᵥ n := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot0 : n ⬝ᵥ n = 0 := le_antisymm (by linarith) hnn
    rw [← euclidean_norm_sq_toLp] at hdot0
    have hn0 : WithLp.toLp 2 n = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdot0)
    exact funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hn0
  · rintro rfl
    refine ⟨fun i ↦ by simp, fun m _ ↦ ?_⟩
    simp only [Optimization.qpObj_def, zero_dotProduct, one_mulVec, zero_add, dotProduct_zero,
      mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Residual bound `‖K n_α - r‖₂ ≤ ‖r‖₂` for any solution `n_α` of Equation (3.10)
(`γ = α ≥ 0`, Section 3.2). -/
theorem residual_le_norm_r [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ} {C : Matrix κ ι ℝ}
    {α : ℝ} (hα : 0 ≤ α) {nα : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) (-C) 0 nα) :
    ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ ≤ ‖WithLp.toLp 2 r‖ := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  have hmin := ((tikhonov_isQPPrimalOpt_iff K r α (-C) 0 nα).mp hopt).2 0 h0_feas
  simp only [tikhonovObj_def, mulVec_zero, zero_sub, WithLp.toLp_neg, WithLp.toLp_zero,
    norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
  have hnn : 0 ≤ (1 / 2 : ℝ) * α * ‖WithLp.toLp 2 nα‖ ^ 2 := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Assumption 3.3**: `‖K n_α - r‖₂ ≤ c δ < ‖r‖₂` gives the
strict inequality `‖K n_α - r‖₂ < ‖r‖₂`. -/
theorem residual_lt_of_noise_assumption {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ} {nα : ι → ℝ}
    {c δ : ℝ} (hres : ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ ≤ c * δ)
    (hcd : c * δ < ‖WithLp.toLp 2 r‖) :
    ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ < ‖WithLp.toLp 2 r‖ :=
  hres.trans_lt hcd

/-- For `α > 0` and any solution `n_α` of Equation (3.10), `‖K n_α - r‖₂ < ‖r‖₂` holds
if and only if `n_α ≠ 0`. -/
theorem residual_lt_iff_ne_zero [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {α : ℝ} (hα : 0 < α) {nα : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) (-C) 0 nα) :
    ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ < ‖WithLp.toLp 2 r‖ ↔ nα ≠ 0 := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  constructor
  · intro hlt h0
    subst h0
    simp only [mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg, lt_self_iff_false] at hlt
  · intro hne
    have hnorm_pos : 0 < ‖WithLp.toLp 2 nα‖ :=
      norm_pos_iff.mpr fun h0 ↦ hne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0)
    have hmin := ((tikhonov_isQPPrimalOpt_iff K r α (-C) 0 nα).mp hopt).2 0 h0_feas
    simp only [tikhonovObj_def, mulVec_zero, zero_sub, WithLp.toLp_neg, WithLp.toLp_zero,
      norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
    have hpen : 0 < (1 / 2 : ℝ) * α * ‖WithLp.toLp 2 nα‖ ^ 2 := by positivity
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- If the strict residual inequality `‖K n_γ - r‖₂ < ‖r‖₂` holds for at least one `γ`,
then every solution `n_α` of Equation (3.10) for every `α ≥ 0` satisfies both
`‖K n_α - r‖₂ < ‖r‖₂` and `n_α ≠ 0`. -/
theorem ne_zero_forall_of_exists [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {γ : ℝ} {nγ : ι → ℝ}
    (hoptγ : Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 nγ)
    (hltγ : ‖WithLp.toLp 2 (K *ᵥ nγ - r)‖ < ‖WithLp.toLp 2 r‖) :
    ∀ α, 0 ≤ α → ∀ nα,
      Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) (-C) 0 nα →
      ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ < ‖WithLp.toLp 2 r‖ ∧ nα ≠ 0 := by
  have hsq_lt : ‖WithLp.toLp 2 (K *ᵥ nγ - r)‖ ^ 2 < ‖WithLp.toLp 2 r‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hltγ
  have hinner_pos : 0 < nγ ⬝ᵥ (Kᵀ *ᵥ r) := by
    rw [euclidean_norm_sq_toLp, euclidean_norm_sq_toLp, sub_dotProduct, dotProduct_sub,
      dotProduct_sub] at hsq_lt
    have hK_nn : 0 ≤ (K *ᵥ nγ) ⬝ᵥ (K *ᵥ nγ) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : r ⬝ᵥ (K *ᵥ nγ) = nγ ⬝ᵥ (Kᵀ *ᵥ r) := by
      rw [← transpose_mulVec_dotProduct', dotProduct_comm]
    have h3 : (K *ᵥ nγ) ⬝ᵥ r = nγ ⬝ᵥ (Kᵀ *ᵥ r) := by rw [dotProduct_comm, h2]
    linarith
  intro α hα nα hoptα
  have hne0 : nα ≠ 0 := by
    intro h0
    subst h0
    have hvi := variational_ineq_tikhonov hα hoptα hoptγ.feasible
    simp only [sub_zero, mulVec_zero, zero_sub, smul_zero, add_zero, dotProduct_neg] at hvi
    linarith
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hmin0 := ((tikhonov_isQPPrimalOpt_iff K r 0 (-C) 0 nα).mp hoptα).2 nγ hoptγ.feasible
    simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at hmin0
    have hle : ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ ≤ ‖WithLp.toLp 2 (K *ᵥ nγ - r)‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    exact ⟨hle.trans_lt hltγ, hne0⟩
  · exact ⟨(residual_lt_iff_ne_zero hα_pos hoptα).mpr hne0, hne0⟩

/-- Global equivalence between strict residual inequality `‖K n_α - r‖₂ < ‖r‖₂` for all `α ≥ 0`
and nonvanishing `n_α ≠ 0` for all `α ≥ 0` under conical constraints `-C n ≤ 0`
(Theorem 3.5). -/
theorem residual_lt_iff_ne_zero_forall [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 (n γ)) :
    (∀ α, 0 ≤ α → ‖WithLp.toLp 2 (K *ᵥ n α - r)‖ < ‖WithLp.toLp 2 r‖) ↔
      (∀ α, 0 ≤ α → n α ≠ 0) := by
  refine ⟨fun hlt α hα h0 ↦ ?_, fun hne α hα ↦ ?_⟩
  · have hlt_a := hlt α hα
    rw [h0, mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg] at hlt_a
    exact lt_irrefl _ hlt_a
  · have h1 : ‖WithLp.toLp 2 (K *ᵥ n 1 - r)‖ < ‖WithLp.toLp 2 r‖ :=
      (residual_lt_iff_ne_zero zero_lt_one (hopt 1 zero_le_one)).mpr (hne 1 zero_le_one)
    exact (ne_zero_forall_of_exists (hopt 1 zero_le_one) h1 α hα (n α) (hopt α hα)).1

/-- Generalized form of the monotonicity condition for conical constraints `-C n ≤ 0`:
if `n_α ≠ 0` and `β < α`, then `n_α ≠ n_β` (without requiring full row rank of `C`). -/
theorem pairwise_ne_of_conical_ne_zero [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {α β : ℝ} (hβα : β < α) {nα nβ : ι → ℝ}
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) (-C) 0 nα)
    (hoptβ : Optimization.IsQPPrimalOpt (tikhonovHessian K β) (tikhonovGrad K r) (-C) 0 nβ)
    (hne0 : nα ≠ 0) : nα ≠ nβ := by
  let _ := Fintype.ofFinite κ
  intro heq
  subst heq
  obtain ⟨qα, hkktα, _, hcsα, _⟩ := tikhonovKKT_of_isQPPrimalOpt hoptα
  obtain ⟨qβ, hkktβ, _, hcsβ, _⟩ := tikhonovKKT_of_isQPPrimalOpt hoptβ
  have hsub : (α - β) • nα + (-C)ᵀ *ᵥ (qα - qβ) = 0 := by
    have h := congrArg₂ (· - ·) hkktα hkktβ
    rw [sub_self] at h
    rw [← h]
    ext i
    simp [mulVec_sub]
    ring
  have hdot : nα ⬝ᵥ ((α - β) • nα + (-C)ᵀ *ᵥ (qα - qβ)) = 0 := by
    rw [hsub, dotProduct_zero]
  have hcs_α : nα ⬝ᵥ ((-C)ᵀ *ᵥ qα) = 0 := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct', dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [sub_zero, mul_comm] using hcsα i
  have hcs_β : nα ⬝ᵥ ((-C)ᵀ *ᵥ qβ) = 0 := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct', dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [sub_zero, mul_comm] using hcsβ i
  have hC : nα ⬝ᵥ ((-C)ᵀ *ᵥ (qα - qβ)) = 0 := by
    rw [mulVec_sub, dotProduct_sub, hcs_α, hcs_β, sub_zero]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hC, add_zero] at hdot
  have hdot_eq : nα ⬝ᵥ nα = 0 := (mul_eq_zero.mp hdot).resolve_left (sub_ne_zero.mpr hβα.ne')
  rw [← euclidean_norm_sq_toLp] at hdot_eq
  have hn0 : WithLp.toLp 2 nα = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdot_eq)
  exact hne0 (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hn0)

/-- Sufficient condition for distinctness of Tikhonov solutions under conical constraints
`-C n ≤ 0` (generalizing the paper's full-row-rank condition): if `0 ≤ β < α` and
`‖K n_α - r‖₂ < ‖r‖₂`, then `n_α ≠ n_β`. -/
theorem pairwise_ne_of_conical_residual_lt [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {nα nβ : ι → ℝ}
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) (-C) 0 nα)
    (hoptβ : Optimization.IsQPPrimalOpt (tikhonovHessian K β) (tikhonovGrad K r) (-C) 0 nβ)
    (hlt : ‖WithLp.toLp 2 (K *ᵥ nα - r)‖ < ‖WithLp.toLp 2 r‖) : nα ≠ nβ :=
  pairwise_ne_of_conical_ne_zero hβα hoptα hoptβ
    ((residual_lt_iff_ne_zero (hβ.trans_lt hβα) hoptα).mp hlt)

end SufficientConditions

/-! ### 4. The Discrepancy Principle and Generalized Tikhonov Cholesky Reduction (Section 3.3) -/

section DiscrepancyPrinciple

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

/-- Continuity of the regularized solution `γ ↦ n_γ` on `(0, ∞)`. -/
theorem continuousOn_tikhonovSol_Ioi [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 < γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b (n γ))
    (h0_feas : Optimization.IsQPFeasible C b 0) :
    ContinuousOn (fun γ ↦ WithLp.toLp 2 (n γ)) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro γ₀ hγ₀ ε hε
  have hγ₀_pos : 0 < γ₀ := hγ₀
  have hbound : ∀ γ, 0 < γ → ‖WithLp.toLp 2 (n γ)‖ ≤ ‖WithLp.toLp 2 r‖ / Real.sqrt γ := by
    intro γ hγ
    have hmin := ((tikhonov_isQPPrimalOpt_iff K r γ C b (n γ)).mp (hopt γ hγ)).2 0 h0_feas
    simp only [tikhonovObj_def, mulVec_zero, zero_sub, WithLp.toLp_neg, WithLp.toLp_zero,
      norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
    have hsq : γ * ‖WithLp.toLp 2 (n γ)‖ ^ 2 ≤ ‖WithLp.toLp 2 r‖ ^ 2 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖]
    have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    rw [le_div_iff₀ hsqrt_pos]
    refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt_pos.le) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt hγ.le, mul_comm _ γ]
    exact hsq
  have hlip : ∀ γ, 0 < γ →
      ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ ≤
        |γ - γ₀| / γ₀ * (‖WithLp.toLp 2 r‖ / Real.sqrt γ) := by
    intro γ hγ
    have h1 := variational_ineq_tikhonov hγ.le (hopt γ hγ) (hopt γ₀ hγ₀_pos).feasible
    have h2 := variational_ineq_tikhonov hγ₀_pos.le (hopt γ₀ hγ₀_pos) (hopt γ hγ).feasible
    have hsum : (n γ - n γ₀) ⬝ᵥ ((Kᵀ * K) *ᵥ (n γ - n γ₀)) + γ₀ * ((n γ - n γ₀) ⬝ᵥ (n γ - n γ₀)) ≤
        (γ₀ - γ) * (n γ ⬝ᵥ (n γ - n γ₀)) := by
      have hid : (n γ₀ - n γ) ⬝ᵥ ((Kᵀ * K) *ᵥ n γ - Kᵀ *ᵥ r + γ • n γ) +
          (n γ - n γ₀) ⬝ᵥ ((Kᵀ * K) *ᵥ n γ₀ - Kᵀ *ᵥ r + γ₀ • n γ₀) =
          -((n γ - n γ₀) ⬝ᵥ ((Kᵀ * K) *ᵥ (n γ - n γ₀))) -
            γ₀ * ((n γ - n γ₀) ⬝ᵥ (n γ - n γ₀)) +
            (γ₀ - γ) * (n γ ⬝ᵥ (n γ - n γ₀)) := by
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, mulVec_sub,
          smul_eq_mul]
        have hsymm : n γ ⬝ᵥ ((Kᵀ * K) *ᵥ n γ₀) = n γ₀ ⬝ᵥ ((Kᵀ * K) *ᵥ n γ) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
            dotProduct_comm]
        rw [dotProduct_comm (n γ₀) (n γ), hsymm]
        ring
      linarith
    have hK_nn : 0 ≤ (n γ - n γ₀) ⬝ᵥ ((Kᵀ * K) *ᵥ (n γ - n γ₀)) := by
      have : (n γ - n γ₀) ⬝ᵥ ((Kᵀ * K) *ᵥ (n γ - n γ₀)) =
          (K *ᵥ (n γ - n γ₀)) ⬝ᵥ (K *ᵥ (n γ - n γ₀)) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm]
      rw [this]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcs : (γ₀ - γ) * (n γ ⬝ᵥ (n γ - n γ₀)) ≤
        |γ - γ₀| * (‖WithLp.toLp 2 (n γ)‖ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖) := by
      have hinner : n γ ⬝ᵥ (n γ - n γ₀) =
          ⟪WithLp.toLp 2 (n γ), WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      have habs_in : |n γ ⬝ᵥ (n γ - n γ₀)| ≤
          ‖WithLp.toLp 2 (n γ)‖ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ := by
        rw [hinner]; exact abs_real_inner_le_norm _ _
      calc (γ₀ - γ) * (n γ ⬝ᵥ (n γ - n γ₀))
          ≤ |(γ₀ - γ) * (n γ ⬝ᵥ (n γ - n γ₀))| := le_abs_self _
        _ = |γ - γ₀| * |n γ ⬝ᵥ (n γ - n γ₀)| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |γ - γ₀| * (‖WithLp.toLp 2 (n γ)‖ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖) :=
            mul_le_mul_of_nonneg_left habs_in (abs_nonneg _)
    have hdiff_eq : (n γ - n γ₀) ⬝ᵥ (n γ - n γ₀) =
        ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ ^ 2 := by
      rw [← euclidean_norm_sq_toLp]; rfl
    have hle_sq : γ₀ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ ^ 2 ≤
        |γ - γ₀| * ‖WithLp.toLp 2 (n γ)‖ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ := by
      rw [hdiff_eq] at hsum
      rw [← mul_assoc] at hcs
      linarith
    by_cases h0 : ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ = 0
    · rw [h0]; positivity
    · have hpos_d : 0 < ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1_le : γ₀ * ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ ≤
          |γ - γ₀| * ‖WithLp.toLp 2 (n γ)‖ := by
        nlinarith
      calc ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖
          ≤ |γ - γ₀| / γ₀ * ‖WithLp.toLp 2 (n γ)‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ₀_pos]
            linarith
        _ ≤ |γ - γ₀| / γ₀ * (‖WithLp.toLp 2 r‖ / Real.sqrt γ) :=
            mul_le_mul_of_nonneg_left (hbound γ hγ) (div_nonneg (abs_nonneg _) hγ₀_pos.le)
  let R := ‖WithLp.toLp 2 r‖ / Real.sqrt (γ₀ / 2)
  let δ := min (γ₀ / 2) (ε * γ₀ / (2 * (R + 1)))
  have hR_nn : 0 ≤ R := by positivity
  have hδ_pos : 0 < δ := lt_min (half_pos hγ₀_pos) (div_pos (mul_pos hε hγ₀_pos) (by positivity))
  refine ⟨δ, hδ_pos, fun γ hγ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hγ_ge : γ₀ / 2 < γ := by linarith [abs_lt.mp (hdist.trans_le (min_le_left _ _))]
  have hsqrt_le : Real.sqrt (γ₀ / 2) ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ_ge.le
  have hbound_R : ‖WithLp.toLp 2 r‖ / Real.sqrt γ ≤ R := by
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr (half_pos hγ₀_pos)) hsqrt_le
  have hdist_lt : |γ - γ₀| < ε * γ₀ / (2 * (R + 1)) :=
    hdist.trans_le (min_le_right _ _)
  have hstep := hlip γ hγ
  calc dist (WithLp.toLp 2 (n γ)) (WithLp.toLp 2 (n γ₀))
      = ‖WithLp.toLp 2 (n γ) - WithLp.toLp 2 (n γ₀)‖ := dist_eq_norm _ _
    _ ≤ |γ - γ₀| / γ₀ * (‖WithLp.toLp 2 r‖ / Real.sqrt γ) := hstep
    _ ≤ |γ - γ₀| / γ₀ * R :=
        mul_le_mul_of_nonneg_left hbound_R (div_nonneg (abs_nonneg _) hγ₀_pos.le)
    _ < (ε * γ₀ / (2 * (R + 1))) / γ₀ * (R + 1) := by
        have hlt1 : |γ - γ₀| / γ₀ < (ε * γ₀ / (2 * (R + 1))) / γ₀ :=
          div_lt_div_of_pos_right hdist_lt hγ₀_pos
        calc |γ - γ₀| / γ₀ * R ≤ |γ - γ₀| / γ₀ * (R + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (abs_nonneg _) hγ₀_pos.le)
          _ < (ε * γ₀ / (2 * (R + 1))) / γ₀ * (R + 1) :=
              mul_lt_mul_of_pos_right hlt1 (by linarith)
    _ = ε / 2 := by field_simp [hγ₀_pos.ne', (show R + 1 ≠ 0 by linarith)]
    _ < ε := half_lt_self hε

/-- Continuity of the residual norm `γ ↦ ‖K n_γ - r‖₂` on `[0, ∞)` (including right-continuity
at `γ = 0`). -/
theorem continuousOn_tikhonovResidual [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b (n γ))
    (h0_feas : Optimization.IsQPFeasible C b 0) :
    ContinuousOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ici 0) := by
  have hIoi : ContinuousOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ioi 0) := by
    have hsol := continuousOn_tikhonovSol_Ioi K r C b n (fun γ hγ ↦ hopt γ hγ.le) h0_feas
    let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι_l := K.toEuclideanLin.toContinuousLinearMap
    have heq : (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) =
        fun γ ↦ ‖L (WithLp.toLp 2 (n γ)) - WithLp.toLp 2 r‖ := by
      ext γ; congr 1
    rw [heq]
    exact ContinuousOn.norm ((L.continuous.comp_continuousOn hsol).sub continuousOn_const)
  intro γ hγ
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hIci : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, hIci, nhdsWithin_union, nhdsWithin_singleton]
    have h0_le : ∀ γ, 0 ≤ γ → ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖ ≤ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ := by
      intro γ hγ
      have h0' := (tikhonov_isQPPrimalOpt_iff K r 0 C b (n 0)).mp (hopt 0 le_rfl)
      have hmin := h0'.2 (n γ) (hopt γ hγ).feasible
      simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at hmin
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have h_ub : ∀ γ, 0 ≤ γ →
        ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖ ^ 2 + γ * ‖WithLp.toLp 2 (n 0)‖ ^ 2 := by
      intro γ hγ
      have hγ' := (tikhonov_isQPPrimalOpt_iff K r γ C b (n γ)).mp (hopt γ hγ)
      have hmin := hγ'.2 (n 0) (hopt 0 le_rfl).feasible
      simp only [tikhonovObj_def] at hmin
      have hnn : 0 ≤ (1 / 2 : ℝ) * γ * ‖WithLp.toLp 2 (n γ)‖ ^ 2 := by positivity
      linarith
    have htend_sq : Tendsto (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ ^ 2)
        (𝓝[>] 0) (𝓝 (‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖ ^ 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by
          have hcont : Continuous (fun γ : ℝ ↦
              ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖ ^ 2 + γ * ‖WithLp.toLp 2 (n 0)‖ ^ 2) := by fun_prop
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun γ hγ ↦ by
          exact pow_le_pow_left₀ (norm_nonneg _) (h0_le γ (le_of_lt hγ)) 2)
        (eventually_nhdsWithin_of_forall fun γ hγ ↦ h_ub γ (le_of_lt hγ))
    have htend : Tendsto (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖)
        (𝓝[>] 0) (𝓝 ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖) := by
      have hsqrt := (Real.continuous_sqrt.tendsto _).comp htend_sq
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_sup.mpr ⟨htend, tendsto_pure_nhds _ _⟩
  · exact (hIoi.continuousAt (Ioi_mem_nhds hγ_pos)).continuousWithinAt

/-- Under generalized nonnegativity constraints `-C n ≤ 0`, `n_γ → 0 = n_∞` and
`‖K n_γ - r‖₂ → ‖r‖₂` as `γ → ∞` (Section 3, following Equation (3.2)). -/
theorem tendsto_tikhonovSol_atTop [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 < γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 (n γ)) :
    Tendsto (fun γ ↦ WithLp.toLp 2 (n γ)) atTop (𝓝 0) ∧
      Tendsto (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) atTop (𝓝 ‖WithLp.toLp 2 r‖) := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  have hbound : ∀ γ, 0 < γ → ‖WithLp.toLp 2 (n γ)‖ ≤ ‖WithLp.toLp 2 r‖ / Real.sqrt γ := by
    intro γ hγ
    have hmin := ((tikhonov_isQPPrimalOpt_iff K r γ (-C) 0 (n γ)).mp (hopt γ hγ)).2 0 h0_feas
    simp only [tikhonovObj_def, mulVec_zero, zero_sub, WithLp.toLp_neg, WithLp.toLp_zero,
      norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
    have hsq : γ * ‖WithLp.toLp 2 (n γ)‖ ^ 2 ≤ ‖WithLp.toLp 2 r‖ ^ 2 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖]
    have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    rw [le_div_iff₀ hsqrt_pos]
    refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt_pos.le) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt hγ.le, mul_comm _ γ]
    exact hsq
  have hsol_tend : Tendsto (fun γ ↦ WithLp.toLp 2 (n γ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun γ hγ ↦ hbound γ (by linarith)⟩) ?_
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine ⟨hsol_tend, ?_⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι_l := K.toEuclideanLin.toContinuousLinearMap
  have heq : (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) =
      fun γ ↦ ‖L (WithLp.toLp 2 (n γ)) - WithLp.toLp 2 r‖ := by
    ext γ; congr 1
  rw [heq]
  have hlim : Tendsto (fun γ ↦ ‖L (WithLp.toLp 2 (n γ)) - WithLp.toLp 2 r‖) atTop
      (𝓝 ‖L 0 - WithLp.toLp 2 r‖) :=
    ((L.continuous.tendsto 0).comp hsol_tend |>.sub tendsto_const_nhds).norm
  simpa [map_zero, zero_sub, norm_neg] using hlim

/-- Under general linear inequality constraints `C n ≤ b`, `n_γ → n_∞` and
`‖K n_γ - r‖₂ → ‖K n_∞ - r‖₂` as `γ → ∞`, where `n_∞` is the minimum-norm feasible element
(Equation (3.2), Section 3). -/
theorem tendsto_tikhonovSol_atTop_general [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ℝ → ι → ℝ) {nInf : ι → ℝ}
    (hopt : ∀ γ, 0 < γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) C b (n γ))
    (hinf : Optimization.IsQPPrimalOpt (1 : Matrix ι ι ℝ) 0 C b nInf) :
    Tendsto (fun γ ↦ WithLp.toLp 2 (n γ)) atTop (𝓝 (WithLp.toLp 2 nInf)) ∧
      Tendsto (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) atTop
        (𝓝 ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖) := by
  have hsq_bound : ∀ γ, 0 < γ →
      ‖WithLp.toLp 2 (n γ)‖ ^ 2 ≤
        ‖WithLp.toLp 2 nInf‖ ^ 2 + ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 / γ := by
    intro γ hγ
    have hmin := ((tikhonov_isQPPrimalOpt_iff K r γ C b (n γ)).mp (hopt γ hγ)).2 nInf hinf.feasible
    simp only [tikhonovObj_def] at hmin
    have hmul : γ * ‖WithLp.toLp 2 (n γ)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 + γ * ‖WithLp.toLp 2 nInf‖ ^ 2 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖]
    have hdiv := div_le_div_of_nonneg_right hmul hγ.le
    rw [mul_div_cancel_left₀ _ hγ.ne', add_div, mul_div_cancel_left₀ _ hγ.ne', add_comm] at hdiv
    exact hdiv
  let R : ℝ := Real.sqrt (‖WithLp.toLp 2 nInf‖ ^ 2 + ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2)
  have hbound_ge1 : ∀ γ, 1 ≤ γ → ‖WithLp.toLp 2 (n γ)‖ ≤ R := by
    intro γ hγ
    have hγ_pos : 0 < γ := by linarith
    have h1 : ‖WithLp.toLp 2 (n γ)‖ ^ 2 ≤
        ‖WithLp.toLp 2 nInf‖ ^ 2 + ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 := by
      have hdiv : ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 / γ ≤
          ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 :=
        div_le_self (sq_nonneg _) hγ
      linarith [hsq_bound γ hγ_pos]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rwa [Real.sq_sqrt (by positivity)])
  have hsol_tend : Tendsto (fun γ ↦ WithLp.toLp 2 (n γ)) atTop (𝓝 (WithLp.toLp 2 nInf)) := by
    rw [tendsto_iff_seq_tendsto]
    intro γ hγ_tend
    have hγ_ge1 : ∀ᶠ k in atTop, (1 : ℝ) ≤ γ k := hγ_tend (Ici_mem_atTop 1)
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hγ_ge1
    have hfreq' : ∀ N : ℕ,
        ∃ k ≥ N, 1 ≤ γ k ∧ ε ≤ dist (WithLp.toLp 2 (n (γ k))) (WithLp.toLp 2 nInf) := by
      intro N
      obtain ⟨k, hk, hdist⟩ := hfreq (max N N₀)
      exact ⟨k, (le_max_left _ _).trans hk, hN₀ k ((le_max_right _ _).trans hk), hdist⟩
    choose φ_step hφ_ge hφ_ge1 hφ_dist using hfreq'
    let φ : ℕ → ℕ := Nat.rec (φ_step 0) (fun _ prev ↦ φ_step (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (φ k + 1))
    have hφ_ge1' (k : ℕ) : 1 ≤ γ (φ k) := by
      cases k with
      | zero => exact hφ_ge1 0
      | succ m => exact hφ_ge1 (φ m + 1)
    have hφ_dist' (k : ℕ) :
        ε ≤ dist (WithLp.toLp 2 (n (γ (φ k)))) (WithLp.toLp 2 nInf) := by
      cases k with
      | zero => exact hφ_dist 0
      | succ m => exact hφ_dist (φ m + 1)
    have hmem_ball (k : ℕ) :
        WithLp.toLp 2 (n (γ (φ k))) ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound_ge1 (γ (φ k)) (hφ_ge1' k)
    obtain ⟨xStar, _, ψ, hψ_mono, hx_conv⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).tendsto_subseq hmem_ball
    let idx := φ ∘ ψ
    have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
    have hγ_sub : Tendsto (fun k ↦ γ (idx k)) atTop atTop :=
      hγ_tend.comp hidx_mono.tendsto_atTop
    have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
      (EuclideanSpace.equiv ι ℝ).continuous
    have hxStar_feas : Optimization.IsQPFeasible C b xStar.ofLp := by
      have hclosed := Optimization.isClosed_qpFeasibleSet C b
      have hmem : ∀ k, (WithLp.toLp 2 (n (γ (idx k)))).ofLp ∈ Optimization.qpFeasibleSet C b :=
        fun k ↦ (hopt (γ (idx k)) (by change 0 < γ (φ (ψ k)); linarith [hφ_ge1' (ψ k)])).feasible
      exact hclosed.mem_of_tendsto ((hcont_ofLp.tendsto xStar).comp hx_conv)
        (Eventually.of_forall hmem)
    have hnorm_lim : Tendsto (fun k ↦ ‖WithLp.toLp 2 (n (γ (idx k)))‖ ^ 2) atTop
        (𝓝 (‖xStar‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto xStar).comp hx_conv
    have hub_lim : Tendsto
        (fun k ↦ ‖WithLp.toLp 2 nInf‖ ^ 2 + ‖WithLp.toLp 2 (K *ᵥ nInf - r)‖ ^ 2 / γ (idx k))
        atTop (𝓝 (‖WithLp.toLp 2 nInf‖ ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hγ_sub)
    have hxStar_sq_le : ‖xStar‖ ^ 2 ≤ ‖WithLp.toLp 2 nInf‖ ^ 2 :=
      le_of_tendsto_of_tendsto hnorm_lim hub_lim (Eventually.of_forall fun k ↦
        hsq_bound (γ (idx k)) (by change 0 < γ (φ (ψ k)); linarith [hφ_ge1' (ψ k)]))
    have hxStar_opt : Optimization.IsQPPrimalOpt (1 : Matrix ι ι ℝ) 0 C b xStar.ofLp := by
      rw [Optimization.isQPPrimalOpt_iff]
      refine ⟨hxStar_feas, fun m hm ↦ ?_⟩
      have hq_le : Optimization.qpObj (1 : Matrix ι ι ℝ) 0 xStar.ofLp ≤
          Optimization.qpObj (1 : Matrix ι ι ℝ) 0 nInf := by
        simp only [Optimization.qpObj_def, zero_dotProduct, one_mulVec, zero_add]
        have hx : xStar.ofLp ⬝ᵥ xStar.ofLp = ‖xStar‖ ^ 2 := by
          rw [← euclidean_norm_sq_toLp]
        have hi : nInf ⬝ᵥ nInf = ‖WithLp.toLp 2 nInf‖ ^ 2 := (euclidean_norm_sq_toLp nInf).symm
        rw [hx, hi]
        linarith
      exact hq_le.trans (hinf.le_of_feasible hm)
    have hxStar_eq : xStar = WithLp.toLp 2 nInf := by
      have heq := Optimization.eq_of_isQPPrimalOpt_of_posDef Matrix.PosDef.one hxStar_opt hinf
      ext i; exact congrFun heq i
    rw [hxStar_eq] at hx_conv
    have hdist_lim :
        Tendsto (fun k ↦ dist (WithLp.toLp 2 (n (γ (idx k)))) (WithLp.toLp 2 nInf)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx_conv
    have hge_lim : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hφ_dist' (ψ k))
    linarith
  refine ⟨hsol_tend, ?_⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι_l := K.toEuclideanLin.toContinuousLinearMap
  have heq : (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) =
      fun γ ↦ ‖L (WithLp.toLp 2 (n γ)) - WithLp.toLp 2 r‖ := by
    ext γ; congr 1
  rw [heq]
  exact (((L.continuous.tendsto _).comp hsol_tend).sub tendsto_const_nhds).norm

/-- **Discrepancy principle bijection**: under conical constraints `-C n ≤ 0`, if every
regularized solution `n_γ` (`γ ≥ 0`) satisfies `‖K n_γ - r‖₂ < ‖r‖₂`, then setting
`r₀ = ‖K n₀ - r‖₂` and `r_∞ = ‖r‖₂`, the residual `γ ↦ ‖K n_γ - r‖₂` is strictly increasing on
`[0, ∞)` and for every `τ ∈ [r₀, r_∞)` there exists a unique `γ ∈ [0, ∞)` with
`‖K n_γ - r‖₂ = τ` (holding without requiring full row rank of `C`). -/
theorem discrepancy_principle_bijection [DecidableEq ι] [Finite κ] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} (n : ℝ → ι → ℝ)
    (hopt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 (n γ))
    (hlt : ∀ γ, 0 ≤ γ → ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ < ‖WithLp.toLp 2 r‖) :
    let r₀ := ‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖
    let r_inf := ‖WithLp.toLp 2 r‖
    StrictMonoOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ici 0) ∧
      ∀ τ, τ ∈ Set.Ico r₀ r_inf →
        ∃! γ, 0 ≤ γ ∧ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ = τ := by
  intro r₀ r_inf
  have hne : ∀ α β, 0 ≤ β → β < α → n α ≠ n β := fun α β hβ hβα ↦
    pairwise_ne_of_conical_residual_lt hβ hβα (hopt α (hβ.trans hβα.le)) (hopt β hβ)
      (hlt α (hβ.trans hβα.le))
  have hmono : StrictMonoOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ici 0) :=
    residual_strictMono_of_pairwise_ne n hopt hne
  refine ⟨hmono, fun τ hτ ↦ ?_⟩
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  have hcont := continuousOn_tikhonovResidual K r (-C) 0 n hopt h0_feas
  have htend := (tendsto_tikhonovSol_atTop K r C n (fun γ hγ ↦ hopt γ hγ.le)).2
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ τ < ‖WithLp.toLp 2 (K *ᵥ n M - r)‖ := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hτ.2))
    refine ⟨max M₀ 1, by positivity, hM₀ (max M₀ 1) (le_max_left _ _)⟩
  have hivt := intermediate_value_Icc hM_pos.le (hcont.mono (Set.Icc_subset_Ici_self))
  have hmem : τ ∈ Set.Icc (‖WithLp.toLp 2 (K *ᵥ n 0 - r)‖) (‖WithLp.toLp 2 (K *ᵥ n M - r)‖) :=
    ⟨hτ.1, hM.le⟩
  obtain ⟨γ, hγ_Icc, hγ_eq⟩ := hivt hmem
  refine ⟨γ, ⟨hγ_Icc.1, hγ_eq⟩, fun γ' ⟨hγ'0, hγ'eq⟩ ↦ ?_⟩
  by_contra hne_γ
  rcases lt_or_gt_of_ne hne_γ with hlt_γ | hgt_γ
  · exact (hmono hγ'0 hγ_Icc.1 hlt_γ).ne (hγ'eq.trans hγ_eq.symm)
  · exact (hmono hγ_Icc.1 hγ'0 hgt_γ).ne (hγ_eq.trans hγ'eq.symm)

/-- **Cholesky transformation for generalized Tikhonov regularization.**
For positive definite `R : Matrix (Fin N) (Fin N) ℝ`, Cholesky factorization yields
an invertible upper-triangular matrix `U` with positive diagonal and `Uᵀ * U = R`, so that
substituting `n = U⁻¹ v` reduces the generalized Tikhonov QP with penalty `γ nᵀ R n` and
constraints `0 ≤ C n` to the standard Tikhonov QP with matrix `K * U⁻¹` and constraint matrix
`C * U⁻¹` (preserving full row rank). -/
theorem generalized_tikhonov_cholesky_reduction {N N_l k : ℕ}
    (K : Matrix (Fin N_l) (Fin N) ℝ) (r : Fin N_l → ℝ) (C : Matrix (Fin k) (Fin N) ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosDef) (γ : ℝ) :
    ∃ U : Matrix (Fin N) (Fin N) ℝ,
      U.IsUpperTriangular ∧ (∀ i, 0 < U i i) ∧ Uᵀ * U = R ∧ IsUnit U.det ∧
        (LinearIndependent ℝ C ↔ LinearIndependent ℝ (C * U⁻¹)) ∧
        ∀ v : Fin N → ℝ,
          let n := U⁻¹ *ᵥ v
          ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n - r)‖ ^ 2 + (1 / 2 : ℝ) * γ * (n ⬝ᵥ (R *ᵥ n)) =
            tikhonovObj (K * U⁻¹) r γ v) ∧
          (Optimization.IsQPFeasible (-C) 0 n ↔ Optimization.IsQPFeasible (-(C * U⁻¹)) 0 v) := by
  obtain ⟨U, hU_tri, hU_diag, hUU⟩ := hR.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hUU' : Uᵀ * U = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUU
  have hU_det : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hU_diag i).ne'
  refine ⟨U, hU_tri, hU_diag, hUU', hU_det, ?_, fun v ↦ ?_⟩
  · let e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin (U⁻¹)ᵀ) (Matrix.mulVecLin Uᵀ)
        (LinearMap.ext fun x ↦ by
          change ((U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ x)) = x
          rw [mulVec_mulVec, ← transpose_mul, Matrix.mul_nonsing_inv U hU_det, transpose_one,
            one_mulVec])
        (LinearMap.ext fun x ↦ by
          change (Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ x)) = x
          rw [mulVec_mulVec, ← transpose_mul, Matrix.nonsing_inv_mul U hU_det, transpose_one,
            one_mulVec])
    have hcomp : (C * U⁻¹ : Matrix (Fin k) (Fin N) ℝ) = fun i ↦ e (C i) := by
      ext i j
      change ∑ m, C i m * U⁻¹ m j = ((U⁻¹)ᵀ *ᵥ C i) j
      simp [mulVec, dotProduct, transpose_apply, mul_comm]
    rw [hcomp]
    exact ⟨fun h ↦ h.map' e.toLinearMap e.ker, fun h ↦ h.of_comp e.toLinearMap⟩
  · constructor
    · rw [tikhonovObj_def, ← hUU', mulVec_mulVec]
      have hquad : (U⁻¹ *ᵥ v) ⬝ᵥ ((Uᵀ * U) *ᵥ (U⁻¹ *ᵥ v)) = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [← mulVec_mulVec, ← transpose_mulVec_dotProduct', transpose_transpose, mulVec_mulVec,
          Matrix.mul_nonsing_inv U hU_det, one_mulVec, euclidean_norm_sq_toLp]
      rw [hquad]
    · simp only [Optimization.isQPFeasible_iff, mulVec_mulVec, Matrix.neg_mul, neg_mulVec]

end DiscrepancyPrinciple

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial `Fin 2` witness verifying that all hypotheses of the monotonicity and
discrepancy-principle theorems hold simultaneously on a genuine `2 × 2` constrained Tikhonov
problem with full-row-rank `C = I_2` and positive target `r = ![1, 2]`, giving
`n_γ = ![1/(1+γ), 2/(1+γ)]` and strict residual monotonicity. -/
theorem exists_discrepancy_principle_witness_fin2 :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (n : ℝ → Fin 2 → ℝ),
      LinearIndependent ℝ C ∧
      (∀ γ, 0 ≤ γ →
        Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 (n γ)) ∧
      (∀ γ, 0 ≤ γ → ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ < ‖WithLp.toLp 2 r‖) ∧
      StrictMonoOn (fun γ ↦ ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖) (Set.Ici 0) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := ![1, 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let n : ℝ → Fin 2 → ℝ := fun γ i ↦ r i / (1 + γ)
  have hC : LinearIndependent ℝ C := by
    change LinearIndependent ℝ (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hi := congrFun ha i
    simp [Matrix.one_apply] at hi
    fin_cases i <;> simpa using hi
  have hopt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K γ) (tikhonovGrad K r) (-C) 0 (n γ) := by
    intro γ hγ
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨fun i ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos, C, one_mulVec, n]
      fin_cases i
      · change 0 ≤ (1 : ℝ) / (1 + γ); positivity
      · change 0 ≤ (2 : ℝ) / (1 + γ); positivity
    · have h_opt_coord : ∀ i : Fin 2,
          (1 / 2 : ℝ) * (n γ i - r i) ^ 2 + (1 / 2 : ℝ) * γ * (n γ i) ^ 2 ≤
            (1 / 2 : ℝ) * (m i - r i) ^ 2 + (1 / 2 : ℝ) * γ * (m i) ^ 2 := fun i ↦ by
        have hdiff : ((1 / 2 : ℝ) * (m i - r i) ^ 2 + (1 / 2 : ℝ) * γ * (m i) ^ 2) -
            ((1 / 2 : ℝ) * (n γ i - r i) ^ 2 + (1 / 2 : ℝ) * γ * (n γ i) ^ 2) =
            (1 / 2 : ℝ) * (1 + γ) * (m i - n γ i) ^ 2 := by
          dsimp only [n]
          have h1γ : 1 + γ ≠ 0 := by linarith
          field_simp [h1γ]
          ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * (1 + γ) * (m i - n γ i) ^ 2 := by positivity
        linarith
      rw [tikhonovObj_def, tikhonovObj_def, euclidean_norm_sq_toLp, euclidean_norm_sq_toLp,
        euclidean_norm_sq_toLp, euclidean_norm_sq_toLp]
      simp only [K, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
      have h0 := h_opt_coord 0
      have h1 := h_opt_coord 1
      linarith
  have hlt : ∀ γ, 0 ≤ γ → ‖WithLp.toLp 2 (K *ᵥ n γ - r)‖ < ‖WithLp.toLp 2 r‖ := by
    intro γ hγ
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), euclidean_norm_sq_toLp, euclidean_norm_sq_toLp]
    simp only [K, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, n, r,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1γ : 1 + γ ≠ 0 := by linarith
    have h0 : (1 / (1 + γ) - 1) ^ 2 < 1 ^ 2 := by
      have habs : |1 / (1 + γ) - 1| < 1 := by
        rw [abs_lt]
        constructor
        · have : 0 < 1 / (1 + γ) := by positivity
          linarith
        · have : 1 / (1 + γ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
      have hsq := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr habs
      simpa only [sq_abs] using hsq
    have h1 : (2 / (1 + γ) - 2) ^ 2 < 2 ^ 2 := by
      have : (2 / (1 + γ) - 2) ^ 2 = 4 * (1 / (1 + γ) - 1) ^ 2 := by field_simp [h1γ]; ring
      linarith
    linarith
  exact ⟨K, r, C, n, hC, hopt, hlt,
    (discrepancy_principle_bijection n hopt hlt).1⟩

end Witness

end Papers.arxiv_1606_01293
