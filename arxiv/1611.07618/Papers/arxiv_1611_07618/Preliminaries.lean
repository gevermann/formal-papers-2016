module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Taylor

/-!
# Section 2: Notations and Preliminaries

Formalizes Section 2 ("Notations and preliminaries") of Guang-an Zou and Bo Wang, *On the study of
stochastic fractional-order differential equation systems* (`arXiv:1611.07618v1`), in Lean with
standard axioms:

1. **Bi-infinite sequence Hilbert space $\ell^2(\mathbb{Z})$**: series representations for the
   inner product and squared norm on `lp (fun _ : ℤ ↦ ℝ) 2`, infinite-dimensionality over
   $\mathbb{R}$, and separability.
2. **Hilbert-valued $L^2(\Omega, H)$ random variables, scalar-driver Hilbert–Schmidt embedding,
   and Itô isometry**: expectation inner-product and squared-norm formulas on
   `MeasureTheory.Lp H 2 P`, the rank-one continuous linear embedding `scalarNoiseOp` of a real
   Hilbert space $H$ into $\mathbb{R} \to_L H$ with exact Hilbert–Schmidt norm $\|x\|_H$, normal
   scalar Brownian motions `IsNormalScalarBrownian`, and existence plus both unswapped and
   Fubini-swapped Itô isometry $\mathbf{E}\|\int_0^t v(s)\,\mathrm{d}W(s)\|^2 =
   \int_0^t \mathbf{E}\|v(s)\|^2\,\mathrm{d}s$.
3. **Riemann–Liouville, Caputo, and Grünwald–Letnikov fractional operators**: non-integer ceiling
   bounds $n = \lfloor\alpha\rfloor + 1$, explicit basepoint-$0$ Bochner integral representations,
   the Grünwald–Letnikov difference quotient and limit derivative with order-$0$ and order-$1$
   consistency theorems, constant annihilation for Caputo derivatives, and the subtracted-Taylor
   Riemann–Liouville representation of the Caputo derivative on $[0, T]$ and on $\mathbb{R}$.
4. **Caputo–Volterra integral equivalence and upper-index counterexample**: equivalence between
   the $C^n([0, T])$ Caputo initial value problem of order $\alpha \in (n - 1, n)$ and its Volterra
   integral equation on any real Banach space, its singular-regime specialization $\alpha \in
   (0, 1)$, and a concrete counterexample demonstrating that replacing the Taylor sum upper index
   $n - 1$ by $\lfloor\alpha\rfloor - 1$ fails for $\alpha = 1 / 2$.

## Main declarations

- `Papers.arxiv_1611_07618.ell2Z`, `Papers.arxiv_1611_07618.ell2Z_inner_eq_tsum`,
  `Papers.arxiv_1611_07618.ell2Z_norm_sq_eq_tsum`,
  `Papers.arxiv_1611_07618.not_finiteDimensional_ell2Z`,
  `Papers.arxiv_1611_07618.separableSpace_ell2Z`
- `Papers.arxiv_1611_07618.scalarNoiseOp`,
  `Papers.arxiv_1611_07618.isHilbertSchmidt_scalarNoiseOp`,
  `Papers.arxiv_1611_07618.hilbertSchmidtNorm_scalarNoiseOp`,
  `Papers.arxiv_1611_07618.unitHilbertBasis`,
  `Papers.arxiv_1611_07618.IsNormalScalarBrownian`,
  `Papers.arxiv_1611_07618.exists_isNormalScalarBrownian`,
  `Papers.arxiv_1611_07618.exists_hilbert_itoIntegral_and_isometry`
- `Papers.arxiv_1611_07618.floor_add_one_bounds_of_nonint`,
  `Papers.arxiv_1611_07618.riemannLiouvilleIntegral_zero_base_eq`,
  `Papers.arxiv_1611_07618.riemannLiouvilleDerivOrder_zero_base_eq`,
  `Papers.arxiv_1611_07618.caputoDerivOrder_zero_base_eq`
- `Papers.arxiv_1611_07618.genBinom`,
  `Papers.arxiv_1611_07618.grunwaldLetnikovQuotient`,
  `Papers.arxiv_1611_07618.HasGrunwaldLetnikovDerivAt`,
  `Papers.arxiv_1611_07618.grunwaldLetnikovDeriv`,
  `Papers.arxiv_1611_07618.hasGrunwaldLetnikovDerivAt_zero`,
  `Papers.arxiv_1611_07618.hasGrunwaldLetnikovDerivAt_one_of_hasDerivAt`
- `Papers.arxiv_1611_07618.caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor_within`,
  `Papers.arxiv_1611_07618.caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor`,
  `Papers.arxiv_1611_07618.caputoDerivOrder_const_zero`
- `Papers.arxiv_1611_07618.caputo_ivp_iff_volterra_contDiffOn`,
  `Papers.arxiv_1611_07618.caputo_ivp_iff_volterra_Icc`,
  `Papers.arxiv_1611_07618.errata_eq_2_9_floor_sum_counterexample`

## Source correspondence

- Section 2, Eq. (2.1) (`SFOCS.tex`, lines 104–108): `ell2Z`, `summable_ell2Z_mul`,
  `ell2Z_inner_eq_tsum`, `summable_ell2Z_sq`, `ell2Z_norm_sq_eq_tsum`,
  `not_finiteDimensional_ell2Z`, `separableSpace_ell2Z`.
- Section 2, $L_2(\Omega, H)$ and Eq. (2.2) (`SFOCS.tex`, lines 110–116):
  `L2_hilbert_inner_eq_integral`, `L2_hilbert_norm_sq_eq_integral`, `scalarNoiseOp`,
  `isHilbertSchmidt_scalarNoiseOp`, `hilbertSchmidtNorm_scalarNoiseOp`, `unitHilbertBasis`,
  `IsNormalScalarBrownian`, `exists_isNormalScalarBrownian`,
  `ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp`,
  `exists_hilbert_itoIntegral_and_isometry`.
- Section 2, Definitions 1–3 and Eq. (2.8) (`SFOCS.tex`, lines 118–136, 156–159):
  `floor_add_one_bounds_of_nonint`, `riemannLiouvilleIntegral_zero_base_eq`,
  `riemannLiouvilleDerivOrder_zero_base_eq`, `caputoDerivOrder_zero_base_eq`, `genBinom`,
  `grunwaldLetnikovQuotient`, `HasGrunwaldLetnikovDerivAt`, `grunwaldLetnikovDeriv`,
  `hasGrunwaldLetnikovDerivAt_zero`, `hasGrunwaldLetnikovDerivAt_one_of_hasDerivAt`.
- Section 2, Remark 2.1 (1) & (3), Eq. (2.6) (`SFOCS.tex`, lines 137–145):
  `caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor_within`,
  `caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor`, `caputoDerivOrder_const_zero`.
- Section 2, Eqs. (2.7), (2.9), (2.10), and Lemma 2.1 (`SFOCS.tex`, lines 147–176):
  `caputo_ivp_iff_volterra_contDiffOn`, `caputo_ivp_iff_volterra_Icc`,
  `errata_eq_2_9_floor_sum_counterexample`.

## Formalization notes

- In `arXiv:1611.07618v1`, Section 2, Eq. (2.9) (`SFOCS.tex`, lines 162–166), the initial-value
  polynomial in the Volterra equation for $n - 1 < \alpha < n$ ($n = [\alpha] + 1$) is printed with
  upper summation index $[\alpha] - 1$ rather than $n - 1 = [\alpha]$ (and Definition 3, Eq. (2.5)
  prints $[(t - \alpha) / h]$ rather than $[t / h]$). For $\alpha = 1 / 2 \in (0, 1)$, $[\alpha] =
  0$, so the sum up to $[\alpha] - 1$ is empty and omits the initial value $y(0) = y_0$ that the
  paper itself restores in Eq. (2.10) (`errata_eq_2_9_floor_sum_counterexample`). The sharp
  deterministic ($\sigma = 0$, $C^n([0, T])$) equivalence with summation over $0 \le k < n$
  (`Finset.range n`) is proved in `caputo_ivp_iff_volterra_contDiffOn` (since white noise
  $\dot{W}(t) = \mathrm{d}W/\mathrm{d}t$ is not a classical pointwise function; the stochastic case
  uses the mild Volterra formulation Eq. (2.10) directly in Section 3).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_1611_07618

/-! ### Bi-Infinite Sequence Hilbert Space $\ell^2(\mathbb{Z})$ -/

/-- The real Hilbert space $\ell^2(\mathbb{Z})$ of square-summable bi-infinite real sequences,
modeled directly on Mathlib's `lp (fun _ : ℤ ↦ ℝ) 2`. -/
abbrev ell2Z : Type := lp (fun _ : ℤ ↦ ℝ) 2

/-- For any two sequences $x, y \in \ell^2(\mathbb{Z})$, the coordinatewise product
$i \mapsto x_i y_i$ is unconditionally summable over $\mathbb{Z}$. -/
theorem summable_ell2Z_mul (x y : ell2Z) : Summable fun i : ℤ ↦ x i * y i :=
  (lp.summable_inner (𝕜 := ℝ) x y).congr fun i ↦ by
    change ⟪x i, y i⟫_ℝ = x i * y i
    simp [mul_comm]

/-- Series representation of the inner product on $\ell^2(\mathbb{Z})$:
$\langle x, y \rangle_{\mathbb{R}} = \sum_{i \in \mathbb{Z}} x_i y_i$. -/
theorem ell2Z_inner_eq_tsum (x y : ell2Z) : ⟪x, y⟫_ℝ = ∑' i : ℤ, x i * y i := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  change ⟪x i, y i⟫_ℝ = x i * y i
  simp [mul_comm]

/-- Every sequence $x \in \ell^2(\mathbb{Z})$ has summable squared coordinates over
$\mathbb{Z}$. -/
theorem summable_ell2Z_sq (x : ell2Z) : Summable fun i : ℤ ↦ (x i) ^ 2 :=
  (summable_ell2Z_mul x x).congr fun i ↦ (sq (x i)).symm

/-- Series representation of the squared norm on $\ell^2(\mathbb{Z})$:
$\|x\|^2 = \sum_{i \in \mathbb{Z}} x_i^2$. -/
theorem ell2Z_norm_sq_eq_tsum (x : ell2Z) : ‖x‖ ^ 2 = ∑' i : ℤ, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, ell2Z_inner_eq_tsum]
  exact tsum_congr fun i ↦ (sq (x i)).symm

/-- The sequence space $\ell^2(\mathbb{Z})$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_ell2Z : ¬ FiniteDimensional ℝ ell2Z := by
  intro _
  let b : HilbertBasis ℤ ℝ ell2Z := default
  have hfin : Finite ℤ := b.orthonormal.linearIndependent.finite
  exact not_finite ℤ

/-- The sequence space $\ell^2(\mathbb{Z})$ is a separable topological space. -/
theorem separableSpace_ell2Z : TopologicalSpace.SeparableSpace ell2Z := by
  let b : HilbertBasis ℤ ℝ ell2Z := default
  let qSpan : List (ℚ × ℤ) → ell2Z := fun l ↦ (l.map fun p ↦ (p.1 : ℝ) • b p.2).sum
  have hq_cnt : Set.Countable (Set.range qSpan) := Set.countable_range qSpan
  have hq_smul : ∀ (q : ℚ) (l : List (ℚ × ℤ)),
      qSpan (l.map fun p ↦ (q * p.1, p.2)) = (q : ℝ) • qSpan l := by
    intro q l
    induction l with
    | nil => simp [qSpan]
    | cons hd tl ih =>
      simp only [qSpan, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, Rat.cast_mul, mul_smul]
  have hspan_sub : (Submodule.span ℝ (Set.range b) : Set ell2Z) ⊆ closure (Set.range qSpan) := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ closure (Set.range qSpan))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact subset_closure ⟨[(1, i)], by simp [qSpan]⟩
    · exact subset_closure ⟨[], by simp [qSpan]⟩
    · intro y z _ _ hy hz
      rw [Metric.mem_closure_iff] at hy hz ⊢
      intro ε hε
      obtain ⟨_, ⟨l₁, rfl⟩, hl₁⟩ := hy (ε / 2) (half_pos hε)
      obtain ⟨_, ⟨l₂, rfl⟩, hl₂⟩ := hz (ε / 2) (half_pos hε)
      refine ⟨qSpan (l₁ ++ l₂), ⟨l₁ ++ l₂, rfl⟩, ?_⟩
      have hsum : qSpan (l₁ ++ l₂) = qSpan l₁ + qSpan l₂ := by
        simp [qSpan, List.map_append, List.sum_append]
      rw [hsum, dist_eq_norm,
        show y + z - (qSpan l₁ + qSpan l₂) = (y - qSpan l₁) + (z - qSpan l₂) by abel]
      rw [dist_eq_norm] at hl₁ hl₂
      exact (norm_add_le _ _).trans_lt (by linarith)
    · intro c y _ hy
      rw [Metric.mem_closure_iff] at hy ⊢
      intro ε hε
      let δ : ℝ := ε / (2 * (|c| + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy δ hδ
      obtain ⟨q, hq⟩ := exists_rat_btwn (show c - ε / (2 * (‖qSpan l‖ + 1)) < c by
        linarith [div_pos hε (by positivity : 0 < 2 * (‖qSpan l‖ + 1))])
      refine ⟨qSpan (l.map fun p ↦ (q * p.1, p.2)), ⟨_, rfl⟩, ?_⟩
      rw [hq_smul q l, dist_eq_norm,
        show c • y - (q : ℝ) • qSpan l = c • (y - qSpan l) + (c - (q : ℝ)) • qSpan l by
          rw [smul_sub, sub_smul]; abel]
      rw [dist_eq_norm] at hl
      have h1 : ‖c • (y - qSpan l)‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |c| * ‖y - qSpan l‖ ≤ |c| * δ := mul_le_mul_of_nonneg_left hl.le (abs_nonneg c)
          _ < (|c| + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
          _ = ε / 2 := by dsimp only [δ]; field_simp
      have h2 : ‖(c - (q : ℝ)) • qSpan l‖ < ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq.2)]
        have hcq : c - (q : ℝ) < ε / (2 * (‖qSpan l‖ + 1)) := by linarith [hq.1]
        calc (c - (q : ℝ)) * ‖qSpan l‖
            ≤ (ε / (2 * (‖qSpan l‖ + 1))) * ‖qSpan l‖ :=
              mul_le_mul_of_nonneg_right hcq.le (norm_nonneg _)
          _ < (ε / (2 * (‖qSpan l‖ + 1))) * (‖qSpan l‖ + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
          _ = ε / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨⟨Set.range qSpan, hq_cnt, ?_⟩⟩
  rw [dense_iff_closure_eq]
  have htop : closure (Submodule.span ℝ (Set.range b) : Set ell2Z) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  exact Set.eq_univ_of_subset (closure_minimal hspan_sub isClosed_closure) htop

/-! ### Hilbert-Valued $L^2(\Omega, H)$, Scalar-Driver Embedding, and Itô Isometry -/

section HilbertStochastic

/-- In the Bochner space $L^2(\Omega, H)$ (`MeasureTheory.Lp H 2 P`), the inner product equals the
expected $H$-inner product $\int_\Omega \langle X(s), Y(s) \rangle_{\mathbb{R}}\,
\mathrm{d}P(s)$. -/
theorem L2_hilbert_inner_eq_integral {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (X Y : Lp H 2 P) :
    ⟪X, Y⟫_ℝ = ∫ x, ⟪X x, Y x⟫_ℝ ∂P :=
  L2.inner_def X Y

/-- In the Bochner space $L^2(\Omega, H)$ (`MeasureTheory.Lp H 2 P`), the squared norm equals the
expected squared $H$-norm $\int_\Omega \|X(s)\|^2\,\mathrm{d}P(s)$. -/
theorem L2_hilbert_norm_sq_eq_integral {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Lp H 2 P) :
    ‖X‖ ^ 2 = ∫ x, ‖X x‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq X, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (X x))

section ScalarNoiseNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Rank-one continuous linear operator $\mathbb{R} \to_L H$ sending $r \mapsto r \cdot x$,
embedding an $H$-valued diffusion integrand into a scalar-driver operator integrand. -/
noncomputable def scalarNoiseOp (x : H) : ℝ →L[ℝ] H :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x

/-- Definitional unfolding of `scalarNoiseOp`. -/
theorem scalarNoiseOp_def (x : H) :
    scalarNoiseOp x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x := rfl

/-- Evaluation of `scalarNoiseOp x` on a real scalar $r \in \mathbb{R}$ yields $r \cdot x$. -/
@[simp, grind =]
theorem scalarNoiseOp_apply (x : H) (r : ℝ) : scalarNoiseOp x r = r • x := by
  simp [scalarNoiseOp_def]

/-- `scalarNoiseOp` maps $0 \in H$ to $0 \in \mathbb{R} \to_L H$. -/
@[simp, grind =]
theorem scalarNoiseOp_zero : scalarNoiseOp (0 : H) = 0 := by
  ext; simp

/-- `scalarNoiseOp` preserves addition in $H$. -/
theorem scalarNoiseOp_add (x y : H) :
    scalarNoiseOp (x + y) = scalarNoiseOp x + scalarNoiseOp y := by
  ext; simp [smul_add]

/-- `scalarNoiseOp` preserves negation in $H$. -/
theorem scalarNoiseOp_neg (x : H) : scalarNoiseOp (-x) = -scalarNoiseOp x := by
  ext; simp

/-- `scalarNoiseOp` preserves subtraction in $H$. -/
theorem scalarNoiseOp_sub (x y : H) :
    scalarNoiseOp (x - y) = scalarNoiseOp x - scalarNoiseOp y := by
  ext; simp [smul_sub]

/-- `scalarNoiseOp` commutes with real scalar multiplication in $H$. -/
theorem scalarNoiseOp_smul (c : ℝ) (x : H) :
    scalarNoiseOp (c • x) = c • scalarNoiseOp x := by
  refine ContinuousLinearMap.ext fun r ↦ ?_
  simp [smul_comm r c x]

/-- Operator norm isometry of `scalarNoiseOp`: $\|r \mapsto r \cdot x\|_{\mathrm{op}} = \|x\|$. -/
@[simp]
theorem norm_scalarNoiseOp (x : H) : ‖scalarNoiseOp x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun r ↦ ?_
    rw [scalarNoiseOp_apply, norm_smul, mul_comm]
  · simpa using (scalarNoiseOp x).le_opNorm (1 : ℝ)

/-- Continuity of `scalarNoiseOp : H → (ℝ →L[ℝ] H)`. -/
theorem continuous_scalarNoiseOp : Continuous (scalarNoiseOp (H := H)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro y hy
  rw [dist_eq_norm, ← scalarNoiseOp_sub, norm_scalarNoiseOp, ← dist_eq_norm]
  exact hy

end ScalarNoiseNormed

/-- Canonical one-element orthonormal Hilbert basis of $\mathbb{R}$ indexed by `Unit`, sending
`()` to $1 \in \mathbb{R}$. -/
noncomputable def unitHilbertBasis : HilbertBasis Unit ℝ ℝ :=
  HilbertBasis.mk (v := fun _ : Unit ↦ (1 : ℝ))
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j])
    (fun r _ ↦ Submodule.le_topologicalClosure _
      (Submodule.mem_span_range_iff_exists_fun _ |>.mpr ⟨fun _ ↦ r, by simp⟩))

/-- Evaluation of `unitHilbertBasis` at any element of `Unit` is $1$. -/
@[simp, grind =]
theorem unitHilbertBasis_apply (u : Unit) : unitHilbertBasis u = (1 : ℝ) := by
  simp [unitHilbertBasis]

section ScalarNoiseHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every rank-one scalar-noise operator `scalarNoiseOp x : ℝ →L[ℝ] H` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_scalarNoiseOp (x : H) : (scalarNoiseOp x).IsHilbertSchmidt :=
  ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (scalarNoiseOp x)

/-- Exact Hilbert–Schmidt norm of `scalarNoiseOp x`:
$\|\mathrm{scalarNoiseOp}(x)\|_{\mathrm{HS}} = \|x\|_H$. -/
@[simp]
theorem hilbertSchmidtNorm_scalarNoiseOp [CompleteSpace H] (x : H) :
    (scalarNoiseOp x).hilbertSchmidtNorm = ‖x‖ := by
  rw [(scalarNoiseOp x).hilbertSchmidtNorm_eq_sqrt unitHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  simp [unitHilbertBasis_apply, ENNReal.toReal_pow, Real.sqrt_sq (norm_nonneg x)]

end ScalarNoiseHilbert

/-- A real-valued stochastic process $W : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ is a
**normal scalar Brownian motion** relative to $(\mathcal{F}, P)$ if the single-mode family
`fun _ : Unit ↦ W` is a normal cylindrical Brownian motion (`IsNormalCylindricalBrownian`). -/
def IsNormalScalarBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsNormalCylindricalBrownian ℱ (fun _ : Unit ↦ W) P

/-- Definitional unfolding of `IsNormalScalarBrownian`. -/
theorem isNormalScalarBrownian_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsNormalScalarBrownian ℱ W P =
      ProbabilityTheory.IsNormalCylindricalBrownian ℱ (fun _ : Unit ↦ W) P := rfl

/-- Unfolding equivalence for `IsNormalScalarBrownian`. -/
@[simp, grind =]
theorem isNormalScalarBrownian_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsNormalScalarBrownian ℱ W P ↔
      ProbabilityTheory.IsNormalCylindricalBrownian ℱ (fun _ : Unit ↦ W) P := Iff.rfl

/-- The underlying measure $P$ of a normal scalar Brownian motion is a probability measure. -/
theorem IsNormalScalarBrownian.isProbabilityMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) : IsProbabilityMeasure P :=
  ProbabilityTheory.IsNormalCylindricalBrownian.isProbabilityMeasure hW

/-- Every trajectory $t \mapsto W_t(\omega)$ of a normal scalar Brownian motion is continuous on
$\mathbb{R}_{\ge 0}$. -/
theorem IsNormalScalarBrownian.continuous_path {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) (ω : Ω) : Continuous (fun t ↦ W t ω) :=
  ProbabilityTheory.IsNormalCylindricalBrownian.continuous_path hW () ω

/-- Every normal scalar Brownian motion is a standard real Brownian motion. -/
theorem IsNormalScalarBrownian.isBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) : ProbabilityTheory.IsBrownianReal W P :=
  ProbabilityTheory.IsNormalCylindricalBrownian.isBrownianReal hW ()

/-- Unconditional existence of a nontrivial filtered probability space carrying a normal scalar
Brownian motion in any universe `u`. -/
theorem exists_isNormalScalarBrownian.{u} :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsNormalScalarBrownian Ω mΩ ℱ W P := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian.{u} (ULift.{u} Unit)
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, β (ULift.up ()), ?_⟩
  rw [isNormalScalarBrownian_iff, ProbabilityTheory.isNormalCylindricalBrownian_iff] at *
  obtain ⟨hprob, hpre, hcont, _, hnull, hrc⟩ := hβ
  refine ⟨hprob, ?_, fun _ x ↦ hcont (ULift.up ()) x, ?_, hnull, hrc⟩
  · have hcomp := hpre.comp_equiv Equiv.ulift.symm
    have hfun : (fun k : Unit ↦ β (Equiv.ulift.symm k)) = fun _ : Unit ↦ β (ULift.up ()) := by
      ext k; cases k; rfl
    rwa [hfun] at hcomp
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨u, hu⟩
    · simp
    · have hS : S = {u} := by
        ext v; simp [Subsingleton.elim v u, hu]
      subst hS
      rw [Finset.prod_singleton]
      congr 1
      ext x
      simp only [Set.mem_iInter, Finset.mem_singleton]
      exact ⟨fun h ↦ h u trivial, fun h i _ ↦ Subsingleton.elim i u ▸ h⟩

private lemma integral_setIntegral_norm_sq_swap_of_stronglyProgressiveOn
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {v : ℝ≥0 → Ω → H}
    (hv_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T v)
    (hv_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖v s.toNNReal ω‖ ^ 2) (Set.Icc 0 T))
    (hv_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖v s.toNNReal ω‖ ^ 2) P) :
    ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) ∂P =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P) := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
  have _ : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Icc]⟩
  have hsq_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖v s ω‖ ^ 2) :=
    hv_prog.norm.comp_continuous (continuous_pow 2)
  let g : Ω × ℝ → ℝ :=
    Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) T).indicator (fun r ↦ ‖v r.toNNReal ω‖ ^ 2) s
  have hg_mem (ω : Ω) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
      g (ω, s) = ‖v s.toNNReal ω‖ ^ 2 :=
    Set.indicator_of_mem (hsub hs) (fun r : ℝ ↦ ‖v r.toNNReal ω‖ ^ 2)
  have hg_sm : StronglyMeasurable g :=
    hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have ht_sub_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) P := by
    have hsm_t : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) P := by
      refine (hg_sm.integral_prod_right (ν := μt)).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hg_mem ω hs
    refine hv_int.mono' hsm_t (hv_ae.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  have hg_int : Integrable g (P.prod μt) := by
    rw [integrable_prod_iff hg_sm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hv_ae] with ω hω
      exact (hω.mono_set hsub).congr_fun (fun s hs ↦ (hg_mem ω hs).symm) measurableSet_Icc
    · refine ht_sub_int.congr (Eventually.of_forall fun ω ↦ ?_)
      refine (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      rw [hg_mem ω hs, Real.norm_of_nonneg (sq_nonneg _)]
  have hswap := integral_integral_swap (f := fun ω s ↦ g (ω, s)) hg_int
  have hlhs : (∫ ω, (∫ s, g (ω, s) ∂μt) ∂P) =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hg_mem ω hs)
  have hrhs : (∫ s, (∫ ω, g (ω, s) ∂P) ∂μt) =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ hg_mem ω hs)
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Itô isometry** (both iterated-integral orders) for any $H$-valued Wiener integral $I$ of a
scalar-driver integrand `fun s ω ↦ scalarNoiseOp (v s ω)` driven by a normal scalar Brownian motion
$W$. -/
theorem ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) {T : ℝ≥0}
    {v I : ℝ≥0 → Ω → H}
    (hv_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T v)
    (hI : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W)
      unitHilbertBasis T (fun s ω ↦ scalarNoiseOp (v s ω)) I) :
    (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) ∂P) ∧
    (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P)) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hunswapped : ∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) ∂P := by
    intro t ht
    simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hI.integral_norm_sq_eq ht
  have hv_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖v s.toNNReal ω‖ ^ 2) (Set.Icc 0 T) := by
    simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hI.ae_integrableOn_hilbertSchmidtNorm_sq
  have hv_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖v s.toNNReal ω‖ ^ 2) P := by
    simpa only [hilbertSchmidtNorm_scalarNoiseOp] using
      hI.integrable_integral_hilbertSchmidtNorm_sq
  refine ⟨hunswapped, fun t ht ↦ (hunswapped t ht).trans
    (integral_setIntegral_norm_sq_swap_of_stronglyProgressiveOn ht hv_prog hv_ae hv_int)⟩

/-- **Existence and Itô isometry of the Hilbert-space stochastic integral against a scalar Wiener
process**: for any complete real Hilbert space $H$, normal scalar Brownian motion $W$, horizon
$T \in \mathbb{R}_{\ge 0}$, and strongly progressive square-integrable $H$-valued integrand $v$,
there exists a continuous $H$-valued Wiener integral $I$ satisfying both the pathwise-integrated
and Fubini-swapped Itô isometry
$\mathbf{E}\|I_t\|^2 = \int_0^t \mathbf{E}\|v(s)\|^2\,\mathrm{d}s$ for all $t \le T$. -/
theorem exists_hilbert_itoIntegral_and_isometry
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P) (T : ℝ≥0) {v : ℝ≥0 → Ω → H}
    (hv_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T v)
    (hv_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖v s.toNNReal ω‖ ^ 2) (Set.Icc 0 T))
    (hv_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖v s.toNNReal ω‖ ^ 2) P) :
    ∃ I : ℝ≥0 → Ω → H,
      ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W)
        unitHilbertBasis T (fun s ω ↦ scalarNoiseOp (v s ω)) I ∧
      (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖v s.toNNReal ω‖ ^ 2) ∂P) ∧
      (∀ t ≤ T, ∫ ω, ‖I t ω‖ ^ 2 ∂P =
        ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖v s.toNNReal ω‖ ^ 2 ∂P)) := by
  have hΦ_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ scalarNoiseOp (v s ω)) :=
    hv_prog.comp_continuous continuous_scalarNoiseOp
  have hΦ_hs : ∀ s ≤ T, ∀ ω, (scalarNoiseOp (v s ω)).IsHilbertSchmidt :=
    fun s _ ω ↦ isHilbertSchmidt_scalarNoiseOp (v s ω)
  have hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (scalarNoiseOp (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
    simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hv_ae
  have hΦ_int : Integrable
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (scalarNoiseOp (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
    simpa only [hilbertSchmidtNorm_scalarNoiseOp] using hv_int
  obtain ⟨I, hI, -, -, -⟩ :=
    ProbabilityTheory.IsNormalCylindricalBrownian.exists_isCylindricalHSWienerIntegral
      hW unitHilbertBasis T hΦ_prog hΦ_hs hΦ_ae hΦ_int
  obtain ⟨hiso_unswapped, hiso_swapped⟩ :=
    ito_isometry_of_isCylindricalHSWienerIntegral_scalarNoiseOp hW hv_prog hI
  exact ⟨I, hI, hiso_unswapped, hiso_swapped⟩

end HilbertStochastic

/-! ### Fractional Integrals, Riemann–Liouville, Caputo, and Grünwald–Letnikov Derivatives -/

section FractionalOperators

/-- For any positive non-integer real order $\alpha > 0$ ($\alpha \notin \mathbb{N}$), setting
$n = \lfloor\alpha\rfloor + 1$ yields $1 \le n$ and $n - 1 < \alpha < n$. -/
theorem floor_add_one_bounds_of_nonint {α : ℝ} (hα : 0 < α) (hnonint : ∀ m : ℕ, α ≠ (m : ℝ)) :
    1 ≤ ⌊α⌋₊ + 1 ∧ ((⌊α⌋₊ + 1 : ℕ) : ℝ) - 1 < α ∧ α < ((⌊α⌋₊ + 1 : ℕ) : ℝ) := by
  refine ⟨Nat.le_add_left 1 ⌊α⌋₊, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact lt_of_le_of_ne (Nat.floor_le hα.le) (hnonint ⌊α⌋₊).symm
  · simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one α

section BasepointZeroFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Basepoint-$0$ Bochner integral representation of the Riemann–Liouville fractional integral:
$(I_{0^+}^\alpha g)(t) = \Gamma(\alpha)^{-1} \int_{(0, t)} (t - s)^{\alpha - 1} g(s)\,
\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_zero_base_eq (α : ℝ) (g : ℝ → E) (t : ℝ) :
    riemannLiouvilleIntegral α 0 g t =
      (Real.Gamma α)⁻¹ • ∫ s in Set.Ioo 0 t, (t - s) ^ (α - 1) • g s := by
  rw [riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [div_eq_inv_mul, mul_smul]

/-- Basepoint-$0$ representation of the order-$(n, \alpha)$ Riemann–Liouville fractional derivative
pulling $\Gamma(n - \alpha)^{-1}$ out of the $n$-th derivative and writing the kernel with
reciprocal exponent $\alpha + 1 - n$. -/
theorem riemannLiouvilleDerivOrder_zero_base_eq (n : ℕ) (α : ℝ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleDerivOrder n α 0 f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ •
        iteratedDeriv n
          (fun u ↦ ∫ s in Set.Ioo 0 u, ((u - s) ^ (α + 1 - (n : ℝ)))⁻¹ • f s) t := by
  have hfun : riemannLiouvilleIntegral ((n : ℝ) - α) 0 f =
      (Real.Gamma ((n : ℝ) - α))⁻¹ •
        fun u ↦ ∫ s in Set.Ioo 0 u, ((u - s) ^ (α + 1 - (n : ℝ)))⁻¹ • f s := by
    ext u
    rw [riemannLiouvilleIntegral_zero_base_eq, Pi.smul_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hus : 0 ≤ u - s := (sub_pos.mpr hs.2).le
    rw [← Real.rpow_neg hus, show -(α + 1 - (n : ℝ)) = (n : ℝ) - α - 1 by ring]
  rw [riemannLiouvilleDerivOrder_def, hfun, iteratedDeriv_const_smul_field]

/-- Basepoint-$0$ Bochner integral representation of the order-$(n, \alpha)$ Caputo fractional
derivative with kernel $(t - s)^{-(\alpha + 1 - n)}$. -/
theorem caputoDerivOrder_zero_base_eq (n : ℕ) (α : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivOrder n α 0 f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ •
        ∫ s in Set.Ioo 0 t, ((t - s) ^ (α + 1 - (n : ℝ)))⁻¹ • iteratedDeriv n f s := by
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_zero_base_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
  rw [← Real.rpow_neg hts, show -(α + 1 - (n : ℝ)) = (n : ℝ) - α - 1 by ring]

end BasepointZeroFormulas

/-! ### Generalized Binomial Coefficients and Grünwald–Letnikov Fractional Derivative -/

/-- Generalized real binomial coefficient
$\binom{\alpha}{j} = \frac{\prod_{k=0}^{j-1} (\alpha - k)}{j!}$ for $\alpha \in \mathbb{R}$ and
$j \in \mathbb{N}$. -/
noncomputable def genBinom (α : ℝ) (j : ℕ) : ℝ :=
  (∏ k ∈ Finset.range j, (α - (k : ℝ))) / (j.factorial : ℝ)

/-- Definitional unfolding of `genBinom`. -/
theorem genBinom_def (α : ℝ) (j : ℕ) :
    genBinom α j = (∏ k ∈ Finset.range j, (α - (k : ℝ))) / (j.factorial : ℝ) := rfl

/-- At $j = 0$, $\binom{\alpha}{0} = 1$. -/
@[simp, grind =]
theorem genBinom_zero (α : ℝ) : genBinom α 0 = 1 := by
  simp [genBinom_def]

/-- At $j = 1$, $\binom{\alpha}{1} = \alpha$. -/
@[simp, grind =]
theorem genBinom_one (α : ℝ) : genBinom α 1 = α := by
  simp [genBinom_def]

/-- Multiplicative step recursion for `genBinom`:
$\binom{\alpha}{j + 1} = \binom{\alpha}{j} \cdot \frac{\alpha - j}{j + 1}$. -/
theorem genBinom_succ (α : ℝ) (j : ℕ) :
    genBinom α (j + 1) = genBinom α j * ((α - (j : ℝ)) / ((j : ℝ) + 1)) := by
  rw [genBinom_def, genBinom_def, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

/-- For $\alpha = 0$ and any $j \ge 1$, $\binom{0}{j} = 0$. -/
theorem genBinom_zero_left_of_pos {j : ℕ} (hj : 0 < j) : genBinom 0 j = 0 := by
  rw [genBinom_def]
  have hprod : (∏ k ∈ Finset.range j, ((0 : ℝ) - (k : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
  rw [hprod, zero_div]

/-- For natural numbers $n, j \in \mathbb{N}$, `genBinom (n : ℝ) j` agrees with the classical
binomial coefficient `(n.choose j : ℝ)`. -/
theorem genBinom_natCast (n j : ℕ) : genBinom (n : ℝ) j = (n.choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [genBinom_succ, ih]
    rcases lt_or_ge n (j + 1) with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hstrict
      · simp
      · rw [Nat.choose_eq_zero_of_lt hstrict, Nat.cast_zero, zero_mul]
    · have hchoose : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
        have hnat := Nat.choose_succ_right_eq n j
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (Nat.le_of_succ_le hle)] at hcast
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [← mul_div_assoc, div_eq_iff hj1]
      exact hchoose.symm

/-- For $\alpha = 1$ and $j \ge 2$, $\binom{1}{j} = 0$. -/
theorem genBinom_one_of_two_le {j : ℕ} (hj : 2 ≤ j) : genBinom 1 j = 0 := by
  simpa using genBinom_natCast 1 j |>.trans (by simp [Nat.choose_eq_zero_of_lt hj])

section GrunwaldLetnikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference quotient of order $\alpha$ and step $h$ for the Grünwald–Letnikov fractional
derivative anchored at $0$:
$h^{-\alpha} \sum_{j = 0}^{\lfloor t / h \rfloor} (-1)^j \binom{\alpha}{j} f(t - j h)$. -/
noncomputable def grunwaldLetnikovQuotient (α : ℝ) (f : ℝ → E) (t h : ℝ) : E :=
  (h ^ (-α)) • ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1),
    ((-1 : ℝ) ^ j * genBinom α j) • f (t - (j : ℝ) * h)

/-- Definitional unfolding of `grunwaldLetnikovQuotient`. -/
theorem grunwaldLetnikovQuotient_def (α : ℝ) (f : ℝ → E) (t h : ℝ) :
    grunwaldLetnikovQuotient α f t h =
      (h ^ (-α)) • ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1),
        ((-1 : ℝ) ^ j * genBinom α j) • f (t - (j : ℝ) * h) := rfl

/-- `grunwaldLetnikovQuotient` vanishes on the zero function. -/
@[simp, grind =]
theorem grunwaldLetnikovQuotient_zero_fun (α t h : ℝ) :
    grunwaldLetnikovQuotient α (0 : ℝ → E) t h = 0 := by
  simp [grunwaldLetnikovQuotient_def]

/-- Linearity of `grunwaldLetnikovQuotient` under addition of functions. -/
theorem grunwaldLetnikovQuotient_add (α : ℝ) (f g : ℝ → E) (t h : ℝ) :
    grunwaldLetnikovQuotient α (f + g) t h =
      grunwaldLetnikovQuotient α f t h + grunwaldLetnikovQuotient α g t h := by
  simp [grunwaldLetnikovQuotient_def, smul_add, Finset.sum_add_distrib]

/-- Linearity of `grunwaldLetnikovQuotient` under real scalar multiplication. -/
theorem grunwaldLetnikovQuotient_smul (α c : ℝ) (f : ℝ → E) (t h : ℝ) :
    grunwaldLetnikovQuotient α (c • f) t h = c • grunwaldLetnikovQuotient α f t h := by
  simp only [grunwaldLetnikovQuotient_def, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_comm ((-1 : ℝ) ^ j * genBinom α j) c, smul_comm (h ^ (-α)) c]

/-- Predicate asserting that $f : \mathbb{R} \to E$ has Grünwald–Letnikov fractional derivative $d$
of order $\alpha$ at $t$ as $h \to 0^+$. -/
def HasGrunwaldLetnikovDerivAt (α : ℝ) (f : ℝ → E) (d : E) (t : ℝ) : Prop :=
  Tendsto (grunwaldLetnikovQuotient α f t) (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasGrunwaldLetnikovDerivAt`. -/
theorem hasGrunwaldLetnikovDerivAt_def (α : ℝ) (f : ℝ → E) (d : E) (t : ℝ) :
    HasGrunwaldLetnikovDerivAt α f d t =
      Tendsto (grunwaldLetnikovQuotient α f t) (𝓝[>] 0) (𝓝 d) := rfl

/-- Unfolding equivalence for `HasGrunwaldLetnikovDerivAt`. -/
@[simp, grind =]
theorem hasGrunwaldLetnikovDerivAt_iff {α : ℝ} {f : ℝ → E} {d : E} {t : ℝ} :
    HasGrunwaldLetnikovDerivAt α f d t ↔
      Tendsto (grunwaldLetnikovQuotient α f t) (𝓝[>] 0) (𝓝 d) := Iff.rfl

/-- Grünwald–Letnikov fractional derivative $({}^G D_{0^+}^\alpha f)(t)$ defined as the right-hand
limit `limUnder (𝓝[>] 0) (grunwaldLetnikovQuotient α f t)`. -/
noncomputable def grunwaldLetnikovDeriv (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  limUnder (𝓝[>] 0) (grunwaldLetnikovQuotient α f t)

/-- Definitional unfolding of `grunwaldLetnikovDeriv`. -/
theorem grunwaldLetnikovDeriv_def (α : ℝ) (f : ℝ → E) (t : ℝ) :
    grunwaldLetnikovDeriv α f t = limUnder (𝓝[>] 0) (grunwaldLetnikovQuotient α f t) := rfl

/-- Uniqueness of Grünwald–Letnikov fractional derivatives at a point. -/
theorem HasGrunwaldLetnikovDerivAt.unique {α t : ℝ} {f : ℝ → E} {d₁ d₂ : E}
    (h₁ : HasGrunwaldLetnikovDerivAt α f d₁ t) (h₂ : HasGrunwaldLetnikovDerivAt α f d₂ t) :
    d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Whenever `HasGrunwaldLetnikovDerivAt α f d t` holds, `grunwaldLetnikovDeriv α f t = d`. -/
theorem HasGrunwaldLetnikovDerivAt.grunwaldLetnikovDeriv_eq {α t : ℝ} {f : ℝ → E} {d : E}
    (h : HasGrunwaldLetnikovDerivAt α f d t) : grunwaldLetnikovDeriv α f t = d :=
  h.limUnder_eq

/-- Addition rule for `HasGrunwaldLetnikovDerivAt`. -/
theorem HasGrunwaldLetnikovDerivAt.add {α t : ℝ} {f g : ℝ → E} {df dg : E}
    (hf : HasGrunwaldLetnikovDerivAt α f df t) (hg : HasGrunwaldLetnikovDerivAt α g dg t) :
    HasGrunwaldLetnikovDerivAt α (f + g) (df + dg) t := by
  rw [hasGrunwaldLetnikovDerivAt_iff] at hf hg ⊢
  exact (hf.add hg).congr fun h ↦ (grunwaldLetnikovQuotient_add α f g t h).symm

/-- Scalar multiplication rule for `HasGrunwaldLetnikovDerivAt`. -/
theorem HasGrunwaldLetnikovDerivAt.const_smul {α t : ℝ} (c : ℝ) {f : ℝ → E} {d : E}
    (hf : HasGrunwaldLetnikovDerivAt α f d t) :
    HasGrunwaldLetnikovDerivAt α (c • f) (c • d) t := by
  rw [hasGrunwaldLetnikovDerivAt_iff] at hf ⊢
  exact (hf.const_smul c).congr fun h ↦ (grunwaldLetnikovQuotient_smul α c f t h).symm

/-- The zero function has Grünwald–Letnikov derivative $0$ of every order $\alpha$ at every
$t \in \mathbb{R}$. -/
theorem hasGrunwaldLetnikovDerivAt_zero_fun (α t : ℝ) :
    HasGrunwaldLetnikovDerivAt α (0 : ℝ → E) 0 t := by
  rw [hasGrunwaldLetnikovDerivAt_iff]
  exact tendsto_const_nhds.congr fun h ↦ (grunwaldLetnikovQuotient_zero_fun α t h).symm

/-- At order $\alpha = 0$, the Grünwald–Letnikov difference quotient collapses identically to
$f(t)$, so `HasGrunwaldLetnikovDerivAt 0 f (f t) t` holds for every $f : \mathbb{R} \to E$ and
$t \in \mathbb{R}$. -/
theorem hasGrunwaldLetnikovDerivAt_zero (f : ℝ → E) (t : ℝ) :
    HasGrunwaldLetnikovDerivAt 0 f (f t) t := by
  rw [hasGrunwaldLetnikovDerivAt_iff]
  have heq : grunwaldLetnikovQuotient 0 f t = fun _ ↦ f t := by
    ext h
    rw [grunwaldLetnikovQuotient_def, neg_zero, Real.rpow_zero, one_smul, Finset.sum_range_succ']
    have htail : (∑ k ∈ Finset.range ⌊t / h⌋₊,
        ((-1 : ℝ) ^ (k + 1) * genBinom 0 (k + 1)) • f (t - ((k + 1 : ℕ) : ℝ) * h)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [genBinom_zero_left_of_pos (Nat.succ_pos k), mul_zero, zero_smul]
    rw [htail, zero_add]
    simp
  rw [heq]
  exact tendsto_const_nhds

/-- At order $\alpha = 0$, `grunwaldLetnikovDeriv 0 f t = f t`. -/
@[simp, grind =]
theorem grunwaldLetnikovDeriv_zero (f : ℝ → E) (t : ℝ) :
    grunwaldLetnikovDeriv 0 f t = f t :=
  (hasGrunwaldLetnikovDerivAt_zero f t).grunwaldLetnikovDeriv_eq

/-- Consistency of the Grünwald–Letnikov fractional derivative at order $\alpha = 1$ with the
classical Fréchet/scalar derivative: for $t > 0$, if `HasDerivAt f d t`, then
`HasGrunwaldLetnikovDerivAt 1 f d t`. -/
theorem hasGrunwaldLetnikovDerivAt_one_of_hasDerivAt {f : ℝ → E} {d : E} {t : ℝ}
    (ht : 0 < t) (hf : HasDerivAt f d t) :
    HasGrunwaldLetnikovDerivAt 1 f d t := by
  rw [hasGrunwaldLetnikovDerivAt_iff]
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [neg_zero] using
        ((continuous_neg (G := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact neg_ne_zero.mpr hh.ne'
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (f t - f (t - h))) (𝓝[>] 0) (𝓝 d) := by
    have hcomp := hf.tendsto_slope_zero.comp hneg
    refine hcomp.congr fun h ↦ ?_
    dsimp only [Function.comp_apply]
    rw [inv_neg, neg_smul, ← smul_neg, neg_sub, ← sub_eq_add_neg]
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with h hh
  have h1le : 1 ≤ ⌊t / h⌋₊ :=
    Nat.le_floor (by simpa using (one_le_div hh.1).mpr hh.2.le)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1le
  rw [grunwaldLetnikovQuotient_def, hm, show m + 1 + 1 = m + 2 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : (∑ k ∈ Finset.range m,
      ((-1 : ℝ) ^ (k + 1 + 1) * genBinom 1 (k + 1 + 1)) •
        f (t - ((k + 1 + 1 : ℕ) : ℝ) * h)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [genBinom_one_of_two_le (by omega), mul_zero, zero_smul]
  rw [htail, zero_add, Real.rpow_neg_one]
  simp only [zero_add, Nat.cast_zero, zero_mul, sub_zero, pow_zero, genBinom_zero, mul_one,
    one_smul, Nat.cast_one, one_mul, pow_one, genBinom_one, neg_one_smul]
  rw [add_comm, ← sub_eq_add_neg]

/-- At order $\alpha = 1$ and $t > 0$, if `HasDerivAt f d t`, then
`grunwaldLetnikovDeriv 1 f t = d`. -/
theorem grunwaldLetnikovDeriv_one_of_hasDerivAt {f : ℝ → E} {d : E} {t : ℝ}
    (ht : 0 < t) (hf : HasDerivAt f d t) :
    grunwaldLetnikovDeriv 1 f t = d :=
  (hasGrunwaldLetnikovDerivAt_one_of_hasDerivAt ht hf).grunwaldLetnikovDeriv_eq

end GrunwaldLetnikov

/-! ### Subtracted-Taylor Representation and Constant Annihilation for Caputo Derivatives -/

section SubtractedTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def taylorPoly (n : ℕ) (c : ℕ → E) (s : ℝ) : E :=
  ∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • c k

private lemma contDiff_taylorPoly (n : ℕ) (m : WithTop ℕ∞) (c : ℕ → E) :
    ContDiff ℝ m (taylorPoly n c) :=
  ContDiff.sum fun k _ ↦ ((contDiff_id.pow k).div_const _).smul contDiff_const

private lemma iteratedDeriv_taylorPoly_zero {n j : ℕ} (hj : j < n) (c : ℕ → E) :
    iteratedDeriv j (taylorPoly n c) 0 = c j := by
  have hterm_cd : ∀ k ∈ Finset.range n,
      ContDiffAt ℝ j (fun s : ℝ ↦ (s ^ k / (k.factorial : ℝ)) • c k) 0 := fun k _ ↦
    (((contDiff_id.pow k).div_const _).smul contDiff_const).contDiffAt
  unfold taylorPoly
  rw [iteratedDeriv_fun_sum hterm_cd]
  have hsingle : ∀ k ∈ Finset.range n,
      iteratedDeriv j (fun s : ℝ ↦ (s ^ k / (k.factorial : ℝ)) • c k) 0 =
        if k = j then c j else 0 := by
    intro k _
    have hsc : ContDiffAt ℝ j (fun s : ℝ ↦ s ^ k / (k.factorial : ℝ)) 0 :=
      ((contDiff_id.pow k).div_const _).contDiffAt
    rw [iteratedDeriv_smul_const hsc, iteratedDeriv_div_const, iteratedDeriv_pow]
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
        Nat.cast_zero, zero_mul, zero_div, zero_smul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.descFactorial_self, Nat.sub_self, pow_zero,
        mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', zero_pow (Nat.sub_ne_zero_of_lt hgt),
        mul_zero, zero_div, zero_smul]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range n) j (fun _ ↦ c j),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hj) h]

private lemma iteratedDeriv_taylorPoly_eq_zero (n : ℕ) (c : ℕ → E) :
    iteratedDeriv n (taylorPoly n c) = 0 := by
  ext s
  have hterm_cd : ∀ k ∈ Finset.range n,
      ContDiffAt ℝ n (fun u : ℝ ↦ (u ^ k / (k.factorial : ℝ)) • c k) s := fun k _ ↦
    (((contDiff_id.pow k).div_const _).smul contDiff_const).contDiffAt
  unfold taylorPoly
  rw [iteratedDeriv_fun_sum hterm_cd, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsc : ContDiffAt ℝ n (fun u : ℝ ↦ u ^ k / (k.factorial : ℝ)) s :=
    ((contDiff_id.pow k).div_const _).contDiffAt
  rw [iteratedDeriv_smul_const hsc, iteratedDeriv_div_const, iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_mul,
    zero_div, zero_smul]

/-- For $n \ge 1$, the Caputo fractional derivative of any constant function vanishes identically.
-/
theorem caputoDerivOrder_const_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (c : E) (t : ℝ) :
    caputoDerivOrder n α 0 (fun _ ↦ c) t = 0 :=
  caputoDerivOrder_const hn α 0 c t

variable [CompleteSpace E]

/-- **Subtracted-Taylor representation of the Caputo fractional derivative** on $[0, T]$: for
$n \ge 1$, $n - 1 < \alpha < n$, $t \in (0, T)$, and $f \in C^n([0, T])$,
$({}^C D_{0^+}^{n, \alpha} f)(t) =
(D_{0^+}^{n, \alpha} [s \mapsto f(s) - \sum_{k=0}^{n-1} \frac{s^k}{k!} f_{[0, T]}^{(k)}(0)])(t)$. -/
theorem caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor_within
    {n : ℕ} {α T t : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (ht : t ∈ Set.Ioo 0 T) (hf : ContDiffOn ℝ n f (Set.Icc 0 T)) :
    caputoDerivOrder n α 0 f t =
      riemannLiouvilleDerivOrder n α 0
        (fun s ↦ f s - ∑ k ∈ Finset.range n,
          (s ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Set.Icc 0 T) 0) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  let c : ℕ → E := fun k ↦ iteratedDerivWithin k f (Set.Icc 0 T) 0
  let P : ℝ → E := taylorPoly n c
  have hP_cd : ContDiffOn ℝ n P (Set.Icc 0 T) := (contDiff_taylorPoly n n c).contDiffOn
  have hg_cd : ContDiffOn ℝ n (fun s ↦ f s - P s) (Set.Icc 0 T) := hf.sub hP_cd
  have hzero : ∀ k < n, iteratedDerivWithin k (fun s ↦ f s - P s) (Set.Icc 0 T) 0 = 0 := by
    intro k hk
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hf_k : ContDiffOn ℝ k f (Set.Icc 0 T) := hf.of_le (by exact_mod_cast hk.le)
    have hP_k : ContDiff ℝ k P := contDiff_taylorPoly n k c
    rw [show (fun s ↦ f s - P s) = f - P from rfl,
      iteratedDerivWithin_sub h0_mem huniq (hf_k 0 h0_mem) (hP_k.contDiffOn 0 h0_mem),
      iteratedDerivWithin_eq_iteratedDeriv huniq hP_k.contDiffAt h0_mem,
      iteratedDeriv_taylorPoly_zero hk c]
    exact sub_self (c k)
  have hrl := riemannLiouvilleDerivOrder_eq_caputoDerivOrder_within_of_eq_zero
    hn hα_lo hα_hi ht hg_cd hzero
  change caputoDerivOrder n α 0 f t = riemannLiouvilleDerivOrder n α 0 (fun s ↦ f s - P s) t
  rw [hrl, caputoDerivOrder_def, caputoDerivOrder_def]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_nhds : Set.Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans ht.2)
  have hf_at : ContDiffAt ℝ n f s := hf.contDiffAt hs_nhds
  have hP_at : ContDiffAt ℝ n P s := (contDiff_taylorPoly n n c).contDiffAt
  rw [show (fun u ↦ f u - P u) = f - P from rfl, iteratedDeriv_sub hf_at hP_at,
    congrFun (iteratedDeriv_taylorPoly_eq_zero n c) s, Pi.zero_apply, sub_zero]

/-- **Global subtracted-Taylor representation of the Caputo fractional derivative**: for $n \ge 1$,
$n - 1 < \alpha < n$, $t > 0$, and $f \in C^n(\mathbb{R})$,
$({}^C D_{0^+}^{n, \alpha} f)(t) =
(D_{0^+}^{n, \alpha} [s \mapsto f(s) - \sum_{k=0}^{n-1} \frac{s^k}{k!} f^{(k)}(0)])(t)$. -/
theorem caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor
    {n : ℕ} {α t : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (ht : 0 < t) (hf : ContDiff ℝ n f) :
    caputoDerivOrder n α 0 f t =
      riemannLiouvilleDerivOrder n α 0
        (fun s ↦ f s - ∑ k ∈ Finset.range n,
          (s ^ k / (k.factorial : ℝ)) • iteratedDeriv k f 0) t := by
  rw [caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor_within
    hn hα_lo hα_hi (T := t + 1) ⟨ht, by linarith⟩ hf.contDiffOn]
  refine riemannLiouvilleDerivOrder_congr (b := t + 1) ⟨ht, by linarith⟩ fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < t + 1))
    (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨le_rfl, by linarith⟩]

end SubtractedTaylor

end FractionalOperators

/-! ### Caputo–Volterra Integral Equivalence and Summation-Bound Counterexample -/

section CaputoVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDerivWithin_congr_set_at {f : ℝ → E} {s u : Set ℝ} {x : ℝ} {k : ℕ}
    (h : s =ᶠ[𝓝 x] u) : iteratedDerivWithin k f s x = iteratedDerivWithin k f u x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h k]

variable [CompleteSpace E]

private lemma taylor_eq_sum_add_riemannLiouvilleIntegral_Icc {n : ℕ} {T t : ℝ} {y : ℝ → E}
    (hn : 1 ≤ n) (hT : 0 < T) (hy : ContDiffOn ℝ n y (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    y t = (∑ k ∈ Finset.range n,
        (t ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k y (Set.Icc 0 T) 0) +
      riemannLiouvilleIntegral (n : ℝ) 0 (iteratedDerivWithin n y (Set.Icc 0 T)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same, add_zero, Finset.sum_range_succ']
    have htail : (∑ k ∈ Finset.range m,
        ((0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          iteratedDerivWithin (k + 1) y (Set.Icc 0 T) 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [htail, zero_add]
    simp
  · have htay := taylor_integral_remainder
      (by rw [uIcc_of_le ht_pos.le]; exact hy.mono (Set.Icc_subset_Icc_right ht.2) :
        ContDiffOn ℝ (m + 1 : ℕ) y (uIcc 0 t))
    rw [uIcc_of_le ht_pos.le, taylor_within_apply] at htay
    have hsum : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k y (Set.Icc 0 t) 0) =
        ∑ k ∈ Finset.range (m + 1),
          (t ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k y (Set.Icc 0 T) 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : Set.Icc 0 t =ᶠ[𝓝 (0 : ℝ)] Set.Icc 0 T := by
        filter_upwards [Iio_mem_nhds ht_pos] with s hs
        exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
      rw [sub_zero, div_eq_inv_mul, iteratedDerivWithin_congr_set_at hset]
    have hrem : (∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) y (Set.Icc 0 t) s) =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0
          (iteratedDerivWithin (m + 1) y (Set.Icc 0 T)) t := by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hset : Set.Icc 0 t =ᶠ[𝓝 s] Set.Icc 0 T := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2⟩, fun h ↦ ⟨h.1, hu.2.le⟩⟩
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, iteratedDerivWithin_congr_set_at hset]
    have _ := hT
    rw [hsum, hrem] at htay
    exact eq_add_of_sub_eq' htay

omit [CompleteSpace E] in
private lemma eq_zero_of_taylorPoly_littleO {n : ℕ} {c : ℕ → E}
    (hn : 1 ≤ n)
    (hlim : Tendsto (fun t : ℝ ↦ (t ^ (n - 1))⁻¹ • taylorPoly n c t) (𝓝[>] 0) (𝓝 0)) :
    ∀ k < n, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlim_k : Tendsto (fun t : ℝ ↦ (t ^ k)⁻¹ • taylorPoly n c t) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ (n - 1 - k)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n - 1 - k))) :=
        ((continuous_id.pow (n - 1 - k)).tendsto 0).mono_left nhdsWithin_le_nhds
      have hprod : Tendsto
          (fun t : ℝ ↦ (t ^ (n - 1 - k)) • ((t ^ (n - 1))⁻¹ • taylorPoly n c t))
          (𝓝[>] 0) (𝓝 (((0 : ℝ) ^ (n - 1 - k)) • (0 : E))) :=
        hpow.smul hlim
      rw [smul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul]
      congr 1
      have hnk : n - 1 - k + k = n - 1 := Nat.sub_add_cancel (by omega : k ≤ n - 1)
      have htnk : t ^ (n - 1) = t ^ (n - 1 - k) * t ^ k := by rw [← pow_add, hnk]
      rw [htnk, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
    let hiSet : Finset ℕ := (Finset.range n).filter (fun j ↦ k < j)
    have hhi_lim : Tendsto
        (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ • c k) +
          ∑ j ∈ hiSet, (t ^ (j - k) / (j.factorial : ℝ)) • c j)
        (𝓝[>] 0) (𝓝 ((k.factorial : ℝ)⁻¹ • c k)) := by
      have hsum0 : Tendsto
          (fun t : ℝ ↦ ∑ j ∈ hiSet, (t ^ (j - k) / (j.factorial : ℝ)) • c j)
          (𝓝[>] 0) (𝓝 0) := by
        have hcd : ContDiff ℝ (0 : WithTop ℕ∞)
            (fun t : ℝ ↦ ∑ j ∈ hiSet, (t ^ (j - k) / (j.factorial : ℝ)) • c j) :=
          ContDiff.sum fun j _ ↦
            (((contDiff_id.pow (j - k)).div_const _).smul contDiff_const)
        have hcont : Continuous
            (fun t : ℝ ↦ ∑ j ∈ hiSet, (t ^ (j - k) / (j.factorial : ℝ)) • c j) :=
          hcd.continuous
        have hval0 : (∑ j ∈ hiSet, ((0 : ℝ) ^ (j - k) / (j.factorial : ℝ)) • c j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hlt : k < j := (Finset.mem_filter.mp hj).2
            rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_div, zero_smul]
        simpa [hval0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add hsum0
    have hev : (fun t : ℝ ↦ (t ^ k)⁻¹ • taylorPoly n c t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ • c k) +
          ∑ j ∈ hiSet, (t ^ (j - k) / (j.factorial : ℝ)) • c j := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      unfold taylorPoly
      rw [Finset.smul_sum]
      have hsplit : Finset.range n =
          (Finset.range n).filter (fun j ↦ j ≤ k) ∪ hiSet := by
        ext j; simp only [hiSet, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hj ↦ (le_or_gt j k).imp (fun h ↦ ⟨hj, h⟩) (fun h ↦ ⟨hj, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint ((Finset.range n).filter (fun j ↦ j ≤ k)) hiSet :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          not_lt_of_ge (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · have hle_eq : (Finset.range n).filter (fun j ↦ j ≤ k) = insert k (Finset.range k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
          omega
        rw [hle_eq, Finset.sum_insert Finset.notMem_range_self]
        have hlow : (∑ j ∈ Finset.range k,
            (t ^ k)⁻¹ • ((t ^ j / (j.factorial : ℝ)) • c j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hk), smul_zero,
              smul_zero]
        rw [hlow, add_zero, smul_smul]
        congr 1
        have htk : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [htk, hkf]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : k < j := (Finset.mem_filter.mp hj).2
        have hjk : j - k + k = j := Nat.sub_add_cancel hlt.le
        have htj : t ^ j = t ^ (j - k) * t ^ k := by rw [← pow_add, hjk]
        rw [smul_smul, htj]
        congr 1
        have htk : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
        field_simp [htk]
    have hck0 : (k.factorial : ℝ)⁻¹ • c k = 0 :=
      tendsto_nhds_unique (hhi_lim.congr' hev.symm) hlim_k
    have hinv_ne : (k.factorial : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    exact (smul_eq_zero.mp hck0).resolve_left hinv_ne

/-- **Caputo–Volterra equivalence on $[0, T]$** for order $n - 1 < \alpha < n$ ($n \ge 1$) in any
real Banach space $E$: a $C^n([0, T])$ trajectory $y$ with continuous forcing
$s \mapsto f(s, y(s))$ solves the Caputo initial value problem
${}^C D_{0^+}^{n, \alpha} y(t) = f(t, y(t))$ on $(0, T)$ with initial derivatives
$y_{[0, T]}^{(k)}(0) = y_0(k)$ ($0 \le k < n$) if and only if it satisfies the Volterra integral
equation $y(t) = \sum_{k=0}^{n-1} \frac{t^k}{k!} y_0(k) + I_{0^+}^\alpha (s \mapsto f(s, y(s)))(t)$
for all $t \in [0, T]$. -/
theorem caputo_ivp_iff_volterra_contDiffOn
    {T α : ℝ} {n : ℕ} (hT : 0 < T) (hn : 1 ≤ n)
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (f : ℝ → E → E) (y₀ : ℕ → E) (y : ℝ → E)
    (hy : ContDiffOn ℝ n y (Set.Icc 0 T))
    (hf : ContinuousOn (fun s ↦ f s (y s)) (Set.Icc 0 T)) :
    ((∀ t ∈ Set.Ioo 0 T, caputoDerivOrder n α 0 y t = f t (y t)) ∧
      (∀ k < n, iteratedDerivWithin k y (Set.Icc 0 T) 0 = y₀ k)) ↔
    (∀ t ∈ Set.Icc 0 T,
      y t = (∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℝ)) • y₀ k) +
        riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t) := by
  let g : ℝ → E := fun s ↦ f s (y s)
  have hα_pos : 0 < α := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hnα_pos : 0 < (n : ℝ) - α := sub_pos.mpr hα_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  constructor
  · rintro ⟨hode, hic⟩ t ht
    let yₙ : ℝ → E := iteratedDerivWithin n y (Set.Icc 0 T)
    have hyₙ_cont : ContinuousOn yₙ (Set.Icc 0 T) :=
      hy.continuousOn_iteratedDerivWithin le_rfl huniq
    have hcap_eq : ∀ s ∈ Set.Ioo 0 T,
        riemannLiouvilleIntegral ((n : ℝ) - α) 0 yₙ s = g s := by
      intro s hs
      dsimp only [g]
      rw [← hode s hs, caputoDerivOrder_def]
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      have hset : Set.Icc 0 T =ᶠ[𝓝 u] Set.univ := by
        filter_upwards [Ioo_mem_nhds hu.1 (hu.2.trans hs.2)] with v hv
        exact ⟨fun _ ↦ trivial, fun _ ↦ Set.Ioo_subset_Icc_self hv⟩
      rw [show yₙ u = iteratedDerivWithin n y (Set.Icc 0 T) u from rfl,
        iteratedDerivWithin_congr_set_at hset, iteratedDerivWithin_univ]
    have hIg : riemannLiouvilleIntegral α 0 g t = riemannLiouvilleIntegral (n : ℝ) 0 yₙ t := by
      have hcongr : riemannLiouvilleIntegral α 0 g t =
          riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral ((n : ℝ) - α) 0 yₙ) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ (hcap_eq s ⟨hs.1, hs.2.trans_le ht.2⟩).symm
      rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos hnα_pos hyₙ_cont ht,
        add_sub_cancel]
    rw [taylor_eq_sum_add_riemannLiouvilleIntegral_Icc hn hT hy ht, ← hIg]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hic k (Finset.mem_range.mp hk)]
  · intro hvolt
    let P : ℝ → E := taylorPoly n y₀
    let z : ℝ → E := fun t ↦ y t - P t
    have hz_cd : ContDiffOn ℝ n z (Set.Icc 0 T) :=
      hy.sub (contDiff_taylorPoly n n y₀).contDiffOn
    have hz_eq : ∀ t ∈ Set.Icc 0 T, z t = riemannLiouvilleIntegral α 0 g t := fun t ht ↦ by
      dsimp only [z, P, taylorPoly]
      rw [hvolt t ht, add_sub_cancel_left]
    let c : ℕ → E := fun k ↦ iteratedDerivWithin k z (Set.Icc 0 T) 0
    let zₙ : ℝ → E := iteratedDerivWithin n z (Set.Icc 0 T)
    have hzₙ_cont : ContinuousOn zₙ (Set.Icc 0 T) :=
      hz_cd.continuousOn_iteratedDerivWithin le_rfl huniq
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hzₙ_cont
    have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (g 0)).trans (hM₁ 0 ⟨le_rfl, hT.le⟩)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (zₙ 0)).trans (hM₂ 0 ⟨le_rfl, hT.le⟩)
    have hc_lim : Tendsto (fun t : ℝ ↦ (t ^ (n - 1))⁻¹ • taylorPoly n c t) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp1 : 0 < α - ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; linarith
      have hr1 : Tendsto (fun t : ℝ ↦ M₁ / Real.Gamma (α + 1) * t ^ (α - ((n - 1 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun t : ℝ ↦ t ^ (α - ((n - 1 : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow hexp1.ne'] using
            ((Real.continuous_rpow_const hexp1.le).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hp.const_mul (M₁ / Real.Gamma (α + 1))
      have hr2 : Tendsto (fun t : ℝ ↦ M₂ / Real.Gamma ((n : ℝ) + 1) * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul
          (M₂ / Real.Gamma ((n : ℝ) + 1))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hr1.add hr2)
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      have hQ_eq : taylorPoly n c t =
          riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral (n : ℝ) 0 zₙ t := by
        have htay := taylor_eq_sum_add_riemannLiouvilleIntegral_Icc hn hT hz_cd ⟨ht.1.le, ht.2.le⟩
        rw [hz_eq t ⟨ht.1.le, ht.2.le⟩] at htay
        exact eq_sub_of_add_eq htay.symm
      rw [hQ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht.1 _))]
      have hb1 : ‖riemannLiouvilleIntegral α 0 g t‖ ≤ M₁ * t ^ α / Real.Gamma (α + 1) := by
        simpa [sub_zero] using norm_riemannLiouvilleIntegral_le hα_pos ht.1.le fun s hs ↦
          hM₁ s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      have hb2 : ‖riemannLiouvilleIntegral (n : ℝ) 0 zₙ t‖ ≤
          M₂ * t ^ (n : ℝ) / Real.Gamma ((n : ℝ) + 1) := by
        simpa [sub_zero] using norm_riemannLiouvilleIntegral_le hn_pos ht.1.le fun s hs ↦
          hM₂ s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      have htri : ‖riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral (n : ℝ) 0 zₙ t‖ ≤
          M₁ * t ^ α / Real.Gamma (α + 1) + M₂ * t ^ (n : ℝ) / Real.Gamma ((n : ℝ) + 1) :=
        (norm_sub_le _ _).trans (add_le_add hb1 hb2)
      have hmul1 : (t ^ (n - 1))⁻¹ * (M₁ * t ^ α / Real.Gamma (α + 1)) =
          M₁ / Real.Gamma (α + 1) * t ^ (α - ((n - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_neg ht.1.le]
        calc t ^ (-(((n - 1 : ℕ) : ℝ))) * (M₁ * t ^ α / Real.Gamma (α + 1))
            = M₁ / Real.Gamma (α + 1) * (t ^ (-(((n - 1 : ℕ) : ℝ))) * t ^ α) := by ring
          _ = M₁ / Real.Gamma (α + 1) * t ^ (α - ((n - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add ht.1, show -(((n - 1 : ℕ) : ℝ)) + α = α - ((n - 1 : ℕ) : ℝ) by ring]
      have hmul2 : (t ^ (n - 1))⁻¹ * (M₂ * t ^ (n : ℝ) / Real.Gamma ((n : ℝ) + 1)) =
          M₂ / Real.Gamma ((n : ℝ) + 1) * t := by
        rw [Real.rpow_natCast]
        have htn : t ^ n = t ^ (n - 1) * t := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        rw [htn]
        have htp : t ^ (n - 1) ≠ 0 := pow_ne_zero _ ht.1.ne'
        field_simp [htp]
      calc (t ^ (n - 1))⁻¹ *
            ‖riemannLiouvilleIntegral α 0 g t - riemannLiouvilleIntegral (n : ℝ) 0 zₙ t‖
          ≤ (t ^ (n - 1))⁻¹ *
              (M₁ * t ^ α / Real.Gamma (α + 1) + M₂ * t ^ (n : ℝ) / Real.Gamma ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (pow_nonneg ht.1.le _))
        _ = M₁ / Real.Gamma (α + 1) * t ^ (α - ((n - 1 : ℕ) : ℝ)) +
            M₂ / Real.Gamma ((n : ℝ) + 1) * t := by
          rw [mul_add, hmul1, hmul2]
    have hc_zero : ∀ k < n, c k = 0 := eq_zero_of_taylorPoly_littleO hn hc_lim
    have hic : ∀ k < n, iteratedDerivWithin k y (Set.Icc 0 T) 0 = y₀ k := by
      intro k hk
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
      have hy_k : ContDiffOn ℝ k y (Set.Icc 0 T) := hy.of_le (by exact_mod_cast hk.le)
      have hP_k : ContDiff ℝ k P := contDiff_taylorPoly n k y₀
      have hsub_zero := hc_zero k hk
      dsimp only [c] at hsub_zero
      rw [show z = y - P from rfl,
        iteratedDerivWithin_sub h0_mem huniq (hy_k 0 h0_mem) (hP_k.contDiffOn 0 h0_mem),
        iteratedDerivWithin_eq_iteratedDeriv huniq hP_k.contDiffAt h0_mem,
        iteratedDeriv_taylorPoly_zero hk y₀] at hsub_zero
      exact sub_eq_zero.mp hsub_zero
    refine ⟨?_, hic⟩
    intro t ht
    rw [caputoDerivOrder_eq_riemannLiouvilleDerivOrder_sub_taylor_within hn hα_lo hα_hi ht hy]
    have hfun_eq : EqOn
        (fun s ↦ y s - ∑ k ∈ Finset.range n,
          (s ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k y (Set.Icc 0 T) 0)
        (riemannLiouvilleIntegral α 0 g) (Set.Ioo 0 T) := by
      intro s hs
      have hsum_eq : (∑ k ∈ Finset.range n,
          (s ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k y (Set.Icc 0 T) 0) = P s :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hic k (Finset.mem_range.mp hk)]
      dsimp only
      rw [hsum_eq]
      exact hz_eq s (Set.Ioo_subset_Icc_self hs)
    rw [riemannLiouvilleDerivOrder_congr ht hfun_eq, riemannLiouvilleDerivOrder_def]
    have hev : riemannLiouvilleIntegral ((n : ℝ) - α) 0 (riemannLiouvilleIntegral α 0 g) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral (n : ℝ) 0 g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hnα_pos hα_pos hf
        (Set.Ioo_subset_Icc_self hu), sub_add_cancel]
    rw [hev.iteratedDeriv_eq n]
    exact iteratedDeriv_riemannLiouvilleIntegral_nat hn hf ht

/-- **Singular-regime Caputo–Volterra equivalence on $[0, T]$** for $0 < \alpha < 1$ ($n = 1$):
for $y \in C^1([0, T])$ and $s \mapsto f(s, y(s))$ continuous on $[0, T]$, $y$ solves
$({}^C D_{0^+}^\alpha y)(t) = f(t, y(t))$ on $(0, T)$ with $y(0) = y_0$ if and only if
$y(t) = y_0 + I_{0^+}^\alpha (s \mapsto f(s, y(s)))(t)$ for all $t \in [0, T]$. -/
theorem caputo_ivp_iff_volterra_Icc
    {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → E → E) (y₀ : E) (y : ℝ → E)
    (hy : ContDiffOn ℝ 1 y (Set.Icc 0 T))
    (hf : ContinuousOn (fun s ↦ f s (y s)) (Set.Icc 0 T)) :
    ((∀ t ∈ Set.Ioo 0 T, caputoDeriv α 0 y t = f t (y t)) ∧ y 0 = y₀) ↔
    (∀ t ∈ Set.Icc 0 T,
      y t = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t) := by
  have heq := caputo_ivp_iff_volterra_contDiffOn hT le_rfl
    (by norm_num; exact hα0) (by norm_num; exact hα1) f (fun _ ↦ y₀) y hy hf
  have hinit : (∀ k < 1, iteratedDerivWithin k y (Set.Icc 0 T) 0 = y₀) ↔ y 0 = y₀ := by
    refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
    · simpa only [iteratedDerivWithin_zero] using h 0 zero_lt_one
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simpa only [iteratedDerivWithin_zero] using h
  simpa [caputoDerivOrder_one, hinit, Finset.sum_range_one] using heq

/-- **Counterexample to the $\lfloor\alpha\rfloor - 1$ upper summation index**: for
$\alpha = 1 / 2 \in (0, 1)$ ($n = \lfloor\alpha\rfloor + 1 = 1$, $\lfloor\alpha\rfloor = 0$),
$T = 1$, $f \equiv 0$, $y \equiv 1$, and $y_0 \equiv 1$, the smooth constant trajectory $y$ solves
the Caputo initial value problem on $[0, 1]$ with $y(0) = 1$, whereas summing the initial Taylor
polynomial over `Finset.range ⌊α⌋₊` produces $0 \neq 1 = y(t)$ at every $t \in [0, 1]$. -/
theorem errata_eq_2_9_floor_sum_counterexample :
    let α : ℝ := 1 / 2
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let y : ℝ → ℝ := fun _ ↦ 1
    let y₀ : ℕ → ℝ := fun _ ↦ 1
    (1 : ℝ) - 1 < α ∧ α < (1 : ℝ) ∧ ⌊α⌋₊ = 0 ∧
      ContDiffOn ℝ 1 y (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioo 0 1, caputoDerivOrder 1 α 0 y t = f t (y t)) ∧
      iteratedDerivWithin 0 y (Set.Icc 0 1) 0 = y₀ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∑ k ∈ Finset.range ⌊α⌋₊, (t ^ k / (k.factorial : ℝ)) • y₀ k) +
          riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t = 0) ∧
      y 0 ≠ (∑ k ∈ Finset.range ⌊α⌋₊, ((0 : ℝ) ^ k / (k.factorial : ℝ)) • y₀ k) +
        riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) 0 := by
  dsimp only
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, hfl, contDiffOn_const, ?_, by simp, ?_, ?_⟩
  · intro t _
    exact caputoDerivOrder_const_zero le_rfl (1 / 2) (1 : ℝ) t
  · intro t _
    rw [hfl, Finset.range_zero, Finset.sum_empty, zero_add]
    exact riemannLiouvilleIntegral_zero (1 / 2) 0 t
  · rw [hfl, Finset.range_zero, Finset.sum_empty, zero_add]
    change (1 : ℝ) ≠ riemannLiouvilleIntegral (1 / 2) 0 (0 : ℝ → ℝ) 0
    rw [riemannLiouvilleIntegral_zero]
    exact one_ne_zero

end CaputoVolterra

end Papers.arxiv_1611_07618
