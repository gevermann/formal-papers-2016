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

public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
public import Papers.arxiv_1611_07618.ComparisonModuli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Modified Fractional Adams Scheme and Stochastic Chaotic Systems

This module formalizes Section 4 ("The chaotic systems and numerical simulations") of Guang-an Zou
and Bo Wang, *On the study of stochastic fractional-order differential equation systems*
(`arXiv:1611.07618v1`), under standard Lean axioms:

* **Modified fractional Adams predictor-corrector scheme**: equidistant time grid `equidistantGrid`,
  corrector weights `adamsCorrectorWeight` ($a_{j, n+1}$), predictor weights `adamsPredictorWeight`
  ($b_{j, n+1}$), predictor and corrector step operators `adamsPredictorStep` and
  `adamsCorrectorStep`, exact telescoping quadrature-sum identities
  $\sum_{j=0}^n b_{j, n+1} = ((n+1)h)^\alpha / \alpha$ and
  $1 + \sum_{j=0}^n a_{j, n+1} = (\alpha + 1)(n + 1)^\alpha$, and exact reproduction of constant
  forcing $f \equiv c, \sigma \equiv 0$.
* **Stochastic fractional-order Newton–Leipnik and Lorenz systems**: vector fields
  `newtonLeipnikDrift`, `newtonLeipnikNoise`, `lorenzDrift`, and `lorenzNoise` on
  `EuclideanSpace ℝ (Fin 3)`, matrix-vector factorizations via $3 \times 3$ matrices, and
  benchmark parameters.
* **Global unboundedness, non-Lipschitzness, and $\mu^2$-scaling counterexamples**: formal
  verification (`errata_section_4_unbounded_quadratic_counterexample`) that the un-clamped
  Newton–Leipnik and Lorenz vector fields are neither globally bounded nor globally Lipschitz on
  $\mathbb{R}^3$, and that at $\mu = 2$ the quadratic noise variance scales as
  $\mu^2 = 4 > 2 = \mu$.
* **Ball-clamped `(A1)` and `(A2)` admissibility**: radial ball retraction
  `ProbabilityTheory.clampBall` is globally $1$-Lipschitz on any real inner product space
  (`norm_clampBall_sub_le`), yielding explicit global Carathéodory, mean-square growth, and
  mean-square Lipschitz admissibility (`newtonLeipnik_ballClamped_admissible`,
  `lorenz_ballClamped_admissible`) for every ball radius $R > 0$.

## Main declarations

* `Papers.arxiv_1611_07618.equidistantGrid`, `adamsCorrectorWeight`, `adamsPredictorWeight`,
  `adamsPredictorStep`, `adamsCorrectorStep`, `sum_adamsPredictorWeight`,
  `one_add_sum_adamsCorrectorWeight`, `adamsPredictorStep_const_zero_noise`,
  `adamsCorrectorStep_const_zero_noise`
* `Papers.arxiv_1611_07618.newtonLeipnikDrift`, `newtonLeipnikNoise`, `newtonLeipnikA`,
  `newtonLeipnikB`, `newtonLeipnikC`, `newtonLeipnikD`, `newtonLeipnikDrift_eq_matrix_mulVec`,
  `newtonLeipnikNoise_eq_matrix_mulVec`
* `Papers.arxiv_1611_07618.lorenzDrift`, `lorenzNoise`, `lorenzA`, `lorenzB`,
  `lorenzDrift_eq_matrix_mulVec`, `lorenzNoise_eq_matrix_mulVec`
* `Papers.arxiv_1611_07618.errata_section_4_unbounded_quadratic_counterexample`,
  `norm_clampBall_sub_le`, `newtonLeipnik_ballClamped_admissible`,
  `lorenz_ballClamped_admissible`

## Source correspondence

* Section 4, Eqs. (4.1)–(4.4) (`SFOCS.tex`, lines 337–362): `equidistantGrid`,
  `adamsCorrectorWeight`, `adamsPredictorWeight`, `adamsPredictorStep`, `adamsCorrectorStep`,
  `sum_adamsPredictorWeight`, `one_add_sum_adamsCorrectorWeight`,
  `adamsPredictorStep_const_zero_noise`, `adamsCorrectorStep_const_zero_noise`.
* Section 4.1, Eqs. (4.5)–(4.7) (`SFOCS.tex`, lines 366–432): `newtonLeipnikDrift`,
  `newtonLeipnikNoise`, `newtonLeipnikA`, `newtonLeipnikB`, `newtonLeipnikC`, `newtonLeipnikD`,
  `newtonLeipnikDrift_eq_matrix_mulVec`, `newtonLeipnikNoise_eq_matrix_mulVec`,
  `newtonLeipnikBetaBenchmark`, `newtonLeipnikRhoBenchmark`, `newtonLeipnikInitBenchmark`,
  `newtonLeipnik_ballClamped_admissible`.
* Section 4.2, Eqs. (4.8)–(4.10) (`SFOCS.tex`, lines 453–520): `lorenzDrift`, `lorenzNoise`,
  `lorenzA`, `lorenzB`, `lorenzDrift_eq_matrix_mulVec`, `lorenzNoise_eq_matrix_mulVec`,
  `lorenzABenchmark`, `lorenzBBenchmark`, `lorenzCBenchmark`, `lorenzInitBenchmark`,
  `lorenz_ballClamped_admissible`.

## Formalization notes

* **Sections 4.1–4.2, Eqs. (4.7) and (4.10) (`arXiv:1611.07618v1`, lines 415–429, 503–517)**:
  First, the paper applies its global well-posedness theorem directly to the un-clamped
  Newton–Leipnik and Lorenz systems on $\mathbb{R}^3$, whereas their quadratic drift and noise
  terms are neither globally bounded nor globally Lipschitz on $\mathbb{R}^3$
  (`errata_section_4_unbounded_quadratic_counterexample`); radial ball clamping via
  `ProbabilityTheory.clampBall` restores global `(A1)` and `(A2)` bounds for every radius $R > 0$
  (`newtonLeipnik_ballClamped_admissible`, `lorenz_ballClamped_admissible`). Second, in Eqs. (4.7)
  and (4.10), the scalar noise intensity $\mu$ is factored out of $\|\sigma(x) - \sigma(y)\|^2$
  without squaring, yielding $3\mu$ instead of a multiple of $\mu^2$ (for $\mu = 2$,
  $\mu^2 = 4 > 2 = \mu$). Third, in Eq. (4.6) (`SFOCS.tex`, line 399), entry $(3, 1)$ of $B$ is
  printed as $5$ rather than $-5$ to match $-5 x y$ in Eq. (4.5) (line 374). Fourth, in Eq. (4.3)
  (`SFOCS.tex`, line 353), the interior weight for $1 \le j \le n$ prints $-(n - j)^{\alpha + 1}$
  instead of $+(n - j)^{\alpha + 1}$ (`one_add_sum_adamsCorrectorWeight`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

/-! ### Modified fractional Adams predictor-corrector scheme -/

section AdamsPredictorCorrector

/-- Equidistant time grid node $t_j = j \cdot h$ of step size $h \in \mathbb{R}$. -/
def equidistantGrid (h : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * h

/-- Definitional unfolding of `equidistantGrid`. -/
theorem equidistantGrid_def (h : ℝ) (j : ℕ) : equidistantGrid h j = (j : ℝ) * h := rfl

/-- At index $0$, the equidistant grid node is $t_0 = 0$. -/
@[simp, grind =]
theorem equidistantGrid_zero (h : ℝ) : equidistantGrid h 0 = 0 := by
  simp [equidistantGrid_def]

/-- Successive equidistant grid nodes satisfy $t_{j+1} - t_j = h$. -/
theorem equidistantGrid_succ_sub (h : ℝ) (j : ℕ) :
    equidistantGrid h (j + 1) - equidistantGrid h j = h := by
  simp [equidistantGrid_def]; ring

/-- For positive step size $h > 0$, `equidistantGrid h` is strictly increasing. -/
theorem strictMono_equidistantGrid {h : ℝ} (hh : 0 < h) : StrictMono (equidistantGrid h) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh

/-- When $h = T / (N + 1)$, the terminal grid node $t_{N+1}$ equals $T$. -/
theorem equidistantGrid_terminal {N : ℕ} {T h : ℝ} (hh : h = T / ((N : ℝ) + 1)) :
    equidistantGrid h (N + 1) = T := by
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [equidistantGrid_def, Nat.cast_add, Nat.cast_one, hh, mul_div_cancel₀ T hden]

/-- Corrector quadrature weight $a_{j, n+1}$ of fractional order $\alpha$ in the modified
fractional Adams predictor-corrector scheme. -/
noncomputable def adamsCorrectorWeight (α : ℝ) (j n : ℕ) : ℝ :=
  if j = 0 then
    (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n : ℝ) + 1) ^ α
  else if j ≤ n then
    ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - j : ℕ) : ℝ) ^ (α + 1) -
      2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)
  else if j = n + 1 then
    1
  else
    0

/-- Predictor quadrature weight
$b_{j, n+1} = \frac{h^\alpha}{\alpha}[(n + 1 - j)^\alpha - (n - j)^\alpha]$ in the fractional
Adams–Bashforth predictor step. -/
noncomputable def adamsPredictorWeight (α h : ℝ) (j n : ℕ) : ℝ :=
  (h ^ α / α) * (((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α)

/-- Definitional unfolding of `adamsPredictorWeight`. -/
theorem adamsPredictorWeight_def (α h : ℝ) (j n : ℕ) :
    adamsPredictorWeight α h j n =
      (h ^ α / α) * (((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α) := rfl

/-- Evaluation of `adamsCorrectorWeight` at $j = 0$. -/
theorem adamsCorrectorWeight_zero (α : ℝ) (n : ℕ) :
    adamsCorrectorWeight α 0 n = (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n : ℝ) + 1) ^ α := by
  simp [adamsCorrectorWeight]

/-- Evaluation of `adamsCorrectorWeight` for interior indices $1 \le j \le n$. -/
theorem adamsCorrectorWeight_of_one_le_le {j n : ℕ} (hj₁ : 1 ≤ j) (hjn : j ≤ n) (α : ℝ) :
    adamsCorrectorWeight α j n =
      ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - j : ℕ) : ℝ) ^ (α + 1) -
        2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1) := by
  have hj0 : j ≠ 0 := Nat.ne_of_gt hj₁
  simp [adamsCorrectorWeight, hj0, hjn]

/-- Evaluation of `adamsCorrectorWeight` at the right endpoint $j = n + 1$. -/
@[simp, grind =]
theorem adamsCorrectorWeight_succ_self (α : ℝ) (n : ℕ) :
    adamsCorrectorWeight α (n + 1) n = 1 := by
  simp [adamsCorrectorWeight]

/-- Fractional Adams–Bashforth predictor step $y_h^p(t_{n+1})$ of order $\alpha$ and step size $h$
with Taylor initial-data order $m$, initial derivatives $y_0$, grid history $y$, drift $f$, scalar
diffusion $\sigma$, and Wiener increment sequence $\Delta W$. -/
noncomputable def adamsPredictorStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α h : ℝ) (m : ℕ) (y₀ : ℕ → E) (f σ : ℝ → E → E) (y : ℕ → E) (ΔW : ℕ → ℝ) (n : ℕ) : E :=
  let tNext : ℝ := equidistantGrid h (n + 1)
  (∑ k ∈ Finset.range m, (tNext ^ k / (k.factorial : ℝ)) • y₀ k) +
    (Real.Gamma α)⁻¹ • ∑ j ∈ Finset.range (n + 1),
      adamsPredictorWeight α h j n • f (equidistantGrid h j) (y j) +
    (Real.Gamma α * h)⁻¹ • ∑ j ∈ Finset.range (n + 1),
      adamsPredictorWeight α h j n • (ΔW n • σ (equidistantGrid h j) (y j))

/-- Modified fractional Adams–Moulton corrector step $y_h(t_{n+1})$ of order $\alpha$ and step size
$h$ given predicted value $y^p$, Taylor initial-data order $m$, initial derivatives $y_0$, grid
history $y$, drift $f$, scalar diffusion $\sigma$, and Wiener increment sequence $\Delta W$. -/
noncomputable def adamsCorrectorStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α h : ℝ) (m : ℕ) (y₀ : ℕ → E) (f σ : ℝ → E → E) (y : ℕ → E) (ΔW : ℕ → ℝ) (n : ℕ)
    (yp : E) : E :=
  let tNext : ℝ := equidistantGrid h (n + 1)
  (∑ k ∈ Finset.range m, (tNext ^ k / (k.factorial : ℝ)) • y₀ k) +
    (h ^ α / Real.Gamma (α + 2)) • f tNext yp +
    (h ^ α / Real.Gamma (α + 2)) • ∑ j ∈ Finset.range (n + 1),
      adamsCorrectorWeight α j n • f (equidistantGrid h j) (y j) +
    (h ^ (α - 1) / Real.Gamma (α + 2)) • (ΔW n • σ tNext yp) +
    (h ^ (α - 1) / Real.Gamma (α + 2)) • ∑ j ∈ Finset.range (n + 1),
      adamsCorrectorWeight α j n • (ΔW n • σ (equidistantGrid h j) (y j))

/-- **Exact telescoping sum of predictor weights**: for $\alpha > 0$ and $h \ge 0$,
$\sum_{j=0}^n b_{j, n+1} = \frac{((n + 1) h)^\alpha}{\alpha}$. -/
theorem sum_adamsPredictorWeight {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), adamsPredictorWeight α h j n) =
      (equidistantGrid h (n + 1)) ^ α / α := by
  simp_rw [adamsPredictorWeight_def, ← Finset.mul_sum]
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ α
  have hcongr : (∑ j ∈ Finset.range (n + 1),
      (((n + 1 - j : ℕ) : ℝ) ^ α - ((n - j : ℕ) : ℝ) ^ α)) =
      ∑ j ∈ Finset.range (n + 1), (g (j + 1) - g j) := by
    rw [← Finset.sum_range_reflect (fun j ↦ g (j + 1) - g j) (n + 1), Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have heq : n + 1 - j = n - j + 1 := by omega
    simp only [g, heq]
  rw [hcongr, Finset.sum_range_sub g (n + 1)]
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hα.ne']
  rw [hg0, sub_zero, equidistantGrid_def, Real.mul_rpow (Nat.cast_nonneg (n + 1)) hh]
  dsimp only [g]; ring

/-- **Exact telescoping sum of corrector weights**: for $\alpha > 0$,
$1 + \sum_{j=0}^n a_{j, n+1} = (\alpha + 1)(n + 1)^\alpha$. -/
theorem one_add_sum_adamsCorrectorWeight {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 + (∑ j ∈ Finset.range (n + 1), adamsCorrectorWeight α j n) =
      (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
  have hα1_ne : α + 1 ≠ 0 := by linarith
  rw [Finset.sum_range_succ', adamsCorrectorWeight_zero]
  cases n with
  | zero => simp [Real.zero_rpow hα1_ne]; ring
  | succ m =>
    let d : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (α + 1) - (k : ℝ) ^ (α + 1)
    have hinterior : (∑ j ∈ Finset.range (m + 1), adamsCorrectorWeight α (j + 1) (m + 1)) =
        ∑ k ∈ Finset.range (m + 1), (d (k + 1) - d k) := by
      rw [← Finset.sum_range_reflect (fun k ↦ d (k + 1) - d k) (m + 1), Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [adamsCorrectorWeight_of_one_le_le (Nat.succ_pos j) (Nat.succ_le_succ hjm) α]
      have hsub1 : m + 1 - (j + 1) = m - j := by omega
      simp only [hsub1, d, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring_nf
    rw [hinterior, Finset.sum_range_sub d (m + 1)]
    have hd0 : d 0 = 1 := by simp [d, Real.zero_rpow hα1_ne]
    rw [hd0]
    dsimp only [d]
    have hpow_split : (((m + 1 + 1 : ℕ) : ℝ)) ^ (α + 1) =
        (((m + 1 + 1 : ℕ) : ℝ)) ^ α * ((m + 1 + 1 : ℕ) : ℝ) :=
      Real.rpow_add_one (by positivity) α
    push_cast at hpow_split ⊢
    rw [hpow_split]; ring

/-- **Exactness of the Adams predictor on constant forcing**: when $f \equiv c$ and
$\sigma \equiv 0$, `adamsPredictorStep` reproduces $\frac{t_{n+1}^\alpha}{\Gamma(\alpha+1)} c$. -/
theorem adamsPredictorStep_const_zero_noise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (m : ℕ) (y₀ : ℕ → E) (c : E) (y : ℕ → E)
    (ΔW : ℕ → ℝ) (n : ℕ) :
    adamsPredictorStep α h m y₀ (fun _ _ ↦ c) (fun _ _ ↦ 0) y ΔW n =
      (∑ k ∈ Finset.range m, ((equidistantGrid h (n + 1)) ^ k / (k.factorial : ℝ)) • y₀ k) +
        ((equidistantGrid h (n + 1)) ^ α / Real.Gamma (α + 1)) • c := by
  simp only [adamsPredictorStep, smul_zero, Finset.sum_const_zero, add_zero,
    ← Finset.sum_smul, sum_adamsPredictorWeight hα hh n]
  congr 1
  rw [← smul_assoc, smul_eq_mul, Real.Gamma_add_one hα.ne']
  congr 1
  field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']

/-- **Exactness of the Adams corrector on constant forcing**: when $f \equiv c$ and
$\sigma \equiv 0$, `adamsCorrectorStep` reproduces $\frac{t_{n+1}^\alpha}{\Gamma(\alpha+1)} c$. -/
theorem adamsCorrectorStep_const_zero_noise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (m : ℕ) (y₀ : ℕ → E) (c : E) (y : ℕ → E)
    (ΔW : ℕ → ℝ) (n : ℕ) (yp : E) :
    adamsCorrectorStep α h m y₀ (fun _ _ ↦ c) (fun _ _ ↦ 0) y ΔW n yp =
      (∑ k ∈ Finset.range m, ((equidistantGrid h (n + 1)) ^ k / (k.factorial : ℝ)) • y₀ k) +
        ((equidistantGrid h (n + 1)) ^ α / Real.Gamma (α + 1)) • c := by
  have hα1_pos : 0 < α + 1 := by linarith
  simp only [adamsCorrectorStep, smul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_smul]
  rw [add_assoc, ← smul_assoc, smul_eq_mul, ← add_smul, ← mul_one_add,
    one_add_sum_adamsCorrectorWeight hα n]
  congr 1
  rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1_pos.ne',
    equidistantGrid_def, Real.mul_rpow (Nat.cast_nonneg (n + 1)) hh]
  congr 1
  field_simp [hα1_pos.ne', (Real.Gamma_pos_of_pos hα1_pos).ne']

end AdamsPredictorCorrector

/-! ### Stochastic fractional-order Newton–Leipnik and Lorenz systems -/

section ChaoticVectorFields

/-- Drift vector field $F(\mathbf{x}) = (-\beta x_0 + x_1 + 10 x_1 x_2, -x_0 - 0.4 x_1 + 5 x_0 x_2,
\rho x_2 - 5 x_0 x_1)$ of the stochastic fractional-order Newton–Leipnik system on
$\mathbb{R}^3$. -/
noncomputable def newtonLeipnikDrift (β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -β * x 0 + x 1 + 10 * x 1 * x 2,
    -x 0 - (2 / 5 : ℝ) * x 1 + 5 * x 0 * x 2,
    ρ * x 2 - 5 * x 0 * x 1
  ]

/-- Multiplicative scalar-noise vector field $\sigma(\mathbf{x}) = \mu \mathbf{x}$ of the
stochastic fractional-order Newton–Leipnik system on $\mathbb{R}^3$. -/
noncomputable def newtonLeipnikNoise (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ * x 0, μ * x 1, μ * x 2]

/-- Linear matrix $A$ in the matrix-vector factorization of the Newton–Leipnik drift. -/
noncomputable def newtonLeipnikA (β ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-β, 1, 0; -1, -(2 / 5 : ℝ), 0; 0, 0, ρ]

/-- Bilinear matrix $B$ multiplying $x_1 \mathbf{x}$ in the Newton–Leipnik drift. -/
def newtonLeipnikB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; -5, 0, 0]

/-- Bilinear matrix $C$ multiplying $x_2 \mathbf{x}$ in the Newton–Leipnik drift. -/
def newtonLeipnikC : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 10, 0; 5, 0, 0; 0, 0, 0]

/-- Diagonal matrix units $D_i$ ($i \in \{0, 1, 2\}$) with $1$ in entry $(i, i)$ and $0$
elsewhere, used in the matrix decompositions of the diffusion vector fields. -/
def newtonLeipnikD (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun j ↦ if j = i then 1 else 0)

/-- Matrix-vector factorization $F(\mathbf{x}) = A\mathbf{x} + x_1 B\mathbf{x} + x_2 C\mathbf{x}$
of the Newton–Leipnik drift on `EuclideanSpace ℝ (Fin 3)`. -/
theorem newtonLeipnikDrift_eq_matrix_mulVec (β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonLeipnikDrift β ρ x =
      WithLp.toLp 2 ((newtonLeipnikA β ρ).mulVec x.ofLp +
        x 1 • newtonLeipnikB.mulVec x.ofLp + x 2 • newtonLeipnikC.mulVec x.ofLp) := by
  ext i
  fin_cases i <;>
    simp [newtonLeipnikDrift, newtonLeipnikA, newtonLeipnikB, newtonLeipnikC,
      dotProduct, Fin.sum_univ_three] <;> ring

/-- Matrix factorization $\sigma(\mathbf{x}) = \sum_{i=0}^2 (\mu x_i) D_i \mathbf{1}$ of the
Newton–Leipnik diffusion vector field on `EuclideanSpace ℝ (Fin 3)`. -/
theorem newtonLeipnikNoise_eq_matrix_mulVec (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonLeipnikNoise μ x =
      WithLp.toLp 2 (∑ i : Fin 3, ((μ * x i) • newtonLeipnikD i).mulVec 1) := by
  ext i
  fin_cases i <;>
    simp [newtonLeipnikNoise, newtonLeipnikD, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Benchmark parameter $\beta = 0.4$ for the Newton–Leipnik system. -/
noncomputable def newtonLeipnikBetaBenchmark : ℝ := 2 / 5

/-- Benchmark parameter $\rho = 0.175$ for the Newton–Leipnik system. -/
noncomputable def newtonLeipnikRhoBenchmark : ℝ := 7 / 40

/-- Benchmark initial condition $\mathbf{x}_0 = (0.19, 0, -0.18)$ for the Newton–Leipnik system. -/
noncomputable def newtonLeipnikInitBenchmark : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![19 / 100, 0, -(9 / 50)]

/-- Drift vector field $F(\mathbf{x}) = (a(x_1 - x_0), c x_0 - x_1 - x_0 x_2, x_0 x_1 - b x_2)$
of the stochastic fractional-order Lorenz system on $\mathbb{R}^3$. -/
noncomputable def lorenzDrift (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    a * (x 1 - x 0),
    c * x 0 - x 1 - x 0 * x 2,
    x 0 * x 1 - b * x 2
  ]

/-- Multiplicative quadratic scalar-noise vector field
$\sigma(\mathbf{x}) = (\mu x_0^2, \mu x_1^2, \mu x_2^2)$ of the stochastic fractional-order Lorenz
system on $\mathbb{R}^3$. -/
noncomputable def lorenzNoise (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ * x 0 ^ 2, μ * x 1 ^ 2, μ * x 2 ^ 2]

/-- Linear matrix $A$ in the matrix-vector factorization of the Lorenz drift. -/
def lorenzA (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-a, a, 0; c, -1, 0; 0, 0, -b]

/-- Bilinear matrix $B$ multiplying $x_0 \mathbf{x}$ in the Lorenz drift. -/
def lorenzB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- Matrix-vector factorization $F(\mathbf{x}) = A\mathbf{x} + x_0 B\mathbf{x}$ of the Lorenz
drift on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lorenzDrift_eq_matrix_mulVec (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzDrift a b c x =
      WithLp.toLp 2 ((lorenzA a b c).mulVec x.ofLp + x 0 • lorenzB.mulVec x.ofLp) := by
  ext i
  fin_cases i <;>
    simp [lorenzDrift, lorenzA, lorenzB, dotProduct, Fin.sum_univ_three] <;> ring

/-- Matrix factorization $\sigma(\mathbf{x}) = \sum_{i=0}^2 (\mu x_i^2) D_i \mathbf{1}$ of the
Lorenz diffusion vector field on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lorenzNoise_eq_matrix_mulVec (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzNoise μ x =
      WithLp.toLp 2 (∑ i : Fin 3, ((μ * x i ^ 2) • newtonLeipnikD i).mulVec 1) := by
  ext i
  fin_cases i <;>
    simp [lorenzNoise, newtonLeipnikD, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Benchmark Prandtl parameter $a = 10$ for the Lorenz system. -/
def lorenzABenchmark : ℝ := 10

/-- Benchmark geometric parameter $b = 8 / 3$ for the Lorenz system. -/
noncomputable def lorenzBBenchmark : ℝ := 8 / 3

/-- Benchmark Rayleigh parameter $c = 28$ for the Lorenz system. -/
def lorenzCBenchmark : ℝ := 28

/-- Benchmark initial condition $\mathbf{x}_0 = (0.1, 0.1, 0.1)$ for the Lorenz system. -/
noncomputable def lorenzInitBenchmark : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 10, 1 / 10, 1 / 10]

end ChaoticVectorFields

/-! ### Global unboundedness, non-Lipschitzness, and $\mu^2$-scaling counterexamples -/

section UnboundedQuadraticCounterexample

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma abs_coord_le_norm_fin3 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin3]
    fin_cases i
    · change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change x 2 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]

/-- **Counterexample to global `(A1)`/`(A2)` bounds and linear-in-$\mu$ scaling**:
1. On $\mathbb{R}^3$, `newtonLeipnikDrift` (at benchmark parameters $\beta = 0.4, \rho = 0.175$)
   and `lorenzDrift`, `lorenzNoise` (at $a = 10, b = 8/3, c = 28, \mu = 1$) violate both global
   boundedness and global Lipschitz continuity along $x_R = (R, R, 0)$.
2. At $\mu = 2$, the quadratic noise variance scales as $\mu^2 = 4 > 2 = \mu$, refuting the
   linear-in-$\mu$ constants $K_1, K_2$. -/
theorem errata_section_4_unbounded_quadratic_counterexample :
    (∀ M : ℝ, ∃ x : EuclideanSpace ℝ (Fin 3),
      M < ‖newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark x‖) ∧
    (∀ M : ℝ, ∃ x y : EuclideanSpace ℝ (Fin 3),
      M * ‖x - y‖ <
        ‖newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark x -
          newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark y‖) ∧
    (∀ M : ℝ, ∃ x : EuclideanSpace ℝ (Fin 3),
      M < ‖lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark x‖ ∧
      M < ‖lorenzNoise 1 x‖) ∧
    (∀ M : ℝ, ∃ x y : EuclideanSpace ℝ (Fin 3),
      M * ‖x - y‖ <
        ‖lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark x -
          lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark y‖ ∧
      M * ‖x - y‖ < ‖lorenzNoise 1 x - lorenzNoise 1 y‖) ∧
    (let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0];
      (2 : ℝ) * ‖e₀ - 0‖ ^ 2 < ‖newtonLeipnikNoise 2 e₀ - newtonLeipnikNoise 2 0‖ ^ 2 ∧
      (2 : ℝ) * (‖e₀‖ ^ 2 + |((0 : EuclideanSpace ℝ (Fin 3)) 0)| ^ 2) * ‖e₀ - 0‖ ^ 2 <
        ‖lorenzNoise 2 e₀ - lorenzNoise 2 0‖ ^ 2) := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 3) := fun R ↦ WithLp.toLp 2 ![R, R, 0]
  let pt' : ℝ → EuclideanSpace ℝ (Fin 3) := fun R ↦ WithLp.toLp 2 ![R + 1, R, 0]
  have hdiff_norm : ∀ R : ℝ, ‖pt' R - pt R‖ = 1 := fun R ↦ by
    have hsq : ‖pt' R - pt R‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [pt, pt']
    nlinarith [norm_nonneg (pt' R - pt R)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M
    let R : ℝ := max (|M| + 1) 1
    refine ⟨pt R, ?_⟩
    have hR : 1 ≤ R := le_max_right _ _
    have habs : |newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark
        (pt R) 2| = 5 * R ^ 2 := by
      simp [newtonLeipnikDrift, pt, abs_mul, abs_of_pos (zero_lt_one.trans_le hR)]; ring
    have hcoord : 5 * R ^ 2 ≤
        ‖newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark (pt R)‖ :=
      habs ▸ abs_coord_le_norm_fin3 _ 2
    nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
  · intro M
    let R : ℝ := max (|M| + 1) 1
    refine ⟨pt' R, pt R, ?_⟩
    rw [hdiff_norm R, mul_one]
    have hR : 1 ≤ R := le_max_right _ _
    let diff := newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark (pt' R) -
      newtonLeipnikDrift newtonLeipnikBetaBenchmark newtonLeipnikRhoBenchmark (pt R)
    have habs : |diff 2| = 5 * R := by
      have hsub : diff 2 = -5 * R := by simp [diff, newtonLeipnikDrift, pt, pt']; ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (zero_lt_one.trans_le hR)]
    have hcoord : 5 * R ≤ ‖diff‖ := habs ▸ abs_coord_le_norm_fin3 diff 2
    nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
  · intro M
    let R : ℝ := max (|M| + 1) 1
    refine ⟨pt R, ?_, ?_⟩
    · have hR : 1 ≤ R := le_max_right _ _
      have habs : |lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark (pt R) 2| =
          R ^ 2 := by simp [lorenzDrift, pt]; ring
      have hcoord : R ^ 2 ≤
          ‖lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark (pt R)‖ :=
        habs ▸ abs_coord_le_norm_fin3 _ 2
      nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
    · have hR : 1 ≤ R := le_max_right _ _
      have habs : |lorenzNoise 1 (pt R) 0| = R ^ 2 := by simp [lorenzNoise, pt]
      have hcoord : R ^ 2 ≤ ‖lorenzNoise 1 (pt R)‖ := habs ▸ abs_coord_le_norm_fin3 _ 0
      nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
  · intro M
    let R : ℝ := max (|M| + 1) 1
    refine ⟨pt' R, pt R, ?_, ?_⟩
    · rw [hdiff_norm R, mul_one]
      have hR : 1 ≤ R := le_max_right _ _
      let diff := lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark (pt' R) -
        lorenzDrift lorenzABenchmark lorenzBBenchmark lorenzCBenchmark (pt R)
      have habs : |diff 2| = R := by
        have hsub : diff 2 = R := by simp [diff, lorenzDrift, pt, pt']; ring
        rw [hsub, abs_of_pos (zero_lt_one.trans_le hR)]
      have hcoord : R ≤ ‖diff‖ := habs ▸ abs_coord_le_norm_fin3 diff 2
      nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
    · rw [hdiff_norm R, mul_one]
      have hR : 1 ≤ R := le_max_right _ _
      let diff := lorenzNoise 1 (pt' R) - lorenzNoise 1 (pt R)
      have habs : |diff 0| = 2 * R + 1 := by
        have hsub : diff 0 = 2 * R + 1 := by simp [diff, lorenzNoise, pt, pt']; ring
        rw [hsub, abs_of_pos (by positivity)]
      have hcoord : 2 * R + 1 ≤ ‖diff‖ := habs ▸ abs_coord_le_norm_fin3 diff 0
      nlinarith [le_abs_self M, le_max_left (|M| + 1) 1]
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    change (2 : ℝ) * ‖e₀ - 0‖ ^ 2 < ‖newtonLeipnikNoise 2 e₀ - newtonLeipnikNoise 2 0‖ ^ 2 ∧
      (2 : ℝ) * (‖e₀‖ ^ 2 + |((0 : EuclideanSpace ℝ (Fin 3)) 0)| ^ 2) * ‖e₀ - 0‖ ^ 2 <
        ‖lorenzNoise 2 e₀ - lorenzNoise 2 0‖ ^ 2
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [e₀]
    have hnl_norm : ‖newtonLeipnikNoise 2 e₀ - newtonLeipnikNoise 2 0‖ ^ 2 = 4 := by
      rw [norm_sq_fin3]; simp [newtonLeipnikNoise, e₀]; norm_num
    have hlor_norm : ‖lorenzNoise 2 e₀ - lorenzNoise 2 0‖ ^ 2 = 4 := by
      rw [norm_sq_fin3]; simp [lorenzNoise, e₀]; norm_num
    simp only [sub_zero, he₀_norm, hnl_norm, hlor_norm, PiLp.zero_apply]
    norm_num

end UnboundedQuadraticCounterexample

/-! ### Global non-expansiveness of radial ball clamping and `(A1)`–`(A2)` admissibility -/

section BallClampedAdmissibility

private lemma norm_sub_sq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq (u - v), ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm v u]; ring

private lemma clampBall_one_side_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} (hr : 0 ≤ r) {x y : H} (hx : ‖x‖ ≤ r) (hy : r < ‖y‖) :
    ‖x - (r / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hy_pos : 0 < ‖y‖ := hr.trans_lt hy
  let s : ℝ := r / ‖y‖
  have hs_nn : 0 ≤ s := div_nonneg hr hy_pos.le
  have hs_lt : s < 1 := (div_lt_one hy_pos).mpr hy
  have hmul_s : s * ‖y‖ = r := div_mul_cancel₀ r hy_pos.ne'
  have hsy_norm : ‖s • y‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn, hmul_s]
  rw [norm_sub_sq_inner x (s • y), norm_sub_sq_inner x y, hsy_norm, inner_smul_right]
  have hcs : ⟪x, y⟫_ℝ ≤ r * ‖y‖ :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx hy_pos.le)
  have hfactor : (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) -
      (‖x‖ ^ 2 + r ^ 2 - 2 * (s * ⟪x, y⟫_ℝ)) =
      (1 - s) * ((1 + s) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) := by
    calc (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) - (‖x‖ ^ 2 + r ^ 2 - 2 * (s * ⟪x, y⟫_ℝ))
        = ‖y‖ ^ 2 - (s * ‖y‖) ^ 2 - 2 * (1 - s) * ⟪x, y⟫_ℝ := by rw [hmul_s]; ring
      _ = (1 - s) * ((1 + s) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) := by ring
  have hpos_inner : 0 ≤ (1 + s) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by
    have h1 : (1 + s) * ‖y‖ ^ 2 = ‖y‖ ^ 2 + r * ‖y‖ := by
      calc (1 + s) * ‖y‖ ^ 2 = ‖y‖ ^ 2 + (s * ‖y‖) * ‖y‖ := by ring
        _ = ‖y‖ ^ 2 + r * ‖y‖ := by rw [hmul_s]
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hs_lt.le) hpos_inner]

/-- **Global non-expansiveness of radial ball clamping**: for any radius $r \ge 0$ in a real inner
product space $H$, `ProbabilityTheory.clampBall r` is $1$-Lipschitz. -/
theorem norm_clampBall_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} (hr : 0 ≤ r) (x y : H) :
    ‖ProbabilityTheory.clampBall r x - ProbabilityTheory.clampBall r y‖ ≤ ‖x - y‖ := by
  have hsq : ‖ProbabilityTheory.clampBall r x - ProbabilityTheory.clampBall r y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
    rw [ProbabilityTheory.clampBall_def, ProbabilityTheory.clampBall_def]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact clampBall_one_side_sq hr hx (lt_of_not_ge hy)
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact clampBall_one_side_sq hr hy (lt_of_not_ge hx)
    · have hx_pos : 0 < ‖x‖ := hr.trans_lt (lt_of_not_ge hx)
      have hy_pos : 0 < ‖y‖ := hr.trans_lt (lt_of_not_ge hy)
      let s : ℝ := r / ‖x‖; let t : ℝ := r / ‖y‖
      have hs_nn : 0 ≤ s := div_nonneg hr hx_pos.le
      have ht_nn : 0 ≤ t := div_nonneg hr hy_pos.le
      have hsx_norm : ‖s • x‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn, div_mul_cancel₀ r hx_pos.ne']
      have hty_norm : ‖t • y‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, div_mul_cancel₀ r hy_pos.ne']
      rw [norm_sub_sq_inner (s • x) (t • y), norm_sub_sq_inner x y, hsx_norm, hty_norm,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hst_r : s * t * (‖x‖ * ‖y‖) = r ^ 2 := by
        calc s * t * (‖x‖ * ‖y‖) = (s * ‖x‖) * (t * ‖y‖) := by ring
          _ = r ^ 2 := by rw [div_mul_cancel₀ r hx_pos.ne', div_mul_cancel₀ r hy_pos.ne']; ring
      have hst_le : s * t ≤ 1 := by
        have : s ≤ 1 := (div_le_one hx_pos).mpr (le_of_not_ge hx)
        have : t ≤ 1 := (div_le_one hy_pos).mpr (le_of_not_ge hy)
        nlinarith
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hstep1 : r ^ 2 + r ^ 2 - 2 * (s * (t * ⟪x, y⟫_ℝ)) ≤
          (s * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) := by
        have hdiff : (s * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) -
            (r ^ 2 + r ^ 2 - 2 * (s * (t * ⟪x, y⟫_ℝ))) = (s * t) * (‖x‖ - ‖y‖) ^ 2 := by
          calc (s * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) -
              (r ^ 2 + r ^ 2 - 2 * (s * (t * ⟪x, y⟫_ℝ)))
              = (s * t) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - 2 * (s * t * (‖x‖ * ‖y‖)) := by rw [hst_r]; ring
            _ = (s * t) * (‖x‖ - ‖y‖) ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg hs_nn ht_nn) (sq_nonneg (‖x‖ - ‖y‖))]
      have hnn_xy : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ :=
        norm_sub_sq_inner x y ▸ sq_nonneg ‖x - y‖
      nlinarith
  nlinarith [norm_nonneg (ProbabilityTheory.clampBall r x - ProbabilityTheory.clampBall r y),
    norm_nonneg (x - y)]

private lemma continuous_toLp_fin3 {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) =
      fun x ↦ f₀ x • EuclideanSpace.single 0 1 + f₁ x • EuclideanSpace.single 1 1 +
        f₂ x • EuclideanSpace.single 2 1 := by
    ext x i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact ((h₀.smul continuous_const).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)

private lemma sq_le_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma abs_lin_bilin_le {c₁ c₂ c₃ x₁ x₂ x₃ x₄ R : ℝ}
    (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) (hx₃ : |x₃| ≤ R) (hx₄ : |x₄| ≤ R) :
    |c₁ * x₁ + c₂ * x₂ + c₃ * x₃ * x₄| ≤ (|c₁| + |c₂| + |c₃| * R) * R := by
  have htri : |c₁ * x₁ + c₂ * x₂ + c₃ * x₃ * x₄| ≤
      |c₁| * |x₁| + |c₂| * |x₂| + |c₃| * |x₃| * |x₄| := by
    calc |c₁ * x₁ + c₂ * x₂ + c₃ * x₃ * x₄|
        ≤ |c₁ * x₁ + c₂ * x₂| + |c₃ * x₃ * x₄| := abs_add_le _ _
      _ ≤ |c₁ * x₁| + |c₂ * x₂| + |c₃ * x₃ * x₄| := by linarith [abs_add_le (c₁ * x₁) (c₂ * x₂)]
      _ = |c₁| * |x₁| + |c₂| * |x₂| + |c₃| * |x₃| * |x₄| := by simp [abs_mul]
  have h1 : |c₁| * |x₁| ≤ |c₁| * R := mul_le_mul_of_nonneg_left hx₁ (abs_nonneg c₁)
  have h2 : |c₂| * |x₂| ≤ |c₂| * R := mul_le_mul_of_nonneg_left hx₂ (abs_nonneg c₂)
  have h3 : |c₃| * |x₃| * |x₄| ≤ |c₃| * R * R := by
    have hx34 : |x₃| * |x₄| ≤ R * R :=
      mul_le_mul hx₃ hx₄ (abs_nonneg x₄) ((abs_nonneg x₁).trans hx₁)
    have hmul := mul_le_mul_of_nonneg_left hx34 (abs_nonneg c₃)
    linarith [show |c₃| * (|x₃| * |x₄|) = |c₃| * |x₃| * |x₄| by ring,
      show |c₃| * (R * R) = |c₃| * R * R by ring]
  linarith [show (|c₁| + |c₂| + |c₃| * R) * R = |c₁| * R + |c₂| * R + |c₃| * R * R by ring]

private lemma abs_lin_bilin_diff_le {c₁ c₂ c₃ d₁ d₂ u₃ u₄ v₃ v₄ R D : ℝ}
    (hu₃ : |u₃| ≤ R) (hv₄ : |v₄| ≤ R)
    (hd₁ : |d₁| ≤ D) (hd₂ : |d₂| ≤ D) (hd₃ : |u₃ - v₃| ≤ D) (hd₄ : |u₄ - v₄| ≤ D) :
    |c₁ * d₁ + c₂ * d₂ + c₃ * (u₃ * u₄ - v₃ * v₄)| ≤ (|c₁| + |c₂| + 2 * |c₃| * R) * D := by
  have hsplit : c₁ * d₁ + c₂ * d₂ + c₃ * (u₃ * u₄ - v₃ * v₄) =
      (c₁ * d₁ + c₂ * d₂) + (c₃ * u₃ * (u₄ - v₄) + c₃ * v₄ * (u₃ - v₃)) := by ring
  have htri : |c₁ * d₁ + c₂ * d₂ + c₃ * (u₃ * u₄ - v₃ * v₄)| ≤
      |c₁| * |d₁| + |c₂| * |d₂| + |c₃| * |u₃| * |u₄ - v₄| + |c₃| * |v₄| * |u₃ - v₃| := by
    rw [hsplit]
    calc |(c₁ * d₁ + c₂ * d₂) + (c₃ * u₃ * (u₄ - v₄) + c₃ * v₄ * (u₃ - v₃))|
        ≤ |c₁ * d₁ + c₂ * d₂| + |c₃ * u₃ * (u₄ - v₄) + c₃ * v₄ * (u₃ - v₃)| := abs_add_le _ _
      _ ≤ (|c₁ * d₁| + |c₂ * d₂|) + (|c₃ * u₃ * (u₄ - v₄)| + |c₃ * v₄ * (u₃ - v₃)|) := by
          linarith [abs_add_le (c₁ * d₁) (c₂ * d₂),
            abs_add_le (c₃ * u₃ * (u₄ - v₄)) (c₃ * v₄ * (u₃ - v₃))]
      _ = |c₁| * |d₁| + |c₂| * |d₂| + |c₃| * |u₃| * |u₄ - v₄| + |c₃| * |v₄| * |u₃ - v₃| := by
          simp [abs_mul]; ring
  have hR : 0 ≤ R := (abs_nonneg u₃).trans hu₃
  have h1 : |c₁| * |d₁| ≤ |c₁| * D := mul_le_mul_of_nonneg_left hd₁ (abs_nonneg c₁)
  have h2 : |c₂| * |d₂| ≤ |c₂| * D := mul_le_mul_of_nonneg_left hd₂ (abs_nonneg c₂)
  have h3 : |c₃| * |u₃| * |u₄ - v₄| ≤ |c₃| * R * D := by
    have hx := mul_le_mul hu₃ hd₄ (abs_nonneg (u₄ - v₄)) hR
    have hmul := mul_le_mul_of_nonneg_left hx (abs_nonneg c₃)
    linarith [show |c₃| * (|u₃| * |u₄ - v₄|) = |c₃| * |u₃| * |u₄ - v₄| by ring,
      show |c₃| * (R * D) = |c₃| * R * D by ring]
  have h4 : |c₃| * |v₄| * |u₃ - v₃| ≤ |c₃| * R * D := by
    have hx := mul_le_mul hv₄ hd₃ (abs_nonneg (u₃ - v₃)) hR
    have hmul := mul_le_mul_of_nonneg_left hx (abs_nonneg c₃)
    linarith [show |c₃| * (|v₄| * |u₃ - v₃|) = |c₃| * |v₄| * |u₃ - v₃| by ring,
      show |c₃| * (R * D) = |c₃| * R * D by ring]
  linarith [show (|c₁| + |c₂| + 2 * |c₃| * R) * D =
    |c₁| * D + |c₂| * D + |c₃| * R * D + |c₃| * R * D by ring]

private lemma scalarMomentGrowthBoundOn_of_uniform_sq {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] {T L : ℝ}
    {f σ : ℝ → H → H} (hf : ∀ t ∈ Icc 0 T, Continuous (f t))
    (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t))
    (hpt : ∀ t ∈ Icc 0 T, ∀ x : H, ‖f t x‖ ^ 2 + ‖σ t x‖ ^ 2 ≤ L) :
    IsScalarMomentGrowthBoundOn P T f σ (fun _ _ ↦ L) := by
  intro t ht X hX
  have hf_int : Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P :=
    (integrable_const L).mono'
      ((((hf t ht).comp_aestronglyMeasurable hX.aestronglyMeasurable).norm).pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hpt t ht (X ω), sq_nonneg ‖σ t (X ω)‖])
  have hσ_int : Integrable (fun ω ↦ ‖σ t (X ω)‖ ^ 2) P :=
    (integrable_const L).mono'
      ((((hσ t ht).comp_aestronglyMeasurable hX.aestronglyMeasurable).norm).pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hpt t ht (X ω), sq_nonneg ‖f t (X ω)‖])
  refine ⟨hf_int, hσ_int, ?_⟩
  rw [← integral_add hf_int hσ_int]
  simpa [integral_const, probReal_univ] using
    integral_mono (hf_int.add hσ_int) (integrable_const L) fun ω ↦ hpt t ht (X ω)

private lemma scalar_admissible_of_clampBall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (T R L M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    {F S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : Continuous F) (hS : Continuous S)
    (hgrowth : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ≤ R → ‖F u‖ ^ 2 + ‖S u‖ ^ 2 ≤ L)
    (hdiff : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖F u - F v‖ ^ 2 + ‖S u - S v‖ ^ 2 ≤ M * ‖u - v‖ ^ 2) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ F (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ S (ProbabilityTheory.clampBall R x)
    IsScalarCaratheodoryPairOn T fR σR ∧
      IsScalarMomentGrowthBoundOn P T fR σR (fun _ _ ↦ L) ∧
      IsScalarMomentDiffBoundOn P T fR σR (fun _ u ↦ M * u) := by
  dsimp only
  have hf_cont : Continuous fun x ↦ F (ProbabilityTheory.clampBall R x) :=
    hF.comp (ProbabilityTheory.continuous_clampBall hR.le)
  have hσ_cont : Continuous fun x ↦ S (ProbabilityTheory.clampBall R x) :=
    hS.comp (ProbabilityTheory.continuous_clampBall hR.le)
  refine ⟨⟨fun _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc,
      fun _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc,
      fun _ _ ↦ hf_cont, fun _ _ ↦ hσ_cont⟩,
    scalarMomentGrowthBoundOn_of_uniform_sq (fun _ _ ↦ hf_cont) (fun _ _ ↦ hσ_cont)
      fun _ _ x ↦ hgrowth _ (ProbabilityTheory.norm_clampBall_le hR.le x),
    (isScalarMomentDiffBoundOn_linear_iff_lipschitz (fun _ _ ↦ hf_cont) (fun _ _ ↦ hσ_cont)).mpr
      fun _ _ x y ↦ ?_⟩
  let u := ProbabilityTheory.clampBall R x; let v := ProbabilityTheory.clampBall R y
  have huv_sq : ‖u - v‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have huv := norm_clampBall_sub_le hR.le x y
    nlinarith [norm_nonneg (u - v), norm_nonneg (x - y)]
  exact (hdiff u v (ProbabilityTheory.norm_clampBall_le hR.le x)
    (ProbabilityTheory.norm_clampBall_le hR.le y)).trans (mul_le_mul_of_nonneg_left huv_sq hM)

/-- Explicit uniform squared growth bound constant $L_R$ for the radius-$R$ ball-clamped
Newton–Leipnik system. -/
noncomputable def newtonLeipnikGrowthConst (β ρ μ R : ℝ) : ℝ :=
  ((|β| + 1 + 10 * R) * R) ^ 2 + ((1 + 2 / 5 + 5 * R) * R) ^ 2 +
    ((|ρ| + 5 * R) * R) ^ 2 + μ ^ 2 * R ^ 2

/-- Definitional expansion of `newtonLeipnikGrowthConst`. -/
theorem newtonLeipnikGrowthConst_def (β ρ μ R : ℝ) :
    newtonLeipnikGrowthConst β ρ μ R =
      ((|β| + 1 + 10 * R) * R) ^ 2 + ((1 + 2 / 5 + 5 * R) * R) ^ 2 +
        ((|ρ| + 5 * R) * R) ^ 2 + μ ^ 2 * R ^ 2 :=
  rfl

/-- Explicit mean-square Lipschitz constant $M_R$ (with quadratic $\mu^2$ noise scaling) for the
radius-$R$ ball-clamped Newton–Leipnik system. -/
noncomputable def newtonLeipnikDiffConst (β ρ μ R : ℝ) : ℝ :=
  (|β| + 1 + 20 * R) ^ 2 + (1 + 2 / 5 + 10 * R) ^ 2 + (|ρ| + 10 * R) ^ 2 + μ ^ 2

/-- Definitional expansion of `newtonLeipnikDiffConst`. -/
theorem newtonLeipnikDiffConst_def (β ρ μ R : ℝ) :
    newtonLeipnikDiffConst β ρ μ R =
      (|β| + 1 + 20 * R) ^ 2 + (1 + 2 / 5 + 10 * R) ^ 2 + (|ρ| + 10 * R) ^ 2 + μ ^ 2 :=
  rfl

/-- **Ball-clamped `(A1)` and `(A2)` admissibility for the stochastic fractional-order
Newton–Leipnik system**: for every radius $R > 0$, horizon $T \in \mathbb{R}$, parameters
$\beta, \rho, \mu \in \mathbb{R}$, and probability measure $P$, the ball-clamped system satisfies
`IsScalarCaratheodoryPairOn`, `IsScalarMomentGrowthBoundOn`, and `IsScalarMomentDiffBoundOn` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem newtonLeipnik_ballClamped_admissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (T β ρ μ R : ℝ) (hR : 0 < R) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikDrift β ρ (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikNoise μ (ProbabilityTheory.clampBall R x)
    IsScalarCaratheodoryPairOn T fR σR ∧
      IsScalarMomentGrowthBoundOn P T fR σR (fun _ _ ↦ newtonLeipnikGrowthConst β ρ μ R) ∧
      IsScalarMomentDiffBoundOn P T fR σR (fun _ u ↦ newtonLeipnikDiffConst β ρ μ R * u) := by
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    (EuclideanSpace.proj i).continuous
  refine scalar_admissible_of_clampBall P T R _ _ hR
    (by unfold newtonLeipnikDiffConst; positivity)
    (continuous_toLp_fin3
      (((continuous_const.mul (hc 0)).add (hc 1)).add ((continuous_const.mul (hc 1)).mul (hc 2)))
      (((hc 0).neg.sub (continuous_const.mul (hc 1))).add
        ((continuous_const.mul (hc 0)).mul (hc 2)))
      ((continuous_const.mul (hc 2)).sub ((continuous_const.mul (hc 0)).mul (hc 1))))
    (continuous_toLp_fin3
      (continuous_const.mul (hc 0)) (continuous_const.mul (hc 1)) (continuous_const.mul (hc 2)))
    (fun u hu ↦ ?_) (fun u v hu hv ↦ ?_)
  · have hu_c : ∀ i : Fin 3, |u i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 u i).trans hu
    have hc0 : |newtonLeipnikDrift β ρ u 0| ≤ (|β| + 1 + 10 * R) * R := by
      simpa [newtonLeipnikDrift] using
        abs_lin_bilin_le (c₁ := -β) (c₂ := 1) (c₃ := 10) (hu_c 0) (hu_c 1) (hu_c 1) (hu_c 2)
    have hc1 : |newtonLeipnikDrift β ρ u 1| ≤ (1 + 2 / 5 + 5 * R) * R := by
      have h := abs_lin_bilin_le (c₁ := -1) (c₂ := -(2 / 5 : ℝ)) (c₃ := 5)
        (hu_c 0) (hu_c 1) (hu_c 0) (hu_c 2)
      simp only [abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        Nat.abs_ofNat] at h
      convert h using 2; simp [newtonLeipnikDrift]; ring
    have hc2 : |newtonLeipnikDrift β ρ u 2| ≤ (|ρ| + 5 * R) * R := by
      have h := abs_lin_bilin_le (c₁ := ρ) (c₂ := 0) (c₃ := -5)
        (hu_c 2) (hu_c 0) (hu_c 0) (hu_c 1)
      simp only [abs_zero, add_zero, abs_neg, Nat.abs_ofNat] at h
      convert h using 2; simp [newtonLeipnikDrift]; ring
    have hσ_sq : ‖newtonLeipnikNoise μ u‖ ^ 2 ≤ μ ^ 2 * R ^ 2 := by
      have h0 : ‖newtonLeipnikNoise μ u‖ ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_sq_fin3, norm_sq_fin3]; simp [newtonLeipnikNoise]; ring
      rw [h0]; exact mul_le_mul_of_nonneg_left
        (sq_le_of_abs_le (by rwa [abs_of_nonneg (norm_nonneg u)])) (sq_nonneg μ)
    rw [norm_sq_fin3, newtonLeipnikGrowthConst]
    linarith [sq_le_of_abs_le hc0, sq_le_of_abs_le hc1, sq_le_of_abs_le hc2]
  · have hu_c : ∀ i : Fin 3, |u i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 u i).trans hu
    have hv_c : ∀ i : Fin 3, |v i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 v i).trans hv
    have huv_c : ∀ i : Fin 3, |u i - v i| ≤ ‖u - v‖ := fun i ↦ abs_coord_le_norm_fin3 (u - v) i
    have hd0 : |(newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 0| ≤
        (|β| + 1 + 20 * R) * ‖u - v‖ := by
      have heq : (newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 0 =
          (-β) * (u 0 - v 0) + 1 * (u 1 - v 1) + 10 * (u 1 * u 2 - v 1 * v 2) := by
        simp [newtonLeipnikDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := -β) (c₂ := 1) (c₃ := 10)
        (hu_c 1) (hv_c 2) (huv_c 0) (huv_c 1) (huv_c 1) (huv_c 2)
      simp only [abs_neg, abs_one, Nat.abs_ofNat] at h
      rw [heq]; linarith
    have hd1 : |(newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 1| ≤
        (1 + 2 / 5 + 10 * R) * ‖u - v‖ := by
      have heq : (newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 1 =
          (-1) * (u 0 - v 0) + (-(2 / 5 : ℝ)) * (u 1 - v 1) + 5 * (u 0 * u 2 - v 0 * v 2) := by
        simp [newtonLeipnikDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := -1) (c₂ := -(2 / 5 : ℝ)) (c₃ := 5)
        (hu_c 0) (hv_c 2) (huv_c 0) (huv_c 1) (huv_c 0) (huv_c 2)
      simp only [abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        Nat.abs_ofNat] at h
      rw [heq]; linarith
    have hd2 : |(newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 2| ≤
        (|ρ| + 10 * R) * ‖u - v‖ := by
      have heq : (newtonLeipnikDrift β ρ u - newtonLeipnikDrift β ρ v) 2 =
          ρ * (u 2 - v 2) + 0 * (u 0 - v 0) + (-5) * (u 0 * u 1 - v 0 * v 1) := by
        simp [newtonLeipnikDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := ρ) (c₂ := 0) (c₃ := -5)
        (hu_c 0) (hv_c 1) (huv_c 2) (huv_c 0) (huv_c 0) (huv_c 1)
      simp only [abs_zero, add_zero, abs_neg, Nat.abs_ofNat] at h
      rw [heq]; linarith
    have hσ_diff : ‖newtonLeipnikNoise μ u - newtonLeipnikNoise μ v‖ ^ 2 = μ ^ 2 * ‖u - v‖ ^ 2 := by
      rw [norm_sq_fin3, norm_sq_fin3]; simp [newtonLeipnikNoise]; ring
    rw [norm_sq_fin3, hσ_diff, newtonLeipnikDiffConst]
    linarith [sq_le_of_abs_le hd0, sq_le_of_abs_le hd1, sq_le_of_abs_le hd2]

/-- Explicit uniform squared growth bound constant $L_R$ for the radius-$R$ ball-clamped
Lorenz system. -/
def lorenzGrowthConst (a b c μ R : ℝ) : ℝ :=
  (2 * |a| * R) ^ 2 + ((|c| + 1 + R) * R) ^ 2 + ((R + |b|) * R) ^ 2 + 3 * μ ^ 2 * R ^ 4

/-- Definitional expansion of `lorenzGrowthConst`. -/
theorem lorenzGrowthConst_def (a b c μ R : ℝ) :
    lorenzGrowthConst a b c μ R =
      (2 * |a| * R) ^ 2 + ((|c| + 1 + R) * R) ^ 2 + ((R + |b|) * R) ^ 2 + 3 * μ ^ 2 * R ^ 4 :=
  rfl

/-- Explicit mean-square Lipschitz constant $M_R$ (with quadratic $\mu^2$ noise scaling) for the
radius-$R$ ball-clamped Lorenz system. -/
def lorenzDiffConst (a b c μ R : ℝ) : ℝ :=
  (2 * |a|) ^ 2 + (|c| + 1 + 2 * R) ^ 2 + (2 * R + |b|) ^ 2 + 12 * μ ^ 2 * R ^ 2

/-- Definitional expansion of `lorenzDiffConst`. -/
theorem lorenzDiffConst_def (a b c μ R : ℝ) :
    lorenzDiffConst a b c μ R =
      (2 * |a|) ^ 2 + (|c| + 1 + 2 * R) ^ 2 + (2 * R + |b|) ^ 2 + 12 * μ ^ 2 * R ^ 2 :=
  rfl

/-- **Ball-clamped `(A1)` and `(A2)` admissibility for the stochastic fractional-order Lorenz
system**: for every radius $R > 0$, horizon $T \in \mathbb{R}$, parameters
$a, b, c, \mu \in \mathbb{R}$, and probability measure $P$, the ball-clamped system satisfies
`IsScalarCaratheodoryPairOn`, `IsScalarMomentGrowthBoundOn`, and `IsScalarMomentDiffBoundOn` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem lorenz_ballClamped_admissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (T a b c μ R : ℝ) (hR : 0 < R) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzDrift a b c (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzNoise μ (ProbabilityTheory.clampBall R x)
    IsScalarCaratheodoryPairOn T fR σR ∧
      IsScalarMomentGrowthBoundOn P T fR σR (fun _ _ ↦ lorenzGrowthConst a b c μ R) ∧
      IsScalarMomentDiffBoundOn P T fR σR (fun _ u ↦ lorenzDiffConst a b c μ R * u) := by
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    (EuclideanSpace.proj i).continuous
  refine scalar_admissible_of_clampBall P T R _ _ hR
    (by unfold lorenzDiffConst; positivity)
    (continuous_toLp_fin3
      (continuous_const.mul ((hc 1).sub (hc 0)))
      (((continuous_const.mul (hc 0)).sub (hc 1)).sub ((hc 0).mul (hc 2)))
      (((hc 0).mul (hc 1)).sub (continuous_const.mul (hc 2))))
    (continuous_toLp_fin3
      (continuous_const.mul ((hc 0).pow 2))
      (continuous_const.mul ((hc 1).pow 2))
      (continuous_const.mul ((hc 2).pow 2)))
    (fun u hu ↦ ?_) (fun u v hu hv ↦ ?_)
  · have hu_c : ∀ i : Fin 3, |u i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 u i).trans hu
    have hc0 : |lorenzDrift a b c u 0| ≤ 2 * |a| * R := by
      have heq : lorenzDrift a b c u 0 = a * u 1 + (-a) * u 0 + 0 * u 0 * u 1 := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_le (c₁ := a) (c₂ := -a) (c₃ := 0)
        (hu_c 1) (hu_c 0) (hu_c 0) (hu_c 1)
      simp only [abs_neg, abs_zero] at h
      rw [heq]; linarith
    have hc1 : |lorenzDrift a b c u 1| ≤ (|c| + 1 + R) * R := by
      have heq : lorenzDrift a b c u 1 = c * u 0 + (-1) * u 1 + (-1) * u 0 * u 2 := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_le (c₁ := c) (c₂ := -1) (c₃ := -1)
        (hu_c 0) (hu_c 1) (hu_c 0) (hu_c 2)
      simp only [abs_neg, abs_one, one_mul] at h
      rw [heq]; exact h
    have hc2 : |lorenzDrift a b c u 2| ≤ (R + |b|) * R := by
      have heq : lorenzDrift a b c u 2 = (-b) * u 2 + 0 * u 0 + 1 * u 0 * u 1 := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_le (c₁ := -b) (c₂ := 0) (c₃ := 1)
        (hu_c 2) (hu_c 0) (hu_c 0) (hu_c 1)
      simp only [abs_neg, abs_zero, abs_one] at h
      rw [heq]; linarith
    have hσ_coord (i : Fin 3) : (μ * u i ^ 2) ^ 2 ≤ μ ^ 2 * R ^ 4 := by
      have h1 : u i ^ 2 ≤ R ^ 2 := by nlinarith [hu_c i, sq_abs (u i), abs_nonneg (u i)]
      have h2 : (u i ^ 2) ^ 2 ≤ R ^ 4 := by nlinarith [sq_nonneg (u i)]
      nlinarith [sq_nonneg μ]
    have hσ_sum : ‖lorenzNoise μ u‖ ^ 2 ≤ 3 * μ ^ 2 * R ^ 4 := by
      rw [norm_sq_fin3]; simp [lorenzNoise]; linarith [hσ_coord 0, hσ_coord 1, hσ_coord 2]
    rw [norm_sq_fin3, lorenzGrowthConst]
    linarith [sq_le_of_abs_le hc0, sq_le_of_abs_le hc1, sq_le_of_abs_le hc2]
  · have hu_c : ∀ i : Fin 3, |u i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 u i).trans hu
    have hv_c : ∀ i : Fin 3, |v i| ≤ R := fun i ↦ (abs_coord_le_norm_fin3 v i).trans hv
    have huv_c : ∀ i : Fin 3, |u i - v i| ≤ ‖u - v‖ := fun i ↦ abs_coord_le_norm_fin3 (u - v) i
    have hd0 : |(lorenzDrift a b c u - lorenzDrift a b c v) 0| ≤ 2 * |a| * ‖u - v‖ := by
      have heq : (lorenzDrift a b c u - lorenzDrift a b c v) 0 =
          a * (u 1 - v 1) + (-a) * (u 0 - v 0) + 0 * (u 0 * u 1 - v 0 * v 1) := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := a) (c₂ := -a) (c₃ := 0) (u₃ := u 0) (v₄ := v 1)
        (hu_c 0) (hv_c 1) (huv_c 1) (huv_c 0) (huv_c 0) (huv_c 1)
      simp only [abs_neg, abs_zero] at h
      rw [heq]; linarith
    have hd1 : |(lorenzDrift a b c u - lorenzDrift a b c v) 1| ≤
        (|c| + 1 + 2 * R) * ‖u - v‖ := by
      have heq : (lorenzDrift a b c u - lorenzDrift a b c v) 1 =
          c * (u 0 - v 0) + (-1) * (u 1 - v 1) + (-1) * (u 0 * u 2 - v 0 * v 2) := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := c) (c₂ := -1) (c₃ := -1) (u₃ := u 0) (v₄ := v 2)
        (hu_c 0) (hv_c 2) (huv_c 0) (huv_c 1) (huv_c 0) (huv_c 2)
      simp only [abs_neg, abs_one, mul_one] at h
      rw [heq]; exact h
    have hd2 : |(lorenzDrift a b c u - lorenzDrift a b c v) 2| ≤
        (2 * R + |b|) * ‖u - v‖ := by
      have heq : (lorenzDrift a b c u - lorenzDrift a b c v) 2 =
          (-b) * (u 2 - v 2) + 0 * (u 0 - v 0) + 1 * (u 0 * u 1 - v 0 * v 1) := by
        simp [lorenzDrift]; ring
      have h := abs_lin_bilin_diff_le (c₁ := -b) (c₂ := 0) (c₃ := 1) (u₃ := u 0) (v₄ := v 1)
        (hu_c 0) (hv_c 1) (huv_c 2) (huv_c 0) (huv_c 0) (huv_c 1)
      simp only [abs_neg, abs_zero, abs_one] at h
      rw [heq]; linarith
    have hσ_coord (i : Fin 3) :
        ((lorenzNoise μ u - lorenzNoise μ v) i) ^ 2 ≤ 4 * μ ^ 2 * R ^ 2 * ‖u - v‖ ^ 2 := by
      have habs : |(lorenzNoise μ u - lorenzNoise μ v) i| ≤ 2 * |μ| * R * ‖u - v‖ := by
        have heq : (lorenzNoise μ u - lorenzNoise μ v) i = μ * ((u i + v i) * (u i - v i)) := by
          fin_cases i <;> simp [lorenzNoise] <;> ring
        rw [heq, abs_mul, abs_mul]
        have hsum : |u i + v i| ≤ 2 * R := by linarith [abs_add_le (u i) (v i), hu_c i, hv_c i]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul hsum (huv_c i) (abs_nonneg _) (by positivity)) (abs_nonneg μ)
        linarith
      calc ((lorenzNoise μ u - lorenzNoise μ v) i) ^ 2
          ≤ (2 * |μ| * R * ‖u - v‖) ^ 2 := sq_le_of_abs_le habs
        _ = 4 * μ ^ 2 * R ^ 2 * ‖u - v‖ ^ 2 := by rw [← sq_abs μ]; ring
    have hσ_diff : ‖lorenzNoise μ u - lorenzNoise μ v‖ ^ 2 ≤
        12 * μ ^ 2 * R ^ 2 * ‖u - v‖ ^ 2 := by
      rw [norm_sq_fin3]; linarith [hσ_coord 0, hσ_coord 1, hσ_coord 2]
    rw [norm_sq_fin3, lorenzDiffConst]
    linarith [sq_le_of_abs_le hd0, sq_le_of_abs_le hd1, sq_le_of_abs_le hd2]

end BallClampedAdmissibility

end Papers.arxiv_1611_07618
