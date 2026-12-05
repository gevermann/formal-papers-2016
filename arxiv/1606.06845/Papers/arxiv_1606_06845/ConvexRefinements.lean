module

public import Papers.arxiv_1606_06845.Defs

/-!
# Dyadic Convex Secant Refinements, Reversals, and Uniform Dyadic Interpolation

This module formalizes Subsection 2.1 ("Convex functions") of Mohammad Sababheh, *Means refinements
via convexity* (`arXiv:1606.06845v1`) inside `namespace Papers.arxiv_1606_06845`, establishing the
exact dyadic decomposition of the Jensen secant gap
`(1 - ν) * f a + ν * f b - f ((1 - ν) * a + ν * b)` into nonnegative midpoint second-difference
terms `sababhehWeight j ν * sababhehDelta f j ν a b`, together with its exterior variant, sharp
reversed inequalities, converse characterization of convexity, exact identities at dyadic rationals
`i / 2 ^ N`, and uniform convergence on `[0, 1]` for continuous functions.

## Main declarations

* `Papers.arxiv_1606_06845.sababhehDelta_nonneg`,
  `Papers.arxiv_1606_06845.sababhehDelta_nonneg_of_convexOn_univ`: nonnegativity of the dyadic
  second difference `sababhehDelta f j ν a b` for `1 ≤ j` when `f` is convex on `[a, b]` with
  `0 ≤ ν < 1`, or globally convex on `ℝ` for arbitrary `ν`.
* `Papers.arxiv_1606_06845.exists_convexOn_Icc_sababhehDelta_one_neg`: boundary counterexample at
  `ν = 1` under the paper's zero-outside-`[a, b]` convention.
* `Papers.arxiv_1606_06845.exact_difference_unit_interval`: exact telescoping remainder formula on
  `[0, 1]` after subtracting the first `N` Sababheh refinement terms from the secant
  `(1 - ν) * f 0 + ν * f 1`.
* `Papers.arxiv_1606_06845.convex_refinement_unit_interval`,
  `Papers.arxiv_1606_06845.convex_secant_refinement`: `N`-term dyadic secant refinement
  inequalities on `[0, 1]` and on `[a, b]`.
* `Papers.arxiv_1606_06845.convex_exterior_secant_refinement`,
  `Papers.arxiv_1606_06845.convex_exterior_secant_refinement_of_convexOn_Icc`: exterior secant
  refinement at `(1 + ν) * a - ν * b` for `ν ≥ 0` and `a < b`.
* `Papers.arxiv_1606_06845.convex_secant_reverse_le_half`,
  `Papers.arxiv_1606_06845.convex_secant_reverse_half_le_lt_one`,
  `Papers.arxiv_1606_06845.convex_secant_reverse_half_le_midpoint`: `N`-term reversed secant
  inequalities on `[0, 1 / 2]` and `[1 / 2, 1)` (and on all of `[1 / 2, 1]` with the explicit
  midpoint difference `f a + f b - 2 * f ((a + b) / 2)`), paired with the boundary counterexample
  `Papers.arxiv_1606_06845.exists_convexOn_Icc_secant_reverse_at_one_false` at `ν = 1`.
* `Papers.arxiv_1606_06845.convexOn_of_secant_reverse`: converse theorem showing that the
  one-term reversed secant inequality on an interval implies convexity.
* `Papers.arxiv_1606_06845.dyadic_partition_equality`: exact equality of the `N`-term refinement
  at every dyadic partition point `i / 2 ^ N` (`0 ≤ i ≤ 2 ^ N`).
* `Papers.arxiv_1606_06845.tendstoUniformlyOn_secant_refinement`,
  `Papers.arxiv_1606_06845.tendstoUniformlyOn_sum_sababhehWeight_mul_sababhehDelta`: uniform
  convergence of the `N`-term dyadic refinement to `(1 - ν) * f 0 + ν * f 1` on `[0, 1]` for every
  function continuous on `[0, 1]`.

## Source correspondence

Read against `arXiv:1606.06845v1` (`arxiv.tex`), Subsection 2.1 (lines 125--303):
* Lemma 2.1 (`\label{first_lemma}`, lines 126--133) and Remark 2.2 (lines 134--136):
  `sababhehDelta_nonneg`, `sababhehDelta_nonneg_of_convexOn_univ`,
  `exists_convexOn_Icc_sababhehDelta_one_neg`.
* Lemma 2.3 (`\label{lemma_exact_difference}`, lines 137--179):
  `exact_difference_unit_interval`.
* Corollary 2.4 (`\label{corollary_main_result_[0,1]}`, lines 181--196):
  `convex_refinement_unit_interval`.
* Theorem 2.5 (`\label{first_main_theorem}`, lines 198--206):
  `convex_secant_refinement`.
* Remark 2.6 (`\label{main_introduction}`, lines 207--214):
  `convex_exterior_secant_refinement`, `convex_exterior_secant_refinement_of_convexOn_Icc`.
* Theorem 2.7 (`\label{first_reversed_theorem}`, lines 216--245):
  `convex_secant_reverse_le_half`, `convex_secant_reverse_half_le_lt_one`,
  `convex_secant_reverse_half_le_midpoint`, `exists_convexOn_Icc_secant_reverse_at_one_false`.
* Proposition 2.8 (`\label{needed_converse_convexity}`, lines 248--269):
  `convexOn_of_secant_reverse`, `convexOn_of_secant_reverse_Ico`.
* Proposition 2.9 (`\label{equality_dyadic}`, lines 273--287):
  `dyadic_partition_equality`.
* Proposition 2.10 (`\label{limit}`, lines 292--302):
  `tendstoUniformlyOn_secant_refinement`, `tendstoUniformlyOn_sum_sababhehWeight_mul_sababhehDelta`.

## Formalization Notes

Two closely related boundary discrepancies at the right endpoint `ν = 1` occur in Subsection 2.1 of
`arXiv:1606.06845v1` under Remark 2.2's explicit convention that a function `f : [a, b] → ℝ` is
extended by `f x = 0` for `x ∉ [a, b]`:

1. **Lemma 2.1 (`\label{first_lemma}`, lines 126--128) at `ν = 1`**: At `ν = 1` and `j ≥ 1`,
   `k_j(1) = ⌊2 ^ (j - 1)⌋ = 2 ^ (j - 1)`, so for `a < b` the nodes `y_j(1)` and `z_j(1)` lie
   strictly to the right of `b`. Under Remark 2.2 (`f x = 0` for `x ∉ [a, b]`),
   `Δ_j f(1; 0, 1) = f 1 + f (1 + 2 ^ (1 - j)) - 2 * f (1 + 2 ^ (-j)) = f 1`, which is negative
   whenever `f 1 < 0` (verified at `j = 1` in `exists_convexOn_Icc_sababhehDelta_one_neg`). The
   nonnegativity `0 ≤ sababhehDelta f j ν a b` holds for all `0 ≤ ν < 1` when `f` is convex on
   `[a, b]` (`sababhehDelta_nonneg`) and for all `ν ∈ ℝ` when `f` is convex on `ℝ`
   (`sababhehDelta_nonneg_of_convexOn_univ`). Because `A_j(1) = 0`, Lemma 2.3, Corollary 2.4,
   and Theorem 2.5 remain valid on the full closed interval `0 ≤ ν ≤ 1`.
2. **Theorem 2.7 (`\label{first_reversed_theorem}`, lines 222--226) at `ν = 1`**: Unlike
   Theorem 2.5, the second reversed inequality multiplies `Δ_1 f(ν; a, b)` by `1 - A_1(ν)`, which
   equals `1` (not `0`) at `ν = 1`. At `ν = 1` the stated inequality simplifies to
   `f b + Δ_1 f(1; a, b) ≥ f b`, which fails for convex functions on `[0, 1]` with `f 1 < 0`
   extended by `0` outside `[0, 1]` (`exists_convexOn_Icc_secant_reverse_at_one_false`). The
   literal `Δ_1 f(ν; a, b)` statement holds on `[1 / 2, 1)`
   (`convex_secant_reverse_half_le_lt_one`), and replacing `Δ_1 f(ν; a, b)` by the intended
   midpoint second difference `f a + f b - 2 * f ((a + b) / 2)` restores validity across the entire
   closed interval `[1 / 2, 1]` (`convex_secant_reverse_half_le_midpoint`).
-/

public section

namespace Papers.arxiv_1606_06845

open Real Filter Finset Set Topology

/-! ### Nonnegativity of dyadic second differences and boundary counterexample -/

/-- For a function `f` convex on `[a, b]` (`a ≤ b`), `sababhehDelta f j ν a b` is nonnegative for
every `j ≥ 1` and `0 ≤ ν < 1`. -/
theorem sababhehDelta_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc a b) f)
    {j : ℕ} (hj : 1 ≤ j) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    0 ≤ sababhehDelta f j ν a b := by
  have hx : sababhehNodeX j ν a b ∈ Icc a b := sababhehNodeX_mem_Icc hab hν0 hν1
  have hy : sababhehNodeY j ν a b ∈ Icc a b := sababhehNodeY_mem_Icc hab hν0 hν1
  have hmid := hf.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [sababhehDelta_def, sababhehNodeZ_eq_midpoint hj ν a b,
    show (sababhehNodeX j ν a b + sababhehNodeY j ν a b) / 2 =
      1 / 2 * sababhehNodeX j ν a b + 1 / 2 * sababhehNodeY j ν a b by ring]
  linarith

/-- For a function `f` convex on all of `ℝ`, `sababhehDelta f j ν a b` is nonnegative for every
`j ≥ 1` and all `ν, a, b : ℝ`. -/
theorem sababhehDelta_nonneg_of_convexOn_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {j : ℕ} (hj : 1 ≤ j) (ν a b : ℝ) :
    0 ≤ sababhehDelta f j ν a b := by
  have hmid := hf.2 (mem_univ (sababhehNodeX j ν a b)) (mem_univ (sababhehNodeY j ν a b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [sababhehDelta_def, sababhehNodeZ_eq_midpoint hj ν a b,
    show (sababhehNodeX j ν a b + sababhehNodeY j ν a b) / 2 =
      1 / 2 * sababhehNodeX j ν a b + 1 / 2 * sababhehNodeY j ν a b by ring]
  linarith

/-- Boundary counterexample at `ν = 1`: there exists a strictly convex quadratic function on
`[0, 1]`, extended by `0` outside `[0, 1]`, for which `sababhehDelta f 1 1 0 1 < 0`. -/
theorem exists_convexOn_Icc_sababhehDelta_one_neg :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧
      (∀ x ∉ Icc (0 : ℝ) 1, f x = 0) ∧
      sababhehDelta f 1 1 0 1 < 0 := by
  let f : ℝ → ℝ := fun x ↦ if x ∈ Icc (0 : ℝ) 1 then x ^ 2 - 2 else 0
  refine ⟨f, ?_, fun x hx ↦ by simp only [f, hx, ↓reduceIte], ?_⟩
  · refine ⟨convex_Icc 0 1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hx12 : a * x₁ + b * x₂ ∈ Icc (0 : ℝ) 1 := by
      simpa only [smul_eq_mul] using convex_Icc 0 1 hx₁ hx₂ ha hb hab
    dsimp only [f]
    simp only [smul_eq_mul, hx₁, hx₂, hx12, ↓reduceIte]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [sq_nonneg (x₁ - x₂), mul_nonneg ha hb]
  · have hk : sababhehK 1 1 = 1 := by
      rw [sababhehK_def]
      norm_num
    have hα : sababhehAlpha 1 1 = 1 := by
      rw [sababhehAlpha_def, hk]
      norm_num
    have hβ : sababhehBeta 1 1 = 2 := by
      rw [sababhehBeta_def, hk]
      norm_num
    have hγ : sababhehGamma 1 1 = 3 / 2 := by
      rw [sababhehGamma_def, hk]
      norm_num
    rw [sababhehDelta_zero_one, hα, hβ, hγ]
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h2 : (2 : ℝ) ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
    have h3 : ((3 : ℝ) / 2) ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
    simp only [f, h1, h2, h3, ↓reduceIte]
    norm_num

/-! ### Exact unit-interval remainder formula and convex secant refinements -/

/-- Exact dyadic remainder identity on `[0, 1]`: for any `f : ℝ → ℝ`, `N : ℕ`, and `ν ∈ [0, 1]`,
subtracting the first `N` Sababheh refinement terms from `(1 - ν) * f 0 + ν * f 1` yields the
linear interpolation of `f` across `[⌊2 ^ N * ν⌋ / 2 ^ N, (⌊2 ^ N * ν⌋ + 1) / 2 ^ N]`. -/
theorem exact_difference_unit_interval (f : ℝ → ℝ) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    (1 - ν) * f 0 + ν * f 1 -
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 =
      ((⌊(2 : ℝ) ^ N * ν⌋ : ℝ) + 1 - (2 : ℝ) ^ N * ν) *
          f ((⌊(2 : ℝ) ^ N * ν⌋ : ℝ) / (2 : ℝ) ^ N) +
        ((2 : ℝ) ^ N * ν - (⌊(2 : ℝ) ^ N * ν⌋ : ℝ)) *
          f (((⌊(2 : ℝ) ^ N * ν⌋ : ℝ) + 1) / (2 : ℝ) ^ N) := by
  induction N with
  | zero =>
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    simp only [hempty, sum_empty, sub_zero, pow_zero, one_mul, div_one]
    rcases eq_or_lt_of_le hν.2 with rfl | hν1
    · norm_num
    · have hfl : ⌊ν⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hν.1, by simpa using hν1⟩
      rw [hfl]
      simp only [Int.cast_zero, zero_add, sub_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), sub_add_eq_sub_sub, ih]
    set x : ℝ := (2 : ℝ) ^ n * ν
    let k : ℤ := ⌊x⌋
    have hkx : (k : ℝ) ≤ x := Int.floor_le x
    have hxk1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have h2x : (2 : ℝ) ^ (n + 1) * ν = 2 * x := by
      rw [pow_succ']
      ring
    have hk_eq : sababhehK (n + 1) ν = k := by
      rw [sababhehK_def, Nat.add_sub_cancel]
    have hα : sababhehAlpha (n + 1) ν = (k : ℝ) / (2 : ℝ) ^ n := by
      rw [sababhehAlpha_def, Nat.add_sub_cancel, hk_eq]
    have hβ : sababhehBeta (n + 1) ν = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [sababhehBeta_def, Nat.add_sub_cancel, hk_eq]
    have hγ : sababhehGamma (n + 1) ν = (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
      rw [sababhehGamma_def, hk_eq]
    rw [sababhehWeight_eq_distToInt (Nat.le_add_left 1 n) ν, Nat.add_sub_cancel,
      sababhehDelta_zero_one, hα, hβ, hγ, h2x,
      show (2 : ℝ) ^ n * ν = x from rfl, show ⌊x⌋ = k from rfl,
      distToInt_eq_min_fract, show Int.fract x = x - k from rfl]
    by_cases hhalf : x - k < 1 / 2
    · have hfl : ⌊2 * x⌋ = 2 * k := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hdiv : ((2 * k : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
        rw [pow_succ']
        push_cast
        exact mul_div_mul_left (k : ℝ) ((2 : ℝ) ^ n) two_ne_zero
      have hdiv2 : (((2 * k : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
          (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by push_cast; rfl
      rw [min_eq_left (by linarith), hfl, hdiv, hdiv2]
      push_cast
      ring
    · push Not at hhalf
      have hfl : ⌊2 * x⌋ = 2 * k + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hdiv1 : ((2 * k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) =
          (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by push_cast; rfl
      have hdiv2 : (((2 * k + 1 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
          ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
        rw [pow_succ', show ((2 * k + 1 : ℤ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) by push_cast; ring]
        exact mul_div_mul_left ((k : ℝ) + 1) ((2 : ℝ) ^ n) two_ne_zero
      rw [min_eq_right (by linarith), hfl, hdiv1, hdiv2]
      push_cast
      ring

/-- `N`-term dyadic secant refinement on `[0, 1]`: for any function `f` convex on `[0, 1]`,
`N : ℕ`, and `ν ∈ [0, 1]`,
`f ν + ∑ j ∈ Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 ≤ (1 - ν) * f 0 + ν * f 1`. -/
theorem convex_refinement_unit_interval {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    f ν + ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 ≤
      (1 - ν) * f 0 + ν * f 1 := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · have hsum : ∑ j ∈ Finset.Icc 1 N, sababhehWeight j 1 * sababhehDelta f j 1 0 1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [sababhehWeight_one (Finset.mem_Icc.mp hj).1, zero_mul]
    rw [hsum]
    linarith
  · have heq := exact_difference_unit_interval f N hν
    set x : ℝ := (2 : ℝ) ^ N * ν
    let k : ℤ := ⌊x⌋
    have hk0 : (0 : ℝ) ≤ k := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (by positivity) hν.1)
    have hk_lt : k < (2 : ℤ) ^ N := by
      rw [Int.floor_lt, Int.cast_pow, Int.cast_ofNat]
      exact mul_lt_of_lt_one_right (by positivity) hν1
    have hk1_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Int.add_one_le_iff.mpr hk_lt
    have hu : (k : ℝ) / (2 : ℝ) ^ N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hk0 (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
    have hv : ((k : ℝ) + 1) / (2 : ℝ) ^ N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr hk1_le⟩
    have hw1 : 0 ≤ (k : ℝ) + 1 - x := sub_nonneg.mpr (Int.lt_floor_add_one x).le
    have hw2 : 0 ≤ x - (k : ℝ) := sub_nonneg.mpr (Int.floor_le x)
    have hconv := hf.2 hu hv hw1 hw2 (by ring)
    simp only [smul_eq_mul] at hconv
    have hcomb : ((k : ℝ) + 1 - x) * ((k : ℝ) / (2 : ℝ) ^ N) +
        (x - (k : ℝ)) * (((k : ℝ) + 1) / (2 : ℝ) ^ N) = ν := by
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      calc ((k : ℝ) + 1 - x) * ((k : ℝ) / (2 : ℝ) ^ N) +
            (x - (k : ℝ)) * (((k : ℝ) + 1) / (2 : ℝ) ^ N)
          = x / (2 : ℝ) ^ N := by ring
        _ = ν := mul_div_cancel_left₀ ν hne
    rw [hcomb] at hconv
    linarith

/-- General `N`-term dyadic secant refinement on `[a, b]`: for `a ≤ b`, `f` convex on `[a, b]`,
`N : ℕ`, and `ν ∈ [0, 1]`,
`f ((1 - ν) * a + ν * b) + ∑ j ∈ Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν a b ≤
(1 - ν) * f a + ν * f b`. -/
theorem convex_secant_refinement {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    f ((1 - ν) * a + ν * b) +
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν a b ≤
      (1 - ν) * f a + ν * f b := by
  let g : ℝ → ℝ := fun t ↦ f ((1 - t) * a + t * b)
  have hg : ConvexOn ℝ (Icc 0 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ u v hu hv huv ↦ ?_⟩
    have hp₁ : (1 - t₁) * a + t₁ * b ∈ Icc a b := weightedArithMean_mem_Icc hab ht₁
    have hp₂ : (1 - t₂) * a + t₂ * b ∈ Icc a b := weightedArithMean_mem_Icc hab ht₂
    have hlin : (1 - (u • t₁ + v • t₂)) * a + (u • t₁ + v • t₂) * b =
        u • ((1 - t₁) * a + t₁ * b) + v • ((1 - t₂) * a + t₂ * b) := by
      simp only [smul_eq_mul]
      linear_combination -huv * a
    simp only [g]
    rw [hlin]
    exact hf.2 hp₁ hp₂ hu hv huv
  have href := convex_refinement_unit_interval hg N hν
  dsimp only [g] at href
  simpa only [sababhehDelta_comp_unit, sub_zero, one_mul, zero_mul, add_zero, zero_add,
    sub_self] using href

/-! ### Exterior secant refinement -/

/-- Local interval version of the exterior secant refinement: for `a < b`, `0 ≤ ν`, `N : ℕ`, and
`f` convex on `[(1 + ν) * a - ν * b, b]`, the exterior secant gap at `(1 + ν) * a - ν * b` dominates
`N` dyadic midpoint refinement terms approaching `a` from the right. -/
theorem convex_exterior_secant_refinement_of_convexOn_Icc {a b : ℝ} (hab : a < b)
    {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc ((1 + ν) * a - ν * b) b) f) :
    (1 + ν) * f a - ν * f b +
        ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ j * ν *
          ((f a + f (((2 : ℝ) ^ (j - 1) - 1) * a / (2 : ℝ) ^ (j - 1) +
              b / (2 : ℝ) ^ (j - 1))) / 2 -
            f (((2 : ℝ) ^ j - 1) * a / (2 : ℝ) ^ j + b / (2 : ℝ) ^ j)) ≤
      f ((1 + ν) * a - ν * b) := by
  let p : ℕ → ℝ := fun k ↦ (((2 : ℝ) ^ k - 1) * a + b) / (2 : ℝ) ^ k
  have hp_split : ∀ k : ℕ,
      (((2 : ℝ) ^ k - 1) * a / (2 : ℝ) ^ k + b / (2 : ℝ) ^ k) = p k := fun k ↦
    (add_div _ _ _).symm
  have htel : ∀ M : ℕ,
      (1 + ν) * f a - ν * f b +
        ∑ j ∈ Finset.Icc 1 M, (2 : ℝ) ^ j * ν *
          ((f a + f (p (j - 1))) / 2 - f (p j)) =
      (1 + (2 : ℝ) ^ M * ν) * f a - (2 : ℝ) ^ M * ν * f (p M) := by
    intro M
    induction M with
    | zero =>
      have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
      rw [hempty, sum_empty]
      simp [p]
    | succ m ihm =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ← add_assoc, ihm,
        Nat.add_sub_cancel, pow_succ]
      ring
  simp_rw [hp_split]
  rw [htel N]
  have hleft : (1 + ν) * a - ν * b ∈ Icc ((1 + ν) * a - ν * b) b :=
    ⟨le_rfl, by nlinarith⟩
  have hpN_mem : p N ∈ Icc ((1 + ν) * a - ν * b) b := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpN_eq : p N = a + (b - a) / (2 : ℝ) ^ N := by
      simp only [p]
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
      ring
    rw [hpN_eq]
    refine ⟨?_, ?_⟩
    · have hpos : 0 ≤ (b - a) / (2 : ℝ) ^ N := div_nonneg (by linarith) (by positivity)
      nlinarith
    · have hle : (b - a) / (2 : ℝ) ^ N ≤ b - a :=
        div_le_self (by linarith) hpow1
      linarith
  set D : ℝ := 1 + (2 : ℝ) ^ N * ν
  have hDpos : 0 < D := by positivity
  have hw1 : 0 ≤ 1 / D := by positivity
  have hw2 : 0 ≤ ((2 : ℝ) ^ N * ν) / D := div_nonneg (by positivity) hDpos.le
  have hw_sum : 1 / D + ((2 : ℝ) ^ N * ν) / D = 1 := by
    rw [← add_div]
    exact div_self hDpos.ne'
  have hcomb : (1 / D) • ((1 + ν) * a - ν * b) + (((2 : ℝ) ^ N * ν) / D) • p N = a := by
    simp only [smul_eq_mul, p]
    have hne2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    have hneD : D ≠ 0 := hDpos.ne'
    have hnum : ((1 + ν) * a - ν * b) +
        (2 : ℝ) ^ N * ν * ((((2 : ℝ) ^ N - 1) * a + b) / (2 : ℝ) ^ N) = D * a := by
      have hmul : (2 : ℝ) ^ N * ν * ((((2 : ℝ) ^ N - 1) * a + b) / (2 : ℝ) ^ N) =
          ν * (((2 : ℝ) ^ N - 1) * a + b) := by
        field_simp
      rw [hmul]
      simp only [D]
      ring
    calc 1 / D * ((1 + ν) * a - ν * b) + (2 : ℝ) ^ N * ν / D *
            ((((2 : ℝ) ^ N - 1) * a + b) / (2 : ℝ) ^ N)
        = (((1 + ν) * a - ν * b) +
            (2 : ℝ) ^ N * ν * ((((2 : ℝ) ^ N - 1) * a + b) / (2 : ℝ) ^ N)) / D := by ring
      _ = D * a / D := by rw [hnum]
      _ = a := mul_div_cancel_left₀ a hneD
  have hconv := hf.2 hleft hpN_mem hw1 hw2 hw_sum
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hDpos.le
  have hneD : D ≠ 0 := hDpos.ne'
  have hrhs : D * (1 / D * f ((1 + ν) * a - ν * b) +
      (2 : ℝ) ^ N * ν / D * f (p N)) =
      f ((1 + ν) * a - ν * b) + (2 : ℝ) ^ N * ν * f (p N) := by
    field_simp
  rw [hrhs] at hmul
  linarith

/-- Exterior dyadic secant refinement for globally convex functions `f : ℝ → ℝ`, `a < b`, `0 ≤ ν`,
and `N : ℕ`:
`(1 + ν) * f a - ν * f b + ∑_{j=1}^N 2 ^ j * ν * ((f a + f p_{j-1}) / 2 - f p_j) ≤
f ((1 + ν) * a - ν * b)`. -/
theorem convex_exterior_secant_refinement {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a b : ℝ} (hab : a < b) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) :
    (1 + ν) * f a - ν * f b +
        ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ j * ν *
          ((f a + f (((2 : ℝ) ^ (j - 1) - 1) * a / (2 : ℝ) ^ (j - 1) +
              b / (2 : ℝ) ^ (j - 1))) / 2 -
            f (((2 : ℝ) ^ j - 1) * a / (2 : ℝ) ^ j + b / (2 : ℝ) ^ j)) ≤
      f ((1 + ν) * a - ν * b) := by
  have hconv := convex_exterior_secant_refinement_of_convexOn_Icc hab hν N
    (hf.subset (subset_univ _) (convex_Icc _ _))
  simpa only [add_div] using hconv

/-! ### Reversed dyadic secant inequalities and boundary sharpness -/

/-- Reversed `N`-term dyadic secant inequality on `[0, 1 / 2]`: for `a ≤ b`, `f` convex on
`[a, b]`, `N : ℕ`, and `ν ∈ [0, 1 / 2]`,
`(1 - ν) * f a + ν * f b + ∑_{j=1}^N A_j(1 - 2ν) * Δ_j f(1 - 2ν; (a + b) / 2, b) ≤
f ((1 - ν) * a + ν * b) + (1 - A_1(ν)) * Δ_1 f(ν; a, b)`. -/
theorem convex_secant_reverse_le_half {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    (1 - ν) * f a + ν * f b +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) * sababhehDelta f j (1 - 2 * ν) ((a + b) / 2) b ≤
      f ((1 - ν) * a + ν * b) + (1 - sababhehWeight 1 ν) * sababhehDelta f 1 ν a b := by
  have hA1 : sababhehWeight 1 ν = ν := sababhehWeight_one_of_le_half hν
  have hΔ1 : sababhehDelta f 1 ν a b = f a + f b - 2 * f ((a + b) / 2) :=
    sababhehDelta_one_of_lt_one f hν.1 (by linarith [hν.2]) a b
  set m : ℝ := (a + b) / 2
  have hmb : m ≤ b := by simp only [m]; linarith
  have hf_mb : ConvexOn ℝ (Icc m b) f :=
    hf.subset (Icc_subset_Icc_left (by simp only [m]; linarith)) (convex_Icc m b)
  have hμ : 1 - 2 * ν ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have href := convex_secant_refinement hmb hf_mb N hμ
  have hpt : (1 - (1 - 2 * ν)) * m + (1 - 2 * ν) * b = ν * a + (1 - ν) * b := by
    simp only [m]
    ring
  rw [hpt] at href
  have hν_Icc : ν ∈ Icc (0 : ℝ) 1 := ⟨hν.1, by linarith [hν.2]⟩
  have hu : (1 - ν) * a + ν * b ∈ Icc a b := weightedArithMean_mem_Icc hab hν_Icc
  have hv : ν * a + (1 - ν) * b ∈ Icc a b := by
    rw [show ν * a + (1 - ν) * b = (1 - (1 - ν)) * a + (1 - ν) * b by ring]
    exact weightedArithMean_mem_Icc hab ⟨by linarith [hν_Icc.2], by linarith [hν_Icc.1]⟩
  have hmid := hf.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmid_pt : 1 / 2 * ((1 - ν) * a + ν * b) + 1 / 2 * (ν * a + (1 - ν) * b) = m := by
    simp only [m]
    ring
  rw [hmid_pt] at hmid
  rw [hA1, hΔ1]
  linarith

/-- Sharp repaired `N`-term reversed dyadic secant inequality across the full upper half-interval
`[1 / 2, 1]`, formulated with the explicit midpoint difference `f a + f b - 2 * f ((a + b) / 2)`. -/
theorem convex_secant_reverse_half_le_midpoint {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    (1 - ν) * f a + ν * f b +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) * sababhehDelta f j (2 - 2 * ν) a ((a + b) / 2) ≤
      f ((1 - ν) * a + ν * b) +
        (1 - sababhehWeight 1 ν) * (f a + f b - 2 * f ((a + b) / 2)) := by
  have hA1 : sababhehWeight 1 ν = 1 - ν := sababhehWeight_one_of_half_le hν
  set m : ℝ := (a + b) / 2
  have ham : a ≤ m := by simp only [m]; linarith
  have hf_am : ConvexOn ℝ (Icc a m) f :=
    hf.subset (Icc_subset_Icc_right (by simp only [m]; linarith)) (convex_Icc a m)
  have hμ : 2 - 2 * ν ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have href := convex_secant_refinement ham hf_am N hμ
  have hpt : (1 - (2 - 2 * ν)) * a + (2 - 2 * ν) * m = ν * a + (1 - ν) * b := by
    simp only [m]
    ring
  rw [hpt] at href
  have hν_Icc : ν ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hν.1], hν.2⟩
  have hu : (1 - ν) * a + ν * b ∈ Icc a b := weightedArithMean_mem_Icc hab hν_Icc
  have hv : ν * a + (1 - ν) * b ∈ Icc a b := by
    rw [show ν * a + (1 - ν) * b = (1 - (1 - ν)) * a + (1 - ν) * b by ring]
    exact weightedArithMean_mem_Icc hab ⟨by linarith [hν_Icc.2], by linarith [hν_Icc.1]⟩
  have hmid := hf.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmid_pt : 1 / 2 * ((1 - ν) * a + ν * b) + 1 / 2 * (ν * a + (1 - ν) * b) = m := by
    simp only [m]
    ring
  rw [hmid_pt] at hmid
  rw [hA1]
  linarith

/-- Reversed `N`-term dyadic secant inequality on `[1 / 2, 1)` with `sababhehDelta f 1 ν a b`. -/
theorem convex_secant_reverse_half_le_lt_one {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (N : ℕ) {ν : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) :
    (1 - ν) * f a + ν * f b +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) * sababhehDelta f j (2 - 2 * ν) a ((a + b) / 2) ≤
      f ((1 - ν) * a + ν * b) + (1 - sababhehWeight 1 ν) * sababhehDelta f 1 ν a b := by
  rw [sababhehDelta_one_of_lt_one f (by linarith) hν1 a b]
  exact convex_secant_reverse_half_le_midpoint hab hf N ⟨hν0, hν1.le⟩

/-- Boundary counterexample at `ν = 1` for the literal `sababhehDelta f 1 ν a b` reversed secant
inequality: there exists a strictly convex function on `[0, 1]`, extended by `0` outside `[0, 1]`,
for which the upper reversed inequality fails strictly at `a = 0`, `b = 1`, `ν = 1` for every
`N : ℕ`. -/
theorem exists_convexOn_Icc_secant_reverse_at_one_false :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧
      (∀ x ∉ Icc (0 : ℝ) 1, f x = 0) ∧
      ∀ N : ℕ,
        f ((1 - (1 : ℝ)) * 0 + (1 : ℝ) * 1) +
            (1 - sababhehWeight 1 1) * sababhehDelta f 1 1 0 1 <
          (1 - (1 : ℝ)) * f 0 + (1 : ℝ) * f 1 +
            ∑ j ∈ Finset.Icc 1 N,
              sababhehWeight j (2 - 2 * (1 : ℝ)) *
                sababhehDelta f j (2 - 2 * (1 : ℝ)) 0 ((0 + 1) / 2) := by
  obtain ⟨f, hf_conv, hf_out, hf_neg⟩ := exists_convexOn_Icc_sababhehDelta_one_neg
  refine ⟨f, hf_conv, hf_out, fun N ↦ ?_⟩
  have hsum : ∑ j ∈ Finset.Icc 1 N,
      sababhehWeight j (2 - 2 * (1 : ℝ)) *
        sababhehDelta f j (2 - 2 * (1 : ℝ)) 0 ((0 + 1) / 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [show (2 : ℝ) - 2 * 1 = 0 by ring, sababhehWeight_zero (Finset.mem_Icc.mp hj).1, zero_mul]
  rw [hsum, sababhehWeight_one le_rfl]
  simp only [sub_self, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  linarith

/-! ### Converse characterization of convexity -/

private lemma dyadic_pow_convexOn {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hmid : ∀ x ∈ s, ∀ y ∈ s, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ∀ (n : ℕ) {x y : ℝ}, x ∈ s → y ∈ s →
      f ((1 - 1 / (2 : ℝ) ^ n) * x + (1 / (2 : ℝ) ^ n) * y) ≤
        (1 - 1 / (2 : ℝ) ^ n) * f x + (1 / (2 : ℝ) ^ n) * f y := by
  intro n
  induction n with
  | zero => intro x y _ _; simp
  | succ m ihm =>
    intro x y hx hy
    let w : ℝ := (1 - 1 / (2 : ℝ) ^ m) * x + (1 / (2 : ℝ) ^ m) * y
    have hw_w1 : 0 ≤ 1 - 1 / (2 : ℝ) ^ m :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
    have hw_mem : w ∈ s := hs hx hy hw_w1 (by positivity) (sub_add_cancel 1 _)
    have hpt : (1 - 1 / (2 : ℝ) ^ (m + 1)) * x + (1 / (2 : ℝ) ^ (m + 1)) * y = (x + w) / 2 := by
      simp only [w, pow_succ]; ring
    rw [hpt]
    calc f ((x + w) / 2)
        ≤ (f x + f w) / 2 := hmid x hx w hw_mem
      _ ≤ (f x + ((1 - 1 / (2 : ℝ) ^ m) * f x + (1 / (2 : ℝ) ^ m) * f y)) / 2 := by
          linarith [ihm hx hy]
      _ = (1 - 1 / (2 : ℝ) ^ (m + 1)) * f x + (1 / (2 : ℝ) ^ (m + 1)) * f y := by
          rw [pow_succ]; ring

private lemma exists_dyadic_bracket {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    (∃ k : ℕ, t = 1 / (2 : ℝ) ^ k) ∨
      ∃ n : ℕ, 1 / (2 : ℝ) ^ (n + 1) < t ∧ t < 1 / (2 : ℝ) ^ n := by
  classical
  have hex : ∃ m : ℕ, 1 / (2 : ℝ) ^ m ≤ t := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht0 (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨m, by simpa [one_div, inv_pow] using hm.le⟩
  set m : ℕ := Nat.find hex
  have hm_spec : 1 / (2 : ℝ) ^ m ≤ t := Nat.find_spec hex
  rcases eq_or_lt_of_le hm_spec with hm_eq | hm_lt
  · exact Or.inl ⟨m, hm_eq.symm⟩
  · right
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      interval_cases m <;> norm_num at hm_lt <;> linarith
    refine ⟨m - 1, by rwa [Nat.sub_add_cancel (by omega)], ?_⟩
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    push Not at hmin
    exact hmin

/-- Sharpened converse characterization of convexity on a convex set `s ⊆ ℝ` assuming the one-term
reversed secant inequality only for `ν ∈ [0, 1)`. -/
theorem convexOn_of_secant_reverse_Ico {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → ∀ ν ∈ Ico (0 : ℝ) 1,
      (1 - ν) * f a + ν * f b ≤
        f ((1 - ν) * a + ν * b) + (1 - sababhehWeight 1 ν) * sababhehDelta f 1 ν a b) :
    ConvexOn ℝ s f := by
  have hmid_le : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f ((x + y) / 2) ≤ (f x + f y) / 2 := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · ring_nf; exact le_rfl
    · have h0 := hf x hx y hy hlt 0 ⟨le_rfl, zero_lt_one⟩
      have h0x : (1 - (0 : ℝ)) * x + (0 : ℝ) * y = x := by ring
      rw [h0x, sababhehWeight_zero le_rfl,
        sababhehDelta_one_of_lt_one f le_rfl zero_lt_one x y] at h0
      linarith
  have hmid : ∀ x ∈ s, ∀ y ∈ s, f ((x + y) / 2) ≤ (f x + f y) / 2 := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact hmid_le x hx y hy hxy
    · rw [add_comm x y, add_comm (f x) (f y)]
      exact hmid_le y hy x hx hyx
  have hseg : ∀ {x y : ℝ}, x ∈ s → y ∈ s → x < y → ∀ t : ℝ, 0 < t → t < 1 →
      f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y := by
    intro x y hx hy hxy t ht0 ht1
    rcases lt_trichotomy t (1 / 2) with ht_half | rfl | ht_half
    · rcases exists_dyadic_bracket ht0 ht_half with ⟨k, rfl⟩ | ⟨n, hn_lo, hn_hi⟩
      · exact dyadic_pow_convexOn hs hmid k hx hy
      · set μ : ℝ := (2 : ℝ) ^ n * t
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hμ_lo : 1 / 2 < μ := by
          have : (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ (n + 1)) = 1 / 2 := by rw [pow_succ]; field_simp
          nlinarith
        have hμ_hi : μ < 1 := by
          have := mul_one_div_cancel hpow_pos.ne'
          nlinarith
        set w : ℝ := (1 - 1 / (2 : ℝ) ^ n) * x + (1 / (2 : ℝ) ^ n) * y
        let b : ℝ := (1 - 2 * t) * x + (2 * t) * y
        have hb_mem : b ∈ s := hs hx hy (by linarith) (by linarith) (sub_add_cancel 1 _)
        have hxb : x < b := by simp only [b]; nlinarith
        let ν : ℝ := 1 / (2 * μ)
        have hμ_pos : 0 < μ := by linarith
        have hν_lo : 1 / 2 ≤ ν := by
          simp only [ν]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hν_hi : ν < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hrev := hf x hx b hb_mem hxb ν ⟨by linarith, hν_hi⟩
        rw [sababhehWeight_one_of_half_le ⟨hν_lo, hν_hi.le⟩,
          sababhehDelta_one_of_lt_one f (by linarith) hν_hi x b,
          show (x + b) / 2 = (1 - t) * x + t * y by simp only [b]; ring,
          show (1 - ν) * x + ν * b = w by
            simp only [ν, b, w, μ]
            have : (2 : ℝ) ^ n * t ≠ 0 := (mul_pos hpow_pos ht0).ne'
            have : (2 : ℝ) ^ n ≠ 0 := hpow_pos.ne'
            field_simp; ring] at hrev
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : 2 * ν * f ((1 - t) * x + t * y) ≤ (2 * ν - 1) * f x + f w) hμ_pos.le
        have h2μν : μ * (2 * ν) = 1 := by simp only [ν]; field_simp
        rw [show μ * (2 * ν * f ((1 - t) * x + t * y)) =
              (μ * (2 * ν)) * f ((1 - t) * x + t * y) by ring, h2μν, one_mul,
          show μ * ((2 * ν - 1) * f x + f w) =
              (μ * (2 * ν) - μ) * f x + μ * f w by ring, h2μν] at hmul
        have hfw : f w ≤ (1 - 1 / (2 : ℝ) ^ n) * f x + (1 / (2 : ℝ) ^ n) * f y :=
          dyadic_pow_convexOn hs hmid n hx hy
        have hfinal : (1 - μ) * f x +
            μ * ((1 - 1 / (2 : ℝ) ^ n) * f x + (1 / (2 : ℝ) ^ n) * f y) =
            (1 - t) * f x + t * f y := by
          simp only [μ]; have : (2 : ℝ) ^ n ≠ 0 := hpow_pos.ne'; field_simp; ring
        nlinarith
    · rw [show (1 - (1 : ℝ) / 2) * x + (1 / 2) * y = (x + y) / 2 by ring,
        show (1 - (1 : ℝ) / 2) * f x + (1 / 2) * f y = (f x + f y) / 2 by ring]
      exact hmid x hx y hy
    · set s' : ℝ := 1 - t
      have hs0 : 0 < s' := by simp only [s']; linarith
      have hs_half : s' < 1 / 2 := by simp only [s']; linarith
      rcases exists_dyadic_bracket hs0 hs_half with ⟨k, hs_eq⟩ | ⟨n, hn_lo, hn_hi⟩
      · have ht_eq : t = 1 - 1 / (2 : ℝ) ^ k := by linarith
        have hdy := dyadic_pow_convexOn hs hmid k hy hx
        rw [hs_eq, ht_eq, show (1 / (2 : ℝ) ^ k) * x + (1 - 1 / (2 : ℝ) ^ k) * y =
          (1 - 1 / (2 : ℝ) ^ k) * y + (1 / (2 : ℝ) ^ k) * x by ring]
        linarith
      · set μ : ℝ := (2 : ℝ) ^ n * s'
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hμ_lo : 1 / 2 < μ := by
          have : (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ (n + 1)) = 1 / 2 := by rw [pow_succ]; field_simp
          nlinarith
        have hμ_hi : μ < 1 := by
          have := mul_one_div_cancel hpow_pos.ne'
          nlinarith
        set w : ℝ := (1 - 1 / (2 : ℝ) ^ n) * y + (1 / (2 : ℝ) ^ n) * x
        let a : ℝ := (2 * s') * x + (1 - 2 * s') * y
        have ha_mem : a ∈ s := hs hx hy (by linarith) (by linarith) (add_sub_cancel _ _)
        have hay : a < y := by simp only [a]; nlinarith
        let ν : ℝ := 1 - 1 / (2 * μ)
        have hμ_pos : 0 < μ := by linarith
        have hν_lo : 0 ≤ ν := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
        have hν_hi : ν ≤ 1 / 2 := by
          simp only [ν]
          have : 1 / 2 ≤ 1 / (2 * μ) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          linarith
        have hrev := hf a ha_mem y hy hay ν ⟨hν_lo, by linarith⟩
        have hmid_ay : (a + y) / 2 = s' * x + t * y := by simp only [a, s']; ring
        rw [sababhehWeight_one_of_le_half ⟨hν_lo, hν_hi⟩,
          sababhehDelta_one_of_lt_one f hν_lo (by linarith) a y, hmid_ay,
          show (1 - ν) * a + ν * y = w by
            simp only [ν, a, w, μ]
            have : (2 : ℝ) ^ n * s' ≠ 0 := (mul_pos hpow_pos hs0).ne'
            have : (2 : ℝ) ^ n ≠ 0 := hpow_pos.ne'
            field_simp; ring] at hrev
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : 2 * (1 - ν) * f (s' * x + t * y) ≤ f w + (1 - 2 * ν) * f y)
          hμ_pos.le
        have h2μν : μ * (2 * (1 - ν)) = 1 := by simp only [ν]; field_simp; ring
        have h2μ_sub : μ * (1 - 2 * ν) = 1 - μ := by simp only [ν]; field_simp; ring
        rw [show μ * (2 * (1 - ν) * f (s' * x + t * y)) =
              (μ * (2 * (1 - ν))) * f (s' * x + t * y) by ring, h2μν, one_mul,
          show μ * (f w + (1 - 2 * ν) * f y) =
              μ * f w + (μ * (1 - 2 * ν)) * f y by ring, h2μ_sub] at hmul
        have hfw : f w ≤ (1 - 1 / (2 : ℝ) ^ n) * f y + (1 / (2 : ℝ) ^ n) * f x :=
          dyadic_pow_convexOn hs hmid n hy hx
        have hfinal : μ * ((1 - 1 / (2 : ℝ) ^ n) * f y + (1 / (2 : ℝ) ^ n) * f x) +
            (1 - μ) * f y = s' * f x + t * f y := by
          simp only [μ, s']; have : (2 : ℝ) ^ n ≠ 0 := hpow_pos.ne'; field_simp; ring
        nlinarith
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    subst hu1; simp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [show u = 1 - v by linarith]
    exact hseg hx hy hxy v hv_pos (by linarith)
  · rw [show u * x + v * x = (u + v) * x by ring, huv, one_mul,
      show u * f x + v * f x = (u + v) * f x by ring, huv, one_mul]
  · rw [show v = 1 - u by linarith, show u * x + (1 - u) * y = (1 - u) * y + u * x by ring,
      show u * f x + (1 - u) * f y = (1 - u) * f y + u * f x by ring]
    exact hseg hy hx hyx u hu_pos (by linarith)

/-- Converse characterization of convexity on a convex set `s ⊆ ℝ`: if for all `a < b` in `s` and
all `ν ∈ [0, 1]`,
`(1 - ν) * f a + ν * f b ≤ f ((1 - ν) * a + ν * b) + (1 - A_1(ν)) * Δ_1 f(ν; a, b)`,
then `f` is convex on `s`. -/
theorem convexOn_of_secant_reverse {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → ∀ ν ∈ Icc (0 : ℝ) 1,
      (1 - ν) * f a + ν * f b ≤
        f ((1 - ν) * a + ν * b) + (1 - sababhehWeight 1 ν) * sababhehDelta f 1 ν a b) :
    ConvexOn ℝ s f :=
  convexOn_of_secant_reverse_Ico hs fun a ha b hb hab ν hν ↦
    hf a ha b hb hab ν (Ico_subset_Icc_self hν)

/-! ### Dyadic partition equality and uniform convergence -/

/-- Exact dyadic partition equality: for any function `f : ℝ → ℝ`, `N : ℕ`, and `i ≤ 2 ^ N`,
at the dyadic node `ν_i = i / 2 ^ N` the `N`-term Sababheh refinement equals the secant value
`(1 - ν_i) * f 0 + ν_i * f 1`. -/
theorem dyadic_partition_equality (f : ℝ → ℝ) (N : ℕ) {i : ℕ} (hi : i ≤ 2 ^ N) :
    f ((i : ℝ) / (2 : ℝ) ^ N) +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j ((i : ℝ) / (2 : ℝ) ^ N) *
            sababhehDelta f j ((i : ℝ) / (2 : ℝ) ^ N) 0 1 =
      (1 - (i : ℝ) / (2 : ℝ) ^ N) * f 0 + ((i : ℝ) / (2 : ℝ) ^ N) * f 1 := by
  set ν : ℝ := (i : ℝ) / (2 : ℝ) ^ N
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hi_le : (i : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hi
  have hν : ν ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg i) hpow_pos.le,
    (div_le_one hpow_pos).mpr hi_le⟩
  have hmul : (2 : ℝ) ^ N * ν = ((i : ℤ) : ℝ) := by
    simp only [ν, Int.cast_natCast]
    exact mul_div_cancel₀ (i : ℝ) hpow_pos.ne'
  have hfl : ⌊(2 : ℝ) ^ N * ν⌋ = (i : ℤ) := by
    rw [hmul, Int.floor_intCast]
  have heq := exact_difference_unit_interval f N hν
  rw [hfl, hmul] at heq
  simp only [Int.cast_natCast, sub_self, zero_mul, add_zero] at heq
  linarith

/-- Uniform convergence of the Sababheh dyadic refinement series to the secant gap
`(1 - ν) * f 0 + ν * f 1 - f ν` on `[0, 1]` for any function `f` continuous on `[0, 1]`. -/
theorem tendstoUniformlyOn_sum_sababhehWeight_mul_sababhehDelta {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    TendstoUniformlyOn
      (fun (N : ℕ) (ν : ℝ) ↦ ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1)
      (fun ν ↦ (1 - ν) * f 0 + ν * f 1 - f ν)
      atTop (Icc 0 1) := by
  have huc : UniformContinuousOn f (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ν hν ↦ ?_⟩
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · have hsum : ∑ j ∈ Finset.Icc 1 N, sababhehWeight j 1 * sababhehDelta f j 1 0 1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [sababhehWeight_one (Finset.mem_Icc.mp hj).1, zero_mul]
    rw [hsum]
    simpa [Real.dist_eq] using hε
  · have heq := exact_difference_unit_interval f N hν
    set x : ℝ := (2 : ℝ) ^ N * ν
    let k : ℤ := ⌊x⌋
    have hk0 : (0 : ℝ) ≤ k := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (by positivity) hν.1)
    have hk_lt : k < (2 : ℤ) ^ N := by
      rw [Int.floor_lt, Int.cast_pow, Int.cast_ofNat]
      exact mul_lt_of_lt_one_right (by positivity) hν1
    have hk1_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Int.add_one_le_iff.mpr hk_lt
    set u : ℝ := (k : ℝ) / (2 : ℝ) ^ N
    set v : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ N
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hk0 hpow_pos.le,
      (div_le_one hpow_pos).mpr (by linarith)⟩
    have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hpow_pos.le,
      (div_le_one hpow_pos).mpr hk1_le⟩
    have hmesh : 1 / (2 : ℝ) ^ N < δ := by
      have hle : ((1 : ℝ) / 2) ^ N ≤ ((1 : ℝ) / 2) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      rw [one_div, ← inv_pow, ← one_div]
      exact hle.trans_lt hN₀
    have hu_le : u ≤ ν := by
      simp only [u]
      exact (div_le_iff₀ hpow_pos).mpr (by rw [mul_comm]; exact Int.floor_le x)
    have hν_lt_v : ν < v := by
      simp only [v]
      exact (lt_div_iff₀ hpow_pos).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one x)
    have hvu : v - u = 1 / (2 : ℝ) ^ N := by
      simp only [u, v]
      ring
    have hdu : dist u ν < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hdv : dist v ν < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hfu : |f u - f ν| < ε := by simpa [Real.dist_eq] using hδ_spec u hu_mem ν hν hdu
    have hfv : |f v - f ν| < ε := by simpa [Real.dist_eq] using hδ_spec v hv_mem ν hν hdv
    set θ : ℝ := x - k
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le x)
    have hθ1 : 0 ≤ 1 - θ := by
      simp only [θ]
      linarith [Int.lt_floor_add_one x]
    have hdiff : ((1 - ν) * f 0 + ν * f 1 - f ν) -
        ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 =
        (1 - θ) * (f u - f ν) + θ * (f v - f ν) := by
      change (1 - ν) * f 0 + ν * f 1 -
          ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 =
          ((k : ℝ) + 1 - x) * f u + θ * f v at heq
      have h1θ : (k : ℝ) + 1 - x = 1 - θ := by simp only [θ]; ring
      rw [h1θ] at heq
      linarith
    rw [Real.dist_eq, hdiff]
    calc |(1 - θ) * (f u - f ν) + θ * (f v - f ν)|
        ≤ |(1 - θ) * (f u - f ν)| + |θ * (f v - f ν)| := abs_add_le _ _
      _ = (1 - θ) * |f u - f ν| + θ * |f v - f ν| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
      _ < (1 - θ) * ε + θ * ε := by
          rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
          · rw [← hθ_eq]
            simp [hfu]
          · exact add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left hfu.le hθ1)
              (mul_lt_mul_of_pos_left hfv hθ_pos)
      _ = ε := by ring

/-- Uniform convergence of the `N`-term dyadic secant refinement
`f ν + ∑_{j=1}^N A_j(ν) * Δ_j f(ν; 0, 1)` to `(1 - ν) * f 0 + ν * f 1` on `[0, 1]` for any
function `f` continuous on `[0, 1]`. -/
theorem tendstoUniformlyOn_secant_refinement {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    TendstoUniformlyOn
      (fun (N : ℕ) (ν : ℝ) ↦
        f ν + ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1)
      (fun ν ↦ (1 - ν) * f 0 + ν * f 1)
      atTop (Icc 0 1) := by
  have h := tendstoUniformlyOn_sum_sababhehWeight_mul_sababhehDelta hf
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN ν hν
  simpa only [Real.dist_eq, show (1 - ν) * f 0 + ν * f 1 - (f ν +
      ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1) =
    ((1 - ν) * f 0 + ν * f 1 - f ν) -
      ∑ j ∈ Finset.Icc 1 N, sababhehWeight j ν * sababhehDelta f j ν 0 1 by ring] using hN ν hν

end Papers.arxiv_1606_06845
