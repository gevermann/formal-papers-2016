module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1607_03793.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bivariate Degree Generating Functions, Moments, and Excess Distributions

Formalization under standard Lean axioms of the generating-function, moment,
empirical digraph, and size-biased excess-degree foundations from Section II of
Ivan Kryven, *Emergence of the giant weak-component in directed random graphs with
arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315,
2016).

## Main declarations

- `Papers.arxiv_1607_03793.twoPointPMF`, `probMass_twoPointPMF`,
  `twoPointPMF_support_finite`, `tsum_twoPointPMF`, `moment_twoPointPMF`,
  `bivariatePGF_twoPointPMF`, `pmf_ext_probMass`: reusable two-point bivariate `PMF`
  construction, moment evaluation, and extensionality.
- `Papers.arxiv_1607_03793.digraphDegreePMF_support_finite`,
  `hasSecondMoments_digraphDegreePMF`, `moment_digraphDegreePMF`,
  `moment_digraphDegreePMF_one_zero`, `moment_digraphDegreePMF_zero_one`,
  `isEdgeBalanced_digraphDegreePMF`: empirical degree moments and edge balance for finite
  nonempty directed graphs.
- `Papers.arxiv_1607_03793.summable_bivariatePGFComplex`, `summable_bivariatePGF`,
  `bivariatePGFComplex_one_one`, `bivariatePGF_one_one`,
  `hasDerivWithinAt_bivariatePGF_fst_one`, `hasDerivWithinAt_bivariatePGF_snd_one`,
  `hasDerivWithinAt_bivariatePGF_sub_one`: polydisk convergence, normalization, and
  left-derivatives at `(1, 1)`.
- `Papers.arxiv_1607_03793.inBiasedPGF_eq_bivariatePGF_excess`,
  `inBiasedPGF_one_one`, `outBiasedPGF_eq_bivariatePGF_excess`,
  `outBiasedPGF_one_one`, `hasDerivAt_bivariatePGF_fst`,
  `hasDerivAt_bivariatePGF_snd`: size-biased excess-degree generating functions and
  interior partial differentiation identities.
- `Papers.arxiv_1607_03793.bivariatePGF_nonneg`, `bivariatePGF_le_one`,
  `bivariatePGF_mono`, `bivariatePGF_eq_one_iff`, `tendsto_bivariatePGF`,
  `continuousOn_bivariatePGF`, `excessOutDegreePMF_moment_one_zero`,
  `excessOutDegreePMF_moment_zero_one`, `excessInDegreePMF_moment_one_zero`,
  `excessInDegreePMF_moment_zero_one`: `[0, 1]` bounds, continuity, and first moments of
  excess degree distributions.

## Source correspondence

- `GWC.tex` lines 78-110 (`eq:MoM`, `eq:requirement`, `eq:transform`, `eq:Ux`, `eq:Uy`):
  bivariate degree moments, edge balance, generating functions, and edge-end sampling.
-/

public section

namespace Papers.arxiv_1607_03793

open Filter Topology
open scoped ENNReal NNReal

/-! ### Reusable Two-Point Bivariate PMF Helpers -/

/-- Two-point probability mass function on `ℕ × ℕ` supported on `{p₁, p₂}` with
weights `w₁, w₂ ≥ 0` summing to `1`. -/
noncomputable def twoPointPMF (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) : PMF (ℕ × ℕ) :=
  ⟨fun p ↦ if p = p₁ then ENNReal.ofReal w₁ else if p = p₂ then ENNReal.ofReal w₂ else 0, by
    classical
    have hfin : ∀ p ∉ ({p₁, p₂} : Finset (ℕ × ℕ)),
        (if p = p₁ then ENNReal.ofReal w₁
         else if p = p₂ then ENNReal.ofReal w₂ else 0) = 0 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [hp.1, hp.2]
    have hs : HasSum
        (fun p ↦ if p = p₁ then ENNReal.ofReal w₁ else if p = p₂ then ENNReal.ofReal w₂ else 0)
        (∑ p ∈ ({p₁, p₂} : Finset (ℕ × ℕ)),
          if p = p₁ then ENNReal.ofReal w₁ else if p = p₂ then ENNReal.ofReal w₂ else 0) :=
      hasSum_sum_of_ne_finset_zero hfin
    rw [Finset.sum_pair hne] at hs
    simpa [hne.symm, ← ENNReal.ofReal_add hw₁ hw₂, hsum] using hs⟩

/-- Point mass of `twoPointPMF` at `(n, k)`. -/
theorem probMass_twoPointPMF (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (n k : ℕ) :
    probMass (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum) n k =
      if (n, k) = p₁ then w₁ else if (n, k) = p₂ then w₂ else 0 := by
  rw [probMass_apply]
  change (if (n, k) = p₁ then ENNReal.ofReal w₁
    else if (n, k) = p₂ then ENNReal.ofReal w₂ else 0).toReal = _
  split_ifs
  · exact ENNReal.toReal_ofReal hw₁
  · exact ENNReal.toReal_ofReal hw₂
  · simp

/-- `twoPointPMF` has finite support contained in `{p₁, p₂}`. -/
theorem twoPointPMF_support_finite (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) :
    (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum).support.Finite := by
  refine ({p₁, p₂} : Set (ℕ × ℕ)).toFinite.subset fun p hp ↦ ?_
  rw [PMF.mem_support_iff] at hp
  by_contra hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  exact hp (by change (if p = p₁ then _ else if p = p₂ then _ else 0) = 0; simp [hmem.1, hmem.2])

/-- Expectation of `g : ℕ × ℕ → ℝ` against `twoPointPMF`. -/
theorem tsum_twoPointPMF (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (g : ℕ × ℕ → ℝ) :
    (∑' p : ℕ × ℕ, g p * ((twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum) p).toReal) =
      g p₁ * w₁ + g p₂ * w₂ := by
  classical
  have hval : ∀ p : ℕ × ℕ, ((twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum) p).toReal =
      if p = p₁ then w₁ else if p = p₂ then w₂ else 0 := by
    intro p
    change (if p = p₁ then ENNReal.ofReal w₁
      else if p = p₂ then ENNReal.ofReal w₂ else 0).toReal = _
    split_ifs
    · exact ENNReal.toReal_ofReal hw₁
    · exact ENNReal.toReal_ofReal hw₂
    · simp
  simp_rw [hval]
  rw [tsum_eq_sum (s := ({p₁, p₂} : Finset (ℕ × ℕ))) fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [hp.1, hp.2]]
  rw [Finset.sum_pair hne]
  simp [hne.symm]

/-- Partial `(i, j)`-th moment of `twoPointPMF`. -/
theorem moment_twoPointPMF (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (i j : ℕ) :
    moment (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum) i j =
      (p₁.1 : ℝ) ^ i * (p₁.2 : ℝ) ^ j * w₁ + (p₂.1 : ℝ) ^ i * (p₂.2 : ℝ) ^ j * w₂ := by
  rw [moment_apply]
  exact tsum_twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum
    (fun p ↦ (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j)

/-- Bivariate generating function of `twoPointPMF`. -/
theorem bivariatePGF_twoPointPMF (p₁ p₂ : ℕ × ℕ) (hne : p₁ ≠ p₂) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (z w : ℝ) :
    bivariatePGF (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum) z w =
      w₁ * z ^ p₁.1 * w ^ p₁.2 + w₂ * z ^ p₂.1 * w ^ p₂.2 := by
  rw [bivariatePGF_apply]
  have h := tsum_twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum (fun p ↦ z ^ p.1 * w ^ p.2)
  have hcongr : (∑' p : ℕ × ℕ,
      (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum p).toReal * z ^ p.1 * w ^ p.2) =
      ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) *
        (twoPointPMF p₁ p₂ hne w₁ w₂ hw₁ hw₂ hsum p).toReal :=
    tsum_congr fun _ ↦ by ring
  rw [hcongr, h]
  ring

/-- Extensionality for bivariate `PMF`s via equality of `probMass`. -/
theorem pmf_ext_probMass {u₁ u₂ : PMF (ℕ × ℕ)}
    (h : ∀ n k, probMass u₁ n k = probMass u₂ n k) : u₁ = u₂ := by
  ext ⟨n, k⟩
  have hreal := h n k
  rw [probMass_apply, probMass_apply] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (u₁.apply_ne_top _) (u₂.apply_ne_top _)).mp hreal

/-! ### Empirical Digraph Degree Distribution and PGF Normalization -/

/-- The empirical degree distribution of any finite nonempty directed graph has finite
support. -/
theorem digraphDegreePMF_support_finite {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) : (digraphDegreePMF D).support.Finite := by
  refine (Set.finite_range fun v : V ↦ (D.inDegree v, D.outDegree v)).subset fun p hp ↦ ?_
  rw [PMF.mem_support_iff] at hp
  have hne : probMass (digraphDegreePMF D) p.1 p.2 ≠ 0 := by
    rw [probMass_apply]
    exact ENNReal.toReal_ne_zero.mpr ⟨hp, (digraphDegreePMF D).apply_ne_top p⟩
  rw [probMass_digraphDegreePMF] at hne
  by_contra hrange
  refine hne ?_
  have hzero : ∀ v : V,
      (if D.inDegree v = p.1 ∧ D.outDegree v = p.2 then (1 : ℝ) else 0) = 0 := by
    intro v
    split_ifs with hv
    · exact False.elim (hrange ⟨v, Prod.ext hv.1 hv.2⟩)
    · rfl
  simp [hzero]

/-- Every finite nonempty directed graph has finite second degree moments. -/
theorem hasSecondMoments_digraphDegreePMF {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) : HasSecondMoments (digraphDegreePMF D) :=
  hasSecondMoments_of_finite_support (digraphDegreePMF_support_finite D)

/-- Exact empirical `(i, j)`-th degree moment of a finite nonempty directed graph. -/
theorem moment_digraphDegreePMF {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (i j : ℕ) :
    moment (digraphDegreePMF D) i j =
      (∑ v : V, (D.inDegree v : ℝ) ^ i * (D.outDegree v : ℝ) ^ j) / (Fintype.card V : ℝ) := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.univ.image fun v : V ↦ (D.inDegree v, D.outDegree v)
  have hprob : ∀ p : ℕ × ℕ,
      (digraphDegreePMF D p).toReal = probMass (digraphDegreePMF D) p.1 p.2 :=
    fun p ↦ (probMass_apply _ p.1 p.2).symm
  rw [moment_apply]
  simp_rw [hprob]
  rw [tsum_eq_sum (s := S) fun p hp ↦ by
    rw [probMass_digraphDegreePMF]
    have h0 : ∀ v : V, ¬ (D.inDegree v = p.1 ∧ D.outDegree v = p.2) := fun v hv ↦
      hp (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, Prod.ext hv.1 hv.2⟩)
    simp [h0]]
  simp_rw [probMass_digraphDegreePMF, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmem : (D.inDegree v, D.outDegree v) ∈ S :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  rw [Finset.sum_eq_single (D.inDegree v, D.outDegree v)]
  · simp
  · intro p _ hpne
    split_ifs with hp
    · exact False.elim (hpne (Prod.ext hp.1.symm hp.2.symm))
    · rfl
  · exact fun h ↦ False.elim (h hmem)

/-- The first in-degree moment of `digraphDegreePMF D` equals `|E| / |V|`. -/
theorem moment_digraphDegreePMF_one_zero {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) :
    moment (digraphDegreePMF D) 1 0 = (D.arcCount : ℝ) / (Fintype.card V : ℝ) := by
  rw [moment_digraphDegreePMF]
  simp only [pow_one, pow_zero, mul_one, ← Nat.cast_sum, D.sum_inDegree_eq_arcCount]

/-- The first out-degree moment of `digraphDegreePMF D` equals `|E| / |V|`. -/
theorem moment_digraphDegreePMF_zero_one {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) :
    moment (digraphDegreePMF D) 0 1 = (D.arcCount : ℝ) / (Fintype.card V : ℝ) := by
  rw [moment_digraphDegreePMF]
  simp only [pow_zero, pow_one, one_mul, ← Nat.cast_sum, D.sum_outDegree_eq_arcCount]

/-- Every finite nonempty directed graph satisfies the edge-balance condition. -/
theorem isEdgeBalanced_digraphDegreePMF {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) : IsEdgeBalanced (digraphDegreePMF D) := by
  have h2 := hasSecondMoments_digraphDegreePMF D
  rw [isEdgeBalanced_iff]
  exact ⟨h2.one_zero, h2.zero_one,
    (moment_digraphDegreePMF_one_zero D).trans (moment_digraphDegreePMF_zero_one D).symm⟩

/-- Absolute convergence of `bivariatePGFComplex u z w` on the closed unit polydisk. -/
theorem summable_bivariatePGFComplex {u : PMF (ℕ × ℕ)} {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ ((u p).toReal : ℂ) * z ^ p.1 * w ^ p.2) := by
  refine Summable.of_norm_bounded (summable_probMass u) fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_pow,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ← probMass_apply]
  have hz' : ‖z‖ ^ p.1 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have hw' : ‖w‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  have hzw : ‖z‖ ^ p.1 * ‖w‖ ^ p.2 ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) p.1) hw').trans hz'
  rw [mul_assoc]
  exact mul_le_of_le_one_right (probMass_nonneg u p.1 p.2) hzw

/-- Absolute convergence of `bivariatePGF u z w` on `[-1, 1] × [-1, 1]`. -/
theorem summable_bivariatePGF {u : PMF (ℕ × ℕ)} {z w : ℝ} (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ (u p).toReal * z ^ p.1 * w ^ p.2) := by
  refine Summable.of_norm_bounded (summable_probMass u) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow, abs_pow,
    ← probMass_apply]
  have hz' : |z| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  have hw' : |w| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg w) hw
  have hzw : |z| ^ p.1 * |w| ^ p.2 ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) p.1) hw').trans hz'
  rw [mul_assoc]
  exact mul_le_of_le_one_right (probMass_nonneg u p.1 p.2) hzw

/-- Normalization `U(1, 1) = 1` for the complex bivariate degree generating function. -/
theorem bivariatePGFComplex_one_one (u : PMF (ℕ × ℕ)) : bivariatePGFComplex u 1 1 = 1 := by
  rw [bivariatePGFComplex_apply]
  simp only [one_pow, mul_one]
  have h1 : (∑' p : ℕ × ℕ, (u p).toReal) = 1 := by
    simpa only [probMass_apply] using tsum_probMass u
  rw [← Complex.ofReal_tsum, h1, Complex.ofReal_one]

/-- Normalization `U(1, 1) = 1` for the real bivariate degree generating function. -/
theorem bivariatePGF_one_one (u : PMF (ℕ × ℕ)) : bivariatePGF u 1 1 = 1 := by
  rw [bivariatePGF_apply]
  simp only [one_pow, mul_one]
  simpa only [probMass_apply] using tsum_probMass u

private lemma hasDerivWithinAt_tsum_pow_Iic_one {c : ℕ × ℕ → ℝ} (hc_nn : ∀ p, 0 ≤ c p)
    (hc_sum : Summable c) (deg : ℕ × ℕ → ℕ)
    (hmom : Summable fun p : ℕ × ℕ ↦ (deg p : ℝ) * c p) :
    HasDerivWithinAt (fun z : ℝ ↦ ∑' p : ℕ × ℕ, c p * z ^ deg p)
      (∑' p : ℕ × ℕ, (deg p : ℝ) * c p) (Set.Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIio : Set.Iic (1 : ℝ) \ {1} = Set.Iio 1 := by
    ext x; simp [Set.mem_Iio, lt_iff_le_and_ne]
  rw [hIio]
  let g : ℝ → ℕ × ℕ → ℝ := fun z p ↦ c p * ∑ j ∈ Finset.range (deg p), z ^ j
  have hlim : Tendsto (fun z ↦ ∑' p : ℕ × ℕ, g z p) (𝓝[Set.Ico 0 1] 1)
      (𝓝 (∑' p : ℕ × ℕ, (deg p : ℝ) * c p)) := by
    have hcongr : (∑' p : ℕ × ℕ, (deg p : ℝ) * c p) =
        ∑' p : ℕ × ℕ, c p * ∑ _j ∈ Finset.range (deg p), (1 : ℝ) ^ _j := by
      refine tsum_congr fun p ↦ ?_
      simp [mul_comm]
    rw [hcongr]
    refine tendsto_tsum_of_dominated_convergence hmom (fun p ↦ ?_) ?_
    · refine Continuous.tendsto' (by fun_prop) 1 _ (by simp [g]) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz p
      have hz0 : 0 ≤ z := hz.1
      have hz1 : z ≤ 1 := hz.2.le
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (deg p), z ^ j :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg hz0 j
      have hsum_le : (∑ j ∈ Finset.range (deg p), z ^ j) ≤ deg p := by
        calc (∑ j ∈ Finset.range (deg p), z ^ j)
            ≤ ∑ _j ∈ Finset.range (deg p), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hz0 hz1
          _ = deg p := by simp
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nn p) hsum_nn), mul_comm]
      exact mul_le_mul_of_nonneg_right hsum_le (hc_nn p)
  have hnhds : 𝓝[Set.Ico (0 : ℝ) 1] 1 = 𝓝[<] 1 := by
    refine le_antisymm (nhdsWithin_mono _ fun x hx ↦ hx.2) ?_
    rw [nhdsWithin_le_iff, mem_nhdsLT_iff_exists_Ioo_subset]
    exact ⟨0, zero_lt_one, fun x hx ↦ ⟨hx.1.le, hx.2⟩⟩
  rw [hnhds] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hz0 : 0 ≤ z := hz.1.le
  have hz1 : z < 1 := hz.2
  have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hsum_z : Summable (fun p : ℕ × ℕ ↦ c p * z ^ deg p) :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hc_nn p) (pow_nonneg hz0 _))
      (fun p ↦ mul_le_of_le_one_right (hc_nn p) (pow_le_one₀ hz0 hz1.le)) hc_sum
  simp only [slope_def_field, one_pow, mul_one]
  have hdiff : ((∑' p, c p * z ^ deg p) - ∑' p, c p) / (z - 1) =
      (1 - z)⁻¹ * ((∑' p, c p) - ∑' p, c p * z ^ deg p) := by
    have : z - 1 = -(1 - z) := by ring
    rw [this, div_neg, ← neg_div, neg_sub, div_eq_inv_mul]
  rw [hdiff, ← hc_sum.tsum_sub hsum_z, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hgeom : (∑ j ∈ Finset.range (deg p), z ^ j) * (1 - z) = 1 - z ^ deg p := by
    induction deg p with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  calc c p * ∑ j ∈ Finset.range (deg p), z ^ j
      = (1 - z)⁻¹ * (c p * ((∑ j ∈ Finset.range (deg p), z ^ j) * (1 - z))) := by
        field_simp [hsub]
    _ = (1 - z)⁻¹ * (c p - c p * z ^ deg p) := by rw [hgeom]; ring

/-- Left-partial derivative of `U(z, 1)` at `z = 1` equals the first in-degree moment
`μ_{1,0}`. -/
theorem hasDerivWithinAt_bivariatePGF_fst_one {u : PMF (ℕ × ℕ)} (h : HasMoment u 1 0) :
    HasDerivWithinAt (fun z ↦ bivariatePGF u z 1) (moment u 1 0) (Set.Iic 1) 1 := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ (u p).toReal) := by
    simpa only [probMass_apply] using summable_probMass u
  have hmom : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (u p).toReal) := by
    simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h
  have key := hasDerivWithinAt_tsum_pow_Iic_one (c := fun p ↦ (u p).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) hsum Prod.fst hmom
  rw [moment_apply]
  refine (key.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
  · exact Eventually.of_forall fun z ↦ by simp [bivariatePGF_apply]
  · simp [bivariatePGF_apply]
  · refine tsum_congr fun p ↦ by ring

/-- Left-partial derivative of `U(1, w)` at `w = 1` equals the first out-degree moment
`μ_{0,1}`. -/
theorem hasDerivWithinAt_bivariatePGF_snd_one {u : PMF (ℕ × ℕ)} (h : HasMoment u 0 1) :
    HasDerivWithinAt (fun w ↦ bivariatePGF u 1 w) (moment u 0 1) (Set.Iic 1) 1 := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ (u p).toReal) := by
    simpa only [probMass_apply] using summable_probMass u
  have hmom : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (u p).toReal) := by
    simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h
  have key := hasDerivWithinAt_tsum_pow_Iic_one (c := fun p ↦ (u p).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) hsum Prod.snd hmom
  rw [moment_apply]
  refine (key.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
  · exact Eventually.of_forall fun w ↦ by simp [bivariatePGF_apply]
  · simp [bivariatePGF_apply]
  · refine tsum_congr fun p ↦ by ring

/-- Under edge balance, `(∂_z - ∂_w) U(z, w)|_{(1, 1)} = 0` along `(0, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_sub_one {u : PMF (ℕ × ℕ)} (hbal : IsEdgeBalanced u) :
    HasDerivWithinAt (fun t ↦ bivariatePGF u t 1 - bivariatePGF u 1 t) 0 (Set.Iic 1) 1 := by
  rw [isEdgeBalanced_iff] at hbal
  have hsub := (hasDerivWithinAt_bivariatePGF_fst_one hbal.1).sub
    (hasDerivWithinAt_bivariatePGF_snd_one hbal.2.1)
  rw [hbal.2.2, sub_self] at hsub
  exact hsub

/-! ### Biased and Excess Degree Generating Functions -/

/-- `U_in(z, w)` equals the bivariate PGF of the excess in-degree distribution. -/
theorem inBiasedPGF_eq_bivariatePGF_excess {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) (z w : ℝ) :
    inBiasedPGF u z w = bivariatePGF (excessInDegreePMF u h₁ hpos) z w := by
  rw [inBiasedPGF_apply, bivariatePGF_apply, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [← probMass_apply, probMass_excessInDegreePMF]
  ring

/-- Normalization `U_in(1, 1) = 1` when `0 < μ_{1,0} < ∞`. -/
theorem inBiasedPGF_one_one {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) :
    inBiasedPGF u 1 1 = 1 := by
  rw [inBiasedPGF_eq_bivariatePGF_excess h₁ hpos, bivariatePGF_one_one]

/-- `U_out(z, w)` equals the bivariate PGF of the excess out-degree distribution. -/
theorem outBiasedPGF_eq_bivariatePGF_excess {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) (z w : ℝ) :
    outBiasedPGF u z w = bivariatePGF (excessOutDegreePMF u h₁ hpos) z w := by
  rw [outBiasedPGF_apply, bivariatePGF_apply, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [← probMass_apply, probMass_excessOutDegreePMF]
  ring

/-- Normalization `U_out(1, 1) = 1` when `0 < μ_{0,1} < ∞`. -/
theorem outBiasedPGF_one_one {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) :
    outBiasedPGF u 1 1 = 1 := by
  rw [outBiasedPGF_eq_bivariatePGF_excess h₁ hpos, bivariatePGF_one_one]

/-- Partial differentiation identity `∂_z U(z, w) = μ_{1,0} U_in(z, w)` for `z ∈ (-1, 1)`
and `|w| ≤ 1`. -/
theorem hasDerivAt_bivariatePGF_fst {u : PMF (ℕ × ℕ)} (h₁ : HasMoment u 1 0)
    (hpos : 0 < moment u 1 0) {z w : ℝ} (hz : z ∈ Set.Ioo (-1) 1) (hw : |w| ≤ 1) :
    HasDerivAt (fun x ↦ bivariatePGF u x w) (moment u 1 0 * inBiasedPGF u z w) z := by
  have hbound : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (u p).toReal) := by
    simpa only [hasMoment_iff, pow_one, pow_zero, mul_one] using h₁
  have hg0 : Summable (fun p : ℕ × ℕ ↦ (u p).toReal * (0 : ℝ) ^ p.1 * w ^ p.2) :=
    summable_bivariatePGF (by norm_num) hw
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (u p).toReal)
    (g := fun p x ↦ (u p).toReal * x ^ p.1 * w ^ p.2)
    (g' := fun p x ↦ (u p).toReal * ((p.1 : ℝ) * x ^ (p.1 - 1)) * w ^ p.2)
    (t := Set.Ioo (-1 : ℝ) 1) (y₀ := 0) (y := z) hbound isOpen_Ioo isPreconnected_Ioo
    (fun p y _ ↦ by
      simpa [mul_assoc] using
        (((hasDerivAt_pow p.1 y).const_mul (u p).toReal).mul_const (w ^ p.2)))
    (fun p y hy ↦ by
      have hy1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hprod : |y| ^ (p.1 - 1) * |w| ^ p.2 ≤ 1 :=
        (mul_le_of_le_one_right (pow_nonneg (abs_nonneg y) (p.1 - 1))
          (pow_le_one₀ (abs_nonneg w) hw)).trans (pow_le_one₀ (abs_nonneg y) hy1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (Nat.cast_nonneg p.1), abs_pow, abs_pow]
      calc (u p).toReal * ((p.1 : ℝ) * |y| ^ (p.1 - 1)) * |w| ^ p.2
          = (p.1 : ℝ) * (u p).toReal * (|y| ^ (p.1 - 1) * |w| ^ p.2) := by ring
        _ ≤ (p.1 : ℝ) * (u p).toReal :=
          mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg p.1) ENNReal.toReal_nonneg) hprod)
    (by norm_num) hg0 hz
  refine (hderiv.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ bivariatePGF_apply u x w)).congr_deriv ?_
  rw [inBiasedPGF_apply, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq fun q hq ↦ by
    rcases q with ⟨_ | m, k⟩
    · simp at hq
    · exact ⟨(m, k), rfl⟩]
  refine tsum_congr fun p ↦ ?_
  rw [probMass_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- Partial differentiation identity `∂_w U(z, w) = μ_{0,1} U_out(z, w)` for `|z| ≤ 1`
and `w ∈ (-1, 1)`. -/
theorem hasDerivAt_bivariatePGF_snd {u : PMF (ℕ × ℕ)} (h₁ : HasMoment u 0 1)
    (hpos : 0 < moment u 0 1) {z w : ℝ} (hz : |z| ≤ 1) (hw : w ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun y ↦ bivariatePGF u z y) (moment u 0 1 * outBiasedPGF u z w) w := by
  have hbound : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (u p).toReal) := by
    simpa only [hasMoment_iff, pow_zero, pow_one, one_mul] using h₁
  have hg0 : Summable (fun p : ℕ × ℕ ↦ (u p).toReal * z ^ p.1 * (0 : ℝ) ^ p.2) :=
    summable_bivariatePGF hz (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := fun p : ℕ × ℕ ↦ (p.2 : ℝ) * (u p).toReal)
    (g := fun p y ↦ (u p).toReal * z ^ p.1 * y ^ p.2)
    (g' := fun p y ↦ (u p).toReal * z ^ p.1 * ((p.2 : ℝ) * y ^ (p.2 - 1)))
    (t := Set.Ioo (-1 : ℝ) 1) (y₀ := 0) (y := w) hbound isOpen_Ioo isPreconnected_Ioo
    (fun p y _ ↦ by
      simpa [mul_assoc] using ((hasDerivAt_pow p.2 y).const_mul ((u p).toReal * z ^ p.1)))
    (fun p y hy ↦ by
      have hy1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hprod : |z| ^ p.1 * |y| ^ (p.2 - 1) ≤ 1 :=
        (mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) p.1)
          (pow_le_one₀ (abs_nonneg y) hy1)).trans (pow_le_one₀ (abs_nonneg z) hz)
      have hp2 : |(p.2 : ℝ)| = p.2 := abs_of_nonneg (Nat.cast_nonneg p.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_pow, hp2, abs_pow]
      calc (u p).toReal * |z| ^ p.1 * ((p.2 : ℝ) * |y| ^ (p.2 - 1))
          = (p.2 : ℝ) * (u p).toReal * (|z| ^ p.1 * |y| ^ (p.2 - 1)) := by ring
        _ ≤ (p.2 : ℝ) * (u p).toReal :=
          mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg p.2) ENNReal.toReal_nonneg) hprod)
    (by norm_num) hg0 hw
  refine (hderiv.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ bivariatePGF_apply u z y)).congr_deriv ?_
  rw [outBiasedPGF_apply, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq fun q hq ↦ by
    rcases q with ⟨n, _ | m⟩
    · simp at hq
    · exact ⟨(n, m), rfl⟩]
  refine tsum_congr fun p ↦ ?_
  rw [probMass_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-! ### `[0, 1]` Bounds, Continuity, and Excess-Degree Moments -/

/-- Nonnegativity of `bivariatePGF u x y` for `x ≥ 0` and `y ≥ 0`. -/
theorem bivariatePGF_nonneg (u : PMF (ℕ × ℕ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bivariatePGF u x y := by
  rw [bivariatePGF_apply]
  exact tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx p.1)) (pow_nonneg hy p.2)

/-- Upper bound `U(x, y) ≤ 1` for `x, y ∈ [0, 1]`. -/
theorem bivariatePGF_le_one (u : PMF (ℕ × ℕ)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bivariatePGF u x y ≤ 1 := by
  rw [bivariatePGF_apply]
  have hsum : Summable (fun p : ℕ × ℕ ↦ (u p).toReal) := by
    simpa only [probMass_apply] using summable_probMass u
  have h1 : (∑' p : ℕ × ℕ, (u p).toReal) = 1 := by
    simpa only [probMass_apply] using tsum_probMass u
  rw [← h1]
  refine Summable.tsum_le_tsum (fun p ↦ ?_)
    (summable_bivariatePGF (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)) hsum
  have hpow : x ^ p.1 * y ^ p.2 ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg hx.1 p.1) (pow_le_one₀ hy.1 hy.2)).trans
      (pow_le_one₀ hx.1 hx.2)
  rw [mul_assoc]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg hpow

/-- Monotonicity of `bivariatePGF u` in both arguments on `[0, 1] × [0, 1]`. -/
theorem bivariatePGF_mono (u : PMF (ℕ × ℕ)) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    bivariatePGF u x₁ y₁ ≤ bivariatePGF u x₂ y₂ := by
  rw [bivariatePGF_apply, bivariatePGF_apply]
  refine Summable.tsum_le_tsum (fun p ↦ ?_)
    (summable_bivariatePGF (abs_le.mpr ⟨by linarith, hx.trans hx₂⟩)
      (abs_le.mpr ⟨by linarith, hy.trans hy₂⟩))
    (summable_bivariatePGF (abs_le.mpr ⟨by linarith, hx₂⟩) (abs_le.mpr ⟨by linarith, hy₂⟩))
  have hpow : x₁ ^ p.1 * y₁ ^ p.2 ≤ x₂ ^ p.1 * y₂ ^ p.2 :=
    mul_le_mul (pow_le_pow_left₀ hx₁ hx p.1) (pow_le_pow_left₀ hy₁ hy p.2)
      (pow_nonneg hy₁ p.2) (pow_nonneg (hx₁.trans hx) p.1)
  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg

/-- Characterization `U(x, y) = 1 ↔ x = 1 ∧ y = 1` on `[0, 1] × [0, 1]` when both first
moments are strictly positive. -/
theorem bivariatePGF_eq_one_iff {u : PMF (ℕ × ℕ)} (hpos₁₀ : 0 < moment u 1 0)
    (hpos₀₁ : 0 < moment u 0 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bivariatePGF u x y = 1 ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun hU ↦ ?_, fun ⟨hx1, hy1⟩ ↦ by rw [hx1, hy1, bivariatePGF_one_one]⟩
  have hsum1 : Summable (fun p : ℕ × ℕ ↦ (u p).toReal) := by
    simpa only [probMass_apply] using summable_probMass u
  have hsum2 : Summable (fun p : ℕ × ℕ ↦ (u p).toReal * x ^ p.1 * y ^ p.2) :=
    summable_bivariatePGF (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  have hts : (∑' p : ℕ × ℕ, (u p).toReal) = 1 := by
    simpa only [probMass_apply] using tsum_probMass u
  have hdiff_zero : (∑' p : ℕ × ℕ, ((u p).toReal - (u p).toReal * x ^ p.1 * y ^ p.2)) = 0 := by
    rw [hsum1.tsum_sub hsum2, hts, ← bivariatePGF_apply, hU, sub_self]
  have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ (u p).toReal - (u p).toReal * x ^ p.1 * y ^ p.2 := fun p ↦ by
    have hpow : x ^ p.1 * y ^ p.2 ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg hx.1 p.1) (pow_le_one₀ hy.1 hy.2)).trans
        (pow_le_one₀ hx.1 hx.2)
    rw [mul_assoc]; exact sub_nonneg.mpr (mul_le_of_le_one_right ENNReal.toReal_nonneg hpow)
  have hzero : ∀ p : ℕ × ℕ, x ^ p.1 * y ^ p.2 < 1 → (u p).toReal = 0 := fun p hlt ↦ by
    have hterm := le_antisymm
      (((hsum1.sub hsum2).le_tsum p fun q _ ↦ hterm_nn q).trans hdiff_zero.le) (hterm_nn p)
    by_contra hne
    have hup_pos : 0 < (u p).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    nlinarith
  have hx_eq : x = 1 := by
    by_contra hxne
    have hxlt : x < 1 := lt_of_le_of_ne hx.2 hxne
    have ht : ∀ p : ℕ × ℕ, (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (u p).toReal = 0 := fun p ↦ by
      rcases eq_or_ne p.1 0 with hp1 | hp1
      · simp [hp1]
      · have hlt := (mul_le_of_le_one_right (pow_nonneg hx.1 p.1)
          (pow_le_one₀ (n := p.2) hy.1 hy.2)).trans_lt (pow_lt_one₀ hx.1 hxlt hp1)
        simp [hzero p hlt]
    have hm0 : moment u 1 0 = 0 := by rw [moment_apply, tsum_congr ht, tsum_zero]
    linarith
  have hy_eq : y = 1 := by
    by_contra hyne
    have hylt : y < 1 := lt_of_le_of_ne hy.2 hyne
    have ht : ∀ p : ℕ × ℕ, (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (u p).toReal = 0 := fun p ↦ by
      rcases eq_or_ne p.2 0 with hp2 | hp2
      · simp [hp2]
      · have hlt := (mul_le_of_le_one_left (pow_nonneg hy.1 p.2)
          (pow_le_one₀ (n := p.1) hx.1 hx.2)).trans_lt (pow_lt_one₀ hy.1 hylt hp2)
        simp [hzero p hlt]
    have hm0 : moment u 0 1 = 0 := by rw [moment_apply, tsum_congr ht, tsum_zero]
    linarith
  exact ⟨hx_eq, hy_eq⟩

/-- Dominated-convergence continuity of `bivariatePGF u` along filters in `[-1, 1] × [-1, 1]`. -/
theorem tendsto_bivariatePGF {α : Type*} {l : Filter α} (u : PMF (ℕ × ℕ)) {f g : α → ℝ}
    {x y : ℝ} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (hfb : ∀ᶠ a in l, |f a| ≤ 1) (hgb : ∀ᶠ a in l, |g a| ≤ 1) :
    Tendsto (fun a ↦ bivariatePGF u (f a) (g a)) l (𝓝 (bivariatePGF u x y)) := by
  simp_rw [bivariatePGF_apply]
  have hsum : Summable (fun p : ℕ × ℕ ↦ (u p).toReal) := by
    simpa only [probMass_apply] using summable_probMass u
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun p ↦ ((hf.pow p.1).const_mul (u p).toReal).mul (hg.pow p.2)) ?_
  filter_upwards [hfb, hgb] with a hfa hga p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow, abs_pow]
  have hprod : |f a| ^ p.1 * |g a| ^ p.2 ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (abs_nonneg (f a)) p.1)
      (pow_le_one₀ (abs_nonneg (g a)) hga)).trans (pow_le_one₀ (abs_nonneg (f a)) hfa)
  rw [mul_assoc]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg hprod

/-- Continuity of `z ↦ bivariatePGF u (f z) (g z)` on `s` when `f, g` map `s` into `[0, 1]`. -/
theorem continuousOn_bivariatePGF (u : PMF (ℕ × ℕ)) {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hfx : ∀ z ∈ s, f z ∈ Set.Icc (0 : ℝ) 1) (hgy : ∀ z ∈ s, g z ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun z ↦ bivariatePGF u (f z) (g z)) s := fun z hz ↦
  tendsto_bivariatePGF u (hf z hz) (hg z hz)
    (Eventually.mono self_mem_nhdsWithin fun t ht ↦
      abs_le.mpr ⟨by linarith [(hfx t ht).1], (hfx t ht).2⟩)
    (Eventually.mono self_mem_nhdsWithin fun t ht ↦
      abs_le.mpr ⟨by linarith [(hgy t ht).1], (hgy t ht).2⟩)

private lemma excessOut_shift_hasSum {u : PMF (ℕ × ℕ)} (h₀₁ : HasMoment u 0 1)
    (hpos : 0 < moment u 0 1) (f : ℕ × ℕ → ℝ) {S : ℝ}
    (hs : HasSum (fun q : ℕ × ℕ ↦ f (q.1, q.2 - 1) * (q.2 : ℝ) * (u q).toReal) S) :
    HasSum (fun p : ℕ × ℕ ↦ f p * (excessOutDegreePMF u h₀₁ hpos p).toReal)
      (S / moment u 0 1) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2
  have hshift := (hinj.hasSum_iff (f := fun q : ℕ × ℕ ↦
      f (q.1, q.2 - 1) * (q.2 : ℝ) * (u q).toReal) fun q hq ↦ by
    rcases q with ⟨n, _ | m⟩ <;> [simp; exact False.elim (hq ⟨(n, m), rfl⟩)]).mpr hs
  rw [div_eq_inv_mul]
  refine (hshift.mul_left (moment u 0 1)⁻¹).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← probMass_apply, probMass_excessOutDegreePMF, probMass_apply, Nat.add_sub_cancel]
  push_cast; ring

private lemma excessIn_shift_hasSum {u : PMF (ℕ × ℕ)} (h₁₀ : HasMoment u 1 0)
    (hpos : 0 < moment u 1 0) (f : ℕ × ℕ → ℝ) {S : ℝ}
    (hs : HasSum (fun q : ℕ × ℕ ↦ f (q.1 - 1, q.2) * (q.1 : ℝ) * (u q).toReal) S) :
    HasSum (fun p : ℕ × ℕ ↦ f p * (excessInDegreePMF u h₁₀ hpos p).toReal)
      (S / moment u 1 0) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2
  have hshift := (hinj.hasSum_iff (f := fun q : ℕ × ℕ ↦
      f (q.1 - 1, q.2) * (q.1 : ℝ) * (u q).toReal) fun q hq ↦ by
    rcases q with ⟨_ | m, k⟩ <;> [simp; exact False.elim (hq ⟨(m, k), rfl⟩)]).mpr hs
  rw [div_eq_inv_mul]
  refine (hshift.mul_left (moment u 1 0)⁻¹).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← probMass_apply, probMass_excessInDegreePMF, probMass_apply, Nat.add_sub_cancel]
  push_cast; ring

/-- First `(1, 0)`-moment of `excessOutDegreePMF` equals `μ_{1,1} / μ_{0,1}`. -/
theorem excessOutDegreePMF_moment_one_zero {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (h₀₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) :
    HasMoment (excessOutDegreePMF u h₀₁ hpos) 1 0 ∧
      moment (excessOutDegreePMF u h₀₁ hpos) 1 0 = moment u 1 1 / moment u 0 1 := by
  have h11 : HasSum (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ) * (u q).toReal) (moment u 1 1) := by
    simpa only [moment_apply, pow_one] using (hasMoment_iff.mp h2.one_one).hasSum
  have hres : HasSum (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (excessOutDegreePMF u h₀₁ hpos p).toReal)
      (moment u 1 1 / moment u 0 1) :=
    (excessOut_shift_hasSum h₀₁ hpos (fun p ↦ (p.1 : ℝ)) h11).congr_fun fun p ↦ by
      simp [pow_one, pow_zero]
  exact ⟨hasMoment_iff.mpr hres.summable, by rw [moment_apply]; exact hres.tsum_eq⟩

/-- First `(0, 1)`-moment of `excessOutDegreePMF` equals `(μ_{0,2} - μ_{0,1}) / μ_{0,1}`. -/
theorem excessOutDegreePMF_moment_zero_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (h₀₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) :
    HasMoment (excessOutDegreePMF u h₀₁ hpos) 0 1 ∧
      moment (excessOutDegreePMF u h₀₁ hpos) 0 1 =
        (moment u 0 2 - moment u 0 1) / moment u 0 1 := by
  have h02 : HasSum (fun q : ℕ × ℕ ↦ (q.2 : ℝ) ^ 2 * (u q).toReal) (moment u 0 2) := by
    simpa only [moment_apply, pow_zero, one_mul] using (hasMoment_iff.mp h2.zero_two).hasSum
  have h01' : HasSum (fun q : ℕ × ℕ ↦ (q.2 : ℝ) * (u q).toReal) (moment u 0 1) := by
    simpa only [moment_apply, pow_zero, pow_one, one_mul] using (hasMoment_iff.mp h₀₁).hasSum
  have hs : HasSum (fun q : ℕ × ℕ ↦ ((q.2 - 1 : ℕ) : ℝ) * (q.2 : ℝ) * (u q).toReal)
      (moment u 0 2 - moment u 0 1) :=
    (h02.sub h01').congr_fun fun q ↦ by
      rcases q with ⟨n, _ | m⟩ <;> [simp; (dsimp only; push_cast; ring)]
  have hres : HasSum (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (excessOutDegreePMF u h₀₁ hpos p).toReal)
      ((moment u 0 2 - moment u 0 1) / moment u 0 1) :=
    (excessOut_shift_hasSum h₀₁ hpos (fun p ↦ (p.2 : ℝ)) hs).congr_fun fun p ↦ by
      simp [pow_zero, pow_one]
  exact ⟨hasMoment_iff.mpr hres.summable, by rw [moment_apply]; exact hres.tsum_eq⟩

/-- First `(1, 0)`-moment of `excessInDegreePMF` equals `(μ_{2,0} - μ_{1,0}) / μ_{1,0}`. -/
theorem excessInDegreePMF_moment_one_zero {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (h₁₀ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) :
    HasMoment (excessInDegreePMF u h₁₀ hpos) 1 0 ∧
      moment (excessInDegreePMF u h₁₀ hpos) 1 0 =
        (moment u 2 0 - moment u 1 0) / moment u 1 0 := by
  have h20 : HasSum (fun q : ℕ × ℕ ↦ (q.1 : ℝ) ^ 2 * (u q).toReal) (moment u 2 0) := by
    simpa only [moment_apply, pow_zero, mul_one] using (hasMoment_iff.mp h2.two_zero).hasSum
  have h10' : HasSum (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (u q).toReal) (moment u 1 0) := by
    simpa only [moment_apply, pow_one, pow_zero, mul_one] using (hasMoment_iff.mp h₁₀).hasSum
  have hs : HasSum (fun q : ℕ × ℕ ↦ ((q.1 - 1 : ℕ) : ℝ) * (q.1 : ℝ) * (u q).toReal)
      (moment u 2 0 - moment u 1 0) :=
    (h20.sub h10').congr_fun fun q ↦ by
      rcases q with ⟨_ | m, k⟩ <;> [simp; (dsimp only; push_cast; ring)]
  have hres : HasSum (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (excessInDegreePMF u h₁₀ hpos p).toReal)
      ((moment u 2 0 - moment u 1 0) / moment u 1 0) :=
    (excessIn_shift_hasSum h₁₀ hpos (fun p ↦ (p.1 : ℝ)) hs).congr_fun fun p ↦ by
      simp [pow_one, pow_zero]
  exact ⟨hasMoment_iff.mpr hres.summable, by rw [moment_apply]; exact hres.tsum_eq⟩

/-- First `(0, 1)`-moment of `excessInDegreePMF` equals `μ_{1,1} / μ_{1,0}`. -/
theorem excessInDegreePMF_moment_zero_one {u : PMF (ℕ × ℕ)} (h2 : HasSecondMoments u)
    (h₁₀ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) :
    HasMoment (excessInDegreePMF u h₁₀ hpos) 0 1 ∧
      moment (excessInDegreePMF u h₁₀ hpos) 0 1 = moment u 1 1 / moment u 1 0 := by
  have h11 : HasSum (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ) * (u q).toReal) (moment u 1 1) := by
    simpa only [moment_apply, pow_one] using (hasMoment_iff.mp h2.one_one).hasSum
  have hs : HasSum (fun q : ℕ × ℕ ↦ (q.2 : ℝ) * (q.1 : ℝ) * (u q).toReal) (moment u 1 1) :=
    h11.congr_fun fun q ↦ by ring
  have hres : HasSum (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ 0 * (p.2 : ℝ) ^ 1 * (excessInDegreePMF u h₁₀ hpos p).toReal)
      (moment u 1 1 / moment u 1 0) :=
    (excessIn_shift_hasSum h₁₀ hpos (fun p ↦ (p.2 : ℝ)) hs).congr_fun fun p ↦ by
      simp [pow_zero, pow_one]
  exact ⟨hasMoment_iff.mpr hres.summable, by rw [moment_apply]; exact hres.tsum_eq⟩

end Papers.arxiv_1607_03793
