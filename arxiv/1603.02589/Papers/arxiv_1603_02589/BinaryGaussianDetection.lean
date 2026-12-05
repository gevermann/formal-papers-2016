module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khizar Qureshi, "Applications of
   Information Theory: Statistics and Statistical Mechanics", arXiv:1603.02589v1,
   https://arxiv.org/abs/1603.02589. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Binary Gaussian Signal Detection, Q-Function Tail Probability, and Chernoff Bound

Formalization of Section "Simulation: Asymptotic Hypothesis Testing" / "Example: Binary Detection"
of Khizar Qureshi, *Applications of Information Theory: Statistics and Statistical Mechanics*
(`arXiv:1603.02589v1`), built directly on `ProbabilityTheory.gaussianQ`, `TauCeti.Real.erfc`, and
`ProbabilityTheory.gaussianReal`.

## Main declarations

* `Papers.arxiv_1603_02589.gaussianQ_eq_erfc_half`: complementary error-function identity
  $Q(x) = \frac{1}{2} \mathrm{erfc}(x / \sqrt{2})$ (correcting Eq. (24)'s $\mathrm{erf}$
  typographical slip).
* `Papers.arxiv_1603_02589.gaussianQ_le_exp_neg_half_sq`: Chernoff upper bound
  $Q(x) \le \exp(-x^2 / 2)$ for all $x \ge 0$ (Eq. (26)).
* `Papers.arxiv_1603_02589.binaryGaussianBayesError`: exact equal-prior MAP/threshold error
  probability $P_e(N, m)$ for $N$-dimensional AWGN detection between $s_1 = (m, \dots, m)$ and
  $s_2 = (0, \dots, 0)$ under $n \sim \mathcal{N}(0, I_N)$.
* `Papers.arxiv_1603_02589.binaryGaussianBayesError_eq_gaussianQ`: exact Q-function error
  formula $P_e(N, m) = Q(\sqrt{N}\, m / 2)$ for all $N \ge 1$ and $m \in \mathbb{R}$ (Eq. (25)).
* `Papers.arxiv_1603_02589.binaryGaussianBayesError_le_chernoff`: Chernoff exponential bound
  $P_e(N, m) \le \exp(-m^2 N / 8)$ for all $N \ge 1$ and $m \ge 0$ (Eq. (27)).
* `Papers.arxiv_1603_02589.tendsto_binaryGaussianBayesError_exponent`: exact asymptotic
  Gaussian Chernoff information exponent $-\frac{1}{N} \log P_e(N, m) \to m^2 / 8$ as
  $N \to \infty$ for $m > 0$.
* `Papers.arxiv_1603_02589.binaryGaussianBayesError_one`,
  `Papers.arxiv_1603_02589.binaryGaussianBayesError_four`,
  `Papers.arxiv_1603_02589.binaryGaussianBayesError_four_lt_one`,
  `Papers.arxiv_1603_02589.binaryGaussianBayesError_strictAnti_m`: concrete evaluations and
  monotonicity laws for $N \in \{1, 4\}$ and $m \in \{1, 2, 3, 4, 5, 6\}$ (line 243).

## Source correspondence

- "Simulation: Asymptotic Hypothesis Testing" / "Example: Binary Detection"
  (`Information_Theory_20151115-copy.tex`, lines 225–269):
  - Eq. (23) & parameter specification (lines 233–243): `binaryGaussianBayesError`,
    `binaryGaussianBayesError_one`, `binaryGaussianBayesError_four`.
  - Eq. (24) (line 248): `gaussianQ_eq_erfc_half`.
  - Eq. (25) (line 252): `binaryGaussianBayesError_eq_gaussianQ`.
  - Eqs. (26)–(27) (lines 257–261): `gaussianQ_le_exp_neg_half_sq`,
    `binaryGaussianBayesError_le_chernoff`, `tendsto_binaryGaussianBayesError_exponent`.

## Formalization notes

- Eq. (24) (line 248) prints $Q(x) = \frac{1}{2}\mathrm{erf}(x/\sqrt{2})$ instead of
  $\frac{1}{2}\mathrm{erfc}(x/\sqrt{2})$; formalized with `TauCeti.Real.erfc` via
  `ProbabilityTheory.gaussianQ_eq_erfc_div_two`.
- Eq. (26) (line 257) prints $Q(x) \le \exp(-x^2/2)\mathrm{erf}$ with a dangling
  `\text{erf}` token and omits the domain restriction $x \ge 0$; formalized on $x \ge 0$.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_02589

/-! ### 1. Q-Function Complementary Error Function Identity and Chernoff Bound -/

section QFunctionBounds

/-- **Complementary error function identity for $Q(x)$ (Eq. 24)**:
$Q(x) = \frac{1}{2} \mathrm{erfc}(x / \sqrt{2})$ for all $x \in \mathbb{R}$. -/
theorem gaussianQ_eq_erfc_half (x : ℝ) :
    ProbabilityTheory.gaussianQ x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 :=
  ProbabilityTheory.gaussianQ_eq_erfc_div_two x

/-- **Chernoff upper bound on $Q(x)$ (Eq. 26)**: for all $x \ge 0$,
$Q(x) \le \frac{1}{2} \exp(-x^2 / 2) \le \exp(-x^2 / 2)$. -/
theorem gaussianQ_le_exp_neg_half_sq {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.gaussianQ x ≤ Real.exp (-x ^ 2 / 2) := by
  have h1 := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx
  have hexp : 0 ≤ Real.exp (-x ^ 2 / 2) := Real.exp_nonneg _
  linarith

end QFunctionBounds

/-! ### 2. N-Dimensional Binary Gaussian Detection and Exact Error Exponent -/

section BinaryGaussianModel

/-- Sufficient-statistic sum law under $H_2$ ($r = n$, $n \sim \mathcal{N}(0, I_N)$): the sum of
$N$ i.i.d. standard normal noise coordinates has law $\mathcal{N}(0, N)$. -/
theorem sum_iid_std_normal_hasLaw (N : ℕ) :
    HasLaw (fun ω : Fin N → ℝ ↦ ∑ i : Fin N, ω i)
      (ProbabilityTheory.gaussianReal 0 (N : ℝ≥0))
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1) := by
  induction N with
  | zero =>
    exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩
  | succ k ih =>
    have hind : iIndepFun (fun (i : Fin (k + 1)) (ω : Fin (k + 1) → ℝ) ↦ ω i)
        (Measure.pi fun _ : Fin (k + 1) ↦ ProbabilityTheory.gaussianReal 0 1) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hlaw : ∀ i : Fin (k + 1),
        HasLaw (fun ω : Fin (k + 1) → ℝ ↦ ω i) (ProbabilityTheory.gaussianReal 0 1)
          (Measure.pi fun _ : Fin (k + 1) ↦ ProbabilityTheory.gaussianReal 0 1) :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin (k + 1) ↦ ProbabilityTheory.gaussianReal 0 1)
        i).hasLaw
    have hcast : (fun ω : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), ω i) =
        fun ω ↦ (∑ j : Fin k, ω j.castSucc) + ω (Fin.last k) := by
      ext ω; exact Fin.sum_univ_castSucc ω
    rw [hcast]
    have hpre : HasLaw (fun ω : Fin (k + 1) → ℝ ↦ ∑ j : Fin k, ω j.castSucc)
        (ProbabilityTheory.gaussianReal 0 (k : ℝ≥0))
        (Measure.pi fun _ : Fin (k + 1) ↦ ProbabilityTheory.gaussianReal 0 1) := by
      have hproj := (hind.precomp (Fin.castSucc_injective (n := k))).hasLaw_pi
        fun j : Fin k ↦ hlaw j.castSucc
      have hcomp := ih.comp hproj
      simpa [Function.comp_def] using hcomp
    have hind_last : IndepFun (fun ω : Fin (k + 1) → ℝ ↦ ∑ j : Fin k, ω j.castSucc)
        (fun ω : Fin (k + 1) → ℝ ↦ ω (Fin.last k))
        (Measure.pi fun _ : Fin (k + 1) ↦ ProbabilityTheory.gaussianReal 0 1) := by
      have hdisj : Disjoint (Finset.univ.image (Fin.castSucc : Fin k → Fin (k + 1)))
          ({Fin.last k} : Finset (Fin (k + 1))) := by simp
      have htuple := hind.indepFun_finset _ _ hdisj (fun i ↦ measurable_pi_apply i)
      have hcomp := htuple.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply (⟨Fin.last k, Finset.mem_singleton_self _⟩ :
          ({Fin.last k} : Finset (Fin (k + 1)))))
      have hleft : (fun ω : Fin (k + 1) → ℝ ↦
            ∑ i : Finset.univ.image (Fin.castSucc : Fin k → Fin (k + 1)), ω i.1) =
          (fun ω ↦ ∑ j : Fin k, ω j.castSucc) := by
        ext ω
        rw [Finset.sum_coe_sort (Finset.univ.image Fin.castSucc) (fun i ↦ ω i),
          Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective k hab)]
      simpa only [Function.comp_def, hleft] using hcomp
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      hind_last hpre (hlaw (Fin.last k))
    refine ⟨by fun_prop, ?_⟩
    simpa [Pi.add_def, Nat.cast_add, Nat.cast_one] using hadd

/-- Equal-prior Bayes error probability $P_e(N, m)$ for $N$-dimensional binary Gaussian detection
between $s_1 = (m, \dots, m)$ and $s_2 = (0, \dots, 0)$ in unit-variance AWGN using the optimal
matched-filter threshold $\sum_{i=1}^N r_i \gtrless \frac{N m}{2}$. -/
@[expose] noncomputable def binaryGaussianBayesError (N : ℕ) (m : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal ((N : ℝ) * m) (N : ℝ≥0)).real
      (Set.Iic ((N : ℝ) * m / 2)) +
    (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)).real
      (Set.Ioi ((N : ℝ) * m / 2))

/-- Definitional expansion of `binaryGaussianBayesError`. -/
theorem binaryGaussianBayesError_def (N : ℕ) (m : ℝ) :
    binaryGaussianBayesError N m =
      (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal ((N : ℝ) * m) (N : ℝ≥0)).real
          (Set.Iic ((N : ℝ) * m / 2)) +
        (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)).real
          (Set.Ioi ((N : ℝ) * m / 2)) := rfl

private lemma gaussianReal_Ioi_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi t) =
      ProbabilityTheory.gaussianQ ((t - μ) / σ) := by
  have h1 : (ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) (Set.Ioi t) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi ((t - μ) / σ)) := by
    have hmap : ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) =
        (ProbabilityTheory.gaussianReal 0 1).map (fun x ↦ μ + σ * x) := by
      have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μ σ
      have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = NNReal.mk (σ ^ 2) (sq_nonneg σ) := mul_one _
      rw [h]; simp [hv]
    rw [hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm x σ]
    constructor <;> intro h <;> linarith
  rw [measureReal_def, h1, ← measureReal_def, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]

private lemma gaussianReal_Iic_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic t) =
      ProbabilityTheory.gaussianQ ((μ - t) / σ) := by
  have h1 : (ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) (Set.Iic t) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi ((μ - t) / σ)) := by
    have hmap : ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) =
        (ProbabilityTheory.gaussianReal 0 1).map (fun x ↦ μ - σ * x) := by
      have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μ (-σ)
      have hv : NNReal.mk ((-σ) ^ 2) (sq_nonneg (-σ)) * 1 = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
        ext; simp
      simpa [hv, sub_eq_add_neg] using h.symm
    have hnull_pt : (ProbabilityTheory.gaussianReal 0 1) {((μ - t) / σ)} = 0 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ Real.volume_singleton
    have hpre : (fun x : ℝ ↦ μ - σ * x) ⁻¹' Set.Iic t = Set.Ioi ((μ - t) / σ) ∪ {(μ - t) / σ} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ioi,
        Set.mem_singleton_iff, div_lt_iff₀ hσ, mul_comm x σ]
      constructor
      · intro h
        rcases lt_or_eq_of_le (show μ - t ≤ σ * x by linarith) with hlt | heq
        · exact Or.inl hlt
        · right; field_simp [hσ.ne']; linarith
      · rintro (hlt | rfl)
        · linarith
        · have : σ * ((μ - t) / σ) = μ - t := mul_div_cancel₀ _ hσ.ne'
          linarith
    rw [hmap, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull_pt, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [measureReal_def, h1, ← measureReal_def, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]

/-- **Exact Q-function error probability for binary Gaussian detection (Eq. 25)**: for every
dimension $N \ge 1$ and signal amplitude $m \in \mathbb{R}$,
$P_e(N, m) = Q\left(\frac{\sqrt{N}\, m}{2}\right)$. -/
theorem binaryGaussianBayesError_eq_gaussianQ {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    binaryGaussianBayesError N m = ProbabilityTheory.gaussianQ (Real.sqrt N * m / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hv : (N : ℝ≥0) = NNReal.mk (Real.sqrt N ^ 2) (sq_nonneg _) := by
    ext; simp [Real.sq_sqrt hN_pos.le]
  rw [binaryGaussianBayesError_def, hv, gaussianReal_Iic_eq_gaussianQ hσ_pos,
    gaussianReal_Ioi_eq_gaussianQ hσ_pos]
  have harg1 : ((N : ℝ) * m - (N : ℝ) * m / 2) / Real.sqrt N = Real.sqrt N * m / 2 := by
    field_simp [hσ_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]; ring
  have harg2 : ((N : ℝ) * m / 2 - 0) / Real.sqrt N = Real.sqrt N * m / 2 := by
    field_simp [hσ_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]; ring
  rw [harg1, harg2]; ring

/-- **Chernoff exponential upper bound on Gaussian detection error (Eq. 27)**: for all $N \ge 1$
and $m \ge 0$, $P_e(N, m) \le \exp(-m^2 N / 8)$. -/
theorem binaryGaussianBayesError_le_chernoff {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    binaryGaussianBayesError N m ≤ Real.exp (-(m ^ 2 * (N : ℝ) / 8)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [binaryGaussianBayesError_eq_gaussianQ hN m]
  refine (gaussianQ_le_exp_neg_half_sq (by positivity)).trans_eq ?_
  congr 1
  have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  calc -(Real.sqrt N * m / 2) ^ 2 / 2
      = -(Real.sqrt N ^ 2 * m ^ 2 / 8) := by ring
    _ = -(m ^ 2 * (N : ℝ) / 8) := by rw [hsq]; ring

/-- **Exact asymptotic Gaussian Chernoff error exponent**: for every signal amplitude $m > 0$,
$-\frac{1}{N} \log P_e(N, m) \to \frac{m^2}{8}$ as $N \to \infty$. -/
theorem tendsto_binaryGaussianBayesError_exponent {m : ℝ} (hm : 0 < m) :
    Tendsto (fun N : ℕ ↦ -((N : ℝ))⁻¹ * Real.log (binaryGaussianBayesError N m))
      atTop (𝓝 (m ^ 2 / 8)) := by
  have hev_N : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hlow_ev : ∀ᶠ N : ℕ in atTop,
      m ^ 2 / 8 + ((N : ℝ))⁻¹ * Real.log 2 ≤
        -((N : ℝ))⁻¹ * Real.log (binaryGaussianBayesError N m) := by
    filter_upwards [hev_N] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [binaryGaussianBayesError_eq_gaussianQ hN m]
    have hQ_pos : 0 < ProbabilityTheory.gaussianQ (Real.sqrt N * m / 2) :=
      ProbabilityTheory.gaussianQ_pos _
    have hQ_le : ProbabilityTheory.gaussianQ (Real.sqrt N * m / 2) ≤
        (1 / 2) * Real.exp (-(m ^ 2 * (N : ℝ) / 8)) := by
      have h1 := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
        (x := Real.sqrt N * m / 2) (by positivity)
      have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have heq : -((Real.sqrt N * m / 2) ^ 2) / 2 = -(m ^ 2 * (N : ℝ) / 8) := by
        calc -((Real.sqrt N * m / 2) ^ 2) / 2
            = -(Real.sqrt N ^ 2 * m ^ 2 / 8) := by ring
          _ = -(m ^ 2 * (N : ℝ) / 8) := by rw [hsq]; ring
      rwa [heq] at h1
    have hlog := Real.log_le_log hQ_pos hQ_le
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), one_div, Real.log_inv,
      Real.log_exp] at hlog
    have hmul : ((N : ℝ))⁻¹ * -(-Real.log 2 + -(m ^ 2 * (N : ℝ) / 8)) ≤
        -((N : ℝ))⁻¹ * Real.log (ProbabilityTheory.gaussianQ (Real.sqrt N * m / 2)) := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.mpr hN_pos.le)
    refine Eq.trans_le ?_ hmul
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp; ring
  have hupp_ev : ∀ᶠ N : ℕ in atTop,
      -((N : ℝ))⁻¹ * Real.log (binaryGaussianBayesError N m) ≤
        m ^ 2 / 8 + ((N : ℝ))⁻¹ *
          Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
            (Real.sqrt N * m / 2)) := by
    filter_upwards [hev_N] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hσ_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    set x : ℝ := Real.sqrt N * m / 2
    have hx_pos : 0 < x := by positivity
    rw [binaryGaussianBayesError_eq_gaussianQ hN m]
    have hbirn := ProbabilityTheory.div_add_one_lt_millsRatio x
    rw [ProbabilityTheory.millsRatio_def,
      lt_div_iff₀ (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero),
      ProbabilityTheory.gaussianPDFReal_def] at hbirn
    simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv] at hbirn
    have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hx2 : -x ^ 2 / 2 = -(m ^ 2 * (N : ℝ) / 8) := by
      dsimp only [x]
      calc -(Real.sqrt N * m / 2) ^ 2 / 2
          = -(Real.sqrt N ^ 2 * m ^ 2 / 8) := by ring
        _ = -(m ^ 2 * (N : ℝ) / 8) := by rw [hsq]; ring
    have hlow_Q : (x / (x ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.exp (-(m ^ 2 * (N : ℝ) / 8)) < ProbabilityTheory.gaussianQ x := by
      have harg : -x ^ 2 * 2⁻¹ = -(m ^ 2 * (N : ℝ) / 8) := by
        rw [← div_eq_mul_inv]; exact hx2
      rw [← harg, mul_assoc, ← div_eq_mul_inv]
      exact hbirn
    have hpos_lhs : 0 < (x / (x ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.exp (-(m ^ 2 * (N : ℝ) / 8)) := by positivity
    have hlog := Real.log_lt_log hpos_lhs hlow_Q
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hinv_log : -Real.log (x / (x ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) =
        Real.log (Real.sqrt (2 * Real.pi) * (x ^ 2 + 1) / x) := by
      rw [← Real.log_inv]
      congr 1
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog.le) (inv_nonneg.mpr hN_pos.le)
    rw [mul_neg, ← neg_mul] at hmul
    refine hmul.trans_eq ?_
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    rw [neg_add, hinv_log, neg_neg]
    dsimp only [x]
    field_simp; ring
  have hlim_low : Tendsto (fun N : ℕ ↦ m ^ 2 / 8 + ((N : ℝ))⁻¹ * Real.log 2)
      atTop (𝓝 (m ^ 2 / 8)) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (h1.mul_const (Real.log 2))
  have hlim_upp : Tendsto (fun N : ℕ ↦ m ^ 2 / 8 + ((N : ℝ))⁻¹ *
      Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
        (Real.sqrt N * m / 2))) atTop (𝓝 (m ^ 2 / 8)) := by
    suffices h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ *
        Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
          (Real.sqrt N * m / 2))) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.add h0
    have hlogN : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * Real.log (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1
          one_ne_zero
      refine (h1.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      ring
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    let C : ℝ := Real.sqrt (2 * Real.pi) * (m ^ 2 + 4) / (2 * m)
    have hC_pos : 0 < C := by positivity
    have hsqz : ∀ᶠ N : ℕ in atTop,
        ‖((N : ℝ))⁻¹ * Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
          (Real.sqrt N * m / 2))‖ ≤
          |Real.log C| * ((N : ℝ))⁻¹ + ((N : ℝ))⁻¹ * Real.log (N : ℝ) := by
      filter_upwards [hev_N] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have hσ_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      have h1σ : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr h1N
      have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have h_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
          (Real.sqrt N * m / 2) := by
        rw [one_le_div (by positivity)]
        have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
          Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        have hquad : Real.sqrt N * m / 2 ≤ (Real.sqrt N * m / 2) ^ 2 + 1 := by
          nlinarith [sq_nonneg (Real.sqrt N * m / 2 - 1)]
        nlinarith [show (0 : ℝ) < Real.sqrt N * m / 2 by positivity]
      have h_le_CN : Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
          (Real.sqrt N * m / 2) ≤ C * (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h_id : C * (N : ℝ) * (Real.sqrt N * m / 2) =
            Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + (N : ℝ)) * Real.sqrt N := by
          dsimp only [C]; field_simp [hm.ne']; ring
        rw [h_id]
        have h_lhs : Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) =
            Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + 1) := by
          calc Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1)
              = Real.sqrt (2 * Real.pi) * (Real.sqrt N ^ 2 * m ^ 2 / 4 + 1) := by ring
            _ = Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + 1) := by rw [hsq]
        rw [h_lhs]
        have hpi_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
        have h1_le_N : (N : ℝ) * m ^ 2 / 4 + 1 ≤ (N : ℝ) * m ^ 2 / 4 + (N : ℝ) := by linarith
        have hstep1 : Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + 1) ≤
            Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le_N hpi_nn
        have hstep2 : Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + (N : ℝ)) * 1 ≤
            Real.sqrt (2 * Real.pi) * ((N : ℝ) * m ^ 2 / 4 + (N : ℝ)) * Real.sqrt N :=
          mul_le_mul_of_nonneg_left h1σ (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
        abs_of_nonneg (Real.log_nonneg h_ge_one)]
      have hlog_le : Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
          (Real.sqrt N * m / 2)) ≤ |Real.log C| + Real.log (N : ℝ) := by
        calc Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
              (Real.sqrt N * m / 2))
            ≤ Real.log (C * (N : ℝ)) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one h_ge_one) h_le_CN
          _ = Real.log C + Real.log (N : ℝ) := Real.log_mul hC_pos.ne' hN_pos.ne'
          _ ≤ |Real.log C| + Real.log (N : ℝ) := by linarith [le_abs_self (Real.log C)]
      calc ((N : ℝ))⁻¹ * Real.log (Real.sqrt (2 * Real.pi) * ((Real.sqrt N * m / 2) ^ 2 + 1) /
            (Real.sqrt N * m / 2))
          ≤ ((N : ℝ))⁻¹ * (|Real.log C| + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hN_pos.le)
        _ = |Real.log C| * ((N : ℝ))⁻¹ + ((N : ℝ))⁻¹ * Real.log (N : ℝ) := by ring
    exact squeeze_zero_norm' hsqz (by simpa using (tendsto_const_nhds.mul hinv).add hlogN)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_upp hlow_ev hupp_ev

/-! ### 3. Concrete Evaluations for $N \in \{1, 4\}$ and $m \in \{1, 2, 3, 4, 5, 6\}$ -/

/-- Exact scalar ($N = 1$) binary Gaussian error probability $P_e(1, m) = Q(m / 2)$ and its
Chernoff upper bound $\exp(-m^2 / 8)$ (line 243). -/
theorem binaryGaussianBayesError_one {m : ℝ} (hm : 0 ≤ m) :
    binaryGaussianBayesError 1 m = ProbabilityTheory.gaussianQ (m / 2) ∧
      binaryGaussianBayesError 1 m ≤ Real.exp (-m ^ 2 / 8) := by
  have heq : binaryGaussianBayesError 1 m = ProbabilityTheory.gaussianQ (m / 2) := by
    simpa using binaryGaussianBayesError_eq_gaussianQ (le_refl 1) m
  refine ⟨heq, ?_⟩
  have hch := binaryGaussianBayesError_le_chernoff (le_refl 1) hm
  simpa [neg_div] using hch

/-- Exact $4$-dimensional ($N = 4$) binary Gaussian error probability $P_e(4, m) = Q(m)$ and its
Chernoff upper bound $\exp(-m^2 / 2)$ (line 243). -/
theorem binaryGaussianBayesError_four {m : ℝ} (hm : 0 ≤ m) :
    binaryGaussianBayesError 4 m = ProbabilityTheory.gaussianQ m ∧
      binaryGaussianBayesError 4 m ≤ Real.exp (-m ^ 2 / 2) := by
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : binaryGaussianBayesError 4 m = ProbabilityTheory.gaussianQ m := by
    rw [binaryGaussianBayesError_eq_gaussianQ (by norm_num) m, hsqrt4]
    ring_nf
  refine ⟨heq, ?_⟩
  have hch := binaryGaussianBayesError_le_chernoff (by norm_num : 1 ≤ 4) hm
  convert hch using 2; norm_num; ring

/-- Increasing the observation dimension from $N = 1$ to $N = 4$ strictly reduces the binary
Gaussian error probability for every $m > 0$ (in particular $m \in \{1, 2, 3, 4, 5, 6\}$). -/
theorem binaryGaussianBayesError_four_lt_one {m : ℝ} (hm : 0 < m) :
    binaryGaussianBayesError 4 m < binaryGaussianBayesError 1 m := by
  rw [(binaryGaussianBayesError_four hm.le).1, (binaryGaussianBayesError_one hm.le).1]
  exact ProbabilityTheory.strictAnti_gaussianQ (by linarith)

/-- Increasing the signal amplitude $m_1 < m_2$ strictly reduces the binary Gaussian error
probability for every fixed dimension $N \ge 1$. -/
theorem binaryGaussianBayesError_strictAnti_m {N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : ℝ} (hm : m₁ < m₂) :
    binaryGaussianBayesError N m₂ < binaryGaussianBayesError N m₁ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  rw [binaryGaussianBayesError_eq_gaussianQ hN m₂, binaryGaussianBayesError_eq_gaussianQ hN m₁]
  exact ProbabilityTheory.strictAnti_gaussianQ (by gcongr)

/-! ### 4. Formalization Notes Counterexamples (Eqs. 24 and 26) -/

/-- Counterexample to the literal $\frac{1}{2}\mathrm{erf}(x/\sqrt{2})$ formula in Eq. (24):
at $x = 0$, $Q(0) = \frac{1}{2} \ne 0 = \frac{1}{2}\mathrm{erf}(0 / \sqrt{2})$. -/
theorem errata_eq24_gaussianQ_ne_half_erf :
    ProbabilityTheory.gaussianQ 0 ≠ TauCeti.Real.erf (0 / Real.sqrt 2) / 2 := by
  rw [ProbabilityTheory.gaussianQ_zero, zero_div, TauCeti.Real.erf_zero, zero_div]
  norm_num

/-- Counterexample to the unguarded Chernoff bound $Q(x) \le \exp(-x^2/2)$ in Eq. (26) for
$x < 0$: at $x = -2$, $Q(-2) > 1/2 > \exp(-(-2)^2 / 2) = e^{-2}$. -/
theorem errata_eq26_not_gaussianQ_le_exp_of_neg :
    ¬ (ProbabilityTheory.gaussianQ (-2) ≤ Real.exp (-(-2 : ℝ) ^ 2 / 2)) := by
  have hQ : (1 / 2 : ℝ) < ProbabilityTheory.gaussianQ (-2) := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
  have hexp : Real.exp (-(-2 : ℝ) ^ 2 / 2) < 1 / 2 := by
    have harg : -(-2 : ℝ) ^ 2 / 2 = -(2 : ℝ) := by norm_num
    rw [harg, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  linarith

end BinaryGaussianModel

end Papers.arxiv_1603_02589
