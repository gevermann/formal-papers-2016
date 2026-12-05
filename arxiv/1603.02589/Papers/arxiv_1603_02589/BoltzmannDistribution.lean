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

public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Statistical Mechanics and the Maximum-Entropy Boltzmann Distribution

Formalization of the "Physical Chemistry" / "The Boltzmann Distribution" / "Key Result" section of
Khizar Qureshi, *Applications of Information Theory: Statistics and Statistical Mechanics*
(`arXiv:1603.02589v1`), connecting microstate multiplicities $W = N! / \prod_j N_j!$, Stirling's
approximation, Shannon entropy $H(P)$, and the Gibbs maximum-entropy Boltzmann distribution
$P_j^* = \exp(-\beta \epsilon_j) / \sum_k \exp(-\beta \epsilon_k)$.

## Main declarations

* `Papers.arxiv_1603_02589.hartleyEntropy`: Boltzmann/Hartley entropy $U(W) = \log W$.
* `Papers.arxiv_1603_02589.microstateMultiplicity`: multinomial microstate count
  $W(c) = N! / \prod_j c_j!$.
* `Papers.arxiv_1603_02589.stirling_log_multiplicity_identity` and
  `Papers.arxiv_1603_02589.tendsto_inv_mul_log_microstateMultiplicity`: exact Stirling algebraic
  identity $N \log N - \sum_j N_j \log N_j = N H(P)$ and rigorous asymptotic limit
  $\frac{1}{N} \log W(c^{(N)}) \to H(P)$ via `Stirling.tendsto_stirlingSeq_sqrt_pi`.
* `Papers.arxiv_1603_02589.boltzmannPartition`, `Papers.arxiv_1603_02589.boltzmannProb`,
  `Papers.arxiv_1603_02589.inverseTemp`, `Papers.arxiv_1603_02589.boltzmannProbTemp`:
  canonical partition function $Z(\beta) = \sum_j e^{-\beta \epsilon_j}$ and Boltzmann probability
  distribution at inverse temperature $\beta = (k_B T)^{-1}$.
* `Papers.arxiv_1603_02589.boltzmann_lagrange_stationarity`: Lagrange-multiplier stationarity
  identity $\log N_j^* = \log N - \log Z(\beta) - \beta \epsilon_j$ and
  $N_j^* = N e^{-\alpha_{\mathrm{Lag}}} e^{-\beta \epsilon_j}$.
* `Papers.arxiv_1603_02589.boltzmann_gibbs_variational_le`,
  `Papers.arxiv_1603_02589.boltzmann_gibbs_variational_eq_iff`,
  `Papers.arxiv_1603_02589.boltzmann_maximizes_entropy_of_meanEnergy`,
  `Papers.arxiv_1603_02589.boltzmann_maximizes_entropy_eq_iff`: Gibbs free-energy variational
  bound and unique maximum-entropy characterization of the Boltzmann distribution.
* `Papers.arxiv_1603_02589.tendsto_boltzmannProbTemp_atTop` and
  `Papers.arxiv_1603_02589.tendsto_entropy_boltzmannProbTemp_atTop`: high-temperature limit
  ($T \to \infty$) converging to the uniform distribution and maximum entropy $\log |\alpha|$.

## Source correspondence

- "Physical Chemistry" / "The Boltzmann Distribution" / "Key Result"
  (`Information_Theory_20151115-copy.tex`, lines 134–224, and lines 66, 271):
  - Eq. (9) (line 137): `hartleyEntropy`.
  - Eq. (12) (line 170): `microstateMultiplicity`.
  - Eqs. (13)–(14) (lines 174–179): `stirling_log_multiplicity_identity`,
    `tendsto_inv_mul_log_microstateMultiplicity`.
  - Eqs. (15)–(22) (lines 182–223): `boltzmannPartition`, `boltzmannProb`, `inverseTemp`,
    `boltzmannProbTemp`, `boltzmann_lagrange_stationarity`, `boltzmann_gibbs_variational_le`,
    `boltzmann_maximizes_entropy_of_meanEnergy`, `boltzmann_maximizes_entropy_eq_iff`.
  - High-temperature maximum-entropy limit (lines 66, 271): `tendsto_boltzmannProbTemp_atTop`,
    `tendsto_entropy_boltzmannProbTemp_atTop`.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_02589

/-! ### 1. Hartley Entropy, Microstate Multiplicity, and Stirling's Limit -/

section Microstates

/-- Boltzmann/Hartley logarithmic uncertainty $U(W) = \log W$ of a state space of size $W$. -/
@[expose] noncomputable def hartleyEntropy (W : ℝ) : ℝ := Real.log W

/-- Definitional expansion of `hartleyEntropy`. -/
theorem hartleyEntropy_def (W : ℝ) : hartleyEntropy W = Real.log W := rfl

/-- A deterministic single-state system ($W = 1$) has zero Hartley entropy. -/
@[simp]
theorem hartleyEntropy_one : hartleyEntropy 1 = 0 := Real.log_one

/-- Hartley entropy is strictly positive whenever $1 < W$. -/
theorem hartleyEntropy_pos {W : ℝ} (hW : 1 < W) : 0 < hartleyEntropy W := Real.log_pos hW

/-- Number of distinguishable particle assignments $W(c) = \frac{(\sum_j c_j)!}{\prod_j c_j!}$
with occupation numbers $c : \alpha \to \mathbb{N}$ across energy levels. -/
@[expose] def microstateMultiplicity {α : Type*} [Fintype α] (c : α → ℕ) : ℕ :=
  Nat.multinomial Finset.univ c

/-- Definitional expansion of `microstateMultiplicity`. -/
theorem microstateMultiplicity_def {α : Type*} [Fintype α] (c : α → ℕ) :
    microstateMultiplicity c = Nat.multinomial Finset.univ c := rfl

/-- Exact factorial relation $W(c) \prod_{j \in \alpha} c_j! = (\sum_{j \in \alpha} c_j)!$. -/
theorem microstateMultiplicity_mul_prod_factorial {α : Type*} [Fintype α] (c : α → ℕ) :
    microstateMultiplicity c * ∏ j : α, (c j).factorial = (∑ j : α, c j).factorial := by
  rw [microstateMultiplicity_def, mul_comm]
  exact Nat.multinomial_spec Finset.univ c

/-- **Exact Stirling algebraic identity (Eq. 14)**: for any occupation counts
$c : \alpha \to \mathbb{N}$ with total particle count $N = \sum_j c_j > 0$,
$N \log N - \sum_j c_j \log c_j = N \sum_j (- (c_j / N) \log (c_j / N))$. -/
theorem stirling_log_multiplicity_identity {α : Type*} [Fintype α] (c : α → ℕ)
    (hN : 0 < ∑ j : α, c j) :
    ((∑ j : α, c j : ℕ) : ℝ) * Real.log ((∑ j : α, c j : ℕ) : ℝ) -
        ∑ j : α, (c j : ℝ) * Real.log (c j : ℝ) =
      ((∑ j : α, c j : ℕ) : ℝ) *
        ∑ j : α, Real.negMulLog ((c j : ℝ) / ((∑ j : α, c j : ℕ) : ℝ)) := by
  set N : ℝ := ((∑ j : α, c j : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN
  have hsum_c : ∑ j : α, (c j : ℝ) = N := by simp [N, Nat.cast_sum]
  have hhead : N * Real.log N = ∑ j : α, (c j : ℝ) * Real.log N := by
    rw [← Finset.sum_mul, hsum_c]
  rw [Finset.mul_sum, hhead, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcj : c j = 0
  · simp [hcj]
  · have hcj_pos : 0 < (c j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcj)
    rw [Real.negMulLog, Real.log_div hcj_pos.ne' hN_pos.ne']
    have hN_ne : N ≠ 0 := hN_pos.ne'
    field_simp; ring

private lemma log_factorial_eq_stirling (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) =
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
        Real.log (2 * Real.pi * (m : ℝ)) / 2 +
        Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h_id : (m.factorial : ℝ) =
      (Stirling.stirlingSeq m / Real.sqrt Real.pi) *
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [Stirling.stirlingSeq]
    have hsqrt : Real.sqrt (2 * Real.pi * (m : ℝ)) =
        Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ)) := by
      rw [show 2 * Real.pi * (m : ℝ) = Real.pi * (2 * (m : ℝ)) by ring,
        Real.sqrt_mul Real.pi_nonneg]
    rw [hsqrt]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2m : Real.sqrt (2 * (m : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hexp : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp
  have h2_pos : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    positivity
  have hst_pos : 0 < Stirling.stirlingSeq m / Real.sqrt Real.pi :=
    pos_of_mul_pos_left (h_id ▸ Nat.cast_pos.mpr (Nat.factorial_pos m)) h2_pos.le
  rw [h_id, Real.log_mul hst_pos.ne' h2_pos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  ring

private lemma tendsto_inv_mul_log_factorial_sub_stirling {N : ℕ → ℕ} {c : ℕ → ℕ} {p : ℝ}
    (hN : Tendsto N atTop atTop) (hc_le : ∀ k, c k ≤ N k)
    (hlim : Tendsto (fun k ↦ (c k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun k ↦ ((N k : ℝ))⁻¹ *
      (Real.log ((c k).factorial : ℝ) -
        ((c k : ℝ) * Real.log (c k : ℝ) - (c k : ℝ)))) atTop (𝓝 0) := by
  have _ := hlim
  have hev_N : ∀ᶠ k : ℕ in atTop, 1 ≤ N k := hN.eventually_ge_atTop 1
  have hlogN : Tendsto (fun k ↦ ((N k : ℝ))⁻¹ * Real.log (N k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1
        one_ne_zero
    refine ((h1.comp tendsto_natCast_atTop_atTop).comp hN).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hst_lim : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi))
      atTop (𝓝 0) := by
    have h1 := ((Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)).log
      (div_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos) (Real.sqrt_ne_zero'.mpr Real.pi_pos)))
    simpa [div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)] using h1
  obtain ⟨B, hB⟩ := hst_lim.bddAbove_range
  obtain ⟨A, hA⟩ := hst_lim.bddBelow_range
  let M : ℝ := max (max |A| |B|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖((N k : ℝ))⁻¹ * (Real.log ((c k).factorial : ℝ) -
        ((c k : ℝ) * Real.log (c k : ℝ) - (c k : ℝ)))‖ ≤
        ((N k : ℝ))⁻¹ * (Real.log (2 * Real.pi * (N k : ℝ)) / 2 + M) := by
    filter_upwards [hev_N] with k hkN
    have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (by omega)
    rcases eq_or_ne (c k) 0 with hck0 | hck_ne
    · simp only [hck0, Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero,
        zero_mul, sub_zero, mul_zero, norm_zero]
      have h2pi : 1 ≤ 2 * Real.pi * (N k : ℝ) := by
        have h1N : (1 : ℝ) ≤ N k := Nat.one_le_cast.mpr hkN
        nlinarith [Real.pi_gt_three]
      have hlog_nn : 0 ≤ Real.log (2 * Real.pi * (N k : ℝ)) / 2 :=
        div_nonneg (Real.log_nonneg h2pi) two_pos.le
      positivity
    · have hck1 : 1 ≤ c k := Nat.one_le_iff_ne_zero.mpr hck_ne
      rw [log_factorial_eq_stirling (c k) hck1]
      have hdiff : ((c k : ℝ) * Real.log (c k : ℝ) - (c k : ℝ) +
          Real.log (2 * Real.pi * (c k : ℝ)) / 2 +
          Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi)) -
          ((c k : ℝ) * Real.log (c k : ℝ) - (c k : ℝ)) =
          Real.log (2 * Real.pi * (c k : ℝ)) / 2 +
          Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi) := by ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hNk_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNk_pos.le)
      have hck_pos : (0 : ℝ) < c k := Nat.cast_pos.mpr hck1
      have hck_le_N : (c k : ℝ) ≤ N k := Nat.cast_le.mpr (hc_le k)
      have h2pi_c : 1 ≤ 2 * Real.pi * (c k : ℝ) := by
        have h1c : (1 : ℝ) ≤ c k := Nat.one_le_cast.mpr hck1
        nlinarith [Real.pi_gt_three]
      have hlog_le : Real.log (2 * Real.pi * (c k : ℝ)) / 2 ≤
          Real.log (2 * Real.pi * (N k : ℝ)) / 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by gcongr)) two_pos.le
      have hst_abs : |Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi)| ≤ M := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have hA1 : A ≤ Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi) :=
            hA ⟨c k, rfl⟩
          have hA2 : -M ≤ A := by
            have := neg_abs_le A
            linarith [le_max_left |A| |B|, le_max_left (max |A| |B|) 1]
          linarith
        · have hB1 : Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi) ≤ B :=
            hB ⟨c k, rfl⟩
          have hB2 : B ≤ M :=
            (le_abs_self B).trans ((le_max_right |A| |B|).trans (le_max_left _ 1))
          linarith
      calc |Real.log (2 * Real.pi * (c k : ℝ)) / 2 +
            Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi)|
          ≤ |Real.log (2 * Real.pi * (c k : ℝ)) / 2| +
            |Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi)| := abs_add_le _ _
        _ = Real.log (2 * Real.pi * (c k : ℝ)) / 2 +
            |Real.log (Stirling.stirlingSeq (c k) / Real.sqrt Real.pi)| := by
            rw [abs_of_nonneg (div_nonneg (Real.log_nonneg h2pi_c) two_pos.le)]
        _ ≤ Real.log (2 * Real.pi * (N k : ℝ)) / 2 + M := add_le_add hlog_le hst_abs
  have hrhs : Tendsto (fun k ↦ ((N k : ℝ))⁻¹ * (Real.log (2 * Real.pi * (N k : ℝ)) / 2 + M))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hsplit : ∀ᶠ k : ℕ in atTop,
        ((N k : ℝ))⁻¹ * (Real.log (2 * Real.pi * (N k : ℝ)) / 2 + M) =
          (Real.log (2 * Real.pi) / 2 + M) * ((N k : ℝ))⁻¹ +
            (1 / 2 : ℝ) * (((N k : ℝ))⁻¹ * Real.log (N k : ℝ)) := by
      filter_upwards [hev_N] with k hkN
      have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (by omega)
      rw [Real.log_mul (by positivity) hNk_pos.ne']
      ring
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    simpa using ((tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hlogN))
  exact squeeze_zero_norm' hbound hrhs

/-- **Boltzmann–Stirling Asymptotic Entropy Limit (Eqs. 13–14)**: for any sequence of occupation
counts $c^{(k)} : \alpha \to \mathbb{N}$ whose total particle number $N_k = \sum_j c^{(k)}_j \to
\infty$ and whose empirical frequencies $c^{(k)}_j / N_k \to P_j$, the normalized log-multiplicity
$\frac{1}{N_k} \log W(c^{(k)})$ converges to the Shannon entropy $H(P) = \sum_j -P_j \log P_j$. -/
theorem tendsto_inv_mul_log_microstateMultiplicity {α : Type*} [Fintype α]
    (c : ℕ → α → ℕ) (P : α → ℝ)
    (hN : Tendsto (fun k ↦ ∑ j : α, c k j) atTop atTop)
    (hP : ∀ j : α, Tendsto (fun k ↦ (c k j : ℝ) / ((∑ i : α, c k i : ℕ) : ℝ)) atTop (𝓝 (P j))) :
    Tendsto (fun k ↦ ((∑ j : α, c k j : ℕ) : ℝ)⁻¹ *
      Real.log (microstateMultiplicity (c k) : ℝ)) atTop
      (𝓝 (∑ j : α, Real.negMulLog (P j))) := by
  let N : ℕ → ℕ := fun k ↦ ∑ j : α, c k j
  have hev_N : ∀ᶠ k : ℕ in atTop, 0 < N k := hN.eventually_gt_atTop 0
  have h_decomp : ∀ᶠ k : ℕ in atTop,
      ((N k : ℝ))⁻¹ * Real.log (microstateMultiplicity (c k) : ℝ) =
        ((N k : ℝ))⁻¹ * (Real.log ((N k).factorial : ℝ) -
          ((N k : ℝ) * Real.log (N k : ℝ) - (N k : ℝ))) -
        ∑ j : α, ((N k : ℝ))⁻¹ * (Real.log ((c k j).factorial : ℝ) -
          ((c k j : ℝ) * Real.log (c k j : ℝ) - (c k j : ℝ))) +
        ∑ j : α, Real.negMulLog ((c k j : ℝ) / (N k : ℝ)) := by
    filter_upwards [hev_N] with k hkN
    have hspec : (microstateMultiplicity (c k) : ℝ) * ∏ j : α, ((c k j).factorial : ℝ) =
        ((N k).factorial : ℝ) := by
      exact_mod_cast microstateMultiplicity_mul_prod_factorial (c k)
    have hmult_pos : (0 : ℝ) < microstateMultiplicity (c k) :=
      Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ (c k))
    have hprod_pos : (0 : ℝ) < ∏ j : α, ((c k j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlog_eq : Real.log (microstateMultiplicity (c k) : ℝ) =
        Real.log ((N k).factorial : ℝ) - ∑ j : α, Real.log ((c k j).factorial : ℝ) := by
      have h1 := congrArg Real.log hspec
      rw [Real.log_mul hmult_pos.ne' hprod_pos.ne',
        Real.log_prod fun j _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos (c k j))).ne'] at h1
      linarith
    have hsum_c : ∑ j : α, (c k j : ℝ) = N k := by simp [N, Nat.cast_sum]
    have hst := stirling_log_multiplicity_identity (c k) hkN
    rw [hlog_eq, ← Finset.mul_sum]
    have hcancel : (Real.log ((N k).factorial : ℝ) -
        ((N k : ℝ) * Real.log (N k : ℝ) - (N k : ℝ))) -
        ∑ j : α, (Real.log ((c k j).factorial : ℝ) -
          ((c k j : ℝ) * Real.log (c k j : ℝ) - (c k j : ℝ))) =
        Real.log ((N k).factorial : ℝ) - ∑ j : α, Real.log ((c k j).factorial : ℝ) -
          ((N k : ℝ) * Real.log (N k : ℝ) - ∑ j : α, (c k j : ℝ) * Real.log (c k j : ℝ)) := by
      simp only [Finset.sum_sub_distrib, hsum_c]; ring
    calc ((N k : ℝ))⁻¹ *
          (Real.log ((N k).factorial : ℝ) - ∑ j : α, Real.log ((c k j).factorial : ℝ))
        = ((N k : ℝ))⁻¹ *
            ((Real.log ((N k).factorial : ℝ) - ∑ j : α, Real.log ((c k j).factorial : ℝ) -
              ((N k : ℝ) * Real.log (N k : ℝ) - ∑ j : α, (c k j : ℝ) * Real.log (c k j : ℝ))) +
              ((N k : ℝ) * Real.log (N k : ℝ) - ∑ j : α, (c k j : ℝ) * Real.log (c k j : ℝ))) := by
            ring
      _ = ((N k : ℝ))⁻¹ *
            ((Real.log ((N k).factorial : ℝ) - ((N k : ℝ) * Real.log (N k : ℝ) - (N k : ℝ))) -
              ∑ j : α, (Real.log ((c k j).factorial : ℝ) -
                ((c k j : ℝ) * Real.log (c k j : ℝ) - (c k j : ℝ))) +
              (N k : ℝ) * ∑ j : α, Real.negMulLog ((c k j : ℝ) / (N k : ℝ))) := by
            rw [← hcancel, hst]
      _ = _ := by
            have hNk_ne : (N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hkN).ne'
            field_simp
  have h1 : Tendsto (fun k ↦ ((N k : ℝ))⁻¹ *
      (Real.log ((N k).factorial : ℝ) - ((N k : ℝ) * Real.log (N k : ℝ) - (N k : ℝ))))
      atTop (𝓝 0) :=
    tendsto_inv_mul_log_factorial_sub_stirling hN (fun _ ↦ le_rfl)
      (Tendsto.congr' (hev_N.mono fun k hkN ↦ by
        dsimp only
        rw [div_self (Nat.cast_ne_zero.mpr hkN.ne')]) tendsto_const_nhds)
  have h2 : Tendsto (fun k ↦ ∑ j : α, ((N k : ℝ))⁻¹ *
      (Real.log ((c k j).factorial : ℝ) -
        ((c k j : ℝ) * Real.log (c k j : ℝ) - (c k j : ℝ)))) atTop (𝓝 0) := by
    simpa [N] using tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_inv_mul_log_factorial_sub_stirling hN
        (fun k ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (hP j)
  have h3 : Tendsto (fun k ↦ ∑ j : α, Real.negMulLog ((c k j : ℝ) / (N k : ℝ)))
      atTop (𝓝 (∑ j : α, Real.negMulLog (P j))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      (Real.continuous_negMulLog.tendsto (P j)).comp (hP j)
  refine Tendsto.congr' (h_decomp.mono fun _ h ↦ h.symm) ?_
  simpa using (h1.sub h2).add h3

end Microstates

/-! ### 2. The Boltzmann Distribution and Maximum Entropy (Key Result) -/

section BoltzmannKeyResult

/-- Canonical partition function $Z(\beta) = \sum_{j \in \alpha} \exp(-\beta \epsilon_j)$. -/
@[expose] noncomputable def boltzmannPartition {α : Type*} [Fintype α] (energy : α → ℝ)
    (β : ℝ) : ℝ :=
  ∑ j : α, Real.exp (-β * energy j)

/-- Definitional expansion of `boltzmannPartition`. -/
theorem boltzmannPartition_def {α : Type*} [Fintype α] (energy : α → ℝ) (β : ℝ) :
    boltzmannPartition energy β = ∑ j : α, Real.exp (-β * energy j) := rfl

/-- On any nonempty finite state space, `boltzmannPartition energy β` is strictly positive. -/
theorem boltzmannPartition_pos {α : Type*} [Fintype α] [Nonempty α] (energy : α → ℝ) (β : ℝ) :
    0 < boltzmannPartition energy β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Inverse thermodynamic temperature $\beta = (k_B T)^{-1}$ (Eq. 21). -/
@[expose] noncomputable def inverseTemp (kB T : ℝ) : ℝ := (kB * T)⁻¹

/-- Definitional expansion of `inverseTemp`. -/
theorem inverseTemp_def (kB T : ℝ) : inverseTemp kB T = (kB * T)⁻¹ := rfl

/-- The canonical **Boltzmann distribution** $P_\beta^*(j) = \exp(-\beta \epsilon_j) / Z(\beta)$
as a `ProbabilityMeasure` on a nonempty finite state space $\alpha$ (Eq. 22). -/
noncomputable def boltzmannProb {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (energy : α → ℝ) (β : ℝ) : ProbabilityMeasure α :=
  (PMF.ofFintype (fun j : α ↦ ENNReal.ofReal (Real.exp (-β * energy j) /
      boltzmannPartition energy β)) (by
    have hZ := boltzmannPartition_pos energy β
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
      ← Finset.sum_div, ← boltzmannPartition_def, div_self hZ.ne',
      ENNReal.ofReal_one])).toMeasure.toProbabilityMeasure

/-- Temperature-parameterized Boltzmann distribution $P_T^*$ with $\beta = (k_B T)^{-1}$. -/
noncomputable def boltzmannProbTemp {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (energy : α → ℝ) (kB T : ℝ) : ProbabilityMeasure α :=
  boltzmannProb energy (inverseTemp kB T)

/-- Real-measure singleton mass of `boltzmannProb energy β` (Eq. 22). -/
theorem boltzmannProb_real_singleton {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) (j : α) :
    (boltzmannProb energy β : Measure α).real {j} =
      Real.exp (-β * energy j) / boltzmannPartition energy β := by
  have hZ := boltzmannPartition_pos energy β
  rw [boltzmannProb, measureReal_def, Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hZ.le)]

/-- Singleton probability mass of `boltzmannProb energy β` (Eq. 22). -/
@[simp]
theorem boltzmannProb_apply_singleton {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) (j : α) :
    ((boltzmannProb energy β) {j} : ℝ) =
      Real.exp (-β * energy j) / boltzmannPartition energy β := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact boltzmannProb_real_singleton energy β j

/-- Every state has strictly positive probability under `boltzmannProb energy β`. -/
theorem boltzmannProb_real_singleton_pos {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) (j : α) :
    0 < (boltzmannProb energy β : Measure α).real {j} := by
  rw [boltzmannProb_real_singleton]
  exact div_pos (Real.exp_pos _) (boltzmannPartition_pos energy β)

/-- **Lagrange-multiplier stationarity identity (Eqs. 19–20)**: with multiplier
$\alpha_{\mathrm{Lag}} = \log Z(\beta)$, the optimal occupation numbers $N_j^* = N P_\beta^*(j)$
satisfy $\log N_j^* = \log N - \alpha_{\mathrm{Lag}} - \beta \epsilon_j$ and
$N_j^* = N e^{-\alpha_{\mathrm{Lag}}} e^{-\beta \epsilon_j}$. -/
theorem boltzmann_lagrange_stationarity {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) {N : ℝ} (hN : 0 < N) (j : α) :
    Real.log (N * (boltzmannProb energy β : Measure α).real {j}) =
        Real.log N - Real.log (boltzmannPartition energy β) - β * energy j ∧
      N * (boltzmannProb energy β : Measure α).real {j} =
        N * Real.exp (-Real.log (boltzmannPartition energy β)) * Real.exp (-β * energy j) := by
  have hZ := boltzmannPartition_pos energy β
  rw [boltzmannProb_real_singleton]
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', Real.log_div (mul_pos hN (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul hN.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  · rw [Real.exp_neg, Real.exp_log hZ]
    ring

private lemma finite_kl_nonneg_and_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    (0 ≤ ∑ j : α, p j * Real.log (p j / q j)) ∧
      ((∑ j : α, p j * Real.log (p j / q j) = 0) ↔ ∀ j, p j = q j) := by
  have hterm_ge : ∀ j : α, p j - q j ≤ p j * Real.log (p j / q j) := by
    intro j
    rcases eq_or_lt_of_le (hp j) with hp0 | hp_pos
    · rw [← hp0]; simp [(hq j).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq j) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hlog_inv : Real.log (q j / p j) = -Real.log (p j / q j) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv] at hmul
      have hp_ne : p j ≠ 0 := hp_pos.ne'
      have hsimp : p j * (q j / p j - 1) = q j - p j := by field_simp
      linarith
  have hsum_ge : 0 ≤ ∑ j : α, p j * Real.log (p j / q j) := by
    calc (0 : ℝ) = ∑ j : α, (p j - q j) := by rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
      _ ≤ ∑ j : α, p j * Real.log (p j / q j) := Finset.sum_le_sum fun j _ ↦ hterm_ge j
  refine ⟨hsum_ge, ⟨fun hzero j ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hsum_diff : ∑ i : α, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hzero, hp1, hq1]; ring
    have hj_eq : p j * Real.log (p j / q j) - (p j - q j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hterm_ge i)).mp hsum_diff j
        (Finset.mem_univ j)
    rcases eq_or_lt_of_le (hp j) with hp0 | hp_pos
    · rw [← hp0] at hj_eq; linarith [hq j]
    · have hlog_eq : Real.log (q j / p j) = q j / p j - 1 := by
        have hlog_inv : Real.log (q j / p j) = -Real.log (p j / q j) := by
          rw [← Real.log_inv, inv_div]
        have hp_ne : p j ≠ 0 := hp_pos.ne'
        have hmul_eq : p j * Real.log (q j / p j) = p j * (q j / p j - 1) := by
          rw [hlog_inv]; field_simp; linarith
        exact mul_left_cancel₀ hp_ne hmul_eq
      have hdiv_one : q j / p j = 1 := by
        by_contra hne
        have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
        rw [sub_add_cancel, ← hlog_eq, Real.exp_log (div_pos (hq j) hp_pos)] at hlt
        exact lt_irrefl _ hlt
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hdiv_one).symm
  · exact Finset.sum_eq_zero fun j _ ↦ by rw [heq j, div_self (hq j).ne', Real.log_one, mul_zero]

private lemma sum_kl_boltzmannProb_eq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ)
    (P : ProbabilityMeasure α) :
    (∑ j : α, (P : Measure α).real {j} *
        Real.log ((P : Measure α).real {j} /
          (boltzmannProb energy β : Measure α).real {j})) =
      Real.log (boltzmannPartition energy β) -
        (TauCeti.Probability.finiteShannonEntropy P -
          β * ∑ j : α, energy j * (P : Measure α).real {j}) := by
  have hZ := boltzmannPartition_pos energy β
  have hsum_P : ∑ j : α, (P : Measure α).real {j} = 1 := by
    have h1 : ∑ j : α, (P : Measure α) {j} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  rw [TauCeti.Probability.finiteShannonEntropy_def]
  simp only [boltzmannProb_real_singleton, Real.negMulLog]
  have hterm : ∀ j ∈ (Finset.univ : Finset α),
      (P : Measure α).real {j} *
        Real.log ((P : Measure α).real {j} /
          (Real.exp (-β * energy j) / boltzmannPartition energy β)) =
      (P : Measure α).real {j} * Real.log (boltzmannPartition energy β) -
        (-(P : Measure α).real {j} * Real.log ((P : Measure α).real {j}) -
          β * (energy j * (P : Measure α).real {j})) := by
    intro j _
    by_cases hPj : (P : Measure α) {j} = 0
    · simp [measureReal_def, hPj]
    · have hPj_pos : 0 < (P : Measure α).real {j} := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hPj (measure_ne_top _ _)
      rw [Real.log_div hPj_pos.ne' (div_pos (Real.exp_pos _) hZ).ne',
        Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_P, one_mul, Finset.mul_sum]

/-- **Gibbs Free-Energy Variational Inequality**: for every probability distribution $P$ on a
nonempty finite state space $\alpha$ and every inverse temperature $\beta \in \mathbb{R}$,
$H(P) - \beta \sum_j \epsilon_j P(\{j\}) \le \log Z(\beta)$, with equality attained at
$P = P_\beta^*$. -/
theorem boltzmann_gibbs_variational_le {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) (P : ProbabilityMeasure α) :
    TauCeti.Probability.finiteShannonEntropy P -
        β * ∑ j : α, energy j * (P : Measure α).real {j} ≤
      Real.log (boltzmannPartition energy β) := by
  have hsum_P : ∑ j : α, (P : Measure α).real {j} = 1 := by
    have h1 : ∑ j : α, (P : Measure α) {j} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hsum_B : ∑ j : α, (boltzmannProb energy β : Measure α).real {j} = 1 := by
    have h1 : ∑ j : α, (boltzmannProb energy β : Measure α) {j} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hkl := (finite_kl_nonneg_and_eq_zero_iff (fun _ ↦ measureReal_nonneg)
    (boltzmannProb_real_singleton_pos energy β) hsum_P hsum_B).1
  rw [sum_kl_boltzmannProb_eq] at hkl
  linarith

/-- Equality holds in the Gibbs variational inequality if and only if $P = P_\beta^*$. -/
theorem boltzmann_gibbs_variational_eq_iff {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ) (P : ProbabilityMeasure α) :
    TauCeti.Probability.finiteShannonEntropy P -
        β * ∑ j : α, energy j * (P : Measure α).real {j} =
      Real.log (boltzmannPartition energy β) ↔
      P = boltzmannProb energy β := by
  have hsum_P : ∑ j : α, (P : Measure α).real {j} = 1 := by
    have h1 : ∑ j : α, (P : Measure α) {j} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hsum_B : ∑ j : α, (boltzmannProb energy β : Measure α).real {j} = 1 := by
    have h1 : ∑ j : α, (boltzmannProb energy β : Measure α) {j} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hkl_iff := (finite_kl_nonneg_and_eq_zero_iff (fun _ ↦ measureReal_nonneg)
    (boltzmannProb_real_singleton_pos energy β) hsum_P hsum_B).2
  rw [sum_kl_boltzmannProb_eq, sub_eq_zero, eq_comm] at hkl_iff
  refine hkl_iff.trans ⟨fun hall ↦ ?_, fun hP j ↦ by rw [hP]⟩
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun j ↦ ?_)
  have hj := hall j
  rw [measureReal_def, measureReal_def] at hj
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hj

/-- **Key Result (Boltzmann Distribution Maximizes Entropy at Fixed Mean Energy)**: among all
probability distributions $P$ on $\alpha$ having the same expected energy
$\sum_j \epsilon_j P(\{j\}) = \sum_j \epsilon_j P_\beta^*(\{j\})$, the Boltzmann distribution
$P_\beta^*$ achieves the maximum Shannon entropy $H(P) \le H(P_\beta^*)$. -/
theorem boltzmann_maximizes_entropy_of_meanEnergy {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ)
    (P : ProbabilityMeasure α)
    (hE : ∑ j : α, energy j * (P : Measure α).real {j} =
      ∑ j : α, energy j * (boltzmannProb energy β : Measure α).real {j}) :
    TauCeti.Probability.finiteShannonEntropy P ≤
      TauCeti.Probability.finiteShannonEntropy (boltzmannProb energy β) := by
  have h1 := boltzmann_gibbs_variational_le energy β P
  have h2 := (boltzmann_gibbs_variational_eq_iff energy β (boltzmannProb energy β)).mpr rfl
  rw [hE] at h1
  linarith

/-- Uniqueness of the maximum-entropy Boltzmann distribution: for any $P$ with the same expected
energy as $P_\beta^*$, $H(P) = H(P_\beta^*)$ if and only if $P = P_\beta^*$. -/
theorem boltzmann_maximizes_entropy_eq_iff {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (energy : α → ℝ) (β : ℝ)
    (P : ProbabilityMeasure α)
    (hE : ∑ j : α, energy j * (P : Measure α).real {j} =
      ∑ j : α, energy j * (boltzmannProb energy β : Measure α).real {j}) :
    TauCeti.Probability.finiteShannonEntropy P =
      TauCeti.Probability.finiteShannonEntropy (boltzmannProb energy β) ↔
      P = boltzmannProb energy β := by
  have h2 := (boltzmann_gibbs_variational_eq_iff energy β (boltzmannProb energy β)).mpr rfl
  rw [← boltzmann_gibbs_variational_eq_iff energy β P, hE]
  constructor <;> intro h <;> linarith

/-- **High-Temperature Equipartition Limit ($T \to \infty$)**: for $k_B > 0$, as temperature
$T \to \infty$, every Boltzmann state probability $P_T^*(\{j\})$ converges to the uniform
probability $|\alpha|^{-1}$. -/
theorem tendsto_boltzmannProbTemp_atTop {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (energy : α → ℝ) {kB : ℝ} (hkB : 0 < kB)
    (j : α) :
    Tendsto (fun T : ℝ ↦ (boltzmannProbTemp energy kB T : Measure α).real {j})
      atTop (𝓝 ((Fintype.card α : ℝ)⁻¹)) := by
  have hbeta : Tendsto (fun T : ℝ ↦ inverseTemp kB T) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hkB)
  have hnum : Tendsto (fun T : ℝ ↦ Real.exp (-inverseTemp kB T * energy j)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ -inverseTemp kB T * energy j) atTop (𝓝 0) := by
      simpa using hbeta.neg.mul_const (energy j)
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
  have hden : Tendsto (fun T : ℝ ↦ boltzmannPartition energy (inverseTemp kB T))
      atTop (𝓝 (Fintype.card α : ℝ)) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ by
      have h1 : Tendsto (fun T : ℝ ↦ -inverseTemp kB T * energy i) atTop (𝓝 0) := by
        simpa using hbeta.neg.mul_const (energy i)
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
    simpa [boltzmannPartition] using hsum
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hdiv := hnum.div hden hcard_ne
  rw [one_div] at hdiv
  refine hdiv.congr fun T ↦ ?_
  dsimp only [Pi.div_apply]
  rw [boltzmannProbTemp, boltzmannProb_real_singleton]

/-- **High-Temperature Maximum Entropy Limit ($T \to \infty$)**: as $T \to \infty$ (with $k_B > 0$),
the Shannon entropy $H(P_T^*)$ of the Boltzmann distribution approaches the maximum possible
entropy $\log |\alpha|$. -/
theorem tendsto_entropy_boltzmannProbTemp_atTop {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (energy : α → ℝ) {kB : ℝ} (hkB : 0 < kB) :
    Tendsto (fun T : ℝ ↦ TauCeti.Probability.finiteShannonEntropy (boltzmannProbTemp energy kB T))
      atTop (𝓝 (Real.log (Fintype.card α : ℝ))) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : Tendsto (fun T : ℝ ↦ ∑ j : α,
      Real.negMulLog ((boltzmannProbTemp energy kB T : Measure α).real {j})) atTop
      (𝓝 (∑ _j : α, Real.negMulLog ((Fintype.card α : ℝ)⁻¹))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      (Real.continuous_negMulLog.tendsto _).comp (tendsto_boltzmannProbTemp_atTop energy hkB j)
  have hlim_eq : ∑ _j : α, Real.negMulLog ((Fintype.card α : ℝ)⁻¹) =
      Real.log (Fintype.card α : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    have hne : (Fintype.card α : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp
  have hfn_eq :
      (fun T : ℝ ↦ TauCeti.Probability.finiteShannonEntropy (boltzmannProbTemp energy kB T)) =
      fun T : ℝ ↦
        ∑ j : α, Real.negMulLog ((boltzmannProbTemp energy kB T : Measure α).real {j}) := by
    ext T; exact TauCeti.Probability.finiteShannonEntropy_def _
  rw [hfn_eq, ← hlim_eq]
  exact hsum

end BoltzmannKeyResult

end Papers.arxiv_1603_02589
