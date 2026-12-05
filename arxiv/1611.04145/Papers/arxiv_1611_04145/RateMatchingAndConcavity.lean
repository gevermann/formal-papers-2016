module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Zheng, Lingyang Song, Dusit Niyato,
   Zhu Han, "Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game
   Approach", arXiv:1611.04145 (v1), https://arxiv.org/abs/1611.04145. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_04145.Model
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate-Matching Optimality Condition and Non-Concavity Analysis

Formalizes Section III.A (`Non-Concavity of The Original Problem`) of Zijie Zheng, Lingyang Song,
Dusit Niyato, and Zhu Han, *Resource Allocation in Wireless Powered Relay Networks: A Bargaining
Game Approach* (`arXiv:1611.04145v1`), establishing that every Nash bargaining maximizer satisfies
two-hop rate matching (`sourceRate = relayRate`), that every feasible strategy is dominated by a
rate-matched feasible strategy, that the induced power-time constraint region is non-convex, and
that the Nash bargaining objective is non-concave on the feasible set.

## Main declarations

- `Papers.arxiv_1611_04145.IsRateMatched`: hop-by-hop rate balance predicate
  `∀ i, sourceRate p x i = relayRate p x i`.
- `Papers.arxiv_1611_04145.isRateMatched_of_maximizer`: global maximizers of `nashObjective`
  over `IsFeasible` satisfy `IsRateMatched`.
- `Papers.arxiv_1611_04145.exists_rateMatched_dominating`: every feasible strategy is dominated
  in `nashObjective` by a feasible rate-matched strategy.
- `Papers.arxiv_1611_04145.inducedPowerTimeSet`: induced $(P_i^{s0}, \beta_i)$ constraint set
  under rate matching and $P^r \le P_0^r$.
- `Papers.arxiv_1611_04145.inducedPowerTimeSet_not_convex`: explicit counterexample showing
  non-convexity of `inducedPowerTimeSet`.
- `Papers.arxiv_1611_04145.nashObjective_not_concave`: explicit feasible witness showing that
  `nashObjective` is not concave on `{x | IsFeasible p x}`.

## Source correspondence

- `arXiv:1611.04145v1`, Section III.A: Lemma 1 (equation `(10)`) and Property 1 (equation `(11)`).

## Formalization notes

In Lemma 1, the source text states "if and only if" (the converse fails since non-optimal
strategies can satisfy equation `(10)`), and its perturbation argument decreases $\gamma_i$ or
$\beta_i$ in isolation, which can violate a binding QoS duration constraint $\beta_i + \gamma_i =
\theta_0$ (equation `(2)`). Here `isRateMatched_of_maximizer` proves necessity at maximizers and
`exists_rateMatched_dominating` proves dominance using feasibility-preserving perturbations
(shifting duration from $\gamma_i$ to $\beta_i$ at fixed $\beta_i + \gamma_i$, or lowering
$P_i^{s0}$). See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators

noncomputable section

public section

/-- Two-hop rate-matching condition $\beta_i \log(1 + P_i^{s0}|h_i|^2/\sigma^2) =
\gamma_i \log(1 + P^r |g_i|^2/\sigma^2)$ for every source-destination pair
(`arXiv:1611.04145v1`, Section III.A, equation `(10)`). -/
def IsRateMatched {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Prop :=
  ∀ i, sourceRate p x i = relayRate p x i

theorem isRateMatched_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    IsRateMatched p x = ∀ i, sourceRate p x i = relayRate p x i := by
  unfold IsRateMatched; rfl

@[simp]
theorem isRateMatched_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} :
    IsRateMatched p x ↔ ∀ i, sourceRate p x i = relayRate p x i := by
  rw [isRateMatched_def]

private lemma log_source_snr_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < Real.log (1 + x.ps0 i * p.hSq i / p.σSq) := by
  apply Real.log_pos
  linarith [div_pos (mul_pos (hx.ps0_pos i) (p.hSq_pos i)) p.σSq_pos]

private lemma log_relay_snr_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) : 0 < Real.log (1 + x.pr * p.gSq i / p.σSq) := by
  apply Real.log_pos
  linarith [div_pos (mul_pos hx.pr_pos (p.gSq_pos i)) p.σSq_pos]

/-- Perturbation for `sourceRate p x i < relayRate p x i`: shift time fraction from `γ i` to
`β i` keeping `β i + γ i` constant to equalize the two hop rates at index `i`. -/
private def shiftGammaToBeta {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) : Strategy N :=
  let rs := Real.log (1 + x.ps0 i * p.hSq i / p.σSq)
  let rr := Real.log (1 + x.pr * p.gSq i / p.σSq)
  let s := x.β i + x.γ i
  { x with
    β := Function.update x.β i (s * rr / (rs + rr))
    γ := Function.update x.γ i (s * rs / (rs + rr)) }

private lemma shiftGammaToBeta_strict_dominates {N : ℕ} [NeZero N]
    {p : NetworkParams N} {x : Strategy N} (hx : IsFeasible p x) {i : Fin N}
    (hlt : sourceRate p x i < relayRate p x i) :
    IsFeasible p (shiftGammaToBeta p x i) ∧
      sourceRate p (shiftGammaToBeta p x i) i = relayRate p (shiftGammaToBeta p x i) i ∧
      (∀ k ≠ i, sourceRate p (shiftGammaToBeta p x i) k = sourceRate p x k ∧
        relayRate p (shiftGammaToBeta p x i) k = relayRate p x k) ∧
      nashObjective p x < nashObjective p (shiftGammaToBeta p x i) := by
  set x' := shiftGammaToBeta p x i with hx'_def
  set rs := Real.log (1 + x.ps0 i * p.hSq i / p.σSq)
  set rr := Real.log (1 + x.pr * p.gSq i / p.σSq)
  set s := x.β i + x.γ i
  have hrs : 0 < rs := log_source_snr_pos hx i
  have hrr : 0 < rr := log_relay_snr_pos hx i
  have hrsr : 0 < rs + rr := add_pos hrs hrr
  have hspos : 0 < s := add_pos (hx.β_pos i) (hx.γ_pos i)
  have hlt_raw : x.β i * rs < x.γ i * rr := by
    simpa [sourceRate_def, relayRate_def, rs, rr] using hlt
  have hps1 : x'.ps1 = x.ps1 := by rw [hx'_def]; rfl
  have hps0 : x'.ps0 = x.ps0 := by rw [hx'_def]; rfl
  have hpr : x'.pr = x.pr := by rw [hx'_def]; rfl
  have hα : x'.α = x.α := by rw [hx'_def]; rfl
  have hβ'_eq : x'.β i = s * rr / (rs + rr) := by simp [hx'_def, shiftGammaToBeta, rs, rr, s]
  have hγ'_eq : x'.γ i = s * rs / (rs + rr) := by simp [hx'_def, shiftGammaToBeta, rs, rr, s]
  have hβ_other : ∀ k ≠ i, x'.β k = x.β k := fun k hk ↦ by simp [hx'_def, shiftGammaToBeta, hk]
  have hγ_other : ∀ k ≠ i, x'.γ k = x.γ k := fun k hk ↦ by simp [hx'_def, shiftGammaToBeta, hk]
  have hβ'_pos : 0 < x'.β i := by rw [hβ'_eq]; exact div_pos (mul_pos hspos hrr) hrsr
  have hγ'_pos : 0 < x'.γ i := by rw [hγ'_eq]; exact div_pos (mul_pos hspos hrs) hrsr
  have hsum_i : x'.β i + x'.γ i = x.β i + x.γ i := by
    rw [hβ'_eq, hγ'_eq]
    calc s * rr / (rs + rr) + s * rs / (rs + rr) = s * (rs + rr) / (rs + rr) := by ring
      _ = s := mul_div_cancel_right₀ s (ne_of_gt hrsr)
  have hβ_lt : x.β i < x'.β i := by
    rw [hβ'_eq, lt_div_iff₀ hrsr]
    linarith [show x.β i * (rs + rr) = x.β i * rs + x.β i * rr by ring,
      show s * rr = x.γ i * rr + x.β i * rr by ring]
  have hsum_all : ∑ k, (x'.β k + x'.γ k) = ∑ k, (x.β k + x.γ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk; exact hsum_i
    · rw [hβ_other k hk, hγ_other k hk]
  have hmaxα : maxAlpha x' = maxAlpha x := by rw [maxAlpha_def, maxAlpha_def, hα]
  have hts : IsTimeSplitting x' := by
    rw [isTimeSplitting_iff, hα, hmaxα, hsum_all]
    refine ⟨hx.timeSplitting.α_nonneg, fun k ↦ ?_, fun k ↦ ?_, hx.timeSplitting.sum_eq_one⟩
    · by_cases hk : k = i
      · subst hk; exact le_of_lt hβ'_pos
      · rw [hβ_other k hk]; exact hx.timeSplitting.β_nonneg k
    · by_cases hk : k = i
      · subst hk; exact le_of_lt hγ'_pos
      · rw [hγ_other k hk]; exact hx.timeSplitting.γ_nonneg k
  have hqos : IsQoSTime p x' := by
    rw [isQoSTime_iff]; intro k; by_cases hk : k = i
    · subst hk; rw [hsum_i]; exact isQoSTime_iff.mp hx.qosTime k
    · rw [hβ_other k hk, hγ_other k hk]; exact isQoSTime_iff.mp hx.qosTime k
  have hpv : IsPowerValid p x' := by
    rw [isPowerValid_iff, hps1, hps0, hpr]; exact isPowerValid_iff.mp hx.powerValid
  have hmatch_i : sourceRate p x' i = relayRate p x' i := by
    rw [sourceRate_def, relayRate_def, hps0, hpr, hβ'_eq, hγ'_eq]
    change s * rr / (rs + rr) * rs = s * rs / (rs + rr) * rr; ring
  have hother_rates :
      ∀ k ≠ i, sourceRate p x' k = sourceRate p x k ∧ relayRate p x' k = relayRate p x k := by
    intro k hk
    rw [sourceRate_def, sourceRate_def, relayRate_def, relayRate_def, hps0, hpr,
      hβ_other k hk, hγ_other k hk]; exact ⟨rfl, rfl⟩
  have hcap_i : pairCapacity p x' i = x'.β i * rs := by
    rw [pairCapacity_def, ← hmatch_i, min_self, sourceRate_def, hps0]
  have hcap_old_i : pairCapacity p x i = x.β i * rs := by
    rw [pairCapacity_def, min_eq_left (le_of_lt hlt), sourceRate_def]
  have hse'_pos : 0 < sourceEnergy x' i := by
    rw [sourceEnergy_def, hps1, hα, hps0]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (hx.powerValid.ps1_nonneg i) (hx.timeSplitting.α_nonneg i))
      (mul_pos (hx.ps0_pos i) hβ'_pos)
  have hu_le_i : sourceUtility p x i ≤ sourceUtility p x' i := by
    rw [sourceUtility_def, sourceUtility_def, hcap_old_i, hcap_i,
      div_le_div_iff₀ (hx.sourceEnergy_pos i) hse'_pos, sourceEnergy_def, sourceEnergy_def,
      hps1, hα, hps0]
    have hA := mul_nonneg (hx.powerValid.ps1_nonneg i) (hx.timeSplitting.α_nonneg i)
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hβ_lt)) (le_of_lt hrs)) hA]
  have hu_other : ∀ k ≠ i, sourceUtility p x' k = sourceUtility p x k := by
    intro k hk; obtain ⟨hs_eq, hr_eq⟩ := hother_rates k hk
    rw [sourceUtility_def, sourceUtility_def, pairCapacity_def, pairCapacity_def, hs_eq, hr_eq,
      sourceEnergy_def, sourceEnergy_def, hps1, hα, hps0, hβ_other k hk]
  have hu'_pos : ∀ k, 0 < sourceUtility p x' k := fun k ↦ by
    by_cases hk : k = i
    · subst hk; exact lt_of_lt_of_le (hx.sourceUtility_pos k) hu_le_i
    · rw [hu_other k hk]; exact hx.sourceUtility_pos k
  have hγ_sum_lt : ∑ k, x'.γ k < ∑ k, x.γ k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun k hk ↦ hγ_other k (Finset.ne_of_mem_erase hk)]
    linarith
  have hUR_lt : relayUtility p x < relayUtility p x' := by
    rw [relayUtility_def, relayUtility_def, harvestedEnergy_def, harvestedEnergy_def,
      relayEnergyCost_def, relayEnergyCost_def, hα, hps1, hpr]
    linarith [mul_lt_mul_of_pos_left hγ_sum_lt (mul_pos p.T_pos hx.pr_pos)]
  have hfeas' : IsFeasible p x' :=
    isFeasible_iff.mpr ⟨hts, hqos, hpv, hu'_pos, lt_trans hx.relayUtility_pos hUR_lt⟩
  have hprod_le : ∏ k, sourceUtility p x k ≤ ∏ k, sourceUtility p x' k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk ↦ hu_other k (Finset.ne_of_mem_erase hk)]
    exact mul_le_mul_of_nonneg_right hu_le_i
      (le_of_lt (Finset.prod_pos fun k _ ↦ hx.sourceUtility_pos k))
  have hobj_lt : nashObjective p x < nashObjective p x' := by
    rw [nashObjective_def, nashObjective_def]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hprod_le (le_of_lt hx.relayUtility_pos))
      (mul_lt_mul_of_pos_left hUR_lt (Finset.prod_pos fun k _ ↦ hu'_pos k))
  exact ⟨hfeas', hmatch_i, hother_rates, hobj_lt⟩

/-- Perturbation for `relayRate p x i < sourceRate p x i`: lower `ps0 i` to match the second-hop
rate while preserving `pairCapacity` and strictly reducing `sourceEnergy`. -/
private def lowerSourcePower {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) : Strategy N :=
  let q := p.σSq / p.hSq i * (Real.exp (relayRate p x i / x.β i) - 1)
  { x with ps0 := Function.update x.ps0 i q }

private lemma lowerSourcePower_strict_dominates {N : ℕ} [NeZero N]
    {p : NetworkParams N} {x : Strategy N} (hx : IsFeasible p x) {i : Fin N}
    (hlt : relayRate p x i < sourceRate p x i) :
    IsFeasible p (lowerSourcePower p x i) ∧
      sourceRate p (lowerSourcePower p x i) i = relayRate p (lowerSourcePower p x i) i ∧
      (∀ k ≠ i, sourceRate p (lowerSourcePower p x i) k = sourceRate p x k ∧
        relayRate p (lowerSourcePower p x i) k = relayRate p x k) ∧
      nashObjective p x < nashObjective p (lowerSourcePower p x i) := by
  set x' := lowerSourcePower p x i with hx'_def
  set q := p.σSq / p.hSq i * (Real.exp (relayRate p x i / x.β i) - 1)
  have hβpos : 0 < x.β i := hx.β_pos i
  have hexp_gt_one : 1 < Real.exp (relayRate p x i / x.β i) :=
    Real.one_lt_exp_iff.mpr (div_pos (hx.relayRate_pos i) hβpos)
  have hq_pos : 0 < q := mul_pos (div_pos p.σSq_pos (p.hSq_pos i)) (by linarith)
  have hratio_lt : relayRate p x i / x.β i < Real.log (1 + x.ps0 i * p.hSq i / p.σSq) := by
    rw [div_lt_iff₀ hβpos, mul_comm, ← sourceRate_def]; exact hlt
  have h1_pos : 0 < 1 + x.ps0 i * p.hSq i / p.σSq := by
    linarith [div_pos (mul_pos (hx.ps0_pos i) (p.hSq_pos i)) p.σSq_pos]
  have hexp_lt : Real.exp (relayRate p x i / x.β i) < 1 + x.ps0 i * p.hSq i / p.σSq := by
    simpa [Real.exp_log h1_pos] using Real.exp_lt_exp.mpr hratio_lt
  have hq_lt : q < x.ps0 i := by
    have hcoeff : 0 < p.σSq / p.hSq i := div_pos p.σSq_pos (p.hSq_pos i)
    calc q = p.σSq / p.hSq i * (Real.exp (relayRate p x i / x.β i) - 1) := rfl
      _ < p.σSq / p.hSq i * (x.ps0 i * p.hSq i / p.σSq) :=
          mul_lt_mul_of_pos_left (by linarith) hcoeff
      _ = x.ps0 i := by
          have hh := ne_of_gt (p.hSq_pos i); have hσ := ne_of_gt p.σSq_pos; field_simp
  have hps1 : x'.ps1 = x.ps1 := by rw [hx'_def]; rfl
  have hpr : x'.pr = x.pr := by rw [hx'_def]; rfl
  have hα : x'.α = x.α := by rw [hx'_def]; rfl
  have hβ : x'.β = x.β := by rw [hx'_def]; rfl
  have hγ : x'.γ = x.γ := by rw [hx'_def]; rfl
  have hq_eq : x'.ps0 i = q := by simp [hx'_def, lowerSourcePower, q]
  have hps0_other : ∀ k ≠ i, x'.ps0 k = x.ps0 k := fun k hk ↦ by
    simp [hx'_def, lowerSourcePower, hk]
  have hts : IsTimeSplitting x' := by
    rw [isTimeSplitting_iff, hα, hβ, hγ, show maxAlpha x' = maxAlpha x by
      rw [maxAlpha_def, maxAlpha_def, hα]]
    exact isTimeSplitting_iff.mp hx.timeSplitting
  have hqos : IsQoSTime p x' := by
    rw [isQoSTime_iff, hβ, hγ]; exact isQoSTime_iff.mp hx.qosTime
  have hpv : IsPowerValid p x' := by
    rw [isPowerValid_iff, hps1, hpr]
    refine ⟨(isPowerValid_iff.mp hx.powerValid).1, fun k ↦ ?_,
      (isPowerValid_iff.mp hx.powerValid).2.2⟩
    by_cases hk : k = i
    · subst hk; rw [hq_eq]
      exact ⟨le_of_lt hq_pos, le_trans (le_of_lt hq_lt) (hx.powerValid.ps0_le k)⟩
    · rw [hps0_other k hk]; exact (isPowerValid_iff.mp hx.powerValid).2.1 k
  have hrel_eq : relayRate p x' i = relayRate p x i := by
    rw [relayRate_def, relayRate_def, hγ, hpr]
  have hmatch_i : sourceRate p x' i = relayRate p x' i := by
    rw [hrel_eq, sourceRate_def, hβ, hq_eq]
    have hsnr : 1 + q * p.hSq i / p.σSq = Real.exp (relayRate p x i / x.β i) := by
      dsimp [q]; have hh := ne_of_gt (p.hSq_pos i); have hσ := ne_of_gt p.σSq_pos
      field_simp; ring
    rw [hsnr, Real.log_exp]; exact mul_div_cancel₀ _ (ne_of_gt hβpos)
  have hother_rates :
      ∀ k ≠ i, sourceRate p x' k = sourceRate p x k ∧ relayRate p x' k = relayRate p x k := by
    intro k hk
    rw [sourceRate_def, sourceRate_def, relayRate_def, relayRate_def, hβ, hγ, hpr,
      hps0_other k hk]; exact ⟨rfl, rfl⟩
  have hcap_eq : pairCapacity p x' i = pairCapacity p x i := by
    rw [pairCapacity_def, pairCapacity_def, hmatch_i, hrel_eq, min_self,
      min_eq_right (le_of_lt hlt)]
  have hse'_pos : 0 < sourceEnergy x' i := by
    rw [sourceEnergy_def, hps1, hα, hβ, hq_eq]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (hx.powerValid.ps1_nonneg i) (hx.timeSplitting.α_nonneg i))
      (mul_pos hq_pos hβpos)
  have hse_lt : sourceEnergy x' i < sourceEnergy x i := by
    rw [sourceEnergy_def, sourceEnergy_def, hps1, hα, hβ, hq_eq]
    linarith [mul_lt_mul_of_pos_right hq_lt hβpos]
  have hu_lt_i : sourceUtility p x i < sourceUtility p x' i := by
    rw [sourceUtility_def, sourceUtility_def, hcap_eq]
    exact div_lt_div_of_pos_left (hx.pairCapacity_pos i) hse'_pos hse_lt
  have hu_other : ∀ k ≠ i, sourceUtility p x' k = sourceUtility p x k := by
    intro k hk; obtain ⟨hs_eq, hr_eq⟩ := hother_rates k hk
    rw [sourceUtility_def, sourceUtility_def, pairCapacity_def, pairCapacity_def, hs_eq, hr_eq,
      sourceEnergy_def, sourceEnergy_def, hps1, hα, hβ, hps0_other k hk]
  have hu'_pos : ∀ k, 0 < sourceUtility p x' k := fun k ↦ by
    by_cases hk : k = i
    · subst hk; exact lt_trans (hx.sourceUtility_pos k) hu_lt_i
    · rw [hu_other k hk]; exact hx.sourceUtility_pos k
  have hUR_eq : relayUtility p x' = relayUtility p x := by
    rw [relayUtility_def, relayUtility_def, harvestedEnergy_def, harvestedEnergy_def,
      relayEnergyCost_def, relayEnergyCost_def, hα, hps1, hpr, hγ]
  have hfeas' : IsFeasible p x' :=
    isFeasible_iff.mpr ⟨hts, hqos, hpv, hu'_pos, hUR_eq.symm ▸ hx.relayUtility_pos⟩
  have hprod_lt : ∏ k, sourceUtility p x k < ∏ k, sourceUtility p x' k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk ↦ hu_other k (Finset.ne_of_mem_erase hk)]
    exact mul_lt_mul_of_pos_right hu_lt_i (Finset.prod_pos fun k _ ↦ hx.sourceUtility_pos k)
  have hobj_lt : nashObjective p x < nashObjective p x' := by
    rw [nashObjective_def, nashObjective_def, hUR_eq]
    exact mul_lt_mul_of_pos_right hprod_lt hx.relayUtility_pos
  exact ⟨hfeas', hmatch_i, hother_rates, hobj_lt⟩

/-- Every global maximizer of `nashObjective` over `IsFeasible` satisfies two-hop rate matching
`sourceRate p x i = relayRate p x i` for every pair (`arXiv:1611.04145v1`, Section III.A,
equation `(10)`). -/
theorem isRateMatched_of_maximizer {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (hmax : ∀ y, IsFeasible p y → nashObjective p y ≤ nashObjective p x) :
    IsRateMatched p x := by
  rw [isRateMatched_iff]; intro i
  rcases lt_trichotomy (sourceRate p x i) (relayRate p x i) with hlt | heq | hgt
  · obtain ⟨hfeas', _, _, hobj_lt⟩ := shiftGammaToBeta_strict_dominates hx hlt
    linarith [hmax _ hfeas']
  · exact heq
  · obtain ⟨hfeas', _, _, hobj_lt⟩ := lowerSourcePower_strict_dominates hx hgt
    linarith [hmax _ hfeas']

/-- Every feasible strategy is dominated in `nashObjective` by a feasible rate-matched strategy
(`arXiv:1611.04145v1`, Section III.A, equation `(10)`). -/
theorem exists_rateMatched_dominating {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) :
    ∃ x', IsFeasible p x' ∧ IsRateMatched p x' ∧ nashObjective p x ≤ nashObjective p x' := by
  suffices ∀ s : Finset (Fin N), ∃ x', IsFeasible p x' ∧
      (∀ i ∈ s, sourceRate p x' i = relayRate p x' i) ∧
      nashObjective p x ≤ nashObjective p x' by
    obtain ⟨x', hfeas', hm, hle⟩ := this Finset.univ
    exact ⟨x', hfeas', isRateMatched_iff.mpr fun i ↦ hm i (Finset.mem_univ i), hle⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ h ↦ False.elim (Finset.notMem_empty _ h), le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, hms, hle⟩ := ih
    rcases lt_trichotomy (sourceRate p y i) (relayRate p y i) with hlt | heq | hgt
    · obtain ⟨hy', hm_i, hother, hobj_lt⟩ := shiftGammaToBeta_strict_dominates hy hlt
      refine ⟨shiftGammaToBeta p y i, hy', fun k hk ↦ ?_, le_trans hle (le_of_lt hobj_lt)⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hm_i
      · have hne : k ≠ i := fun h ↦ hi (h ▸ hks)
        rw [(hother k hne).1, (hother k hne).2]; exact hms k hks
    · refine ⟨y, hy, fun k hk ↦ ?_, hle⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact heq
      · exact hms k hks
    · obtain ⟨hy', hm_i, hother, hobj_lt⟩ := lowerSourcePower_strict_dominates hy hgt
      refine ⟨lowerSourcePower p y i, hy', fun k hk ↦ ?_, le_trans hle (le_of_lt hobj_lt)⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hm_i
      · have hne : k ≠ i := fun h ↦ hi (h ▸ hks)
        rw [(hother k hne).1, (hother k hne).2]; exact hms k hks

/-- Induced $(P_i^{s0}, \beta_i)$ constraint region under hop rate matching and $P^r \le P_0^r$
(`arXiv:1611.04145v1`, Section III.A, equation `(11)`). -/
def inducedPowerTimeSet {N : ℕ} (p : NetworkParams N) (i : Fin N) (γ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ p.P₀s ∧ 0 < z.2 ∧ z.2 < 1 ∧
    p.σSq / p.gSq i * ((1 + z.1 * p.hSq i / p.σSq) ^ (z.2 / γ) - 1) ≤ p.P₀r}

theorem inducedPowerTimeSet_def {N : ℕ} (p : NetworkParams N) (i : Fin N) (γ : ℝ) :
    inducedPowerTimeSet p i γ =
      {z | 0 < z.1 ∧ z.1 ≤ p.P₀s ∧ 0 < z.2 ∧ z.2 < 1 ∧
        p.σSq / p.gSq i * ((1 + z.1 * p.hSq i / p.σSq) ^ (z.2 / γ) - 1) ≤ p.P₀r} := by
  unfold inducedPowerTimeSet; rfl

@[simp]
theorem mem_inducedPowerTimeSet_iff {N : ℕ} {p : NetworkParams N} {i : Fin N} {γ : ℝ}
    {z : ℝ × ℝ} :
    z ∈ inducedPowerTimeSet p i γ ↔
      0 < z.1 ∧ z.1 ≤ p.P₀s ∧ 0 < z.2 ∧ z.2 < 1 ∧
        p.σSq / p.gSq i * ((1 + z.1 * p.hSq i / p.σSq) ^ (z.2 / γ) - 1) ≤ p.P₀r := by
  rw [inducedPowerTimeSet_def]; rfl

/-- Every feasible rate-matched strategy satisfies `(x.ps0 i, x.β i) ∈ inducedPowerTimeSet`
(`arXiv:1611.04145v1`, Section III.A, equation `(11)`). -/
theorem mem_inducedPowerTimeSet_of_rateMatched {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x : Strategy N} (hx : IsFeasible p x) (hm : IsRateMatched p x) (i : Fin N) :
    (x.ps0 i, x.β i) ∈ inducedPowerTimeSet p i (x.γ i) := by
  rw [mem_inducedPowerTimeSet_iff]
  refine ⟨hx.ps0_pos i, hx.powerValid.ps0_le i, hx.β_pos i, ?_, ?_⟩
  · have hsum_le : x.β i + x.γ i ≤ ∑ k, (x.β k + x.γ k) :=
      Finset.single_le_sum (fun k _ ↦ add_nonneg (hx.timeSplitting.β_nonneg k)
        (hx.timeSplitting.γ_nonneg k)) (Finset.mem_univ i)
    linarith [hx.timeSplitting.sum_eq_one, hx.maxAlpha_pos, hx.γ_pos i]
  · have hmatch := isRateMatched_iff.mp hm i
    rw [sourceRate_def, relayRate_def] at hmatch
    have hγ : x.γ i ≠ 0 := ne_of_gt (hx.γ_pos i)
    have h1s : 0 < 1 + x.ps0 i * p.hSq i / p.σSq := by
      linarith [div_pos (mul_pos (hx.ps0_pos i) (p.hSq_pos i)) p.σSq_pos]
    have h1r : 0 < 1 + x.pr * p.gSq i / p.σSq := by
      linarith [div_pos (mul_pos hx.pr_pos (p.gSq_pos i)) p.σSq_pos]
    have hrpow : (1 + x.ps0 i * p.hSq i / p.σSq) ^ (x.β i / x.γ i) =
        1 + x.pr * p.gSq i / p.σSq := by
      rw [Real.rpow_def_of_pos h1s]
      have hexp_arg : Real.log (1 + x.ps0 i * p.hSq i / p.σSq) * (x.β i / x.γ i) =
          Real.log (1 + x.pr * p.gSq i / p.σSq) := by
        calc Real.log (1 + x.ps0 i * p.hSq i / p.σSq) * (x.β i / x.γ i)
            = x.β i * Real.log (1 + x.ps0 i * p.hSq i / p.σSq) / x.γ i := by ring
          _ = x.γ i * Real.log (1 + x.pr * p.gSq i / p.σSq) / x.γ i := by rw [hmatch]
          _ = Real.log (1 + x.pr * p.gSq i / p.σSq) := mul_div_cancel_left₀ _ hγ
      rw [hexp_arg, Real.exp_log h1r]
    rw [hrpow]
    have hg := ne_of_gt (p.gSq_pos i); have hσ := ne_of_gt p.σSq_pos
    have hident : p.σSq / p.gSq i * (1 + x.pr * p.gSq i / p.σSq - 1) = x.pr := by
      field_simp; ring
    rw [hident]; exact hx.powerValid.pr_le

/-- The induced $(P_i^{s0}, \beta_i)$ constraint set is not convex in general
(`arXiv:1611.04145v1`, Section III.A, equation `(11)`). -/
theorem inducedPowerTimeSet_not_convex :
    ∃ (p : NetworkParams 1) (γ : ℝ), 0 < γ ∧ γ < 1 ∧
      ¬ Convex ℝ (inducedPowerTimeSet p 0 γ) := by
  let p : NetworkParams 1 :=
    { T := 1, T_pos := by norm_num, θ₀ := 1 / 10, θ₀_pos := by norm_num,
      θ₀_total_lt := by norm_num, P₀s := 1, P₀s_pos := by norm_num,
      P₀r := 1, P₀r_pos := by norm_num, σSq := 1, σSq_pos := by norm_num,
      hSq := fun _ ↦ 1, hSq_pos := fun _ ↦ by norm_num,
      gSq := fun _ ↦ 1, gSq_pos := fun _ ↦ by norm_num,
      η := 1 / 2, η_pos := by norm_num, η_lt_one := by norm_num,
      E₀ := 0, E₀_nonneg := by norm_num }
  refine ⟨p, 1 / 8, by norm_num, by norm_num, fun hconv ↦ ?_⟩
  have hz₁ : ((1 : ℝ), (1 / 8 : ℝ)) ∈ inducedPowerTimeSet p 0 (1 / 8) := by
    rw [mem_inducedPowerTimeSet_iff]
    refine ⟨by norm_num, by norm_num [p], by norm_num, by norm_num, ?_⟩
    rw [show (1 / 8 : ℝ) / (1 / 8 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]; norm_num [p]
  have hz₂ : ((1 / 16 : ℝ), (1 / 2 : ℝ)) ∈ inducedPowerTimeSet p 0 (1 / 8) := by
    rw [mem_inducedPowerTimeSet_iff]
    refine ⟨by norm_num, by norm_num [p], by norm_num, by norm_num, ?_⟩
    rw [show (1 / 2 : ℝ) / (1 / 8 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num [p]
  have hmid := hconv hz₁ hz₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hineq := (mem_inducedPowerTimeSet_iff.mp hmid).2.2.2.2
  have hbase : 1 + ((1 / 2 : ℝ) • ((1 : ℝ), (1 / 8 : ℝ)) +
      (1 / 2 : ℝ) • ((1 / 16 : ℝ), (1 / 2 : ℝ))).1 * p.hSq 0 / p.σSq = 49 / 32 := by
    norm_num [p]
  have hexp : (((1 / 2 : ℝ) • ((1 : ℝ), (1 / 8 : ℝ)) +
      (1 / 2 : ℝ) • ((1 / 16 : ℝ), (1 / 2 : ℝ))).2) / (1 / 8 : ℝ) = 5 / 2 := by norm_num
  rw [hbase, hexp, show p.σSq / p.gSq 0 = 1 by norm_num [p], show p.P₀r = 1 from rfl,
    one_mul] at hineq
  have hsq_le : ((49 / 32 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) ≤ 2 ^ (2 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (by linarith) 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsq_le
  norm_num at hsq_le

/-- Coordinatewise zero strategy. -/
instance instZeroStrategy {N : ℕ} : Zero (Strategy N) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Coordinatewise strategy addition. -/
instance instAddStrategy {N : ℕ} : Add (Strategy N) :=
  ⟨fun x y ↦ ⟨x.ps1 + y.ps1, x.ps0 + y.ps0, x.pr + y.pr, x.α + y.α, x.β + y.β, x.γ + y.γ⟩⟩

/-- Coordinatewise strategy negation. -/
instance instNegStrategy {N : ℕ} : Neg (Strategy N) :=
  ⟨fun x ↦ ⟨-x.ps1, -x.ps0, -x.pr, -x.α, -x.β, -x.γ⟩⟩

/-- Coordinatewise strategy subtraction. -/
instance instSubStrategy {N : ℕ} : Sub (Strategy N) :=
  ⟨fun x y ↦ ⟨x.ps1 - y.ps1, x.ps0 - y.ps0, x.pr - y.pr, x.α - y.α, x.β - y.β, x.γ - y.γ⟩⟩

/-- Coordinatewise real scalar multiplication on strategies. -/
instance instSMulRealStrategy {N : ℕ} : SMul ℝ (Strategy N) :=
  ⟨fun c x ↦ ⟨c • x.ps1, c • x.ps0, c * x.pr, c • x.α, c • x.β, c • x.γ⟩⟩

@[simp] theorem Strategy.zero_ps1 {N : ℕ} : (0 : Strategy N).ps1 = 0 := rfl
@[simp] theorem Strategy.zero_ps0 {N : ℕ} : (0 : Strategy N).ps0 = 0 := rfl
@[simp] theorem Strategy.zero_pr {N : ℕ} : (0 : Strategy N).pr = 0 := rfl
@[simp] theorem Strategy.zero_α {N : ℕ} : (0 : Strategy N).α = 0 := rfl
@[simp] theorem Strategy.zero_β {N : ℕ} : (0 : Strategy N).β = 0 := rfl
@[simp] theorem Strategy.zero_γ {N : ℕ} : (0 : Strategy N).γ = 0 := rfl

@[simp] theorem Strategy.add_ps1 {N : ℕ} (x y : Strategy N) : (x + y).ps1 = x.ps1 + y.ps1 := rfl
@[simp] theorem Strategy.add_ps0 {N : ℕ} (x y : Strategy N) : (x + y).ps0 = x.ps0 + y.ps0 := rfl
@[simp] theorem Strategy.add_pr {N : ℕ} (x y : Strategy N) : (x + y).pr = x.pr + y.pr := rfl
@[simp] theorem Strategy.add_α {N : ℕ} (x y : Strategy N) : (x + y).α = x.α + y.α := rfl
@[simp] theorem Strategy.add_β {N : ℕ} (x y : Strategy N) : (x + y).β = x.β + y.β := rfl
@[simp] theorem Strategy.add_γ {N : ℕ} (x y : Strategy N) : (x + y).γ = x.γ + y.γ := rfl

@[simp] theorem Strategy.smul_ps1 {N : ℕ} (c : ℝ) (x : Strategy N) :
    (c • x).ps1 = c • x.ps1 := rfl
@[simp] theorem Strategy.smul_ps0 {N : ℕ} (c : ℝ) (x : Strategy N) :
    (c • x).ps0 = c • x.ps0 := rfl
@[simp] theorem Strategy.smul_pr {N : ℕ} (c : ℝ) (x : Strategy N) : (c • x).pr = c * x.pr := rfl
@[simp] theorem Strategy.smul_α {N : ℕ} (c : ℝ) (x : Strategy N) : (c • x).α = c • x.α := rfl
@[simp] theorem Strategy.smul_β {N : ℕ} (c : ℝ) (x : Strategy N) : (c • x).β = c • x.β := rfl
@[simp] theorem Strategy.smul_γ {N : ℕ} (c : ℝ) (x : Strategy N) : (c • x).γ = c • x.γ := rfl

/-- Additive commutative group structure on `Strategy N`. -/
instance instAddCommGroupStrategy {N : ℕ} : AddCommGroup (Strategy N) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Real vector space structure on `Strategy N`. -/
instance instModuleRealStrategy {N : ℕ} : Module ℝ (Strategy N) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- The Nash bargaining objective `nashObjective p` is not concave on `{x | IsFeasible p x}` in
general (`arXiv:1611.04145v1`, Section III.A). Moreover, there exist network parameters and two
feasible strategies whose midpoint is also feasible and violates Jensen's concavity inequality. -/
theorem nashObjective_not_concave :
    ∃ (p : NetworkParams 1) (x₁ x₂ : Strategy 1),
      IsFeasible p x₁ ∧ IsFeasible p x₂ ∧
      IsFeasible p ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ∧
      nashObjective p ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) <
        (1 / 2 : ℝ) * nashObjective p x₁ + (1 / 2 : ℝ) * nashObjective p x₂ ∧
      ¬ ConcaveOn ℝ {x | IsFeasible p x} (nashObjective p) := by
  let p : NetworkParams 1 :=
    { T := 1, T_pos := by norm_num, θ₀ := 1 / 10, θ₀_pos := by norm_num,
      θ₀_total_lt := by norm_num, P₀s := 10, P₀s_pos := by norm_num,
      P₀r := 1, P₀r_pos := by norm_num, σSq := 1, σSq_pos := by norm_num,
      hSq := fun _ ↦ 10, hSq_pos := fun _ ↦ by norm_num,
      gSq := fun _ ↦ 1000, gSq_pos := fun _ ↦ by norm_num,
      η := 1 / 2, η_pos := by norm_num, η_lt_one := by norm_num,
      E₀ := 0, E₀_nonneg := by norm_num }
  let x₁ : Strategy 1 :=
    { ps1 := fun _ ↦ 1 / 10, ps0 := fun _ ↦ 10, pr := 1 / 10,
      α := fun _ ↦ 1 / 5, β := fun _ ↦ 1 / 10, γ := fun _ ↦ 7 / 10 }
  let x₂ : Strategy 1 :=
    { ps1 := fun _ ↦ 1, ps0 := fun _ ↦ 10, pr := 1 / 10,
      α := fun _ ↦ 4 / 5, β := fun _ ↦ 1 / 10, γ := fun _ ↦ 1 / 10 }
  let xm : Strategy 1 := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hlog : 0 < Real.log 101 := Real.log_pos (by norm_num)
  have hmax₁ : maxAlpha x₁ = 1 / 5 :=
    le_antisymm (maxAlpha_le_iff.mpr fun _ ↦ by norm_num [x₁]) (le_maxAlpha x₁ 0)
  have hmax₂ : maxAlpha x₂ = 4 / 5 :=
    le_antisymm (maxAlpha_le_iff.mpr fun _ ↦ by norm_num [x₂]) (le_maxAlpha x₂ 0)
  have hmaxm : maxAlpha xm = 1 / 2 := by
    apply le_antisymm (maxAlpha_le_iff.mpr fun _ ↦ by norm_num [xm, x₁, x₂])
    have h0 : xm.α 0 = 1 / 2 := by norm_num [xm, x₁, x₂]
    linarith [le_maxAlpha xm 0]
  have hcap₁ : pairCapacity p x₁ 0 = (1 / 10 : ℝ) * Real.log 101 := by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]
    have hs : x₁.β 0 * Real.log (1 + x₁.ps0 0 * p.hSq 0 / p.σSq) =
        (1 / 10 : ℝ) * Real.log 101 := by norm_num [x₁, p]
    have hr : x₁.γ 0 * Real.log (1 + x₁.pr * p.gSq 0 / p.σSq) =
        (7 / 10 : ℝ) * Real.log 101 := by norm_num [x₁, p]
    rw [hs, hr, min_eq_left (by linarith)]
  have hcap₂ : pairCapacity p x₂ 0 = (1 / 10 : ℝ) * Real.log 101 := by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]; norm_num [p, x₂]
  have hcapm : pairCapacity p xm 0 = (1 / 10 : ℝ) * Real.log 101 := by
    rw [pairCapacity_def, sourceRate_def, relayRate_def]
    have hs : xm.β 0 * Real.log (1 + xm.ps0 0 * p.hSq 0 / p.σSq) =
        (1 / 10 : ℝ) * Real.log 101 := by norm_num [xm, x₁, x₂, p]
    have hr : xm.γ 0 * Real.log (1 + xm.pr * p.gSq 0 / p.σSq) =
        (2 / 5 : ℝ) * Real.log 101 := by norm_num [xm, x₁, x₂, p]
    rw [hs, hr, min_eq_left (by linarith)]
  have hu₁ : sourceUtility p x₁ 0 = (5 / 51 : ℝ) * Real.log 101 := by
    rw [sourceUtility_def, hcap₁, sourceEnergy_def]; norm_num [x₁]; ring
  have hu₂ : sourceUtility p x₂ 0 = (1 / 18 : ℝ) * Real.log 101 := by
    rw [sourceUtility_def, hcap₂, sourceEnergy_def]; norm_num [x₂]; ring
  have hum : sourceUtility p xm 0 = (4 / 51 : ℝ) * Real.log 101 := by
    rw [sourceUtility_def, hcapm, sourceEnergy_def]; norm_num [xm, x₁, x₂]; ring
  have hUR₁ : relayUtility p x₁ = 3 / 100 := by
    rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def]; norm_num [p, x₁]
  have hUR₂ : relayUtility p x₂ = 399 / 100 := by
    rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def]; norm_num [p, x₂]
  have hURm : relayUtility p xm = 267 / 200 := by
    rw [relayUtility_def, harvestedEnergy_def, relayEnergyCost_def]; norm_num [p, xm, x₁, x₂]
  have hfeas₁ : IsFeasible p x₁ := by
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff, hmax₁, hUR₁]
    refine ⟨⟨fun _ ↦ by norm_num [x₁], fun _ ↦ by norm_num [x₁], fun _ ↦ by norm_num [x₁],
      by norm_num [x₁]⟩, fun _ ↦ by norm_num [p, x₁],
      ⟨fun _ ↦ ⟨by norm_num [x₁], by norm_num [p, x₁]⟩,
        fun _ ↦ ⟨by norm_num [x₁], by norm_num [p, x₁]⟩,
        ⟨by norm_num [x₁], by norm_num [p, x₁]⟩⟩,
      fun i ↦ by rw [Fin.eq_zero i, hu₁]; positivity, by norm_num⟩
  have hfeas₂ : IsFeasible p x₂ := by
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff, hmax₂, hUR₂]
    refine ⟨⟨fun _ ↦ by norm_num [x₂], fun _ ↦ by norm_num [x₂], fun _ ↦ by norm_num [x₂],
      by norm_num [x₂]⟩, fun _ ↦ by norm_num [p, x₂],
      ⟨fun _ ↦ ⟨by norm_num [x₂], by norm_num [p, x₂]⟩,
        fun _ ↦ ⟨by norm_num [x₂], by norm_num [p, x₂]⟩,
        ⟨by norm_num [x₂], by norm_num [p, x₂]⟩⟩,
      fun i ↦ by rw [Fin.eq_zero i, hu₂]; positivity, by norm_num⟩
  have hfeasm : IsFeasible p xm := by
    rw [isFeasible_iff, isTimeSplitting_iff, isQoSTime_iff, isPowerValid_iff, hmaxm, hURm]
    refine ⟨⟨fun _ ↦ by norm_num [xm, x₁, x₂], fun _ ↦ by norm_num [xm, x₁, x₂],
      fun _ ↦ by norm_num [xm, x₁, x₂], by norm_num [xm, x₁, x₂]⟩,
      fun _ ↦ by norm_num [p, xm, x₁, x₂],
      ⟨fun _ ↦ ⟨by norm_num [xm, x₁, x₂], by norm_num [p, xm, x₁, x₂]⟩,
        fun _ ↦ ⟨by norm_num [xm, x₁, x₂], by norm_num [p, xm, x₁, x₂]⟩,
        ⟨by norm_num [xm, x₁, x₂], by norm_num [p, xm, x₁, x₂]⟩⟩,
      fun i ↦ by rw [Fin.eq_zero i, hum]; positivity, by norm_num⟩
  have hobj_strict : nashObjective p xm <
      (1 / 2 : ℝ) * nashObjective p x₁ + (1 / 2 : ℝ) * nashObjective p x₂ := by
    rw [nashObjective_def, nashObjective_def, nashObjective_def, Fintype.prod_unique,
      Fintype.prod_unique, Fintype.prod_unique, Fin.default_eq_zero, hu₁, hu₂, hum,
      hUR₁, hUR₂, hURm]; linarith
  refine ⟨p, x₁, x₂, hfeas₁, hfeas₂, hfeasm, hobj_strict, fun ⟨_, hconc₂⟩ ↦ ?_⟩
  have hjensen := hconc₂ hfeas₁ hfeas₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  change (1 / 2 : ℝ) * nashObjective p x₁ + (1 / 2 : ℝ) * nashObjective p x₂ ≤
    nashObjective p xm at hjensen
  linarith

end

end

end Papers.arxiv_1611_04145
