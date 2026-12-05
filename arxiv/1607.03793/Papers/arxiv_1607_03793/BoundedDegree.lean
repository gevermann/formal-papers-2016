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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_1607_03793.Defs

/-!
# Bounded-Degree Evolving Directed Random Graphs: Definitions and API

Canonical definitions and foundational API under standard Lean axioms for the
bounded-degree evolving directed random-graph model and Flory-Stockmayer
step-polymerization specialization in Ivan Kryven, *Emergence of the giant
weak-component in directed random graphs with arbitrary degree distributions*
(`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main declarations

- `Papers.arxiv_1607_03793.meanEdges`, `inSpotFraction`, `outSpotFraction`,
  `evolvingJointMass`, `binomialNatPMF`, `evolvingDegreePMF`, `masterEqRHS`:
  Riccati mean-edge trajectory, spot-conversion fractions, binomial-mixture
  degree `PMF`, and differential-difference master-equation operator.
- `Papers.arxiv_1607_03793.quadCoeffA`, `quadCoeffB`, `quadCoeffC`,
  `criticalInFraction`, `criticalOutFraction`, `transitionTimeFromIn`,
  `transitionTimeFromOut`, `finiteTimeParamA1`, `finiteTimeParamA2`:
  phase-transition thresholds, critical times, and finite-time parameters.
- `Papers.arxiv_1607_03793.floryStockmayerPMF`, `floryAlphaCrit`, `floryRho`,
  `floryStoichRatio`, `floryBranchingCoeff`: three-species Flory-Stockmayer
  polymerization distribution and gelation parameters.

## Source correspondence

- `GWC.tex` lines 250-438 (`eq:mu0011`, `eq:mu1100`, `eq:0moment`, `eq:balance`,
  `eq:ode1000`, `eq:1000`, `eq:Usol`, `eq:u`): bounded-degree master equation,
  Riccati mean-edge trajectory, and binomial-mixture degree distribution.
- `GWC.tex` lines 441-599 (`eq:bounds`, `eq:mom2`, `eq:quad`, `eq:weakgiantx`,
  `eq:weakgianty`, `eq:criterion2`, `eq:momFlory`, `eq:cxcrit`, `eq:flo`, `eq:last`):
  critical spot-conversion fractions, transition times, finite-time criteria, and
  Flory-Stockmayer gelation parameters.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies
verified in `MasterEquation`, `PhaseTransition`, and `FloryStockmayer`. Here
`meanEdges` uses the corrected equal-bounds trajectory `ν₁₀ ^ 2 * t / (1 + ν₁₀ * t)`
when `ν₀₁ = ν₁₀`, and `floryStockmayerPMF` places mass on `(2, 0)`, `(0, 2)`, and
`(n, 0)` matching the two-group linear monomer specification and moment equations.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal

/-! ### Bounded-Degree Evolving Random Graph Process -/

/-- Exact mean edge density `μ(t)` solving `μ'(t) = (ν_{0,1} - μ(t))(ν_{1,0} - μ(t))`
with `μ(0) = 0`, covering both distinct and equal initial spot densities. -/
noncomputable def meanEdges (ν₀₁ ν₁₀ t : ℝ) : ℝ :=
  if ν₀₁ = ν₁₀ then
    ν₁₀ ^ 2 * t / (1 + ν₁₀ * t)
  else
    ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)))

theorem meanEdges_def (ν₀₁ ν₁₀ t : ℝ) :
    meanEdges ν₀₁ ν₁₀ t =
      if ν₀₁ = ν₁₀ then
        ν₁₀ ^ 2 * t / (1 + ν₁₀ * t)
      else
        ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) := by rfl

@[simp]
theorem meanEdges_zero (ν₀₁ ν₁₀ : ℝ) : meanEdges ν₀₁ ν₁₀ 0 = 0 := by
  by_cases h : ν₀₁ = ν₁₀
  · simp [meanEdges, h]
  · have hne : ν₀₁ - ν₁₀ ≠ 0 := sub_ne_zero.mpr h
    simp only [meanEdges, h, ↓reduceIte, zero_mul, Real.exp_zero, mul_one]
    field_simp
    ring

/-- Fraction `c_n(t) = μ(t) / ν_{1,0}` of initial in-spots converted into edges. -/
noncomputable def inSpotFraction (P : PMF (ℕ × ℕ)) (t : ℝ) : ℝ :=
  meanEdges (moment P 0 1) (moment P 1 0) t / moment P 1 0

theorem inSpotFraction_def (P : PMF (ℕ × ℕ)) (t : ℝ) :
    inSpotFraction P t = meanEdges (moment P 0 1) (moment P 1 0) t / moment P 1 0 := by rfl

/-- Fraction `c_k(t) = μ(t) / ν_{0,1}` of initial out-spots converted into edges. -/
noncomputable def outSpotFraction (P : PMF (ℕ × ℕ)) (t : ℝ) : ℝ :=
  meanEdges (moment P 0 1) (moment P 1 0) t / moment P 0 1

theorem outSpotFraction_def (P : PMF (ℕ × ℕ)) (t : ℝ) :
    outSpotFraction P t = meanEdges (moment P 0 1) (moment P 1 0) t / moment P 0 1 := by rfl

/-- Four-dimensional joint degree-and-bound probability mass `u(n, k, n_max, k_max, t)`
at time `t`. -/
noncomputable def evolvingJointMass (P : PMF (ℕ × ℕ))
    (n k nMax kMax : ℕ) (t : ℝ) : ℝ :=
  (nMax.choose n : ℝ) * (kMax.choose k : ℝ) *
    inSpotFraction P t ^ n * (1 - inSpotFraction P t) ^ (nMax - n) *
    outSpotFraction P t ^ k * (1 - outSpotFraction P t) ^ (kMax - k) *
    probMass P nMax kMax

theorem evolvingJointMass_def (P : PMF (ℕ × ℕ)) (n k nMax kMax : ℕ) (t : ℝ) :
    evolvingJointMass P n k nMax kMax t =
      (nMax.choose n : ℝ) * (kMax.choose k : ℝ) *
        inSpotFraction P t ^ n * (1 - inSpotFraction P t) ^ (nMax - n) *
        outSpotFraction P t ^ k * (1 - outSpotFraction P t) ^ (kMax - k) *
        probMass P nMax kMax := by rfl

/-- Right-hand side of the bounded-degree differential-difference master equation
for a vertex class `(nMax, kMax)`, guarding `n = 0` and `k = 0` boundaries. -/
def masterEqRHS (ν₀₁ ν₁₀ μ : ℝ) (nMax kMax : ℕ)
    (u : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  (if n = 0 then 0 else ((nMax : ℝ) - (n : ℝ) + 1) * (ν₀₁ - μ) * u (n - 1) k) +
  (if k = 0 then 0 else ((kMax : ℝ) - (k : ℝ) + 1) * (ν₁₀ - μ) * u n (k - 1)) -
  (((nMax : ℝ) - (n : ℝ)) * (ν₀₁ - μ) + ((kMax : ℝ) - (k : ℝ)) * (ν₁₀ - μ)) * u n k

theorem masterEqRHS_def (ν₀₁ ν₁₀ μ : ℝ) (nMax kMax : ℕ)
    (u : ℕ → ℕ → ℝ) (n k : ℕ) :
    masterEqRHS ν₀₁ ν₁₀ μ nMax kMax u n k =
      (if n = 0 then 0 else ((nMax : ℝ) - (n : ℝ) + 1) * (ν₀₁ - μ) * u (n - 1) k) +
      (if k = 0 then 0 else ((kMax : ℝ) - (k : ℝ) + 1) * (ν₁₀ - μ) * u n (k - 1)) -
      (((nMax : ℝ) - (n : ℝ)) * (ν₀₁ - μ) + ((kMax : ℝ) - (k : ℝ)) * (ν₁₀ - μ)) * u n k := by
  rfl

/-- Nonnegativity and upper bound `meanEdges ν₀₁ ν₁₀ t ≤ min ν₀₁ ν₁₀` for `t ≥ 0`. -/
theorem meanEdges_bounds {ν₀₁ ν₁₀ t : ℝ}
    (h₀₁ : 0 < ν₀₁) (h₁₀ : 0 < ν₁₀) (ht : 0 ≤ t) :
    0 ≤ meanEdges ν₀₁ ν₁₀ t ∧ meanEdges ν₀₁ ν₁₀ t ≤ min ν₀₁ ν₁₀ := by
  by_cases heq : ν₀₁ = ν₁₀
  · subst heq
    have hden : 0 < 1 + ν₀₁ * t := by positivity
    refine ⟨by simp only [meanEdges, ↓reduceIte]; positivity, ?_⟩
    rw [min_self]
    simp only [meanEdges, ↓reduceIte]
    rw [div_le_iff₀ hden]
    nlinarith
  · simp only [meanEdges, heq, ↓reduceIte]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hΔ : 0 < ν₁₀ - ν₀₁ := sub_pos.mpr hlt
      have hexp : 1 ≤ Real.exp (t * (ν₁₀ - ν₀₁)) := Real.one_le_exp (by positivity)
      have hden_pos : 0 < ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁ := by nlinarith
      have hval : ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) =
          ν₀₁ * ν₁₀ * (Real.exp (t * (ν₁₀ - ν₀₁)) - 1) /
            (ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁) := by
        have h1 : ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) ≠ 0 := by linarith
        have h2 : ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁ ≠ 0 := hden_pos.ne'
        field_simp
        ring
      rw [hval, min_eq_left hlt.le]
      have hnum_nonneg : 0 ≤ ν₀₁ * ν₁₀ * (Real.exp (t * (ν₁₀ - ν₀₁)) - 1) :=
        mul_nonneg (mul_nonneg h₀₁.le h₁₀.le) (sub_nonneg.mpr hexp)
      refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
      rw [div_le_iff₀ hden_pos]
      have hsub : ν₀₁ * (ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) - ν₀₁) -
          ν₀₁ * ν₁₀ * (Real.exp (t * (ν₁₀ - ν₀₁)) - 1) = ν₀₁ * (ν₁₀ - ν₀₁) := by ring
      linarith [mul_pos h₀₁ hΔ]
    · have hΔ : ν₁₀ - ν₀₁ < 0 := sub_neg.mpr hgt
      have hexp_le : Real.exp (t * (ν₁₀ - ν₀₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hΔ.le)
      have hexp_pos : 0 < Real.exp (t * (ν₁₀ - ν₀₁)) := Real.exp_pos _
      have hden_pos : 0 < ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) := by nlinarith
      have hval : ν₀₁ - ν₀₁ * (ν₀₁ - ν₁₀) / (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) =
          ν₀₁ * ν₁₀ * (1 - Real.exp (t * (ν₁₀ - ν₀₁))) /
            (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) := by
        have h1 : ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁)) ≠ 0 := hden_pos.ne'
        field_simp
        ring
      rw [hval, min_eq_right hgt.le]
      have hnum_nonneg : 0 ≤ ν₀₁ * ν₁₀ * (1 - Real.exp (t * (ν₁₀ - ν₀₁))) :=
        mul_nonneg (mul_nonneg h₀₁.le h₁₀.le) (sub_nonneg.mpr hexp_le)
      refine ⟨div_nonneg hnum_nonneg hden_pos.le, ?_⟩
      rw [div_le_iff₀ hden_pos]
      have hsub : ν₁₀ * (ν₀₁ - ν₁₀ * Real.exp (t * (ν₁₀ - ν₀₁))) -
          ν₀₁ * ν₁₀ * (1 - Real.exp (t * (ν₁₀ - ν₀₁))) =
          ν₁₀ * ((ν₀₁ - ν₁₀) * Real.exp (t * (ν₁₀ - ν₀₁))) := by ring
      linarith [mul_pos h₁₀ (mul_pos (sub_pos.mpr hgt) hexp_pos)]

private theorem sum_binomial_ennreal (nMax : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ i : Fin (nMax + 1),
      ENNReal.ofReal ((nMax.choose i.1 : ℝ) * p ^ i.1 * (1 - p) ^ (nMax - i.1))) = 1 := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hsum : (∑ i : Fin (nMax + 1),
      (nMax.choose i.1 : ℝ) * p ^ i.1 * (1 - p) ^ (nMax - i.1)) = 1 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (nMax.choose k : ℝ) * p ^ k * (1 - p) ^ (nMax - k))]
    calc
      (∑ k ∈ Finset.range (nMax + 1),
          (nMax.choose k : ℝ) * p ^ k * (1 - p) ^ (nMax - k))
          = ∑ k ∈ Finset.range (nMax + 1),
              p ^ k * (1 - p) ^ (nMax - k) * (nMax.choose k : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (p + (1 - p)) ^ nMax := (add_pow p (1 - p) nMax).symm
      _ = 1 := by simp
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, hsum, ENNReal.ofReal_one]

/-- Binomial `PMF` on `ℕ` supported on `{0, ..., nMax}` with parameter `p ∈ [0, 1]`. -/
noncomputable def binomialNatPMF (nMax : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    PMF ℕ :=
  (PMF.ofFintype
    (fun i : Fin (nMax + 1) ↦
      ENNReal.ofReal ((nMax.choose i.1 : ℝ) * p ^ i.1 * (1 - p) ^ (nMax - i.1)))
    (sum_binomial_ennreal nMax hp₀ hp₁)).map Fin.val

/-- Point mass of `binomialNatPMF` equals the exact binomial probability at every `k : ℕ`. -/
@[simp]
theorem toReal_binomialNatPMF_apply (nMax : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    (binomialNatPMF nMax hp₀ hp₁ k).toReal =
      (nMax.choose k : ℝ) * p ^ k * (1 - p) ^ (nMax - k) := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  rw [binomialNatPMF, PMF.map_apply]
  by_cases hk : k ≤ nMax
  · rw [tsum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · simp only [↓reduceIte, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (by positivity)
    · intro i hi
      have hne : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
  · simp only [tsum_fintype, PMF.ofFintype_apply]
    rw [Finset.sum_eq_zero (fun i _ ↦ by
      split_ifs with h
      · omega
      · rfl), ENNReal.toReal_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp

/-- Bivariate degree distribution `d(n, k, t) = ∑_{n_max, k_max} u(n, k, n_max, k_max, t)`
of the bounded-degree evolving random graph at time `t ≥ 0`. -/
noncomputable def evolvingDegreePMF (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    PMF (ℕ × ℕ) :=
  let b := meanEdges_bounds h₀₁ h₁₀ ht
  have hcn₀ : 0 ≤ inSpotFraction P t := div_nonneg b.1 h₁₀.le
  have hcn₁ : inSpotFraction P t ≤ 1 :=
    (div_le_one h₁₀).mpr (b.2.trans (min_le_right _ _))
  have hck₀ : 0 ≤ outSpotFraction P t := div_nonneg b.1 h₀₁.le
  have hck₁ : outSpotFraction P t ≤ 1 :=
    (div_le_one h₀₁).mpr (b.2.trans (min_le_left _ _))
  P.bind fun m ↦
    (binomialNatPMF m.1 hcn₀ hcn₁).bind fun n ↦
      (binomialNatPMF m.2 hck₀ hck₁).map fun k ↦ (n, k)

/-! ### Phase-Transition Thresholds and Flory-Stockmayer Parameters -/

/-- Quadratic coefficient `a = (ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0}) - ν_{1,1}^2`. -/
noncomputable def quadCoeffA (P : PMF (ℕ × ℕ)) : ℝ :=
  moment P 0 1 * moment P 1 0 - moment P 0 2 * moment P 1 0 - moment P 1 1 ^ 2 -
    moment P 0 1 * moment P 2 0 + moment P 0 2 * moment P 2 0

theorem quadCoeffA_def (P : PMF (ℕ × ℕ)) :
    quadCoeffA P =
      moment P 0 1 * moment P 1 0 - moment P 0 2 * moment P 1 0 - moment P 1 1 ^ 2 -
        moment P 0 1 * moment P 2 0 + moment P 0 2 * moment P 2 0 := by rfl

/-- Linear coefficient `b = 2 ν_{0,1} ν_{1,1}` in the quadratic criterion on `c_n`. -/
noncomputable def quadCoeffB (P : PMF (ℕ × ℕ)) : ℝ :=
  2 * moment P 0 1 * moment P 1 1

theorem quadCoeffB_def (P : PMF (ℕ × ℕ)) :
    quadCoeffB P = 2 * moment P 0 1 * moment P 1 1 := by rfl

/-- Constant coefficient `c = -ν_{0,1}^2` in the quadratic criterion on `c_n`. -/
noncomputable def quadCoeffC (P : PMF (ℕ × ℕ)) : ℝ :=
  -(moment P 0 1 ^ 2)

theorem quadCoeffC_def (P : PMF (ℕ × ℕ)) :
    quadCoeffC P = -(moment P 0 1 ^ 2) := by rfl

/-- Critical in-spot conversion fraction
`c_{n,critical} = ν_{0,1} / (ν_{1,1} + √((ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0})))`. -/
noncomputable def criticalInFraction (P : PMF (ℕ × ℕ)) : ℝ :=
  moment P 0 1 /
    (moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))

theorem criticalInFraction_def (P : PMF (ℕ × ℕ)) :
    criticalInFraction P =
      moment P 0 1 /
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) := by rfl

/-- Critical out-spot conversion fraction
`c_{k,critical} = ν_{1,0} / (ν_{1,1} + √((ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0})))`. -/
noncomputable def criticalOutFraction (P : PMF (ℕ × ℕ)) : ℝ :=
  moment P 1 0 /
    (moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)))

theorem criticalOutFraction_def (P : PMF (ℕ × ℕ)) :
    criticalOutFraction P =
      moment P 1 0 /
        (moment P 1 1 +
          Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0))) := by rfl

/-- Time `t` for a given in-spot conversion fraction `c_n` when `ν_{1,0} ≠ ν_{0,1}`. -/
noncomputable def transitionTimeFromIn (ν₀₁ ν₁₀ cₙ : ℝ) : ℝ :=
  Real.log (((1 - cₙ) * ν₀₁) / (ν₀₁ - cₙ * ν₁₀)) / (ν₁₀ - ν₀₁)

theorem transitionTimeFromIn_def (ν₀₁ ν₁₀ cₙ : ℝ) :
    transitionTimeFromIn ν₀₁ ν₁₀ cₙ =
      Real.log (((1 - cₙ) * ν₀₁) / (ν₀₁ - cₙ * ν₁₀)) / (ν₁₀ - ν₀₁) := by rfl

/-- Time `t` for a given out-spot conversion fraction `c_k` when `ν_{1,0} ≠ ν_{0,1}`. -/
noncomputable def transitionTimeFromOut (ν₀₁ ν₁₀ cₖ : ℝ) : ℝ :=
  Real.log ((ν₁₀ - cₖ * ν₀₁) / ((1 - cₖ) * ν₁₀)) / (ν₁₀ - ν₀₁)

theorem transitionTimeFromOut_def (ν₀₁ ν₁₀ cₖ : ℝ) :
    transitionTimeFromOut ν₀₁ ν₁₀ cₖ =
      Real.log ((ν₁₀ - cₖ * ν₀₁) / ((1 - cₖ) * ν₁₀)) / (ν₁₀ - ν₀₁) := by rfl

/-- Parameter `A_1 = (ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0}) - (ν_{1,1} - ν_{0,1})^2`
at the `c_n = 1` boundary (`ν_{0,1} ≥ ν_{1,0}`). -/
noncomputable def finiteTimeParamA1 (P : PMF (ℕ × ℕ)) : ℝ :=
  (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) -
    (moment P 1 1 - moment P 0 1) ^ 2

theorem finiteTimeParamA1_def (P : PMF (ℕ × ℕ)) :
    finiteTimeParamA1 P =
      (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) -
        (moment P 1 1 - moment P 0 1) ^ 2 := by rfl

/-- Parameter `A_2 = (ν_{0,2} - ν_{0,1})(ν_{2,0} - ν_{1,0}) - (ν_{1,1} - ν_{1,0})^2`
at the `c_k = 1` boundary (`ν_{0,1} ≤ ν_{1,0}`). -/
noncomputable def finiteTimeParamA2 (P : PMF (ℕ × ℕ)) : ℝ :=
  (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) -
    (moment P 1 1 - moment P 1 0) ^ 2

theorem finiteTimeParamA2_def (P : PMF (ℕ × ℕ)) :
    finiteTimeParamA2 P =
      (moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0) -
        (moment P 1 1 - moment P 1 0) ^ 2 := by rfl

private def florySpeciesPoint (n : ℕ) : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩ => (0, 2)
  | ⟨_ + 2, _⟩ => (n, 0)

private noncomputable def florySpeciesWeight (f₁ f₂ f₃ : ℝ) : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal f₁
  | ⟨1, _⟩ => ENNReal.ofReal f₂
  | ⟨_ + 2, _⟩ => ENNReal.ofReal f₃

private theorem sum_florySpeciesWeight {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    (∑ i : Fin 3, florySpeciesWeight f₁ f₂ f₃ i) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [florySpeciesWeight]
  rw [← ENNReal.ofReal_add hf₁ hf₂, ← ENNReal.ofReal_add (add_nonneg hf₁ hf₂) hf₃,
    hsum, ENNReal.ofReal_one]

/-- Initial degree-bound distribution for the three-species Flory-Stockmayer
step-polymerization mixture: linear `A_2` monomers `(2, 0)` with fraction `f₁`,
linear `B_2` monomers `(0, 2)` with fraction `f₂`, and branched `A_n` monomers
`(n, 0)` with fraction `f₃`. -/
noncomputable def floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1)
    (n : ℕ) : PMF (ℕ × ℕ) :=
  (PMF.ofFintype (florySpeciesWeight f₁ f₂ f₃)
    (sum_florySpeciesWeight hf₁ hf₂ hf₃ hsum)).map (florySpeciesPoint n)

/-- Point mass of `floryStockmayerPMF` at any `(a, b) : ℕ × ℕ`. -/
theorem probMass_floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1)
    (n a b : ℕ) :
    probMass (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) a b =
      (if (a, b) = (2, 0) then f₁ else 0) +
      (if (a, b) = (0, 2) then f₂ else 0) +
      (if (a, b) = (n, 0) then f₃ else 0) := by
  simp only [probMass_apply, floryStockmayerPMF, PMF.map_apply, tsum_fintype,
    Fin.sum_univ_three, PMF.ofFintype_apply]
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨by dsimp [florySpeciesWeight]; split_ifs <;> simp,
        by dsimp [florySpeciesWeight]; split_ifs <;> simp⟩)
      (by dsimp [florySpeciesWeight]; split_ifs <;> simp),
    ENNReal.toReal_add
      (by dsimp [florySpeciesWeight]; split_ifs <;> simp)
      (by dsimp [florySpeciesWeight]; split_ifs <;> simp)]
  congr 1
  · congr 1
    · dsimp [florySpeciesPoint, florySpeciesWeight]
      by_cases h : (a, b) = (2, 0) <;> simp [h, ENNReal.toReal_ofReal hf₁]
    · dsimp [florySpeciesPoint, florySpeciesWeight]
      by_cases h : (a, b) = (0, 2) <;> simp [h, ENNReal.toReal_ofReal hf₂]
  · dsimp [florySpeciesPoint, florySpeciesWeight]
    by_cases h : (a, b) = (n, 0) <;> simp [h, ENNReal.toReal_ofReal hf₃]

/-- Point mass of `evolvingDegreePMF P` equals the marginal sum of `evolvingJointMass P`. -/
theorem probMass_evolvingDegreePMF (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (n k : ℕ) :
    probMass (evolvingDegreePMF P h₁₀ h₀₁ ht) n k =
      ∑' m : ℕ × ℕ, evolvingJointMass P n k m.1 m.2 t := by
  let b := meanEdges_bounds h₀₁ h₁₀ ht
  have hcn₀ : 0 ≤ inSpotFraction P t := div_nonneg b.1 h₁₀.le
  have hcn₁ : inSpotFraction P t ≤ 1 :=
    (div_le_one h₁₀).mpr (b.2.trans (min_le_right _ _))
  have hck₀ : 0 ≤ outSpotFraction P t := div_nonneg b.1 h₀₁.le
  have hck₁ : outSpotFraction P t ≤ 1 :=
    (div_le_one h₀₁).mpr (b.2.trans (min_le_left _ _))
  have hinner : ∀ m : ℕ × ℕ,
      (((binomialNatPMF m.1 hcn₀ hcn₁).bind fun n' ↦
        (binomialNatPMF m.2 hck₀ hck₁).map fun k' ↦ (n', k')) (n, k)) =
        binomialNatPMF m.1 hcn₀ hcn₁ n * binomialNatPMF m.2 hck₀ hck₁ k := fun m ↦ by
    rw [PMF.bind_apply, tsum_eq_single n]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single k]
      · simp
      · intro k' hk'; simp [hk'.symm]
    · intro n' hn'
      have h0 : ((binomialNatPMF m.2 hck₀ hck₁).map fun k' ↦ (n', k')) (n, k) = 0 := by
        rw [PMF.map_apply]
        simp [hn'.symm]
      simp [h0]
  have hval : evolvingDegreePMF P h₁₀ h₀₁ ht (n, k) =
      ∑' m : ℕ × ℕ, P m *
        (binomialNatPMF m.1 hcn₀ hcn₁ n * binomialNatPMF m.2 hck₀ hck₁ k) := by
    simp only [evolvingDegreePMF, PMF.bind_apply, hinner]
  simp only [probMass_apply, hval]
  rw [ENNReal.tsum_toReal_eq fun m ↦ ENNReal.mul_ne_top (P.apply_ne_top m)
    (ENNReal.mul_ne_top ((binomialNatPMF m.1 hcn₀ hcn₁).apply_ne_top n)
      ((binomialNatPMF m.2 hck₀ hck₁).apply_ne_top k))]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_binomialNatPMF_apply, toReal_binomialNatPMF_apply]
  simp only [evolvingJointMass_def, probMass_apply]
  ring

/-- Flory critical branching threshold `α_c = 1 / (n - 1)` for `n`-functional monomers. -/
noncomputable def floryAlphaCrit (n : ℕ) : ℝ :=
  1 / ((n : ℝ) - 1)

theorem floryAlphaCrit_def (n : ℕ) : floryAlphaCrit n = 1 / ((n : ℝ) - 1) := by rfl

/-- Fraction `ρ = n f₃ / (2 f₁ + n f₃)` of `A`-groups belonging to branched monomers. -/
noncomputable def floryRho (f₁ f₃ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * f₃ / (2 * f₁ + (n : ℝ) * f₃)

theorem floryRho_def (f₁ f₃ : ℝ) (n : ℕ) :
    floryRho f₁ f₃ n = (n : ℝ) * f₃ / (2 * f₁ + (n : ℝ) * f₃) := by rfl

/-- Stoichiometric ratio `r = (2 f₁ + n f₃) / (2 f₂)` of initial `A`-groups to `B`-groups. -/
noncomputable def floryStoichRatio (f₁ f₂ f₃ : ℝ) (n : ℕ) : ℝ :=
  (2 * f₁ + (n : ℝ) * f₃) / (2 * f₂)

theorem floryStoichRatio_def (f₁ f₂ f₃ : ℝ) (n : ℕ) :
    floryStoichRatio f₁ f₂ f₃ n = (2 * f₁ + (n : ℝ) * f₃) / (2 * f₂) := by rfl

/-- Flory branching coefficient `α = p_A^2 r (α_c + ρ - α_c ρ)`. -/
def floryBranchingCoeff (pA r αc ρ : ℝ) : ℝ :=
  pA ^ 2 * r * (αc + ρ - αc * ρ)

theorem floryBranchingCoeff_def (pA r αc ρ : ℝ) :
    floryBranchingCoeff pA r αc ρ = pA ^ 2 * r * (αc + ρ - αc * ρ) := by rfl

end Papers.arxiv_1607_03793
