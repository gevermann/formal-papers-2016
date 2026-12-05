module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.FreeEnergyImplicit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Single-Phase Domains, Mean Occupation, and Equation of State (`arXiv:1610.01845v4`)

Formalization of single-phase points and domains, phase coexistence, openness and smoothness of the
single-phase set, strict monotonicity of `ȳ` and `n̄`, limiting pressure, and the equation of state
from Section 2.3 of Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a
Curie-Weiss system with binary interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Single-phase points, domains, and phase coexistence**:
  `IsSinglePhasePoint`, `singlePhaseSet`, `IsSinglePhaseDomain`, `IsPhaseCoexistencePoint`,
  `not_isSinglePhasePoint_of_isPhaseCoexistencePoint`,
  `exists_ne_prodCellGibbs_of_isPhaseCoexistencePoint`, `optimalY`, `cellOccupationLaw`,
  `thermodynamicPhase`.
- **Openness, smoothness, and monotonicity**:
  `isOpen_singlePhaseSet`, `isSinglePhaseDomain_connectedComponentIn`,
  `contDiffOn_optimalY`, `isOpen_slice_of_isOpen`, `contDiffOn_optimalY_slice`,
  `hasDerivAt_optimalY_slice`, `pos_deriv_optimalY_slice`, `strictMonoOn_optimalY_slice`.
- **Mean occupation, limiting pressure, and equation of state**:
  `meanOccupation`, `meanOccupation_eq_div_singleCellZ`, `meanOccupation_eq_optimalY_div`,
  `strictMonoOn_meanOccupation_slice`, `contDiffOn_meanOccupation_slice`,
  `isOpen_image_meanOccupation_slice`, `chemicalPotentialOfDensity`,
  `chemicalPotentialOfDensity_meanOccupation`, `meanOccupation_chemicalPotentialOfDensity`,
  `strictMonoOn_chemicalPotentialOfDensity`, `contDiffOn_chemicalPotentialOfDensity`,
  `limitingPressure`, `contDiffOn_limitingPressure`, `equationOfState`,
  `contDiffOn_equationOfState`, `equationOfState_meanOccupation`.

## Source correspondence

- `Dobush_cor.tex` (Section 2.3):
  - Definition 2.1 (lines 486–495) and Eqs. `(2.21)`–`(2.22)`: `IsSinglePhasePoint`,
    `singlePhaseSet`, `IsSinglePhaseDomain`, `cellOccupationLaw`, `thermodynamicPhase`.
  - Proposition 2.3 (lines 638–652) and Eq. `(2.25)`: `isOpen_singlePhaseSet`,
    `contDiffOn_optimalY`, `strictMonoOn_optimalY_slice`.
  - Eqs. `(2.26)`, `(2.27)`, and `(2.28)`: `meanOccupation`, `chemicalPotentialOfDensity`,
    `limitingPressure`, `equationOfState`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Single-phase domains and phase coexistence -/

/-- `(p, μ)` is a single-phase point if `p > 0` and `y ↦ E(y, p, μ)` has a unique global
maximizer `ȳ` with strictly negative second derivative `E₂(ȳ, p, μ) < 0`. -/
@[expose]
def IsSinglePhasePoint (a v p μ : ℝ) : Prop :=
  0 < p ∧ ∃ y : ℝ,
    IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y ∧
    (∀ y' : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y' → y' = y) ∧
    freeEnergyDeriv₂ a v y p μ < 0

@[simp, grind =]
theorem isSinglePhasePoint_iff (a v p μ : ℝ) :
    IsSinglePhasePoint a v p μ ↔ 0 < p ∧ ∃ y : ℝ,
      IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y ∧
      (∀ y' : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y' → y' = y) ∧
      freeEnergyDeriv₂ a v y p μ < 0 := Iff.rfl

/-- Set of all single-phase parameter pairs `(p, μ) ∈ ℝ × ℝ`. -/
@[expose]
def singlePhaseSet (a v : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | IsSinglePhasePoint a v q.1 q.2}

/-- Unfolding formula for `singlePhaseSet`. -/
theorem singlePhaseSet_def (a v : ℝ) :
    singlePhaseSet a v = {q : ℝ × ℝ | IsSinglePhasePoint a v q.1 q.2} := rfl

@[simp, grind =]
theorem mem_singlePhaseSet {a v : ℝ} {q : ℝ × ℝ} :
    q ∈ singlePhaseSet a v ↔ IsSinglePhasePoint a v q.1 q.2 := Iff.rfl

/-- `R ⊆ ℝ × ℝ` is a single-phase domain if it is open, nonempty, connected, and contained in
`singlePhaseSet a v`. -/
@[expose]
def IsSinglePhaseDomain (a v : ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  IsOpen R ∧ R.Nonempty ∧ IsConnected R ∧ R ⊆ singlePhaseSet a v

@[simp, grind =]
theorem isSinglePhaseDomain_iff (a v : ℝ) (R : Set (ℝ × ℝ)) :
    IsSinglePhaseDomain a v R ↔
      IsOpen R ∧ R.Nonempty ∧ IsConnected R ∧ R ⊆ singlePhaseSet a v := Iff.rfl

/-- `(p, μ)` is a phase-coexistence point if `p > 0` and `y ↦ E(y, p, μ)` admits at least two
distinct global maximizers. -/
@[expose]
def IsPhaseCoexistencePoint (a v p μ : ℝ) : Prop :=
  0 < p ∧ ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧
    IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₁ ∧
    IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₂

@[simp, grind =]
theorem isPhaseCoexistencePoint_iff (a v p μ : ℝ) :
    IsPhaseCoexistencePoint a v p μ ↔ 0 < p ∧ ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₁ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₂ := Iff.rfl

/-- No phase-coexistence point can be a single-phase point. -/
theorem not_isSinglePhasePoint_of_isPhaseCoexistencePoint {a v p μ : ℝ}
    (h : IsPhaseCoexistencePoint a v p μ) : ¬ IsSinglePhasePoint a v p μ := by
  rintro ⟨_, y, _, huniq, _⟩
  rcases h with ⟨_, y₁, y₂, hne, hy₁, hy₂⟩
  exact hne ((huniq y₁ hy₁).trans (huniq y₂ hy₂).symm)

/-- A phase-coexistence point yields two distinct infinite-product Gibbs phases `prodCellGibbs`. -/
theorem exists_ne_prodCellGibbs_of_isPhaseCoexistencePoint {a v p μ : ℝ}
    (ha : 0 < a) (hv : 0 < v) (h : IsPhaseCoexistencePoint a v p μ) :
    ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₁ ∧
      IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y₂ ∧
      prodCellGibbs a v y₁ p μ ≠ prodCellGibbs a v y₂ p μ := by
  rcases h with ⟨hp, y₁, y₂, hne, hy₁, hy₂⟩
  refine ⟨y₁, y₂, hne, hy₁, hy₂, fun heq ↦ hne ?_⟩
  exact injOn_prodCellGibbs ha hv hp μ trivial trivial heq

/-- Canonical global maximizer `ȳ(p, μ)` of `y ↦ E(y, p, μ)` (totalized to `0` if none exists). -/
@[expose]
def optimalY (a v p μ : ℝ) : ℝ := by
  classical
  exact if h : ∃ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y then
    Classical.choose h
  else 0

/-- Unfolding formula for `optimalY`. -/
theorem optimalY_def (a v p μ : ℝ) :
    optimalY a v p μ = by
      classical
      exact if h : ∃ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y then
        Classical.choose h else 0 := rfl

/-- `optimalY a v p μ` is a global maximizer of `y ↦ E(y, p, μ)` for `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem optimalY_isMaxOn {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p) (μ : ℝ) :
    IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ (optimalY a v p μ) := by
  classical
  have hex := exists_isMaxOn_freeEnergy ha hv hp μ
  rw [optimalY_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- `optimalY a v p μ` is a global maximizer at any single-phase point. -/
theorem optimalY_isMaxOn_of_isSinglePhasePoint {a v p μ : ℝ}
    (h : IsSinglePhasePoint a v p μ) :
    IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ (optimalY a v p μ) := by
  classical
  rcases h with ⟨_, y, hy, _, _⟩
  have hex : ∃ y, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y := ⟨y, hy⟩
  rw [optimalY_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Any global maximizer at a single-phase point equals `optimalY a v p μ`. -/
theorem eq_optimalY_of_isMaxOn {a v p μ y' : ℝ} (h : IsSinglePhasePoint a v p μ)
    (hy' : IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y') : y' = optimalY a v p μ := by
  have hmax := optimalY_isMaxOn_of_isSinglePhasePoint h
  rcases h with ⟨_, y, _, huniq, _⟩
  exact (huniq y' hy').trans (huniq _ hmax).symm

/-- `E₁(ȳ(p, μ), p, μ) = 0` for `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem freeEnergyDeriv₁_optimalY_eq_zero {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) : freeEnergyDeriv₁ a v (optimalY a v p μ) p μ = 0 :=
  freeEnergyDeriv₁_eq_zero_of_isMaxOn hv (mul_pos (lt_trans zero_lt_one ha) hp).le
    (optimalY_isMaxOn ha hv hp μ)

/-- `E₁(ȳ(p, μ), p, μ) = 0` at any single-phase point. -/
theorem freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint {a v p μ : ℝ} (ha : 0 < a)
    (hv : 0 ≤ v) (h : IsSinglePhasePoint a v p μ) :
    freeEnergyDeriv₁ a v (optimalY a v p μ) p μ = 0 :=
  freeEnergyDeriv₁_eq_zero_of_isMaxOn hv (mul_pos ha h.1).le
    (optimalY_isMaxOn_of_isSinglePhasePoint h)

/-- `E₂(ȳ(p, μ), p, μ) < 0` at any single-phase point. -/
theorem freeEnergyDeriv₂_optimalY_lt_zero {a v p μ : ℝ} (h : IsSinglePhasePoint a v p μ) :
    freeEnergyDeriv₂ a v (optimalY a v p μ) p μ < 0 := by
  have hmax := optimalY_isMaxOn_of_isSinglePhasePoint h
  rcases h with ⟨_, y, _, huniq, hE2⟩
  rwa [huniq _ hmax]

/-- Strict positivity `0 < optimalY a v p μ` for `1 < a`, `0 < v`, `0 < p`. -/
theorem optimalY_pos {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p) (μ : ℝ) :
    0 < optimalY a v p μ :=
  pos_of_freeEnergyDeriv₁_eq_zero (lt_trans zero_lt_one ha) hv hp
    (freeEnergyDeriv₁_optimalY_eq_zero ha hv.le hp μ)

/-- Strict positivity `0 < optimalY a v p μ` at any single-phase point for `0 < a`, `0 < v`. -/
theorem optimalY_pos_of_isSinglePhasePoint {a v p μ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (h : IsSinglePhasePoint a v p μ) : 0 < optimalY a v p μ :=
  pos_of_freeEnergyDeriv₁_eq_zero ha hv h.1
    (freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint ha hv.le h)

/-- Single-cell occupation probability measure `Q_{p, μ}` at `ȳ(p, μ)`. -/
@[expose]
def cellOccupationLaw (a v p μ : ℝ) : Measure ℕ :=
  singleCellGibbs a v (optimalY a v p μ) p μ

/-- Unfolding formula for `cellOccupationLaw`. -/
theorem cellOccupationLaw_def (a v p μ : ℝ) :
    cellOccupationLaw a v p μ = singleCellGibbs a v (optimalY a v p μ) p μ := rfl

/-- `cellOccupationLaw a v p μ` is a probability measure for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem isProbabilityMeasure_cellOccupationLaw {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hp : 0 < p) (μ : ℝ) : IsProbabilityMeasure (cellOccupationLaw a v p μ) := by
  rw [cellOccupationLaw_def]; exact isProbabilityMeasure_singleCellGibbs ha hv hp _ μ

/-- Infinite-product thermodynamic phase `𝐐_{p, μ}` at `ȳ(p, μ)`. -/
@[expose]
def thermodynamicPhase (a v p μ : ℝ) : Measure (ℕ → ℕ) :=
  prodCellGibbs a v (optimalY a v p μ) p μ

/-- Unfolding formula for `thermodynamicPhase`. -/
theorem thermodynamicPhase_def (a v p μ : ℝ) :
    thermodynamicPhase a v p μ = prodCellGibbs a v (optimalY a v p μ) p μ := rfl

/-- `thermodynamicPhase a v p μ` is a probability measure for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem isProbabilityMeasure_thermodynamicPhase {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hp : 0 < p) (μ : ℝ) : IsProbabilityMeasure (thermodynamicPhase a v p μ) := by
  rw [thermodynamicPhase_def]; exact isProbabilityMeasure_prodCellGibbs ha hv hp _ μ

/-! ### 2. Openness, smoothness, and monotonicity on single-phase domains -/

private lemma exists_nhds_implicit_optimalY {a v p₀ μ₀ : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    (hq₀ : (p₀, μ₀) ∈ singlePhaseSet a v) :
    ∃ U₁ U₂ : Set ℝ, ∃ yBar : ℝ × ℝ → ℝ,
      IsOpen U₁ ∧ IsOpen U₂ ∧ p₀ ∈ U₁ ∧ μ₀ ∈ U₂ ∧
      U₁ ×ˢ U₂ ⊆ singlePhaseSet a v ∧ ContDiffOn ℝ ⊤ yBar (U₁ ×ˢ U₂) ∧
      (∀ p ∈ U₁, ∀ μ ∈ U₂, optimalY a v p μ = yBar (p, μ)) ∧
      ∀ p ∈ U₁, ∀ μ ∈ U₂, HasDerivAt (fun t ↦ yBar (p, t))
        (-(1 / freeEnergyDeriv₂ a v (yBar (p, μ)) p μ) *
          deriv (fun t ↦ freeEnergyDeriv₁ a v (yBar (p, μ)) p t) μ) μ := by
  rw [mem_singlePhaseSet] at hq₀
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hp₀ : 0 < p₀ := hq₀.1
  let y₀ : ℝ := optimalY a v p₀ μ₀
  have hy₀_max : IsMaxOn (fun t ↦ freeEnergy a v t p₀ μ₀) Set.univ y₀ :=
    optimalY_isMaxOn_of_isSinglePhasePoint hq₀
  have hE1 : freeEnergyDeriv₁ a v y₀ p₀ μ₀ = 0 :=
    freeEnergyDeriv₁_optimalY_eq_zero ha hv hp₀ μ₀
  have hE2_lt : freeEnergyDeriv₂ a v y₀ p₀ μ₀ < 0 := freeEnergyDeriv₂_optimalY_lt_zero hq₀
  obtain ⟨D₁, D₂, D₃, yBar, hD₁, hD₂, hD₃, hy₀_D1, hμ₀_D2, hp₀_D3, hD₃_Ioi, hyBar_cd,
      hyBar_cont, hyBar_self, hyBar_maps, hzero_set, hyBar_deriv⟩ :=
    exists_real_implicit_y ha0 hv hp₀ hE1 hE2_lt.ne
  obtain ⟨r₃₀, hr₃₀, hr₃₀_ball⟩ := Metric.isOpen_iff.mp hD₃ p₀ hp₀_D3
  obtain ⟨r₂₀, hr₂₀, hr₂₀_ball⟩ := Metric.isOpen_iff.mp hD₂ μ₀ hμ₀_D2
  let r₃' : ℝ := min r₃₀ (p₀ / 2)
  let r₂' : ℝ := min r₂₀ 1
  have hr₃' : 0 < r₃' := lt_min hr₃₀ (half_pos hp₀)
  have hr₂' : 0 < r₂' := lt_min hr₂₀ zero_lt_one
  let B₃ : Set ℝ := Metric.ball p₀ r₃'
  let B₂ : Set ℝ := Metric.ball μ₀ r₂'
  let K : Set (ℝ × ℝ) := Set.Icc (p₀ / 2) (3 * p₀ / 2) ×ˢ Set.Icc (μ₀ - 1) (μ₀ + 1)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_pos : ∀ q ∈ K, 0 < q.1 := fun q hq ↦ by linarith [hq.1.1]
  have hB_sub_K : B₃ ×ˢ B₂ ⊆ K := fun ⟨p, μ⟩ ⟨hp, hμ⟩ ↦ by
    have hp1 : |p - p₀| < p₀ / 2 :=
      (by simpa [Real.dist_eq] using Metric.mem_ball.mp hp : |p - p₀| < r₃').trans_le
        (min_le_right _ _)
    have hμ1 : |μ - μ₀| < 1 :=
      (by simpa [Real.dist_eq] using Metric.mem_ball.mp hμ : |μ - μ₀| < r₂').trans_le
        (min_le_right _ _)
    exact ⟨⟨by linarith [(abs_lt.mp hp1).1], by linarith [(abs_lt.mp hp1).2]⟩,
      ⟨by linarith [(abs_lt.mp hμ1).1], by linarith [(abs_lt.mp hμ1).2]⟩⟩
  have hB_sub_D : B₃ ×ˢ B₂ ⊆ D₃ ×ˢ D₂ := fun ⟨p, μ⟩ ⟨hp, hμ⟩ ↦
    ⟨hr₃₀_ball (Metric.ball_subset_ball (min_le_left _ _) hp),
      hr₂₀_ball (Metric.ball_subset_ball (min_le_left _ _) hμ)⟩
  obtain ⟨c, hc, C, hquad⟩ := exists_uniform_quadratic_bound_freeEnergy ha hv hK_compact hK_pos
  let E₀ : ℝ := freeEnergy a v y₀ p₀ μ₀
  let R : ℝ := max (|y₀| + 1) (Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) + 1)
  have hR_y₀ : |y₀| < R := by
    have : |y₀| + 1 ≤ R := le_max_left _ _
    linarith
  have hR_quad : -c * R ^ 2 + C < E₀ - 1 := by
    have hs : Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) < R := by
      have : Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) + 1 ≤ R := le_max_right _ _
      linarith
    have hs_nn : 0 ≤ Real.sqrt (max 0 ((C - (E₀ - 1)) / c)) := Real.sqrt_nonneg _
    have hsq : max 0 ((C - (E₀ - 1)) / c) < R ^ 2 := by
      calc max 0 ((C - (E₀ - 1)) / c) = (Real.sqrt (max 0 ((C - (E₀ - 1)) / c))) ^ 2 :=
            (Real.sq_sqrt (le_max_left _ _)).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith) hs
    have hdiv : (C - (E₀ - 1)) / c < R ^ 2 := (le_max_right _ _).trans_lt hsq
    nlinarith [(div_lt_iff₀ hc).mp hdiv]
  let L : Set ℝ := Set.Icc (-R) R \ D₁
  have hL_compact : IsCompact L := isCompact_Icc.diff hD₁
  have hL_sub : ∃ η > 0, ∃ U_L : Set (ℝ × ℝ), IsOpen U_L ∧ (p₀, μ₀) ∈ U_L ∧
      ∀ q ∈ U_L, ∀ y ∈ L, freeEnergy a v y q.1 q.2 < E₀ - η := by
    by_cases hL_ne : L.Nonempty
    · have hE_cont0 : ContinuousOn (fun y ↦ freeEnergy a v y p₀ μ₀) L :=
        (contDiffOn_freeEnergy ha0.le hv).continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun _ _ ↦ ⟨trivial, hp₀, trivial⟩
      obtain ⟨y_star, hy_star, hmax_L⟩ := hL_compact.exists_isMaxOn hL_ne hE_cont0
      have hy_star_ne : y_star ≠ y₀ := fun heq ↦ hy_star.2 (heq ▸ hy₀_D1)
      have hy_star_lt : freeEnergy a v y_star p₀ μ₀ < E₀ :=
        lt_of_le_of_ne (hy₀_max trivial) fun heq ↦ hy_star_ne
          ((hq₀.2.choose_spec.2.1 y_star fun t ht ↦ (hy₀_max ht).trans_eq heq.symm).trans
            (hq₀.2.choose_spec.2.1 y₀ hy₀_max).symm)
      let η : ℝ := (E₀ - freeEnergy a v y_star p₀ μ₀) / 2
      have hη : 0 < η := half_pos (sub_pos.mpr hy_star_lt)
      have hE_cont : ContinuousOn (fun qy : (ℝ × ℝ) × ℝ ↦ freeEnergy a v qy.2 qy.1.1 qy.1.2)
          ((Set.Ioi 0 ×ˢ Set.univ) ×ˢ Set.univ) :=
        (contDiffOn_freeEnergy ha0.le hv).continuousOn.comp
          (continuous_snd.continuousOn.prodMk
            ((continuous_fst.comp continuous_fst).continuousOn.prodMk
              (continuous_snd.comp continuous_fst).continuousOn))
          fun qy hqy ↦ ⟨trivial, hqy.1.1, trivial⟩
      have hopen_set : IsOpen ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
      have hcover : ∀ y ∈ L, ∃ W : Set (ℝ × ℝ), ∃ V : Set ℝ,
          IsOpen W ∧ IsOpen V ∧ (p₀, μ₀) ∈ W ∧ y ∈ V ∧
          ∀ q ∈ W, ∀ y' ∈ V, freeEnergy a v y' q.1 q.2 < E₀ - η := fun y hy ↦ by
        have hlt_y : freeEnergy a v y p₀ μ₀ < E₀ - η := by
          have hle_y : freeEnergy a v y p₀ μ₀ ≤ freeEnergy a v y_star p₀ μ₀ := hmax_L hy
          dsimp only [η] at *; linarith
        have hcont_at : ContinuousAt
            (fun qy : (ℝ × ℝ) × ℝ ↦ freeEnergy a v qy.2 qy.1.1 qy.1.2) ((p₀, μ₀), y) :=
          hE_cont.continuousAt (hopen_set.mem_nhds ⟨⟨hp₀, trivial⟩, trivial⟩)
        have hnhds : {qy : (ℝ × ℝ) × ℝ | freeEnergy a v qy.2 qy.1.1 qy.1.2 < E₀ - η} ∈
            𝓝 ((p₀, μ₀), y) :=
          hcont_at.preimage_mem_nhds (Iio_mem_nhds hlt_y)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        rcases hnhds with ⟨W₀, hW₀, V₀, hV₀, hWV⟩
        refine ⟨interior W₀, interior V₀, isOpen_interior, isOpen_interior,
          mem_interior_iff_mem_nhds.mpr hW₀, mem_interior_iff_mem_nhds.mpr hV₀,
          fun q hq y' hy' ↦ hWV (Set.mk_mem_prod (interior_subset hq) (interior_subset hy'))⟩
      choose W V hW_open hV_open hp₀_W hy_V hWV using hcover
      classical
      let W' : ℝ → Set (ℝ × ℝ) := fun y ↦ if h : y ∈ L then W y h else Set.univ
      let V' : ℝ → Set ℝ := fun y ↦ if h : y ∈ L then V y h else Set.univ
      have hV'_open : ∀ y ∈ L, IsOpen (V' y) := fun y hy ↦ by
        simp only [V', dite_eq_left hy]; exact hV_open y hy
      have hL_cov : L ⊆ ⋃ y ∈ L, V' y := fun y hy ↦
        Set.mem_biUnion hy (by simp only [V', dite_eq_left hy]; exact hy_V y hy)
      obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hL_compact.elim_finite_subcover_image hV'_open hL_cov
      let F : Finset ℝ := hs_fin.toFinset
      refine ⟨η, hη, ⋂ y ∈ F, W' y, ?_, ?_, fun q hq y' hy' ↦ ?_⟩
      · exact isOpen_biInter_finset fun y hy_F ↦ by
          have hy_L : y ∈ L := hs_sub (hs_fin.mem_toFinset.mp hy_F)
          simp only [W', dite_eq_left hy_L]; exact hW_open y hy_L
      · exact Set.mem_iInter₂.mpr fun y hy_F ↦ by
          have hy_L : y ∈ L := hs_sub (hs_fin.mem_toFinset.mp hy_F)
          simp only [W', dite_eq_left hy_L]; exact hp₀_W y hy_L
      · have hy'_cov : y' ∈ ⋃ y ∈ s, V' y := hs_cov hy'
        obtain ⟨y, hy_s, hy'_V⟩ := Set.mem_iUnion₂.mp hy'_cov
        have hy_L : y ∈ L := hs_sub hy_s
        have hy_F : y ∈ F := hs_fin.mem_toFinset.mpr hy_s
        have hq_W : q ∈ W' y := Set.mem_iInter₂.mp hq y hy_F
        simp only [W', V', dite_eq_left hy_L] at hq_W hy'_V
        exact hWV y hy_L q hq_W y' hy'_V
    · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
      exact ⟨1, zero_lt_one, Set.univ, isOpen_univ, trivial, fun _ _ y hy ↦ by
        rw [hL_ne] at hy; exact hy.elim⟩
  obtain ⟨η, hη, U_L, hU_L_open, hq₀_UL, hU_L_lt⟩ := hL_sub
  let δ_val : ℝ := min 1 η
  have hδ_val : 0 < δ_val := lt_min zero_lt_one hη
  have hyBar_E_cont : ContinuousAt
      (fun q : ℝ × ℝ ↦ freeEnergy a v (yBar q) q.1 q.2) (p₀, μ₀) := by
    have hE_at : ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ freeEnergy a v t.1 t.2.1 t.2.2)
        (y₀, p₀, μ₀) :=
      (contDiffOn_freeEnergy ha0.le hv).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hp₀, trivial⟩)
    exact hE_at.comp_of_eq
      ((hyBar_cont.continuousAt ((hD₃.prod hD₂).mem_nhds ⟨hp₀_D3, hμ₀_D2⟩)).prodMk
        (continuousAt_fst.prodMk continuousAt_snd)) (by simp [hyBar_self])
  have hE2_cont : ContinuousAt (fun q : ℝ × ℝ ↦ freeEnergyDeriv₂ a v (yBar q) q.1 q.2)
      (p₀, μ₀) := by
    have hE2_at : ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₂ a v t.1 t.2.1 t.2.2)
        (y₀, p₀, μ₀) :=
      (contDiffOn_freeEnergyDeriv₂ ha0.le hv).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hp₀, trivial⟩)
    exact hE2_at.comp_of_eq
      ((hyBar_cont.continuousAt ((hD₃.prod hD₂).mem_nhds ⟨hp₀_D3, hμ₀_D2⟩)).prodMk
        (continuousAt_fst.prodMk continuousAt_snd)) (by simp [hyBar_self])
  have hgood : ∀ᶠ q : ℝ × ℝ in 𝓝 (p₀, μ₀),
      q ∈ (B₃ ×ˢ B₂) ∩ U_L ∧
      E₀ - δ_val < freeEnergy a v (yBar q) q.1 q.2 ∧
      freeEnergyDeriv₂ a v (yBar q) q.1 q.2 < 0 := by
    filter_upwards [((Metric.isOpen_ball.prod Metric.isOpen_ball).inter hU_L_open).mem_nhds
      ⟨⟨Metric.mem_ball_self hr₃', Metric.mem_ball_self hr₂'⟩, hq₀_UL⟩,
      hyBar_E_cont.preimage_mem_nhds
        (Ioi_mem_nhds (by simp only [hyBar_self]; change E₀ - δ_val < E₀; linarith)),
      hE2_cont.preimage_mem_nhds (Iio_mem_nhds (by simpa [hyBar_self] using hE2_lt))] with
      q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  rw [nhds_prod_eq] at hgood
  change {q : ℝ × ℝ | q ∈ (B₃ ×ˢ B₂) ∩ U_L ∧
      E₀ - δ_val < freeEnergy a v (yBar q) q.1 q.2 ∧
      freeEnergyDeriv₂ a v (yBar q) q.1 q.2 < 0} ∈ 𝓝 p₀ ×ˢ 𝓝 μ₀ at hgood
  rw [Filter.mem_prod_iff] at hgood
  rcases hgood with ⟨U₁₀, hU₁₀, U₂₀, hU₂₀, hgood_sub⟩
  let U₁ : Set ℝ := interior U₁₀
  let U₂ : Set ℝ := interior U₂₀
  have hU₁_open : IsOpen U₁ := isOpen_interior
  have hU₂_open : IsOpen U₂ := isOpen_interior
  have hp₀_U₁ : p₀ ∈ U₁ := mem_interior_iff_mem_nhds.mpr hU₁₀
  have hμ₀_U₂ : μ₀ ∈ U₂ := mem_interior_iff_mem_nhds.mpr hU₂₀
  have hU_spec : ∀ p ∈ U₁, ∀ μ ∈ U₂,
      (p, μ) ∈ B₃ ×ˢ B₂ ∧ (p, μ) ∈ U_L ∧
      E₀ - δ_val < freeEnergy a v (yBar (p, μ)) p μ ∧
      freeEnergyDeriv₂ a v (yBar (p, μ)) p μ < 0 := fun p hp μ hμ ↦
    let h := hgood_sub ⟨interior_subset hp, interior_subset hμ⟩
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hU_opt : ∀ p ∈ U₁, ∀ μ ∈ U₂,
      IsSinglePhasePoint a v p μ ∧ optimalY a v p μ = yBar (p, μ) := fun p hp μ hμ ↦ by
    obtain ⟨hB, hUL, hE_lb, hE2_neg⟩ := hU_spec p hp μ hμ
    have hD := hB_sub_D hB
    have hp_pos : 0 < p := hD₃_Ioi hD.1
    have hK := hB_sub_K hB
    have huniq : ∀ y' : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y' →
        y' = yBar (p, μ) := fun y' hy' ↦ by
      have hE_ge : E₀ - δ_val < freeEnergy a v y' p μ := hE_lb.trans_le (hy' trivial)
      have hy'_Icc : y' ∈ Set.Icc (-R) R := by
        by_contra hout
        have hR_le : R < |y'| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
          rcases hout with h | h <;> rw [lt_abs]
          · exact Or.inr (by linarith)
          · exact Or.inl h
        have hsq : R ^ 2 < y' ^ 2 := by
          rw [← sq_abs y']
          exact sq_lt_sq' (by linarith [hR_y₀, abs_nonneg y₀, abs_nonneg y']) hR_le
        have hle := hquad (p, μ) hK y'
        have h1 : -c * y' ^ 2 + C < -c * R ^ 2 + C := by nlinarith
        have h2 : E₀ - 1 ≤ E₀ - δ_val := by linarith [min_le_left (1 : ℝ) η]
        linarith
      have hy'_D1 : y' ∈ D₁ := by
        by_contra hout
        have hlt := hU_L_lt (p, μ) hUL y' ⟨hy'_Icc, hout⟩
        have h2 : E₀ - η ≤ E₀ - δ_val := by linarith [min_le_right (1 : ℝ) η]
        linarith
      have hE1' : freeEnergyDeriv₁ a v y' p μ = 0 :=
        freeEnergyDeriv₁_eq_zero_of_isMaxOn hv (mul_pos ha0 hp_pos).le hy'
      have hmem : (y', p, μ) ∈
          {(yBar (p', μ'), p', μ') | (p' : ℝ) (μ' : ℝ) (_ : p' ∈ D₃) (_ : μ' ∈ D₂)} := by
        rw [← hzero_set]; exact ⟨hy'_D1, hD.1, hD.2, hE1'⟩
      obtain ⟨p', μ', _, _, heq⟩ := hmem
      have hp_eq : p' = p := (congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.1) heq)
      have hμ_eq : μ' = μ := (congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.2) heq)
      have hy_eq : yBar (p', μ') = y' := (congrArg Prod.fst heq)
      rw [← hy_eq, hp_eq, hμ_eq]
    have hmax := optimalY_isMaxOn ha hv hp_pos μ
    have hopt_eq : optimalY a v p μ = yBar (p, μ) := huniq _ hmax
    have hyBar_max : IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ (yBar (p, μ)) :=
      hopt_eq ▸ hmax
    exact ⟨⟨hp_pos, yBar (p, μ), hyBar_max, huniq, hE2_neg⟩, hopt_eq⟩
  refine ⟨U₁, U₂, yBar, hU₁_open, hU₂_open, hp₀_U₁, hμ₀_U₂,
    fun ⟨p, μ⟩ ⟨hp, hμ⟩ ↦ (hU_opt p hp μ hμ).1,
    hyBar_cd.mono (fun ⟨p, μ⟩ ⟨hp, hμ⟩ ↦ hB_sub_D (hU_spec p hp μ hμ).1),
    fun p hp μ hμ ↦ (hU_opt p hp μ hμ).2, fun p hp μ hμ ↦ ?_⟩
  have hD := hB_sub_D (hU_spec p hp μ hμ).1
  exact (hyBar_deriv p hD.1 μ hD.2).2

/-- Openness of `singlePhaseSet a v` for `1 < a`, `0 ≤ v`. -/
theorem isOpen_singlePhaseSet {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) :
    IsOpen (singlePhaseSet a v) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p₀, μ₀⟩ hq₀
  obtain ⟨U₁, U₂, _, hU₁, hU₂, hp₀, hμ₀, hsub, _⟩ := exists_nhds_implicit_optimalY ha hv hq₀
  exact mem_nhds_iff.mpr ⟨U₁ ×ˢ U₂, hsub, hU₁.prod hU₂, ⟨hp₀, hμ₀⟩⟩

/-- Every connected component of `singlePhaseSet a v` is a single-phase domain when `1 < a`,
`0 ≤ v`. -/
theorem isSinglePhaseDomain_connectedComponentIn {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    {q : ℝ × ℝ} (hq : q ∈ singlePhaseSet a v) :
    IsSinglePhaseDomain a v (connectedComponentIn (singlePhaseSet a v) q) := by
  refine ⟨(isOpen_singlePhaseSet ha hv).connectedComponentIn, ?_, ?_,
    connectedComponentIn_subset _ _⟩
  · exact ⟨q, mem_connectedComponentIn hq⟩
  · exact isConnected_connectedComponentIn_iff.mpr hq

/-- Smoothness (`C^⊤`) of `(p, μ) ↦ optimalY a v p μ` on `singlePhaseSet a v` for `1 < a`,
`0 ≤ v`. -/
theorem contDiffOn_optimalY {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ optimalY a v q.1 q.2) (singlePhaseSet a v) := by
  intro ⟨p₀, μ₀⟩ hq₀
  obtain ⟨U₁, U₂, yBar, hU₁, hU₂, hp₀, hμ₀, _, hyBar_cd, hopt_eq, _⟩ :=
    exists_nhds_implicit_optimalY ha hv hq₀
  have hnhds : U₁ ×ˢ U₂ ∈ 𝓝 (p₀, μ₀) := (hU₁.prod hU₂).mem_nhds ⟨hp₀, hμ₀⟩
  have heq : (fun q : ℝ × ℝ ↦ optimalY a v q.1 q.2) =ᶠ[𝓝 (p₀, μ₀)] yBar := by
    filter_upwards [hnhds] with q hq
    exact hopt_eq q.1 hq.1 q.2 hq.2
  exact ((hyBar_cd.contDiffAt hnhds).congr_of_eventuallyEq heq).contDiffWithinAt

/-- Openness of the horizontal slice `{μ | (p₀, μ) ∈ R}` of an open set `R ⊆ ℝ × ℝ`. -/
theorem isOpen_slice_of_isOpen {R : Set (ℝ × ℝ)} (hR : IsOpen R) (p₀ : ℝ) :
    IsOpen {μ : ℝ | (p₀, μ) ∈ R} :=
  hR.preimage (continuous_const.prodMk continuous_id)

/-- Smoothness (`C^⊤`) of `μ ↦ optimalY a v p₀ μ` on `{μ | (p₀, μ) ∈ R}` for any open
`R ⊆ singlePhaseSet a v` (`1 < a`, `0 ≤ v`). -/
theorem contDiffOn_optimalY_slice {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) {R : Set (ℝ × ℝ)}
    (hR_sub : R ⊆ singlePhaseSet a v) (p₀ : ℝ) :
    ContDiffOn ℝ ⊤ (fun μ : ℝ ↦ optimalY a v p₀ μ) {μ : ℝ | (p₀, μ) ∈ R} :=
  ((contDiffOn_optimalY ha hv).mono hR_sub).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hμ ↦ hμ

/-- Exact derivative of `μ ↦ optimalY a v p₀ μ` on `{μ | (p₀, μ) ∈ R}` for open
`R ⊆ singlePhaseSet a v` (`1 < a`, `0 ≤ v`). -/
theorem hasDerivAt_optimalY_slice {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) {R : Set (ℝ × ℝ)}
    (hR_sub : R ⊆ singlePhaseSet a v) {p₀ μ₀ : ℝ} (hμ₀ : (p₀, μ₀) ∈ R) :
    HasDerivAt (fun t ↦ optimalY a v p₀ t)
      (-(1 / freeEnergyDeriv₂ a v (optimalY a v p₀ μ₀) p₀ μ₀) *
        phi₂ a v (optimalY a v p₀ μ₀ + μ₀) p₀) μ₀ := by
  obtain ⟨U₁, U₂, yBar, _, hU₂, hp₀, hμ₀_U, _, _, hopt_eq, hyBar_deriv⟩ :=
    exists_nhds_implicit_optimalY ha hv (hR_sub hμ₀)
  have h_ev : (fun t ↦ optimalY a v p₀ t) =ᶠ[𝓝 μ₀] (fun t ↦ yBar (p₀, t)) := by
    filter_upwards [hU₂.mem_nhds hμ₀_U] with t ht
    exact hopt_eq p₀ hp₀ t ht
  have hd : HasDerivAt (fun t ↦ yBar (p₀, t))
      (-(1 / freeEnergyDeriv₂ a v (yBar (p₀, μ₀)) p₀ μ₀) *
        deriv (fun t ↦ freeEnergyDeriv₁ a v (yBar (p₀, μ₀)) p₀ t) μ₀) μ₀ :=
    hyBar_deriv p₀ hp₀ μ₀ hμ₀_U
  have hp₀_pos : 0 < p₀ := (hR_sub hμ₀).1
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  rw [(hasDerivAt_freeEnergyDeriv₁_mu hv (mul_pos ha0 hp₀_pos).le _ μ₀).deriv,
    ← hopt_eq p₀ hp₀ μ₀ hμ₀_U] at hd
  exact HasDerivAt.congr_of_eventuallyEq hd h_ev

/-- Strict positivity of `d/dμ ȳ(p₀, μ)` on `{μ | (p₀, μ) ∈ R}` for open
`R ⊆ singlePhaseSet a v` (`1 < a`, `0 < v`). -/
theorem pos_deriv_optimalY_slice {a v : ℝ} (ha : 1 < a) (hv : 0 < v) {R : Set (ℝ × ℝ)}
    (hR_sub : R ⊆ singlePhaseSet a v) {p₀ μ₀ : ℝ} (hμ₀ : (p₀, μ₀) ∈ R) :
    0 < deriv (fun t ↦ optimalY a v p₀ t) μ₀ := by
  have hd := hasDerivAt_optimalY_slice ha hv.le hR_sub hμ₀
  rw [hd.deriv]
  have hsp := hR_sub hμ₀
  rw [mem_singlePhaseSet] at hsp
  have hE2 := freeEnergyDeriv₂_optimalY_lt_zero hsp
  have hphi2 := pos_phi₂ (lt_trans zero_lt_one ha) hv hsp.1 (optimalY a v p₀ μ₀ + μ₀)
  exact mul_pos (neg_pos.mpr (one_div_neg.mpr hE2)) hphi2

/-- Global strict monotonicity of `μ ↦ optimalY a v p₀ μ` on `{μ | IsSinglePhasePoint a v p₀ μ}`
for `0 < a`, `0 < v` (by supermodularity of `freeEnergy`). -/
theorem strictMonoOn_optimalY_slice {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (p₀ : ℝ) :
    StrictMonoOn (fun μ ↦ optimalY a v p₀ μ) {μ : ℝ | IsSinglePhasePoint a v p₀ μ} := by
  intro μ₁ h₁ μ₂ h₂ hlt
  have hp₀ : 0 < p₀ := h₁.1
  have hap : 0 ≤ a * p₀ := (mul_pos ha hp₀).le
  have hphi1_mono : StrictMono (fun x ↦ phi₁ a v x p₀) := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    rw [(hasDerivAt_phi₁ hv.le hap x).deriv]
    exact pos_phi₂ ha hv hp₀ x
  let y₁ := optimalY a v p₀ μ₁
  let y₂ := optimalY a v p₀ μ₂
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt_y
  · have heq' : y₁ = y₂ := heq.symm
    have hE1 := freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint ha hv.le h₁
    have hE2 := freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint ha hv.le h₂
    rw [freeEnergyDeriv₁_eq_neg_add_phi₁] at hE1 hE2
    change -(y₁ / p₀) + phi₁ a v (y₁ + μ₁) p₀ = 0 at hE1
    change -(y₂ / p₀) + phi₁ a v (y₂ + μ₂) p₀ = 0 at hE2
    rw [heq'] at hE1
    have hphi_eq : phi₁ a v (y₂ + μ₁) p₀ = phi₁ a v (y₂ + μ₂) p₀ := by linarith
    have hlt_x : y₂ + μ₁ < y₂ + μ₂ := by linarith
    exact (hphi1_mono hlt_x).ne hphi_eq
  · let g : ℝ → ℝ := fun y ↦ freeEnergy a v y p₀ μ₂ - freeEnergy a v y p₀ μ₁
    have hg_mono : StrictMono g := by
      refine strictMono_of_deriv_pos fun y ↦ ?_
      have hd : HasDerivAt g (phi₁ a v (y + μ₂) p₀ - phi₁ a v (y + μ₁) p₀) y := by
        have h_eq : g = fun y ↦ phi a v (y + μ₂) p₀ - phi a v (y + μ₁) p₀ := funext fun y ↦ by
          dsimp only [g]; rw [freeEnergy_eq_neg_add_phi, freeEnergy_eq_neg_add_phi]; ring
        rw [h_eq]
        have hlin2 : HasDerivAt (fun t : ℝ ↦ t + μ₂) 1 y := by
          simpa using (hasDerivAt_id y).add_const μ₂
        have hlin1 : HasDerivAt (fun t : ℝ ↦ t + μ₁) 1 y := by
          simpa using (hasDerivAt_id y).add_const μ₁
        have hd2 : HasDerivAt (fun t ↦ phi a v (t + μ₂) p₀) (phi₁ a v (y + μ₂) p₀) y := by
          simpa [Function.comp_def] using
            HasDerivAt.comp y (hasDerivAt_phi hv.le hap (y + μ₂)) hlin2
        have hd1 : HasDerivAt (fun t ↦ phi a v (t + μ₁) p₀) (phi₁ a v (y + μ₁) p₀) y := by
          simpa [Function.comp_def] using
            HasDerivAt.comp y (hasDerivAt_phi hv.le hap (y + μ₁)) hlin1
        exact hd2.sub hd1
      rw [hd.deriv]
      exact sub_pos.mpr (hphi1_mono (by linarith))
    have hg_lt : g y₂ < g y₁ := hg_mono hlt_y
    have hmax1 : freeEnergy a v y₂ p₀ μ₁ ≤ freeEnergy a v y₁ p₀ μ₁ :=
      (optimalY_isMaxOn_of_isSinglePhasePoint h₁) trivial
    have hmax2 : freeEnergy a v y₁ p₀ μ₂ ≤ freeEnergy a v y₂ p₀ μ₂ :=
      (optimalY_isMaxOn_of_isSinglePhasePoint h₂) trivial
    dsimp only [g] at hg_lt
    linarith

/-! ### 3. Mean occupation, limiting pressure, and equation of state -/

/-- Mean cell occupation `n̄(p, μ) = ∑' n, n * Q_{p, μ}({n})`. -/
@[expose]
def meanOccupation (a v p μ : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (cellOccupationLaw a v p μ).real {n}

/-- Unfolding formula for `meanOccupation`. -/
theorem meanOccupation_def (a v p μ : ℝ) :
    meanOccupation a v p μ = ∑' n : ℕ, (n : ℝ) * (cellOccupationLaw a v p μ).real {n} := rfl

/-- Mean occupation ratio identity `n̄(p, μ) = K₁(ȳ, p, μ) / K(ȳ, p, μ)`. -/
theorem meanOccupation_eq_div_singleCellZ {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hp : 0 < p) (μ : ℝ) :
    meanOccupation a v p μ =
      singleCellZ₁ a v (optimalY a v p μ) p μ / singleCellZ a v (optimalY a v p μ) p μ := by
  rw [meanOccupation_def, cellOccupationLaw_def]
  exact tsum_nat_mul_singleCellGibbs_eq ha hv hp (optimalY a v p μ) μ

/-- Mean occupation formula `n̄(p, μ) = ȳ(p, μ) / p` for `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem meanOccupation_eq_optimalY_div {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) : meanOccupation a v p μ = optimalY a v p μ / p := by
  rw [meanOccupation_def, cellOccupationLaw_def]
  exact tsum_nat_mul_singleCellGibbs_eq_div (lt_trans zero_lt_one ha) hv hp
    (freeEnergyDeriv₁_optimalY_eq_zero ha hv hp μ)

/-- Mean occupation formula `n̄(p, μ) = ȳ(p, μ) / p` at any single-phase point (`0 < a`,
`0 ≤ v`). -/
theorem meanOccupation_eq_optimalY_div_of_isSinglePhasePoint {a v p μ : ℝ} (ha : 0 < a)
    (hv : 0 ≤ v) (h : IsSinglePhasePoint a v p μ) :
    meanOccupation a v p μ = optimalY a v p μ / p := by
  rw [meanOccupation_def, cellOccupationLaw_def]
  exact tsum_nat_mul_singleCellGibbs_eq_div ha hv h.1
    (freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint ha hv h)

/-- Strict monotonicity of `μ ↦ n̄(p₀, μ)` on `{μ | IsSinglePhasePoint a v p₀ μ}` for `0 < a`,
`0 < v`, `0 < p₀`. -/
theorem strictMonoOn_meanOccupation_slice {a v p₀ : ℝ} (ha : 0 < a) (hv : 0 < v) (hp₀ : 0 < p₀) :
    StrictMonoOn (fun μ ↦ meanOccupation a v p₀ μ) {μ : ℝ | IsSinglePhasePoint a v p₀ μ} := by
  intro μ₁ h₁ μ₂ h₂ hlt
  change meanOccupation a v p₀ μ₁ < meanOccupation a v p₀ μ₂
  rw [meanOccupation_eq_optimalY_div_of_isSinglePhasePoint ha hv.le h₁,
    meanOccupation_eq_optimalY_div_of_isSinglePhasePoint ha hv.le h₂]
  exact div_lt_div_of_pos_right (strictMonoOn_optimalY_slice ha hv p₀ h₁ h₂ hlt) hp₀

/-- Smoothness (`C^⊤`) of `μ ↦ n̄(p₀, μ)` on `{μ | (p₀, μ) ∈ R}` for open
`R ⊆ singlePhaseSet a v` (`1 < a`, `0 ≤ v`, `0 < p₀`). -/
theorem contDiffOn_meanOccupation_slice {a v p₀ : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp₀ : 0 < p₀)
    {R : Set (ℝ × ℝ)} (hR_sub : R ⊆ singlePhaseSet a v) :
    ContDiffOn ℝ ⊤ (fun μ : ℝ ↦ meanOccupation a v p₀ μ) {μ : ℝ | (p₀, μ) ∈ R} := by
  have heq : (fun μ : ℝ ↦ meanOccupation a v p₀ μ) = fun μ ↦ optimalY a v p₀ μ / p₀ :=
    funext fun μ ↦ meanOccupation_eq_optimalY_div ha hv hp₀ μ
  rw [heq]
  exact (contDiffOn_optimalY_slice ha hv hR_sub p₀).div_const p₀

/-- Openness of the density slice `N_p = n̄(p, ·) '' I_p` for open `R ⊆ singlePhaseSet a v`
(`1 < a`, `0 < v`, `0 < p`). -/
theorem isOpen_image_meanOccupation_slice {a v p₀ : ℝ} (ha : 1 < a) (hv : 0 < v) (hp₀ : 0 < p₀)
    {R : Set (ℝ × ℝ)} (hR_open : IsOpen R) (hR_sub : R ⊆ singlePhaseSet a v) :
    IsOpen ((meanOccupation a v p₀) '' {μ : ℝ | (p₀, μ) ∈ R}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨μ₀, hμ₀, rfl⟩
  have hI_open : IsOpen {μ : ℝ | (p₀, μ) ∈ R} := isOpen_slice_of_isOpen hR_open p₀
  have hcd : ContDiffAt ℝ ⊤ (meanOccupation a v p₀) μ₀ :=
    (contDiffOn_meanOccupation_slice ha hv.le hp₀ hR_sub).contDiffAt (hI_open.mem_nhds hμ₀)
  have hd_eq : meanOccupation a v p₀ = fun μ ↦ optimalY a v p₀ μ / p₀ :=
    funext fun μ ↦ meanOccupation_eq_optimalY_div ha hv.le hp₀ μ
  have hd_opt := hasDerivAt_optimalY_slice ha hv.le hR_sub hμ₀
  have hd : HasDerivAt (meanOccupation a v p₀)
      (deriv (fun t ↦ optimalY a v p₀ t) μ₀ / p₀) μ₀ := by
    rw [hd_eq, hd_opt.deriv]
    exact hd_opt.div_const p₀
  have hd_pos : 0 < deriv (fun t ↦ optimalY a v p₀ t) μ₀ / p₀ :=
    div_pos (pos_deriv_optimalY_slice ha hv hR_sub hμ₀) hp₀
  have hstrict : HasStrictDerivAt (meanOccupation a v p₀)
      (deriv (fun t ↦ optimalY a v p₀ t) μ₀ / p₀) μ₀ :=
    hcd.hasStrictFDerivAt hd.hasFDerivAt (by simp)
  have hmap := hstrict.map_nhds_eq hd_pos.ne'
  rw [← hmap, Filter.mem_map]
  exact Filter.mem_of_superset (hI_open.mem_nhds hμ₀) (Set.subset_preimage_image _ _)

/-- Inverse chemical potential `μ̄(p, n) = muBar a v p (p * n)` as a function of density `n`. -/
@[expose]
def chemicalPotentialOfDensity (a v p n : ℝ) : ℝ := muBar a v p (p * n)

/-- Unfolding formula for `chemicalPotentialOfDensity`. -/
theorem chemicalPotentialOfDensity_def (a v p n : ℝ) :
    chemicalPotentialOfDensity a v p n = muBar a v p (p * n) := rfl

/-- Left inverse `μ̄(p, n̄(p, μ)) = μ` at any single-phase point (`0 < a`, `0 < v`). -/
theorem chemicalPotentialOfDensity_meanOccupation {a v p μ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (h : IsSinglePhasePoint a v p μ) :
    chemicalPotentialOfDensity a v p (meanOccupation a v p μ) = μ := by
  rw [chemicalPotentialOfDensity_def,
    meanOccupation_eq_optimalY_div_of_isSinglePhasePoint ha hv.le h, mul_div_cancel₀ _ h.1.ne']
  have hE1 := freeEnergyDeriv₁_optimalY_eq_zero_of_isSinglePhasePoint ha hv.le h
  exact ((freeEnergyDeriv₁_eq_zero_iff_eq_muBar ha hv h.1 (optimalY a v p μ) μ).mp hE1).2.symm

/-- Right inverse `n̄(p, μ̄(p, n)) = n` on the density image of `{μ | IsSinglePhasePoint a v p μ}`
(`0 < a`, `0 < v`). -/
theorem meanOccupation_chemicalPotentialOfDensity {a v p n : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hn : n ∈ (meanOccupation a v p) '' {μ : ℝ | IsSinglePhasePoint a v p μ}) :
    meanOccupation a v p (chemicalPotentialOfDensity a v p n) = n := by
  rcases hn with ⟨μ, hμ, rfl⟩
  rw [chemicalPotentialOfDensity_meanOccupation ha hv hμ]

/-- Strict monotonicity of `n ↦ μ̄(p, n)` on the single-phase density image (`0 < a`, `0 < v`,
`0 < p`). -/
theorem strictMonoOn_chemicalPotentialOfDensity {a v p : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp : 0 < p) :
    StrictMonoOn (chemicalPotentialOfDensity a v p)
      ((meanOccupation a v p) '' {μ : ℝ | IsSinglePhasePoint a v p μ}) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ hlt
  rw [chemicalPotentialOfDensity_meanOccupation ha hv h₁,
    chemicalPotentialOfDensity_meanOccupation ha hv h₂]
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt_μ
  · exact lt_irrefl _ hlt
  · exact absurd hlt (not_lt_of_gt (strictMonoOn_meanOccupation_slice ha hv hp h₂ h₁ hlt_μ))

/-- Smoothness (`C^⊤`) of `n ↦ μ̄(p, n)` on `(0, ∞)` (`0 < a`, `0 < v`, `0 < p`). -/
theorem contDiffOn_chemicalPotentialOfDensity {a v p : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp : 0 < p) : ContDiffOn ℝ ⊤ (chemicalPotentialOfDensity a v p) (Set.Ioi 0) := by
  have heq : chemicalPotentialOfDensity a v p = fun n ↦ muBar a v p (p * n) :=
    funext fun n ↦ chemicalPotentialOfDensity_def a v p n
  rw [heq]
  exact (contDiffOn_muBar ha hv hp).comp (contDiffOn_const.mul contDiffOn_id)
    fun n hn ↦ mul_pos hp hn

/-- Limiting grand-canonical pressure `P(p, μ) = v⁻¹ * E(ȳ(p, μ), p, μ)`. -/
@[expose]
def limitingPressure (a v p μ : ℝ) : ℝ :=
  v⁻¹ * freeEnergy a v (optimalY a v p μ) p μ

/-- Unfolding formula for `limitingPressure`. -/
theorem limitingPressure_def (a v p μ : ℝ) :
    limitingPressure a v p μ = v⁻¹ * freeEnergy a v (optimalY a v p μ) p μ := rfl

/-- Smoothness (`C^⊤`) of `(p, μ) ↦ P(p, μ)` on `singlePhaseSet a v` (`1 < a`, `0 ≤ v`). -/
theorem contDiffOn_limitingPressure {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ limitingPressure a v q.1 q.2) (singlePhaseSet a v) := by
  have heq : (fun q : ℝ × ℝ ↦ limitingPressure a v q.1 q.2) =
      fun q ↦ v⁻¹ * freeEnergy a v (optimalY a v q.1 q.2) q.1 q.2 :=
    funext fun q ↦ limitingPressure_def a v q.1 q.2
  rw [heq]
  have hE : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ freeEnergy a v (optimalY a v q.1 q.2) q.1 q.2)
      (singlePhaseSet a v) :=
    (contDiffOn_freeEnergy (lt_trans zero_lt_one ha).le hv).comp
      ((contDiffOn_optimalY ha hv).prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
      fun q hq ↦ ⟨trivial, hq.1, trivial⟩
  exact contDiffOn_const.mul hE

/-- Equation of state `P̄(n) = v⁻¹ * E(p * n, p, μ̄(p, n))` as a function of density `n`. -/
@[expose]
def equationOfState (a v p n : ℝ) : ℝ :=
  v⁻¹ * freeEnergy a v (p * n) p (chemicalPotentialOfDensity a v p n)

/-- Unfolding formula for `equationOfState`. -/
theorem equationOfState_def (a v p n : ℝ) :
    equationOfState a v p n =
      v⁻¹ * freeEnergy a v (p * n) p (chemicalPotentialOfDensity a v p n) := rfl

/-- Smoothness (`C^⊤`) of `n ↦ P̄(n)` on `(0, ∞)` (`0 < a`, `0 < v`, `0 < p`). -/
theorem contDiffOn_equationOfState {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ContDiffOn ℝ ⊤ (equationOfState a v p) (Set.Ioi 0) := by
  have heq : equationOfState a v p =
      fun n ↦ v⁻¹ * freeEnergy a v (p * n) p (chemicalPotentialOfDensity a v p n) :=
    funext fun n ↦ equationOfState_def a v p n
  rw [heq]
  have hE : ContDiffOn ℝ ⊤
      (fun n ↦ freeEnergy a v (p * n) p (chemicalPotentialOfDensity a v p n)) (Set.Ioi 0) :=
    (contDiffOn_freeEnergy ha.le hv.le).comp
      ((contDiffOn_const.mul contDiffOn_id).prodMk
        (contDiffOn_const.prodMk (contDiffOn_chemicalPotentialOfDensity ha hv hp)))
      fun _ _ ↦ ⟨trivial, hp, trivial⟩
  exact contDiffOn_const.mul hE

/-- Consistency `P̄(n̄(p, μ)) = P(p, μ)` at any single-phase point (`0 < a`, `0 < v`). -/
theorem equationOfState_meanOccupation {a v p μ : ℝ} (ha : 0 < a) (hv : 0 < v)
    (h : IsSinglePhasePoint a v p μ) :
    equationOfState a v p (meanOccupation a v p μ) = limitingPressure a v p μ := by
  rw [equationOfState_def, limitingPressure_def,
    chemicalPotentialOfDensity_meanOccupation ha hv h,
    meanOccupation_eq_optimalY_div_of_isSinglePhasePoint ha hv.le h,
    mul_div_cancel₀ _ h.1.ne']

end Papers.arxiv_1610_01845
