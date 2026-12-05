module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.TruncatedCounting
public import PaperLib.Analysis.Nevanlinna.WeightedSharing
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Core Nevanlinna Definitions for Banerjee--Chakraborty (arXiv:1608.02228v2)

Formalizes the Section 1 notions of non-constant meromorphic functions, finite-linear-measure
small error terms `S(r, f)`, small functions, multiplicity-filtered and `p`-truncated counting
functions `N_p`, deficiencies `δ_p`, `Θ`, `δ`, and power-truncation indices `μ_p`, `μ_p*`.

## Main declarations

* `Papers.arxiv_1608_02228.IsNonconstantMeromorphic`
* `Papers.arxiv_1608_02228.IsFiniteMeasureSmallError`, `Papers.arxiv_1608_02228.IsSmallFunction`
* `Papers.arxiv_1608_02228.valDivisor`, `Papers.arxiv_1608_02228.countingGe`,
  `Papers.arxiv_1608_02228.reducedCountingGe`, `Papers.arxiv_1608_02228.countingLe`,
  `Papers.arxiv_1608_02228.reducedCountingLe`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting`
* `Papers.arxiv_1608_02228.deficiencyP`, `Papers.arxiv_1608_02228.ramificationIndex`,
  `Papers.arxiv_1608_02228.deficiency`
* `Papers.arxiv_1608_02228.mu`, `Papers.arxiv_1608_02228.muStar`,
  `Papers.arxiv_1608_02228.pTruncatedLogCounting_pow_zero_le`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1 (`S(r, f)`, small functions): `IsNonconstantMeromorphic`,
    `IsFiniteMeasureSmallError`, `IsSmallFunction`.
  - Definition 1.1: `countingGe`, `reducedCountingGe`, `countingLe`, `reducedCountingLe`.
  - Definition 1.2: `pTruncatedLogCounting`.
  - Definition 1.3: `deficiencyP`, `ramificationIndex`, `deficiency`.
  - Definition 1.4: `mu`, `muStar`, `pTruncatedLogCounting_pow_zero_le`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Section 1: Non-Constant Meromorphic Functions and Finite-Measure Small Errors -/

/-- A function `f : ℂ → ℂ` is non-constant meromorphic if it is meromorphic on `ℂ` and does not
agree codiscretely with any constant. -/
def IsNonconstantMeromorphic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c

/-- Definitional characterization of `IsNonconstantMeromorphic`. -/
theorem isNonconstantMeromorphic_def (f : ℂ → ℂ) :
    IsNonconstantMeromorphic f ↔ Meromorphic f ∧ ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c :=
  Iff.rfl

/-- A non-constant meromorphic function is meromorphic on `ℂ`. -/
theorem IsNonconstantMeromorphic.meromorphic {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) :
    Meromorphic f := hf.1

/-- A non-constant meromorphic function is not codiscretely constant. -/
theorem IsNonconstantMeromorphic.not_const {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) :
    ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := hf.2

/-- A non-constant meromorphic function is not codiscretely zero. -/
theorem IsNonconstantMeromorphic.not_codiscrete_zero {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) : ¬ (f =ᶠ[codiscrete ℂ] 0) :=
  fun h0 ↦ hf.2 ⟨0, h0⟩

/-- A non-constant meromorphic function has finite meromorphic order at every point of `ℂ`. -/
theorem IsNonconstantMeromorphic.meromorphicOrderAt_ne_top {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hf.not_codiscrete_zero
    ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf.1).mp ⟨z, htop⟩)

/-- For any non-constant meromorphic `f`, `characteristic f ⊤ r → +∞` as `r → +∞`. -/
theorem IsNonconstantMeromorphic.tendsto_characteristic_top_atTop {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) : Tendsto (characteristic f ⊤) atTop atTop :=
  ValueDistribution.tendsto_characteristic_top_atTop hf.1 hf.2

/-- For any non-constant meromorphic `f`, `characteristic f ⊤ r` is eventually positive. -/
theorem IsNonconstantMeromorphic.eventually_characteristic_top_pos {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r :=
  hf.tendsto_characteristic_top_atTop.eventually_gt_atTop 0

/-- Two functions agreeing codiscretely share `IsNonconstantMeromorphic`. -/
theorem IsNonconstantMeromorphic.congr_codiscrete {f g : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsNonconstantMeromorphic g :=
  ⟨hf.1.congr_codiscrete hfg, fun ⟨c, hc⟩ ↦ hf.2 ⟨c, hfg.trans hc⟩⟩

/-- Quantity `S : ℝ → ℝ` is `S(r, f)` in the paper's finite-linear-measure sense if there exists
a measurable exceptional set `E ⊆ (0, ∞)` of finite Lebesgue measure such that
`S r = o(T(r, f))` as `r → +∞` outside `E`. -/
def IsFiniteMeasureSmallError (f : ℂ → ℂ) (S : ℝ → ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioi 0 ∧ volume E < ⊤ ∧
    ∀ ε > 0, ∀ᶠ r in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r

/-- Definitional characterization of `IsFiniteMeasureSmallError`. -/
theorem isFiniteMeasureSmallError_def (f : ℂ → ℂ) (S : ℝ → ℝ) :
    IsFiniteMeasureSmallError f S ↔
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioi 0 ∧ volume E < ⊤ ∧
        ∀ ε > 0, ∀ᶠ r in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r :=
  Iff.rfl

/-- A finite-measure small error term is also a zero-upper-density `ValueDistribution.IsSmallError`.
-/
theorem IsFiniteMeasureSmallError.isSmallError {f : ℂ → ℂ} {S : ℝ → ℝ}
    (hS : IsFiniteMeasureSmallError f S) : IsSmallError f S := by
  obtain ⟨E, _, _, hEt, hbd⟩ := hS
  exact ⟨E, hasZeroUpperDensity_of_measure_ne_top hEt.ne, hbd⟩

/-- The zero function is `IsFiniteMeasureSmallError f`. -/
theorem IsFiniteMeasureSmallError.zero (f : ℂ → ℂ) :
    IsFiniteMeasureSmallError f (fun _ ↦ 0) :=
  ⟨∅, MeasurableSet.empty, empty_subset _, by simp, fun ε hε ↦
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hr _ ↦ by
      simpa using mul_nonneg hε.le (characteristic_nonneg hr)⟩

/-- Negation preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.neg {f : ℂ → ℂ} {S : ℝ → ℝ}
    (hS : IsFiniteMeasureSmallError f S) : IsFiniteMeasureSmallError f (fun r ↦ -S r) := by
  obtain ⟨E, hEm, hEs, hEt, hbd⟩ := hS
  exact ⟨E, hEm, hEs, hEt, fun ε hε ↦ (hbd ε hε).mono fun r hr hrE ↦ by simpa using hr hrE⟩

/-- Addition preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.add {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsFiniteMeasureSmallError f S₁) (h₂ : IsFiniteMeasureSmallError f S₂) :
    IsFiniteMeasureSmallError f (fun r ↦ S₁ r + S₂ r) := by
  obtain ⟨E₁, hEm₁, hEs₁, hEt₁, hbd₁⟩ := h₁
  obtain ⟨E₂, hEm₂, hEs₂, hEt₂, hbd₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, hEm₁.union hEm₂, union_subset hEs₁ hEs₂, measure_union_lt_top hEt₁ hEt₂,
    fun ε hε ↦ ?_⟩
  filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  linarith [abs_add_le (S₁ r) (S₂ r), hr₁ fun h ↦ hrE (Or.inl h), hr₂ fun h ↦ hrE (Or.inr h)]

/-- Subtraction preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.sub {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsFiniteMeasureSmallError f S₁) (h₂ : IsFiniteMeasureSmallError f S₂) :
    IsFiniteMeasureSmallError f (fun r ↦ S₁ r - S₂ r) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.const_mul {f : ℂ → ℂ} {S : ℝ → ℝ} (c : ℝ)
    (hS : IsFiniteMeasureSmallError f S) : IsFiniteMeasureSmallError f (fun r ↦ c * S r) := by
  by_cases hc : c = 0
  · subst hc; simpa using IsFiniteMeasureSmallError.zero f
  · obtain ⟨E, hEm, hEs, hEt, hbd⟩ := hS
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨E, hEm, hEs, hEt, fun ε hε ↦
      (hbd (ε / |c|) (div_pos hε hc_pos)).mono fun r hr hrE ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr hrE) hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])

/-- Finite sums preserve `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.sum {ι : Type*} {f : ℂ → ℂ} (s : Finset ι) {S : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsFiniteMeasureSmallError f (S i)) :
    IsFiniteMeasureSmallError f (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsFiniteMeasureSmallError.zero f
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any quantity eventually bounded in absolute value by a small error term is small. -/
theorem IsFiniteMeasureSmallError.of_abs_le {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ r in atTop, |S₁ r| ≤ |S₂ r|) (h₂ : IsFiniteMeasureSmallError f S₂) :
    IsFiniteMeasureSmallError f S₁ := by
  obtain ⟨E, hEm, hEs, hEt, hbd⟩ := h₂
  refine ⟨E, hEm, hEs, hEt, fun ε hε ↦ ?_⟩
  filter_upwards [h₁, hbd ε hε] with r hr₁ hr₂ hrE
  exact hr₁.trans (hr₂ hrE)

/-- Congruence at `+∞` preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.congr_eventually {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (heq : S₁ =ᶠ[atTop] S₂) (h : IsFiniteMeasureSmallError f S₁) :
    IsFiniteMeasureSmallError f S₂ :=
  h.of_abs_le (heq.mono fun _ hr ↦ by rw [hr])

/-- Any constant is `IsFiniteMeasureSmallError f` whenever `f` is non-constant meromorphic. -/
theorem IsFiniteMeasureSmallError.of_const {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (c : ℝ) : IsFiniteMeasureSmallError f (fun _ ↦ c) := by
  refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (|c| / ε)] with r hr _
  have h1 : |c| ≤ ε * characteristic f ⊤ r := (div_le_iff₀' hε).mp hr
  simpa using h1

/-- Congruence of the base function preserves `IsFiniteMeasureSmallError`. -/
theorem IsFiniteMeasureSmallError.congr_codiscrete_base {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hfg : f =ᶠ[codiscrete ℂ] g) (hS : IsFiniteMeasureSmallError f S) :
    IsFiniteMeasureSmallError g S := by
  obtain ⟨E, hEm, hEs, hEt, hbd⟩ := hS
  refine ⟨E, hEm, hEs, hEt, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd ε hε] with r hr1 hr hrE
  rw [← characteristic_congr_codiscrete hfg (by linarith)]
  exact hr hrE

/-- For any non-constant meromorphic `f`, `T(r, f)` is not `IsFiniteMeasureSmallError f`. -/
theorem IsNonconstantMeromorphic.not_isFiniteMeasureSmallError_characteristic {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) : ¬ IsFiniteMeasureSmallError f (characteristic f ⊤) :=
  fun h ↦ by
    obtain ⟨E, _, _, hEt, hbd⟩ := h
    have hdens := hasZeroUpperDensity_of_measure_ne_top hEt.ne
    obtain ⟨r, hrE, hT_pos, hr_le⟩ :=
      (hdens.frequently_notMem.and_eventually
        (hf.eventually_characteristic_top_pos.and (hbd (1 / 2) (by norm_num)))).exists
    have h1 := hr_le hrE
    rw [abs_of_pos hT_pos] at h1
    linarith

/-- A meromorphic function `a : ℂ → ℂ` is a small function with respect to `f` if
`T(r, a) = S(r, f)` in the finite-linear-measure sense. -/
def IsSmallFunction (f a : ℂ → ℂ) : Prop :=
  Meromorphic a ∧ IsFiniteMeasureSmallError f (characteristic a ⊤)

/-- Definitional characterization of `IsSmallFunction`. -/
theorem isSmallFunction_def (f a : ℂ → ℂ) :
    IsSmallFunction f a ↔ Meromorphic a ∧ IsFiniteMeasureSmallError f (characteristic a ⊤) :=
  Iff.rfl

/-- A small function is meromorphic on `ℂ`. -/
theorem IsSmallFunction.meromorphic {f a : ℂ → ℂ} (ha : IsSmallFunction f a) : Meromorphic a :=
  ha.1

/-- The Nevanlinna characteristic of a small function is `IsFiniteMeasureSmallError f`. -/
theorem IsSmallFunction.isFiniteMeasureSmallError {f a : ℂ → ℂ} (ha : IsSmallFunction f a) :
    IsFiniteMeasureSmallError f (characteristic a ⊤) := ha.2

/-! ### Section 2: Value Divisors and Multiplicity-Filtered / Truncated Counting Functions -/

/-- Nonnegative divisor of `a`-points of `f` on `ℂ` (`(divisor f univ)⁻` for `a = ⊤` and
`(divisor (f · - a₀) univ)⁺` for `a = a₀ : ℂ`), aliasing `ValueDistribution.valueDivisor`. -/
noncomputable abbrev valDivisor (f : ℂ → ℂ) (a : WithTop ℂ) : Function.locallyFinsupp ℂ ℤ :=
  ValueDistribution.valueDivisor f a

theorem valDivisor_top (f : ℂ → ℂ) : valDivisor f ⊤ = (divisor f univ)⁻ :=
  ValueDistribution.valueDivisor_top f

theorem valDivisor_coe (f : ℂ → ℂ) (a₀ : ℂ) :
    valDivisor f (a₀ : WithTop ℂ) = (divisor (fun z ↦ f z - a₀) univ)⁺ :=
  ValueDistribution.valueDivisor_coe f a₀

theorem valDivisor_zero (f : ℂ → ℂ) : valDivisor f 0 = (divisor f univ)⁺ :=
  ValueDistribution.valueDivisor_zero f

theorem valDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ valDivisor f a :=
  ValueDistribution.valueDivisor_nonneg f a

theorem valDivisor_apply_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    0 ≤ valDivisor f a z :=
  valDivisor_nonneg f a z

theorem logCounting_valDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valDivisor f a).logCounting = logCounting f a :=
  ValueDistribution.logCounting_valueDivisor f a

theorem truncatedLogCounting_valDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valDivisor f a).truncate₁.logCounting = truncatedLogCounting f a :=
  ValueDistribution.logCounting_valueDivisor_truncate₁ f a

theorem valDivisor_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) : valDivisor f a = valDivisor g a :=
  ValueDistribution.valueDivisor_congr_codiscrete hfg a

private noncomputable def countingGeDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valDivisor f a).mapRange (fun m ↦ if 1 ≤ p ∧ (p : ℤ) ≤ m then m else 0) (by simp)

private noncomputable def reducedCountingGeDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valDivisor f a).mapRange (fun m ↦ if 1 ≤ p ∧ (p : ℤ) ≤ m then 1 else 0) (by simp; omega)

private noncomputable def countingLeDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valDivisor f a).mapRange (fun m ↦ if m ≤ (p : ℤ) then m else 0) (by simp)

private noncomputable def reducedCountingLeDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valDivisor f a).mapRange (fun m ↦ if 1 ≤ m ∧ m ≤ (p : ℤ) then 1 else 0) (by simp)

/-- Counting function `N(r, a; f | ≥ p)` of `a`-points of `f` with multiplicity `≥ p`,
wrapping `ValueDistribution.restrictedLogCounting`. -/
noncomputable def countingGe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  ValueDistribution.restrictedLogCounting f a (fun m ↦ 1 ≤ p ∧ p ≤ m) r

/-- Reduced counting function `N̄(r, a; f | ≥ p)` of `a`-points of `f` with multiplicity `≥ p`,
wrapping `ValueDistribution.restrictedTruncatedLogCounting`. -/
noncomputable def reducedCountingGe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  ValueDistribution.restrictedTruncatedLogCounting f a (fun m ↦ 1 ≤ p ∧ p ≤ m) r

/-- Counting function `N(r, a; f | ≤ p)` of `a`-points of `f` with multiplicity `≤ p`,
wrapping `ValueDistribution.restrictedLogCounting`. -/
noncomputable def countingLe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  ValueDistribution.restrictedLogCounting f a (fun m ↦ m ≤ p) r

/-- Reduced counting function `N̄(r, a; f | ≤ p)` of `a`-points of `f` with multiplicity `≤ p`,
wrapping `ValueDistribution.restrictedTruncatedLogCounting`. -/
noncomputable def reducedCountingLe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  ValueDistribution.restrictedTruncatedLogCounting f a (fun m ↦ 1 ≤ m ∧ m ≤ p) r

private lemma countingGe_eq_divisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    countingGe f a p r = (countingGeDivisor f a p).logCounting r := by
  rw [countingGe, ValueDistribution.restrictedLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hnn := valDivisor_apply_nonneg f a z
  rw [ValueDistribution.filterDivisor_apply, countingGeDivisor,
    Function.locallyFinsuppWithin.mapRange_apply]
  change (if 1 ≤ p ∧ p ≤ (valDivisor f a z).toNat then valDivisor f a z else 0) = _
  split_ifs <;> omega

private lemma reducedCountingGe_eq_divisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    reducedCountingGe f a p r = (reducedCountingGeDivisor f a p).logCounting r := by
  rw [reducedCountingGe, ValueDistribution.restrictedTruncatedLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hnn := valDivisor_apply_nonneg f a z
  rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.filterDivisor_apply,
    reducedCountingGeDivisor, Function.locallyFinsuppWithin.mapRange_apply]
  change min (if 1 ≤ p ∧ p ≤ (valDivisor f a z).toNat then valDivisor f a z else 0) 1 = _
  split_ifs <;> omega

private lemma countingLe_eq_divisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    countingLe f a p r = (countingLeDivisor f a p).logCounting r := by
  rw [countingLe, ValueDistribution.restrictedLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hnn := valDivisor_apply_nonneg f a z
  rw [ValueDistribution.filterDivisor_apply, countingLeDivisor,
    Function.locallyFinsuppWithin.mapRange_apply]
  change (if (valDivisor f a z).toNat ≤ p then valDivisor f a z else 0) = _
  split_ifs <;> omega

private lemma reducedCountingLe_eq_divisor (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    reducedCountingLe f a p r = (reducedCountingLeDivisor f a p).logCounting r := by
  rw [reducedCountingLe, ValueDistribution.restrictedTruncatedLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hnn := valDivisor_apply_nonneg f a z
  rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.filterDivisor_apply,
    reducedCountingLeDivisor, Function.locallyFinsuppWithin.mapRange_apply]
  change min (if 1 ≤ (valDivisor f a z).toNat ∧ (valDivisor f a z).toNat ≤ p
    then valDivisor f a z else 0) 1 = _
  split_ifs <;> omega

theorem countingGe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingGe f a p r :=
  ValueDistribution.restrictedLogCounting_nonneg f a _ hr

theorem reducedCountingGe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedCountingGe f a p r :=
  ValueDistribution.restrictedTruncatedLogCounting_nonneg f a _ hr

theorem countingLe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingLe f a p r :=
  ValueDistribution.restrictedLogCounting_nonneg f a _ hr

theorem reducedCountingLe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedCountingLe f a p r :=
  ValueDistribution.restrictedTruncatedLogCounting_nonneg f a _ hr

@[simp]
theorem reducedCountingGe_one (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingGe f a 1 r = truncatedLogCounting f a r := by
  rw [← truncatedLogCounting_valDivisor, reducedCountingGe_eq_divisor]
  have hdiv : reducedCountingGeDivisor f a 1 = (valDivisor f a).truncate₁ := by
    ext z
    simp only [reducedCountingGeDivisor, Function.locallyFinsuppWithin.mapRange_apply]
    have hnn := valDivisor_apply_nonneg f a z
    norm_num; omega
  rw [hdiv]

/-- The `p`-truncated counting function `N_p(r, a; f) = ∑_{j=1}^p N̄(r, a; f | ≥ j)`
(Definition 1.2). -/
noncomputable def pTruncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 p, reducedCountingGe f a j r

/-- Definitional formula for `pTruncatedLogCounting`. -/
theorem pTruncatedLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    pTruncatedLogCounting f a p r = ∑ j ∈ Finset.Icc 1 p, reducedCountingGe f a j r := by rfl

private lemma sum_Icc_ite_eq_min {m : ℤ} (hm : 0 ≤ m) (p : ℕ) :
    ∑ j ∈ Finset.Icc 1 p, (if 1 ≤ j ∧ (j : ℤ) ≤ m then (1 : ℤ) else 0) = min m (p : ℤ) := by
  induction p with
  | zero =>
    simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    exact (min_eq_right hm).symm
  | succ p ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.le_add_left, true_and]
    push_cast
    split_ifs <;> omega

/-- `pTruncatedLogCounting f a p r` equals the logarithmic counting function of the
`p`-truncated divisor `min (valDivisor f a) p`. -/
theorem pTruncatedLogCounting_eq_truncate_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ)
    (r : ℝ) :
    pTruncatedLogCounting f a p r =
      ((valDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r := by
  rw [pTruncatedLogCounting_def]
  simp only [reducedCountingGe_eq_divisor]
  have hmap : (∑ j ∈ Finset.Icc 1 p, reducedCountingGeDivisor f a j).logCounting r =
      ∑ j ∈ Finset.Icc 1 p, (reducedCountingGeDivisor f a j).logCounting r := by
    rw [map_sum]; simp
  rw [← hmap]
  have hdiv : (∑ j ∈ Finset.Icc 1 p, reducedCountingGeDivisor f a j) =
      (valDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p) := by
    ext z
    rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    simp only [reducedCountingGeDivisor, Function.locallyFinsuppWithin.mapRange_apply]
    exact sum_Icc_ite_eq_min (valDivisor_apply_nonneg f a z) p
  rw [hdiv]

@[simp]
theorem pTruncatedLogCounting_zero (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    pTruncatedLogCounting f a 0 r = 0 := by
  simp [pTruncatedLogCounting_def]

@[simp]
theorem pTruncatedLogCounting_one (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    pTruncatedLogCounting f a 1 r = truncatedLogCounting f a r := by
  simp [pTruncatedLogCounting_def]

theorem pTruncatedLogCounting_two (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    pTruncatedLogCounting f a 2 r = truncatedLogCounting f a r + reducedCountingGe f a 2 r := by
  rw [pTruncatedLogCounting_def, Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton, reducedCountingGe_one]

theorem pTruncatedLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ pTruncatedLogCounting f a p r :=
  Finset.sum_nonneg fun j _ ↦ reducedCountingGe_nonneg f a j hr

theorem pTruncatedLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : pTruncatedLogCounting f a p r ≤ logCounting f a r := by
  rw [pTruncatedLogCounting_eq_truncate_logCounting, ← logCounting_valDivisor]
  exact Function.locallyFinsuppWithin.logCounting_le
    (Function.locallyFinsuppWithin.truncate_le _ _ _) hr

theorem pTruncatedLogCounting_mono_p (f : ℂ → ℂ) (a : WithTop ℂ) {p q : ℕ} (hpq : p ≤ q)
    {r : ℝ} (hr : 1 ≤ r) :
    pTruncatedLogCounting f a p r ≤ pTruncatedLogCounting f a q r := by
  rw [pTruncatedLogCounting_def, pTruncatedLogCounting_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hpq)
    fun j _ _ ↦ reducedCountingGe_nonneg f a j hr

theorem pTruncatedLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    pTruncatedLogCounting f a p r = pTruncatedLogCounting g a p r := by
  simp only [pTruncatedLogCounting_eq_truncate_logCounting, valDivisor_congr_codiscrete hfg a]

/-- `N̄(r, a; f) ≤ N_p(r, a; f)` for `1 ≤ p` and `1 ≤ r`. -/
theorem truncatedLogCounting_le_pTruncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) {p : ℕ}
    (hp : 1 ≤ p) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting f a r ≤ pTruncatedLogCounting f a p r := by
  simpa using pTruncatedLogCounting_mono_p f a hp hr

/-! ### Section 3: Deficiencies `δ_p`, `Θ`, `δ` and Power Truncation `μ_p`, `μ_p*` -/

/-- `p`-truncated Nevanlinna deficiency `δ_p(a, f) = 1 - limsup_{r → ∞} N_p(r, a; f) / T(r, f)`
(Definition 1.3). -/
noncomputable def deficiencyP (p : ℕ) (a : WithTop ℂ) (f : ℂ → ℂ) : ℝ :=
  1 - limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop

/-- Ramification index `Θ(a, f) = δ_1(a, f) = 1 - limsup_{r → ∞} N̄(r, a; f) / T(r, f)`. -/
noncomputable def ramificationIndex (a : WithTop ℂ) (f : ℂ → ℂ) : ℝ :=
  deficiencyP 1 a f

/-- Classical Nevanlinna deficiency `δ(a, f) = 1 - limsup_{r → ∞} N(r, a; f) / T(r, f)`. -/
noncomputable def deficiency (a : WithTop ℂ) (f : ℂ → ℂ) : ℝ :=
  1 - limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop

theorem deficiencyP_def (p : ℕ) (a : WithTop ℂ) (f : ℂ → ℂ) :
    deficiencyP p a f =
      1 - limsup (fun r ↦ pTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop := by rfl

theorem ramificationIndex_def (a : WithTop ℂ) (f : ℂ → ℂ) :
    ramificationIndex a f = deficiencyP 1 a f := by rfl

theorem ramificationIndex_eq_one_sub_limsup_truncated (a : WithTop ℂ) (f : ℂ → ℂ) :
    ramificationIndex a f =
      1 - limsup (fun r ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop := by
  simp [ramificationIndex_def, deficiencyP_def]

theorem deficiency_def (a : WithTop ℂ) (f : ℂ → ℂ) :
    deficiency a f =
      1 - limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop := by rfl

/-- `μ_p = min {n, p}` (Definition 1.4). -/
def mu (n p : ℕ) : ℕ := min n p

/-- `μ_p* = p + 1 - μ_p` (Definition 1.4). -/
def muStar (n p : ℕ) : ℕ := p + 1 - mu n p

theorem mu_def (n p : ℕ) : mu n p = min n p := by rfl

theorem muStar_def (n p : ℕ) : muStar n p = p + 1 - mu n p := by rfl

theorem mu_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) : 1 ≤ mu n p := by
  simp [mu_def, hn, hp]

theorem mu_le_right (n p : ℕ) : mu n p ≤ p := by
  rw [mu_def]; exact min_le_right n p

theorem mu_le_left (n p : ℕ) : mu n p ≤ n := by
  rw [mu_def]; exact min_le_left n p

theorem muStar_pos {n p : ℕ} : 1 ≤ muStar n p := by
  have h := mu_le_right n p
  rw [muStar_def]; omega

private lemma min_mul_le_mu_mul_min (n p m : ℕ) (hn : 1 ≤ n) :
    min (n * m) p ≤ min n p * min m (p + 1 - min n p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hnp : n ≥ p
    · have hmin : min n p = p := min_eq_right hnp
      rw [hmin]
      have hsub : p + 1 - p = 1 := by omega
      have hm1 : 1 ≤ m := hm
      rw [hsub, min_eq_right hm1, mul_one]
      exact min_le_right _ _
    · have hnp' : n < p := Nat.lt_of_not_ge hnp
      have hmin : min n p = n := min_eq_left hnp'.le
      rw [hmin]
      by_cases hm_le : m ≤ p + 1 - n
      · rw [min_eq_left hm_le]
        exact min_le_left _ _
      · have hm_gt : p + 1 - n < m := Nat.lt_of_not_ge hm_le
        rw [min_eq_right hm_gt.le]
        refine (min_le_right (n * m) p).trans ?_
        have hprod : p ≤ n * (p + 1 - n) := by
          zify [hn, hnp'.le, show n ≤ p + 1 by omega]
          nlinarith
        exact hprod

/-- Multiplicity comparison inequality from Definition 1.4:
for `1 ≤ n`, `1 ≤ p`, meromorphic `f`, and `1 ≤ r`,
`N_p(r, 0; f^n) ≤ μ_p * N_{μ_p*}(r, 0; f)`. -/
theorem pTruncatedLogCounting_pow_zero_le {f : ℂ → ℂ} (hf : Meromorphic f) {n p : ℕ}
    (hn : 1 ≤ n) (_hp : 1 ≤ p) {r : ℝ} (hr : 1 ≤ r) :
    pTruncatedLogCounting (f ^ n) 0 p r ≤
      (mu n p : ℝ) * pTruncatedLogCounting f 0 (muStar n p) r := by
  by_cases hf0 : f =ᶠ[codiscrete ℂ] 0
  · have hn0 : n ≠ 0 := by omega
    have hfn0 : f ^ n =ᶠ[codiscrete ℂ] 0 := hf0.mono fun z hz ↦ by simp [hz, hn0]
    have hdiv0 : valDivisor (f ^ n) 0 = 0 := by
      rw [valDivisor_congr_codiscrete hfn0 0, valDivisor_zero]
      have hdz : divisor (0 : ℂ → ℂ) univ = 0 := by
        change divisor (fun _ : ℂ ↦ (0 : ℂ)) univ = 0
        exact divisor_const (0 : ℂ)
      rw [hdz]; simp
    rw [pTruncatedLogCounting_eq_truncate_logCounting, hdiv0]
    simp only [Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
    exact mul_nonneg (Nat.cast_nonneg _) (pTruncatedLogCounting_nonneg f 0 (muStar n p) hr)
  · rw [pTruncatedLogCounting_eq_truncate_logCounting,
      pTruncatedLogCounting_eq_truncate_logCounting]
    have hnsmul : (mu n p : ℝ) * ((valDivisor f 0).truncate (muStar n p : ℤ)
        (Int.natCast_nonneg _)).logCounting r =
        ((mu n p : ℕ) • ((valDivisor f 0).truncate (muStar n p : ℤ)
          (Int.natCast_nonneg _))).logCounting r := by
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [hnsmul]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
      valDivisor_zero]
    have hdiv_pow : (divisor (f ^ n) univ)⁺ z = (n : ℤ) * (divisor f univ)⁺ z := by
      rw [divisor_pow hf.meromorphicOn n, Function.locallyFinsuppWithin.posPart_apply,
        Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_nsmul,
        Pi.smul_apply, nsmul_eq_mul, posPart_def, posPart_def]
      change max ((n : ℤ) * divisor f univ z) 0 = (n : ℤ) * max (divisor f univ z) 0
      rcases le_total (divisor f univ z) 0 with h | h
      · simp [max_eq_right h,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h)]
      · simp [max_eq_left h, max_eq_left (mul_nonneg (Int.natCast_nonneg n) h)]
    rw [hdiv_pow]
    set m : ℕ := ((divisor f univ)⁺ z).toNat
    have hm_eq : (divisor f univ)⁺ z = (m : ℤ) := by
      have hnn : 0 ≤ (divisor f univ)⁺ z := posPart_nonneg (divisor f univ) z
      exact (Int.toNat_of_nonneg hnn).symm
    rw [hm_eq, mu_def, muStar_def]
    exact_mod_cast min_mul_le_mu_mul_min n p m hn

end Papers.arxiv_1608_02228
