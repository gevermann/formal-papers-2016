module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Value Sharing, Small Functions, and Restricted Counting Functions

Foundational Nevanlinna value-sharing definitions, finite-measure small error terms `S(r, f)`,
small meromorphic functions, and multiplicity-restricted / shared counting functions for
Banerjee and Chakraborty, *On the Generalizations Of Br\"{u}ck Conjecture* (`arXiv:1608.02543`).

## Main declarations

* `NonConstantMeromorphic`: non-constant meromorphic functions on `ℂ`.
* `IsSmallErrorMeas`, `IsSmallFunction`, `HasInfiniteLinearMeasure`: finite-measure small error
  quantities `S(r, f)`, small meromorphic functions, and sets `I ⊆ (0, ∞)` of infinite linear
  measure.
* `valMult`, `valDivisor`, `truncatedAPoints`, `distinctTruncatedAPoints`,
  `ShareValueIM`, `ShareValueCM`, `ShareTruncatedIM`.
* `countingGe`, `reducedCountingGe`, `countingLe`, `reducedCountingLe`, `countingLt`,
  `truncatedOrderCounting` (`N_p`), `countingLargeDiff` (`\ol N_L`), `countingGtEq`,
  `countingSimpleShared` (`N_E^{1)}`), `countingMultShared` (`\ol N_E^{(2}`),
  `countingGeMissing`, `countingNeVal`, `reducedCountingNeVal`, `countingDiffMult` (`\ol N_*`),
  `reducedCountingCriticalZero` (`\ol N_0`).
* `truncatedOrderCounting_one`, `truncatedOrderCounting_eq_sum_reducedCountingGe`,
  `countingDiffMult_comm`, `countingDiffMult_eq_add`.

## Source correspondence

* `main.tex`, Section 1 (lines 52–68, 165–178) and Section 2
  (line 181).
-/

@[expose] public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Section 1: Non-Constant Meromorphic Functions, Small Errors, and Value Sharing -/

/-- A function `f : ℂ → ℂ` is a non-constant meromorphic function on `ℂ` if `Meromorphic f` holds
and `f` is not codiscretely equal to any constant `w : ℂ`. -/
def NonConstantMeromorphic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w

/-- Definitional characterization of `NonConstantMeromorphic`. -/
theorem nonConstantMeromorphic_def (f : ℂ → ℂ) :
    NonConstantMeromorphic f ↔ Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
  Iff.rfl

/-- A non-constant meromorphic function is meromorphic on `ℂ`. -/
theorem NonConstantMeromorphic.meromorphic {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) :
    Meromorphic f := hf.1

/-- A non-constant meromorphic function is not codiscretely zero. -/
theorem NonConstantMeromorphic.not_eventuallyEq_zero {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) :
    ¬ (f =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hf.2 ⟨0, h0⟩

/-- A non-constant meromorphic function has finite meromorphic order at every `z : ℂ`. -/
theorem NonConstantMeromorphic.meromorphicOrderAt_ne_top {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hf.not_eventuallyEq_zero
    ((hf.meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

/-- A set `I : Set ℝ` of positive real numbers of infinite linear measure (`main.tex:67`). -/
def HasInfiniteLinearMeasure (I : Set ℝ) : Prop :=
  I ⊆ Set.Ioi 0 ∧ MeasureTheory.volume I = ⊤

/-- Definitional characterization of `HasInfiniteLinearMeasure`. -/
theorem hasInfiniteLinearMeasure_def (I : Set ℝ) :
    HasInfiniteLinearMeasure I ↔ I ⊆ Set.Ioi 0 ∧ MeasureTheory.volume I = ⊤ := Iff.rfl

/-- A quantity `S : ℝ → ℝ` is `S(r, f)` in the sense of `main.tex:60-61`: there exists an
exceptional set `E ⊆ (0, ∞)` of finite linear measure outside which `S r = o(T(r, f))`. -/
def IsSmallErrorMeas (f : ℂ → ℂ) (S : ℝ → ℝ) : Prop :=
  ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r

/-- Definitional characterization of `IsSmallErrorMeas`. -/
theorem isSmallErrorMeas_def (f : ℂ → ℂ) (S : ℝ → ℝ) :
    IsSmallErrorMeas f S ↔
      ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
        ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r := Iff.rfl

/-- Any finite-measure small error term is also a zero-upper-density `IsSmallError`. -/
theorem IsSmallErrorMeas.isSmallError {f : ℂ → ℂ} {S : ℝ → ℝ} (h : IsSmallErrorMeas f S) :
    ValueDistribution.IsSmallError f S := by
  obtain ⟨E, _, hE, hbd⟩ := h
  exact ⟨E, hasZeroUpperDensity_of_measure_ne_top hE.ne, hbd⟩

/-- The zero function is `S(r, f)`. -/
theorem IsSmallErrorMeas.zero (f : ℂ → ℂ) : IsSmallErrorMeas f (fun _ ↦ 0) :=
  ⟨∅, empty_subset _, by simp, fun ε hε ↦ by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr _
    simpa [abs_zero] using mul_nonneg hε.le (characteristic_nonneg hr)⟩

/-- Negation preserves `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.neg {f : ℂ → ℂ} {S : ℝ → ℝ} (h : IsSmallErrorMeas f S) :
    IsSmallErrorMeas f (fun r ↦ -S r) := by
  obtain ⟨E, hEsub, hE, hbd⟩ := h
  exact ⟨E, hEsub, hE, fun ε hε ↦ (hbd ε hε).mono fun r hr hrE ↦ by simpa [abs_neg] using hr hrE⟩

/-- Sum of two `IsSmallErrorMeas` quantities is `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.add {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallErrorMeas f S₁) (h₂ : IsSmallErrorMeas f S₂) :
    IsSmallErrorMeas f (fun r ↦ S₁ r + S₂ r) := by
  obtain ⟨E₁, hE₁sub, hE₁, hbd₁⟩ := h₁
  obtain ⟨E₂, hE₂sub, hE₂, hbd₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, union_subset hE₁sub hE₂sub, measure_union_lt_top hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  have h1 := hr₁ fun h ↦ hrE (Or.inl h)
  have h2 := hr₂ fun h ↦ hrE (Or.inr h)
  calc |S₁ r + S₂ r| ≤ |S₁ r| + |S₂ r| := abs_add_le _ _
    _ ≤ (ε / 2) * characteristic f ⊤ r + (ε / 2) * characteristic f ⊤ r := add_le_add h1 h2
    _ = ε * characteristic f ⊤ r := by ring

/-- Difference of two `IsSmallErrorMeas` quantities is `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.sub {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallErrorMeas f S₁) (h₂ : IsSmallErrorMeas f S₂) :
    IsSmallErrorMeas f (fun r ↦ S₁ r - S₂ r) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiple preserves `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.const_mul {f : ℂ → ℂ} {S : ℝ → ℝ} (c : ℝ)
    (h : IsSmallErrorMeas f S) : IsSmallErrorMeas f (fun r ↦ c * S r) := by
  obtain ⟨E, hEsub, hE, hbd⟩ := h
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr _
    simpa [zero_mul, abs_zero] using mul_nonneg hε.le (characteristic_nonneg hr)
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨E, hEsub, hE, fun ε hε ↦ ?_⟩
    filter_upwards [hbd (ε / |c|) (div_pos hε hc_pos)] with r hr hrE
    rw [abs_mul]
    calc |c| * |S r| ≤ |c| * ((ε / |c|) * characteristic f ⊤ r) :=
          mul_le_mul_of_nonneg_left (hr hrE) (abs_nonneg c)
      _ = ε * characteristic f ⊤ r := by field_simp [hc_pos.ne']

/-- Finite sums preserve `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.sum {ι : Type*} {f : ℂ → ℂ} (s : Finset ι) {S : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsSmallErrorMeas f (S i)) :
    IsSmallErrorMeas f (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSmallErrorMeas.zero f
  | insert i s hi ih =>
    have hi_h := h i (Finset.mem_insert_self i s)
    have hs_h := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hi_h.add hs_h

/-- Comparison lemma: if `|S₁ r| ≤ |S₂ r|` eventually, then `IsSmallErrorMeas f S₂` implies
`IsSmallErrorMeas f S₁`. -/
theorem IsSmallErrorMeas.of_abs_le {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ r : ℝ in atTop, |S₁ r| ≤ |S₂ r|) (h₂ : IsSmallErrorMeas f S₂) :
    IsSmallErrorMeas f S₁ := by
  obtain ⟨E, hEsub, hE, hbd⟩ := h₂
  refine ⟨E, hEsub, hE, fun ε hε ↦ ?_⟩
  filter_upwards [h₁, hbd ε hε] with r hr1 hr2 hrE
  exact hr1.trans (hr2 hrE)

/-- Pointwise asymptotic equality eventually preserves `IsSmallErrorMeas`. -/
theorem IsSmallErrorMeas.congr_eventually {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (heq : S₁ =ᶠ[atTop] S₂) (h : IsSmallErrorMeas f S₁) : IsSmallErrorMeas f S₂ :=
  h.of_abs_le (heq.mono fun _ hr ↦ by rw [hr])

/-- If `T(r, f) → ∞`, then any bounded function is `S(r, f)`. -/
theorem IsSmallErrorMeas.of_isBigO_one {f : ℂ → ℂ}
    (ht : Tendsto (characteristic f ⊤) atTop atTop) {S : ℝ → ℝ}
    (hO : S =O[atTop] (1 : ℝ → ℝ)) : IsSmallErrorMeas f S := by
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  have hM : ∀ᶠ r in atTop, max C 0 ≤ ε * characteristic f ⊤ r := by
    have hdiv : ∀ᶠ r in atTop, max C 0 / ε ≤ characteristic f ⊤ r :=
      ht.eventually_ge_atTop (max C 0 / ε)
    filter_upwards [hdiv] with r hr
    exact (div_le_iff₀' hε).mp hr
  filter_upwards [hC, hM] with r hrC hrM _
  simp only [Pi.one_apply, Real.norm_eq_abs, norm_one, mul_one] at hrC
  exact hrC.trans ((le_max_left C 0).trans hrM)

/-- Any constant function is `S(r, f)` whenever `T(r, f) → ∞`. -/
theorem IsSmallErrorMeas.of_const {f : ℂ → ℂ}
    (ht : Tendsto (characteristic f ⊤) atTop atTop) (c : ℝ) :
    IsSmallErrorMeas f (fun _ ↦ c) :=
  IsSmallErrorMeas.of_isBigO_one ht
    (Asymptotics.IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp))

/-- Any `S = O(log r)` is `S(r, f)` when `log r = o(T(r, f))`. -/
theorem IsSmallErrorMeas.of_isBigO_log {f : ℂ → ℂ} (hf : IsTranscendental f)
    {S : ℝ → ℝ} (hO : S =O[atTop] Real.log) : IsSmallErrorMeas f S := by
  obtain ⟨C, hC⟩ := hO.bound
  set C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) := hf.2.2
  have hlt := hlim.eventually (Iio_mem_nhds (div_pos hε hC'_pos))
  filter_upwards [hC, hlt, eventually_ge_atTop (1 : ℝ), hf.2.1] with r hr hlt' hr1 hTpos _
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hr
  have h1 : Real.log r < (ε / C') * characteristic f ⊤ r := (div_lt_iff₀ hTpos).mp hlt'
  have hC_le : C ≤ C' := le_max_left C 1
  calc |S r| ≤ C * Real.log r := hr
    _ ≤ C' * Real.log r := mul_le_mul_of_nonneg_right hC_le hlog_nn
    _ ≤ C' * ((ε / C') * characteristic f ⊤ r) := mul_le_mul_of_nonneg_left h1.le hC'_pos.le
    _ = ε * characteristic f ⊤ r := by field_simp [hC'_pos.ne']

/-- A meromorphic function `a : ℂ → ℂ` is a small function with respect to `f` (`main.tex:63`)
provided `T(r, a) = S(r, f)`. -/
def IsSmallFunction (f a : ℂ → ℂ) : Prop :=
  Meromorphic a ∧ IsSmallErrorMeas f (characteristic a ⊤)

/-- Definitional characterization of `IsSmallFunction`. -/
theorem isSmallFunction_def (f a : ℂ → ℂ) :
    IsSmallFunction f a ↔ Meromorphic a ∧ IsSmallErrorMeas f (characteristic a ⊤) := Iff.rfl

/-- Any constant function is a small function when `T(r, f) → ∞`. -/
theorem isSmallFunction_const {f : ℂ → ℂ} (ht : Tendsto (characteristic f ⊤) atTop atTop)
    (c : ℂ) : IsSmallFunction f (fun _ ↦ c) := by
  refine ⟨Meromorphic.const c, ?_⟩
  simp only [characteristic_const]
  exact IsSmallErrorMeas.of_const ht (Real.posLog ‖c‖)

/-- The `a`-point multiplicity of `f : ℂ → ℂ` at `z : ℂ` for `a : WithTop ℂ` (`0` if `f` is not
`a`-valued at `z` or `f ≡ a`). -/
noncomputable def valMult (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) : ℕ :=
  match a with
  | ⊤ => poleMultiplicity f z
  | (a₀ : ℂ) => zeroMultiplicity (fun w ↦ f w - a₀) z

@[simp]
theorem valMult_top (f : ℂ → ℂ) (z : ℂ) : valMult f ⊤ z = poleMultiplicity f z := rfl

@[simp]
theorem valMult_coe (f : ℂ → ℂ) (a₀ z : ℂ) :
    valMult f a₀ z = zeroMultiplicity (fun w ↦ f w - a₀) z := rfl

@[simp]
theorem valMult_zero (f : ℂ → ℂ) (z : ℂ) : valMult f 0 z = zeroMultiplicity f z := by
  simpa using valMult_coe f 0 z

/-- The non-negative `a`-point divisor of `f : ℂ → ℂ` on `ℂ`. -/
noncomputable def valDivisor (f : ℂ → ℂ) (a : WithTop ℂ) : Function.locallyFinsupp ℂ ℤ :=
  match a with
  | ⊤ => (divisor f univ)⁻
  | (a₀ : ℂ) => (divisor (fun w ↦ f w - a₀) univ)⁺

@[simp]
theorem valDivisor_top (f : ℂ → ℂ) : valDivisor f ⊤ = (divisor f univ)⁻ := rfl

@[simp]
theorem valDivisor_coe (f : ℂ → ℂ) (a₀ : ℂ) :
    valDivisor f a₀ = (divisor (fun w ↦ f w - a₀) univ)⁺ := rfl

@[simp]
theorem valDivisor_zero (f : ℂ → ℂ) : valDivisor f 0 = (divisor f univ)⁺ := by
  simpa using valDivisor_coe f 0

theorem valDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ valDivisor f a := by
  cases a with
  | top =>
    rw [valDivisor_top]
    exact negPart_nonneg (divisor f univ)
  | coe a₀ =>
    rw [valDivisor_coe]
    exact posPart_nonneg (divisor (fun w ↦ f w - a₀) univ)

theorem int_cast_valMult (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    (valMult f a z : ℤ) = valDivisor f a z := by
  cases a with
  | top =>
    rw [valMult_top, valDivisor_top, poleMultiplicity_def,
      Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    omega
  | coe a₀ =>
    rw [valMult_coe, valDivisor_coe, zeroMultiplicity_def,
      Function.locallyFinsuppWithin.posPart_apply, posPart_def]
    omega

theorem logCounting_valDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valDivisor f a).logCounting = ValueDistribution.logCounting f a := by
  cases a with
  | top => rw [valDivisor_top, ValueDistribution.logCounting_top]
  | coe a₀ => rw [valDivisor_coe, ValueDistribution.logCounting_coe]

/-- The set `E_{m)}(a; f)` of `a`-points of `f` of multiplicity at most `m : ℕ∞` counted as
pairs `(z, multiplicity)` (`main.tex:56`). -/
def truncatedAPoints (m : ℕ∞) (a : WithTop ℂ) (f : ℂ → ℂ) : Set (ℂ × ℕ) :=
  {p | 0 < p.2 ∧ (p.2 : ℕ∞) ≤ m ∧ valMult f a p.1 = p.2}

/-- The set `\ol E_{m)}(a; f)` of distinct `a`-points of `f` of multiplicity at most `m : ℕ∞`
(`main.tex:57`). -/
def distinctTruncatedAPoints (m : ℕ∞) (a : WithTop ℂ) (f : ℂ → ℂ) : Set ℂ :=
  {z | 0 < valMult f a z ∧ (valMult f a z : ℕ∞) ≤ m}

/-- `f` and `g` satisfy `\ol E_{m)}(a; f) = \ol E_{m)}(a; g)` (`main.tex:58, 139`). -/
def ShareTruncatedIM (m : ℕ∞) (a : WithTop ℂ) (f g : ℂ → ℂ) : Prop :=
  distinctTruncatedAPoints m a f = distinctTruncatedAPoints m a g

/-- `f` and `g` share the value `a` IM (`\ol E_∞(a; f) = \ol E_∞(a; g)`, `main.tex:54, 58`). -/
def ShareValueIM (a : WithTop ℂ) (f g : ℂ → ℂ) : Prop :=
  ShareTruncatedIM ⊤ a f g

/-- `f` and `g` share the value `a` CM (`E_∞(a; f) = E_∞(a; g)`, `main.tex:54, 58`). -/
def ShareValueCM (a : WithTop ℂ) (f g : ℂ → ℂ) : Prop :=
  truncatedAPoints ⊤ a f = truncatedAPoints ⊤ a g

/-- Small-function value sharing IM: `f - a` and `g - a` share `0` IM (`main.tex:64`). -/
def ShareSmallFunIM (a f g : ℂ → ℂ) : Prop :=
  ShareValueIM (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z)

/-- Small-function value sharing CM: `f - a` and `g - a` share `0` CM (`main.tex:64`). -/
def ShareSmallFunCM (a f g : ℂ → ℂ) : Prop :=
  ShareValueCM (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z)

/-- Small-function truncated sharing: `\ol E_{m)}(a, f) = \ol E_{m)}(a, g)` (`main.tex:139`). -/
def ShareSmallFunTruncatedIM (m : ℕ∞) (a f g : ℂ → ℂ) : Prop :=
  ShareTruncatedIM m (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z)

@[simp]
theorem mem_truncatedAPoints (m : ℕ∞) (a : WithTop ℂ) (f : ℂ → ℂ) (p : ℂ × ℕ) :
    p ∈ truncatedAPoints m a f ↔ 0 < p.2 ∧ (p.2 : ℕ∞) ≤ m ∧ valMult f a p.1 = p.2 := Iff.rfl

@[simp]
theorem mem_distinctTruncatedAPoints (m : ℕ∞) (a : WithTop ℂ) (f : ℂ → ℂ) (z : ℂ) :
    z ∈ distinctTruncatedAPoints m a f ↔ 0 < valMult f a z ∧ (valMult f a z : ℕ∞) ≤ m := Iff.rfl

theorem shareTruncatedIM_iff (m : ℕ∞) (a : WithTop ℂ) (f g : ℂ → ℂ) :
    ShareTruncatedIM m a f g ↔
      ∀ z : ℂ, (0 < valMult f a z ∧ (valMult f a z : ℕ∞) ≤ m) ↔
        (0 < valMult g a z ∧ (valMult g a z : ℕ∞) ≤ m) :=
  Set.ext_iff

theorem shareSmallFunIM_def (a f g : ℂ → ℂ) :
    ShareSmallFunIM a f g ↔
      ShareValueIM (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z) := Iff.rfl

theorem shareSmallFunCM_def (a f g : ℂ → ℂ) :
    ShareSmallFunCM a f g ↔
      ShareValueCM (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z) := Iff.rfl

theorem shareSmallFunTruncatedIM_def (m : ℕ∞) (a f g : ℂ → ℂ) :
    ShareSmallFunTruncatedIM m a f g ↔
      ShareTruncatedIM m (0 : WithTop ℂ) (fun z ↦ f z - a z) (fun z ↦ g z - a z) := Iff.rfl

@[simp]
theorem shareValueIM_iff (a : WithTop ℂ) (f g : ℂ → ℂ) :
    ShareValueIM a f g ↔ ∀ z : ℂ, 0 < valMult f a z ↔ 0 < valMult g a z := by
  simp [ShareValueIM, ShareTruncatedIM, Set.ext_iff, distinctTruncatedAPoints]

@[simp]
theorem shareValueCM_iff (a : WithTop ℂ) (f g : ℂ → ℂ) :
    ShareValueCM a f g ↔ ∀ z : ℂ, valMult f a z = valMult g a z := by
  simp only [ShareValueCM, truncatedAPoints, Set.ext_iff, Prod.forall, Set.mem_ofPred_eq]
  constructor
  · intro h z
    by_cases hf : 0 < valMult f a z
    · have h1 : 0 < valMult f a z ∧ (valMult f a z : ℕ∞) ≤ ⊤ ∧
          valMult f a z = valMult f a z := ⟨hf, le_top, rfl⟩
      exact ((h z (valMult f a z)).mp h1).2.2.symm
    · have hf0 : valMult f a z = 0 := Nat.eq_zero_of_not_pos hf
      by_contra hne
      have hg : 0 < valMult g a z := Nat.pos_of_ne_zero fun hg0 ↦ hne (hf0.trans hg0.symm)
      have h1 : 0 < valMult g a z ∧ (valMult g a z : ℕ∞) ≤ ⊤ ∧
          valMult g a z = valMult g a z := ⟨hg, le_top, rfl⟩
      have h2 := (h z (valMult g a z)).mpr h1
      omega
  · intro h z n
    simp only [h]

/-! ### Section 2: Restricted and Shared Counting Functions -/

/-- Restrict a locally finite divisor `D : Function.locallyFinsupp ℂ ℤ` to points satisfying
`P : ℂ → Prop`. -/
noncomputable def filterDivisor (D : Function.locallyFinsupp ℂ ℤ) (P : ℂ → Prop) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z := let _ := Classical.propDecidable (P z); if P z then D z else 0
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    classical
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z hz
    refine ⟨t, ht, hfin.subset ?_⟩
    rintro w ⟨hw, hnw⟩
    refine ⟨hw, fun h0 ↦ hnw ?_⟩
    dsimp only
    split_ifs
    · exact h0
    · rfl

@[simp]
theorem filterDivisor_apply (D : Function.locallyFinsupp ℂ ℤ) (P : ℂ → Prop) (z : ℂ) :
    filterDivisor D P z = let _ := Classical.propDecidable (P z); if P z then D z else 0 := rfl

theorem filterDivisor_nonneg {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) (P : ℂ → Prop) :
    0 ≤ filterDivisor D P := fun z ↦ by
  classical
  simp only [filterDivisor_apply]
  split_ifs
  · exact hD z
  · exact le_rfl

theorem filterDivisor_le {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) (P : ℂ → Prop) :
    filterDivisor D P ≤ D := fun z ↦ by
  classical
  simp only [filterDivisor_apply]
  split_ifs
  · exact le_rfl
  · exact hD z

/-- `N(r, a; f | ≥ p)`: counting function of `a`-points of `f` of multiplicity `≥ p`
(`main.tex:166(i)`). -/
noncomputable def countingGe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ p ≤ valMult f a z)).logCounting r

/-- `\ol N(r, a; f | ≥ p)`: reduced counting function of `a`-points of `f` of multiplicity `≥ p`
(`main.tex:166(i)`). -/
noncomputable def reducedCountingGe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ p ≤ valMult f a z)).truncate₁.logCounting r

/-- `N(r, a; f | ≤ p)`: counting function of `a`-points of `f` of multiplicity `≤ p`
(`main.tex:166(ii)`). -/
noncomputable def countingLe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z ≤ p)).logCounting r

/-- `\ol N(r, a; f | ≤ p)`: reduced counting function of `a`-points of `f` of multiplicity `≤ p`
(`main.tex:166(ii)`). -/
noncomputable def reducedCountingLe (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z ≤ p)).truncate₁.logCounting r

/-- `N(r, a; f | < k)`: counting function of `a`-points of `f` of multiplicity `< k`
(`main.tex:184`). -/
noncomputable def countingLt (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z < k)).logCounting r

/-- `N_p(r, a; f)`: `p`-truncated counting function (`main.tex:167`). -/
noncomputable def truncatedOrderCounting (p : ℕ) (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  ((valDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r

/-- `\ol N_L(r, a; f, g)`: reduced counting function of `a`-points where `mult_f > mult_g ≥ 1`
(`main.tex:168`). Note the paper writes `\ol N_L(r, a; f)` suppressing `g`. -/
noncomputable def countingLargeDiff (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ 0 < valMult g a z ∧ valMult g a z < valMult f a z)).truncate₁.logCounting r

/-- `\ol N_{f > s}(r, a; g)`: reduced counting function of `a`-points where `mult_f > mult_g = s`
(`main.tex:168`). -/
noncomputable def countingGtEq (f g : ℂ → ℂ) (a : WithTop ℂ) (s : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ valMult g a z = s ∧ s < valMult f a z)).truncate₁.logCounting r

/-- `N_E^{1)}(r, a; f, g)`: counting function of simple common `a`-points (`p = q = 1`,
`main.tex:168`). -/
noncomputable def countingSimpleShared (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ valMult f a z = 1 ∧ valMult g a z = 1)).truncate₁.logCounting r

/-- `\ol N_E^{(2}(r, a; f, g)`: reduced counting function of common multiple `a`-points of equal
multiplicity (`p = q ≥ 2`, `main.tex:168`). -/
noncomputable def countingMultShared (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ 2 ≤ valMult f a z ∧ valMult f a z = valMult g a z)).truncate₁.logCounting r

/-- `\ol N_{f ≥ k+1}(r, a; f | g ≠ a)`: reduced counting function of `a`-points of `f` of
multiplicity `≥ k + 1` that are not `a`-points of `g` (`main.tex:170`). -/
noncomputable def countingGeMissing (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ k + 1 ≤ valMult f a z ∧ valMult g a z = 0)).truncate₁.logCounting r

/-- `\ol N_{f ≥ m+1}(r, a; f | g ≠ a)` for `m : ℕ∞` (`0` when `m = ⊤`, `main.tex:181`). -/
noncomputable def countingGeMissingENat (f g : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ∞) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a)
    (fun z ↦ m + 1 ≤ (valMult f a z : ℕ∞) ∧ valMult g a z = 0)).truncate₁.logCounting r

/-- `N(r, a; f | g ≠ b)`: counting function of `a`-points of `f` (with multiplicity) that are
not `b`-points of `g` (`main.tex:172`). -/
noncomputable def countingNeVal (f g : ℂ → ℂ) (a b : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ valMult g b z = 0)).logCounting r

/-- `\ol N(r, a; f | g ≠ b)`: reduced counting function of `a`-points of `f` that are not
`b`-points of `g` (`main.tex:140`). -/
noncomputable def reducedCountingNeVal (f g : ℂ → ℂ) (a b : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a) (fun z ↦ valMult g b z = 0)).truncate₁.logCounting r

/-- `\ol N_*(r, a; f, g)`: reduced counting function of `a`-points of `f` and `g` with different
nonzero multiplicities (`main.tex:176`). -/
noncomputable def countingDiffMult (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor f a + valDivisor g a)
    (fun z ↦ 0 < valMult f a z ∧ 0 < valMult g a z ∧
      valMult f a z ≠ valMult g a z)).truncate₁.logCounting r

/-- `\ol N_0(r, 0; F')`: reduced counting function of zeros of `deriv F` that are neither zeros
nor `1`-points of `F` (`main.tex:181`). -/
noncomputable def reducedCountingCriticalZero (F : ℂ → ℂ) (r : ℝ) : ℝ :=
  (filterDivisor (valDivisor (deriv F) 0)
    (fun z ↦ valMult F 0 z = 0 ∧ valMult F (1 : ℂ) z = 0)).truncate₁.logCounting r

/-! ### Section 3: Basic Identities and Bounds for Counting Functions -/

theorem countingGe_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    countingGe f a p r =
      (filterDivisor (valDivisor f a) (fun z ↦ p ≤ valMult f a z)).logCounting r := rfl

theorem reducedCountingGe_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    reducedCountingGe f a p r =
      (filterDivisor (valDivisor f a) (fun z ↦ p ≤ valMult f a z)).truncate₁.logCounting r := rfl

theorem countingLe_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    countingLe f a p r =
      (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z ≤ p)).logCounting r := rfl

theorem reducedCountingLe_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    reducedCountingLe f a p r =
      (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z ≤ p)).truncate₁.logCounting r := rfl

theorem countingLt_def (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    countingLt f a k r =
      (filterDivisor (valDivisor f a) (fun z ↦ valMult f a z < k)).logCounting r := rfl

theorem truncatedOrderCounting_def (p : ℕ) (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    truncatedOrderCounting p f a r =
      ((valDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r := rfl

theorem countingLargeDiff_def (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingLargeDiff f g a r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ 0 < valMult g a z ∧ valMult g a z < valMult f a z)).truncate₁.logCounting r := rfl

theorem countingGtEq_def (f g : ℂ → ℂ) (a : WithTop ℂ) (s : ℕ) (r : ℝ) :
    countingGtEq f g a s r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ valMult g a z = s ∧ s < valMult f a z)).truncate₁.logCounting r := rfl

theorem countingSimpleShared_def (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingSimpleShared f g a r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ valMult f a z = 1 ∧ valMult g a z = 1)).truncate₁.logCounting r := rfl

theorem countingMultShared_def (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingMultShared f g a r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ 2 ≤ valMult f a z ∧ valMult f a z = valMult g a z)).truncate₁.logCounting r := rfl

theorem countingGeMissing_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    countingGeMissing f g a k r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ k + 1 ≤ valMult f a z ∧ valMult g a z = 0)).truncate₁.logCounting r := rfl

theorem countingGeMissingENat_def (f g : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ∞) (r : ℝ) :
    countingGeMissingENat f g a m r =
      (filterDivisor (valDivisor f a)
        (fun z ↦ m + 1 ≤ (valMult f a z : ℕ∞) ∧ valMult g a z = 0)).truncate₁.logCounting r := rfl

theorem countingNeVal_def (f g : ℂ → ℂ) (a b : WithTop ℂ) (r : ℝ) :
    countingNeVal f g a b r =
      (filterDivisor (valDivisor f a) (fun z ↦ valMult g b z = 0)).logCounting r := rfl

theorem reducedCountingNeVal_def (f g : ℂ → ℂ) (a b : WithTop ℂ) (r : ℝ) :
    reducedCountingNeVal f g a b r =
      (filterDivisor (valDivisor f a) (fun z ↦ valMult g b z = 0)).truncate₁.logCounting r := rfl

theorem countingDiffMult_def (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingDiffMult f g a r =
      (filterDivisor (valDivisor f a + valDivisor g a)
        (fun z ↦ 0 < valMult f a z ∧ 0 < valMult g a z ∧
          valMult f a z ≠ valMult g a z)).truncate₁.logCounting r := rfl

theorem reducedCountingCriticalZero_def (F : ℂ → ℂ) (r : ℝ) :
    reducedCountingCriticalZero F r =
      (filterDivisor (valDivisor (deriv F) 0)
        (fun z ↦ valMult F 0 z = 0 ∧ valMult F (1 : ℂ) z = 0)).truncate₁.logCounting r := rfl

@[simp]
theorem countingGeMissingENat_coe (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    countingGeMissingENat f g a k r = countingGeMissing f g a k r := by
  have hdiv :
      (filterDivisor (valDivisor f a)
        (fun z ↦ (k : ℕ∞) + 1 ≤ (valMult f a z : ℕ∞) ∧ valMult g a z = 0)).truncate₁ =
      (filterDivisor (valDivisor f a)
        (fun z ↦ k + 1 ≤ valMult f a z ∧ valMult g a z = 0)).truncate₁ := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
    norm_cast
  simp only [countingGeMissingENat, countingGeMissing, hdiv]

@[simp]
theorem countingGeMissingENat_top (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingGeMissingENat f g a ⊤ r = 0 := by
  classical
  have hdiv : (filterDivisor (valDivisor f a) fun _ : ℂ ↦ False) = 0 := by
    ext z
    simp [filterDivisor_apply]
  simp [countingGeMissingENat, hdiv]

theorem countingGeMissingENat_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ∞) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ countingGeMissingENat f g a m r :=
  Function.locallyFinsuppWithin.logCounting_truncate_nonneg
    (filterDivisor_nonneg (valDivisor_nonneg f a) _) hr

@[simp]
theorem truncatedOrderCounting_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    truncatedOrderCounting 1 f a = truncatedLogCounting f a := by
  ext r
  cases a with
  | top => rfl
  | coe a₀ => rfl

theorem truncatedOrderCounting_nonneg {p : ℕ} {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ truncatedOrderCounting p f a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (Function.locallyFinsuppWithin.truncate_nonneg _ (Int.natCast_nonneg p) (valDivisor_nonneg f a))
    hr

theorem truncatedOrderCounting_le_logCounting (p : ℕ) (f : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedOrderCounting p f a r ≤ ValueDistribution.logCounting f a r := by
  rw [← logCounting_valDivisor f a]
  exact Function.locallyFinsuppWithin.logCounting_le
    (Function.locallyFinsuppWithin.truncate_le _ _ _) hr

theorem countingGe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingGe f a p r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valDivisor_nonneg f a) _) hr

theorem reducedCountingGe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedCountingGe f a p r :=
  Function.locallyFinsuppWithin.logCounting_truncate_nonneg
    (filterDivisor_nonneg (valDivisor_nonneg f a) _) hr

theorem countingLe_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingLe f a p r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valDivisor_nonneg f a) _) hr

theorem countingLt_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingLt f a k r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valDivisor_nonneg f a) _) hr

theorem reducedCountingGe_one_eq (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedCountingGe f a 1 = truncatedLogCounting f a := by
  have hdiv : (filterDivisor (valDivisor f a) (fun z ↦ 1 ≤ valMult f a z)).truncate₁ =
      (valDivisor f a).truncate ((1 : ℕ) : ℤ) (Int.natCast_nonneg 1) := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
    rw [← int_cast_valMult f a z]
    rcases eq_or_ne (valMult f a z) 0 with h0 | hpos
    · simp [h0]
    · have h1 : 1 ≤ valMult f a z := Nat.pos_of_ne_zero hpos
      simp [h1]
  ext r
  rw [← truncatedOrderCounting_one, reducedCountingGe, truncatedOrderCounting, hdiv]

/-- Paper formula (`main.tex:167`): `N_p(r, a; f) = ∑_{j=1}^p \ol N(r, a; f | ≥ j)`. -/
theorem truncatedOrderCounting_eq_sum_reducedCountingGe (p : ℕ) (f : ℂ → ℂ) (a : WithTop ℂ)
    (r : ℝ) :
    truncatedOrderCounting p f a r =
      ∑ j ∈ Finset.Icc 1 p, reducedCountingGe f a j r := by
  have hdiv : (valDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p) =
      ∑ j ∈ Finset.Icc 1 p,
        (filterDivisor (valDivisor f a) (fun z ↦ j ≤ valMult f a z)).truncate₁ := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, filterDivisor_apply]
    rw [← int_cast_valMult f a z]
    have hsum : ∀ (m : ℕ), (min (m : ℤ) (p : ℤ)) =
        ∑ j ∈ Finset.Icc 1 p, min (if j ≤ m then (m : ℤ) else 0) 1 := by
      intro m
      classical
      have hterm : ∀ j ∈ Finset.Icc 1 p,
          min (if j ≤ m then (m : ℤ) else 0) 1 = if j ≤ m then (1 : ℤ) else 0 := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        split_ifs with hjm
        · have : (1 : ℤ) ≤ m := by omega
          exact min_eq_right this
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have hset : (Finset.Icc 1 p).filter (· ≤ m) = Finset.Icc 1 (min m p) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hset, Nat.card_Icc]
      omega
    convert hsum (valMult f a z)
  rw [truncatedOrderCounting, hdiv, map_sum, Finset.sum_apply]
  rfl

theorem countingLe_add_countingGe (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    countingLe f a k r + countingGe f a (k + 1) r = ValueDistribution.logCounting f a r := by
  have hdiv : filterDivisor (valDivisor f a) (fun z ↦ valMult f a z ≤ k) +
      filterDivisor (valDivisor f a) (fun z ↦ k + 1 ≤ valMult f a z) = valDivisor f a := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, filterDivisor_apply]
    by_cases h : valMult f a z ≤ k
    · have hnot : ¬ (k + 1 ≤ valMult f a z) := by omega
      simp [h, hnot]
    · have hge : k + 1 ≤ valMult f a z := by omega
      simp [h, hge]
  rw [countingLe, countingGe, ← Pi.add_apply (f := (filterDivisor _ _).logCounting),
    ← map_add, hdiv, logCounting_valDivisor]

theorem countingLt_add_countingGe (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    countingLt f a k r + countingGe f a k r = ValueDistribution.logCounting f a r := by
  have hdiv : filterDivisor (valDivisor f a) (fun z ↦ valMult f a z < k) +
      filterDivisor (valDivisor f a) (fun z ↦ k ≤ valMult f a z) = valDivisor f a := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, filterDivisor_apply]
    by_cases h : valMult f a z < k
    · have hnot : ¬ (k ≤ valMult f a z) := by omega
      simp [h, hnot]
    · have hge : k ≤ valMult f a z := by omega
      simp [h, hge]
  rw [countingLt, countingGe, ← Pi.add_apply (f := (filterDivisor _ _).logCounting),
    ← map_add, hdiv, logCounting_valDivisor]

/-- Symmetry of `\ol N_*(r, a; f, g)` (`main.tex:178`). -/
theorem countingDiffMult_comm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    countingDiffMult f g a = countingDiffMult g f a := by
  have hdiv :
      (filterDivisor (valDivisor f a + valDivisor g a)
        (fun z ↦ 0 < valMult f a z ∧ 0 < valMult g a z ∧
          valMult f a z ≠ valMult g a z)).truncate₁ =
      (filterDivisor (valDivisor g a + valDivisor f a)
        (fun z ↦ 0 < valMult g a z ∧ 0 < valMult f a z ∧
          valMult g a z ≠ valMult f a z)).truncate₁ := by
    ext z
    classical
    simp only [filterDivisor_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply]
    rw [add_comm (valDivisor f a z) (valDivisor g a z)]
    by_cases h1 : 0 < valMult f a z ∧ 0 < valMult g a z ∧ valMult f a z ≠ valMult g a z
    · have h2 : 0 < valMult g a z ∧ 0 < valMult f a z ∧ valMult g a z ≠ valMult f a z := by
        tauto
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 :
          ¬ (0 < valMult g a z ∧ 0 < valMult f a z ∧ valMult g a z ≠ valMult f a z) := by
        tauto
      rw [ite_eq_right h1, ite_eq_right h2]
  ext r
  rw [countingDiffMult, countingDiffMult, hdiv]

/-- Paper identity (`main.tex:178`): `\ol N_*(r, a; f, g) = \ol N_L(r, a; f) + \ol N_L(r, a; g)`. -/
theorem countingDiffMult_eq_add (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingDiffMult f g a r = countingLargeDiff f g a r + countingLargeDiff g f a r := by
  have hdiv :
      (filterDivisor (valDivisor f a + valDivisor g a)
        (fun z ↦ 0 < valMult f a z ∧ 0 < valMult g a z ∧
          valMult f a z ≠ valMult g a z)).truncate₁ =
      (filterDivisor (valDivisor f a)
        (fun z ↦ 0 < valMult g a z ∧ valMult g a z < valMult f a z)).truncate₁ +
      (filterDivisor (valDivisor g a)
        (fun z ↦ 0 < valMult f a z ∧ valMult f a z < valMult g a z)).truncate₁ := by
    ext z
    classical
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
    rw [← int_cast_valMult f a z, ← int_cast_valMult g a z]
    rcases Nat.lt_trichotomy (valMult f a z) (valMult g a z) with hlt | heq | hgt
    · by_cases hf0 : 0 < valMult f a z
      · have hg0 : 0 < valMult g a z := lt_trans hf0 hlt
        split_ifs <;> omega
      · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hg0 : 0 < valMult g a z
      · have hf0 : 0 < valMult f a z := lt_trans hg0 hgt
        split_ifs <;> omega
      · split_ifs <;> omega
  simp only [countingDiffMult, countingLargeDiff, hdiv, map_add, Pi.add_apply]

end Papers.arxiv_1608_02543
