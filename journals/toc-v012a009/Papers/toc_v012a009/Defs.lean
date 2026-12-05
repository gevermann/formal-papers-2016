module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös and Thomas Watson, "Communication
   Complexity of Set-Disjointness for All Probabilities", toc-v012a009, DOI:
   https://doi.org/10.4086/toc.2016.v012a009. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.UnboundedError
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Randomized Communication Complexity, SBP, USBP, and Corruption

This module introduces the core definitions and basic structural properties for the formalization
of *Communication Complexity of Set-Disjointness for All Probabilities* by Mika Göös and
Thomas Watson (`toc-v012a009`, DOI: `10.4086/toc.2016.v012a009`).

## Main definitions

* `Papers.toc_v012a009.pubAcceptProb`, `Papers.toc_v012a009.privAcceptProb`:
  acceptance probabilities of public-coin and private-coin Boolean communication protocols.
* `Papers.toc_v012a009.PubSolvesGap`, `Papers.toc_v012a009.PrivSolvesGap`:
  `(α, β)`-acceptance correctness on `1`-inputs (`≥ α`) and `0`-inputs (`≤ β`).
* `Papers.toc_v012a009.pubGapComplexity`, `Papers.toc_v012a009.privGapComplexity`:
  the generalized measures `R^{pub}_{α, β}(f)` and `R^{priv}_{α, β}(f)`.
* `Papers.toc_v012a009.sbpComplexity`, `Papers.toc_v012a009.usbpComplexity`:
  the small bounded-error communication measures `SBP(f)` and `USBP(f)`.
* `Papers.toc_v012a009.IsBalanced`, `Papers.toc_v012a009.IsBiasedRect`,
  `Papers.toc_v012a009.corrBoundWith`, `Papers.toc_v012a009.corrBound`:
  the corruption lower bound method `Corr(f)` and its bias-parameterized form.
* `Papers.toc_v012a009.pubAndAmplify`, `Papers.toc_v012a009.privAndAmplify`:
  `k`-fold AND-amplification of public-coin and private-coin protocols.
* `Papers.toc_v012a009.pubUppComplexity`: public-coin unbounded-error complexity (Footnote 1).
* `Papers.toc_v012a009.IsEpsUDISJMatrix`, `Papers.toc_v012a009.hadamardPow`:
  `ε`-UDISJ matrices and entrywise matrix powers for Section 5.

## Main results

* `Papers.toc_v012a009.pubAcceptProb_pubAndAmplify`,
  `Papers.toc_v012a009.privAcceptProb_privAndAmplify`:
  AND-amplification raises acceptance probabilities to the `k`-th power and scales cost by `k`.
* `Papers.toc_v012a009.pubGapComplexity_le_privGapComplexity`:
  public coins simulate private coins.
* `Papers.toc_v012a009.usbpComplexity_le_sbpComplexity`: sparsification bound
  `USBP(f) ≤ O(SBP(f) + log |X||Y|)` via multiplicative Chernoff bounds.
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal unitInterval

variable {X Y X' Y' : Type*}

/-! ### Acceptance probabilities and `(α, β)`-gap communication complexity -/

/-- Acceptance probability of a public-coin Boolean protocol `μ` on input `(x, y)`. -/
@[expose] noncomputable def pubAcceptProb (μ : PublicCoin X Y Bool) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y = true}).toReal

/-- Acceptance probability of a private-coin Boolean protocol `P` on input `(x, y)`. -/
@[expose] noncomputable def privAcceptProb {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (x : X) (y : Y) : ℝ :=
  ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
    {r | P.run (x, r.1) (y, r.2) = true}).toReal

/-- Acceptance probability of a public-coin protocol as an outer-measure evaluation. -/
theorem pubAcceptProb_eq_toOuterMeasure (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y = (μ.toOuterMeasure {p | p.run x y = true}).toReal :=
  rfl

/-- Acceptance probability of a public-coin protocol as a `tsum` over deterministic protocols. -/
theorem pubAcceptProb_eq_tsum (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y =
      ∑' p : Protocol X Y Bool, if p.run x y = true then (μ p).toReal else 0 := by
  classical
  rw [pubAcceptProb, PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun p => by
    by_cases hp : p.run x y = true
    · simp [Set.indicator_of_mem, hp, PMF.apply_ne_top]
    · simp [Set.indicator_of_notMem, hp]]
  refine tsum_congr fun p => ?_
  by_cases hp : p.run x y = true
  · simp [Set.indicator_of_mem, hp]
  · simp [Set.indicator_of_notMem, hp]

/-- Acceptance probability of a private-coin protocol as an outer-measure evaluation. -/
theorem privAcceptProb_eq_toOuterMeasure {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (x : X) (y : Y) :
    privAcceptProb P x y =
      ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
        {r | P.run (x, r.1) (y, r.2) = true}).toReal :=
  rfl

/-- Precomposing inputs on a private-coin protocol evaluates acceptance at the mapped inputs. -/
theorem privAcceptProb_comap {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (g : X' → X) (h : Y' → Y) (x : X') (y : Y') :
    privAcceptProb (P.comap (fun xr => (g xr.1, xr.2)) (fun yr => (h yr.1, yr.2))) x y =
      privAcceptProb P (g x) (h y) := by
  simp [privAcceptProb]

/-- Acceptance probability of a constant-output private-coin protocol. -/
theorem privAcceptProb_output {a b : ℕ} (z : Bool) (x : X) (y : Y) :
    privAcceptProb (Protocol.output z : PrivateCoin a b X Y Bool) x y =
      if z = true then 1 else 0 := by
  cases z
  · simp [privAcceptProb]
  · simp only [privAcceptProb, Protocol.run_output, ↓reduceIte, Set.ofPred_true,
      PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]

/-- Acceptance probability of a 0-coin private-coin wrapper around a deterministic protocol. -/
theorem privAcceptProb_comap_fst (P : Protocol X Y Bool) (x : X) (y : Y) :
    privAcceptProb (P.comap Prod.fst Prod.fst : PrivateCoin 0 0 X Y Bool) x y =
      if P.run x y = true then 1 else 0 := by
  cases h : P.run x y <;> simp [privAcceptProb, h]

/-- Acceptance probability lies in `[0, 1]` for public-coin protocols. -/
theorem pubAcceptProb_nonneg (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    0 ≤ pubAcceptProb μ x y :=
  ENNReal.toReal_nonneg

/-- Acceptance probability is at most `1` for public-coin protocols. -/
theorem pubAcceptProb_le_one (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one μ _

/-- Acceptance probability as the `true`-mass of the output distribution. -/
theorem pubAcceptProb_eq_map_true (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y = ((μ.map fun p => p.run x y) true).toReal := by
  classical
  rw [pubAcceptProb, ← PMF.toOuterMeasure_apply_singleton _ true, PMF.toOuterMeasure_map_apply]
  rfl

/-- Acceptance probability of a deterministic protocol as a pure public-coin protocol. -/
theorem pubAcceptProb_pure (p : Protocol X Y Bool) (x : X) (y : Y) :
    pubAcceptProb (PMF.pure p) x y = if p.run x y = true then 1 else 0 := by
  classical
  rw [pubAcceptProb, PMF.toOuterMeasure_pure_apply]
  by_cases h : p.run x y = true <;> simp [h]

/-- Acceptance probability of a mapped distribution over protocols. -/
theorem pubAcceptProb_map {Ω : Type*} (ν : PMF Ω) (g : Ω → Protocol X Y Bool) (x : X) (y : Y) :
    pubAcceptProb (ν.map g) x y = (ν.toOuterMeasure {ω | (g ω).run x y = true}).toReal := by
  rw [pubAcceptProb, PMF.toOuterMeasure_map_apply]
  rfl

/-- Acceptance probability of a mapped finite distribution as a finite sum. -/
theorem pubAcceptProb_map_eq_sum {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (g : Ω → Protocol X Y Bool) (x : X) (y : Y) :
    pubAcceptProb (ν.map g) x y =
      ∑ ω : Ω, if (g ω).run x y = true then (ν ω).toReal else 0 := by
  rw [pubAcceptProb_map, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : (g ω).run x y = true <;> simp [h]

/-- Acceptance probability of a private-coin protocol agrees with its public-coin view. -/
@[simp] theorem pubAcceptProb_toPublicCoin {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (x : X) (y : Y) :
    pubAcceptProb P.toPublicCoin x y = privAcceptProb P x y := by
  rw [PrivateCoin.toPublicCoin, pubAcceptProb_map]
  simp [privAcceptProb]

/-- Acceptance probability of a private-coin protocol is nonnegative. -/
theorem privAcceptProb_nonneg {a b : ℕ} (P : PrivateCoin a b X Y Bool) (x : X) (y : Y) :
    0 ≤ privAcceptProb P x y :=
  ENNReal.toReal_nonneg

/-- Acceptance probability of a private-coin protocol is at most `1`. -/
theorem privAcceptProb_le_one {a b : ℕ} (P : PrivateCoin a b X Y Bool) (x : X) (y : Y) :
    privAcceptProb P x y ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one _ _

/-- Acceptance probability of a private-coin protocol as a fraction of random strings. -/
theorem privAcceptProb_eq_card {a b : ℕ} (P : PrivateCoin a b X Y Bool) (x : X) (y : Y) :
    privAcceptProb P x y =
      ((Finset.univ.filter fun r : BitString a × BitString b =>
          P.run (x, r.1) (y, r.2) = true).card : ℝ) / (2 ^ a * 2 ^ b) := by
  rw [privAcceptProb, PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, BitString.card, Set.mem_ofPred_eq]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [ENNReal.toReal_inv]

/-- Relation between `privAcceptProb` and `PrivateCoin.errorProb` for a Boolean function. -/
theorem privAcceptProb_eq_one_sub_errorProb_of_true {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    {f : X → Y → Bool} {x : X} {y : Y} (hf : f x y = true) :
    privAcceptProb P x y = 1 - P.errorProb (fun x y z => f x y = z) x y := by
  have hcomp := PMF.toOuterMeasure_toReal_add_compl
    (PMF.uniformOfFintype (BitString a × BitString b))
    {r : BitString a × BitString b | P.run (x, r.1) (y, r.2) = true}
  have heq : {r : BitString a × BitString b | P.run (x, r.1) (y, r.2) = true}ᶜ =
      {r | ¬f x y = P.run (x, r.1) (y, r.2)} := by
    ext r
    cases P.run (x, r.1) (y, r.2) <;> simp [hf]
  rw [heq] at hcomp
  change privAcceptProb P x y + P.errorProb (fun x y z => f x y = z) x y = 1 at hcomp
  linarith

/-- On a `0`-input, `privAcceptProb` equals `PrivateCoin.errorProb`. -/
theorem privAcceptProb_eq_errorProb_of_false {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    {f : X → Y → Bool} {x : X} {y : Y} (hf : f x y = false) :
    privAcceptProb P x y = P.errorProb (fun x y z => f x y = z) x y := by
  rw [privAcceptProb, PrivateCoin.errorProb]
  congr 1
  congr 1
  ext r
  cases P.run (x, r.1) (y, r.2) <;> simp [hf]

/-- Public-coin `(α, β)`-acceptance correctness on a Boolean function `f`:
accepts `1`-inputs with probability at least `α` and `0`-inputs with probability at most `β`. -/
@[expose] def PubSolvesGap (μ : PublicCoin X Y Bool) (α β : ℝ) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → α ≤ pubAcceptProb μ x y) ∧
    (∀ x y, f x y = false → pubAcceptProb μ x y ≤ β)

/-- Private-coin `(α, β)`-acceptance correctness on a Boolean function `f`:
accepts `1`-inputs with probability at least `α` and `0`-inputs with probability at most `β`. -/
@[expose] def PrivSolvesGap {a b : ℕ} (P : PrivateCoin a b X Y Bool) (α β : ℝ)
    (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → α ≤ privAcceptProb P x y) ∧
    (∀ x y, f x y = false → privAcceptProb P x y ≤ β)

/-- Generalized public-coin communication complexity `R^{pub}_{α, β}(f)` (Section 1.2). -/
noncomputable def pubGapComplexity (α β : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoin X Y Bool // PubSolvesGap μ α β f}, μ.1.depth

/-- Generalized private-coin communication complexity `R^{priv}_{α, β}(f)` (Section 1.2). -/
noncomputable def privGapComplexity (α β : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ (a : ℕ) (b : ℕ) (P : {P : PrivateCoin a b X Y Bool // PrivSolvesGap P α β f}),
    (P.1.depth : ℕ∞)

/-- Monotonicity of `PubSolvesGap` in thresholds `α, β`. -/
theorem PubSolvesGap.mono {μ : PublicCoin X Y Bool} {α α' β β' : ℝ} {f : X → Y → Bool}
    (h : PubSolvesGap μ α β f) (hα : α' ≤ α) (hβ : β ≤ β') :
    PubSolvesGap μ α' β' f :=
  ⟨fun x y hf => hα.trans (h.1 x y hf), fun x y hf => (h.2 x y hf).trans hβ⟩

/-- Monotonicity of `PrivSolvesGap` in thresholds `α, β`. -/
theorem PrivSolvesGap.mono {a b : ℕ} {P : PrivateCoin a b X Y Bool} {α α' β β' : ℝ}
    {f : X → Y → Bool} (h : PrivSolvesGap P α β f) (hα : α' ≤ α) (hβ : β ≤ β') :
    PrivSolvesGap P α' β' f :=
  ⟨fun x y hf => hα.trans (h.1 x y hf), fun x y hf => (h.2 x y hf).trans hβ⟩

/-- Converting a private-coin `(α, β)`-protocol to a public-coin one preserves correctness. -/
theorem PrivSolvesGap.toPublicCoin {a b : ℕ} {P : PrivateCoin a b X Y Bool} {α β : ℝ}
    {f : X → Y → Bool} (h : PrivSolvesGap P α β f) :
    PubSolvesGap P.toPublicCoin α β f :=
  ⟨fun x y hf => by simpa using h.1 x y hf, fun x y hf => by simpa using h.2 x y hf⟩

/-- Upper-bound characterization of `pubGapComplexity`. -/
theorem pubGapComplexity_le_depth {μ : PublicCoin X Y Bool} {α β : ℝ} {f : X → Y → Bool}
    (h : PubSolvesGap μ α β f) : pubGapComplexity α β f ≤ μ.depth :=
  ENat.iInf_subtype_le h

/-- `pubGapComplexity α β f ≤ k` iff some public-coin `(α, β)`-protocol has depth at most `k`. -/
theorem pubGapComplexity_le_iff {α β : ℝ} {f : X → Y → Bool} {k : ℕ} :
    pubGapComplexity α β f ≤ k ↔
      ∃ μ : PublicCoin X Y Bool, PubSolvesGap μ α β f ∧ μ.depth ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

/-- Lower-bound characterization of `pubGapComplexity`. -/
theorem le_pubGapComplexity_iff {α β : ℝ} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ pubGapComplexity α β f ↔
      ∀ μ : PublicCoin X Y Bool, PubSolvesGap μ α β f → k ≤ μ.depth :=
  ENat.le_iInf_subtype_iff

/-- Upper-bound characterization of `privGapComplexity`. -/
theorem privGapComplexity_le_depth {a b : ℕ} {P : PrivateCoin a b X Y Bool} {α β : ℝ}
    {f : X → Y → Bool} (h : PrivSolvesGap P α β f) :
    privGapComplexity α β f ≤ P.depth :=
  ENat.iInf₂_subtype_natCast_le h

/-- `privGapComplexity α β f ≤ k` iff some private-coin `(α, β)`-protocol has depth at most `k`. -/
theorem privGapComplexity_le_iff {α β : ℝ} {f : X → Y → Bool} {k : ℕ} :
    privGapComplexity α β f ≤ k ↔
      ∃ a b, ∃ P : PrivateCoin a b X Y Bool, PrivSolvesGap P α β f ∧ P.depth ≤ k :=
  ENat.iInf₂_subtype_natCast_le_natCast_iff

/-- Lower-bound characterization of `privGapComplexity`. -/
theorem le_privGapComplexity_iff {α β : ℝ} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ privGapComplexity α β f ↔
      ∀ a b (P : PrivateCoin a b X Y Bool), PrivSolvesGap P α β f → k ≤ P.depth :=
  ENat.le_iInf₂_subtype_natCast_iff

/-- Monotonicity of `pubGapComplexity` in `α` and `β`. -/
theorem pubGapComplexity_mono {α α' β β' : ℝ} {f : X → Y → Bool}
    (hα : α' ≤ α) (hβ : β ≤ β') :
    pubGapComplexity α' β' f ≤ pubGapComplexity α β f :=
  le_pubGapComplexity_iff.mpr fun _ hμ => pubGapComplexity_le_depth (hμ.mono hα hβ)

/-- Monotonicity of `privGapComplexity` in `α` and `β`. -/
theorem privGapComplexity_mono {α α' β β' : ℝ} {f : X → Y → Bool}
    (hα : α' ≤ α) (hβ : β ≤ β') :
    privGapComplexity α' β' f ≤ privGapComplexity α β f :=
  le_privGapComplexity_iff.mpr fun _ _ _ hP => privGapComplexity_le_depth (hP.mono hα hβ)

/-- Public-coin complexity is at most private-coin complexity. -/
theorem pubGapComplexity_le_privGapComplexity (α β : ℝ) (f : X → Y → Bool) :
    pubGapComplexity α β f ≤ privGapComplexity α β f :=
  le_privGapComplexity_iff.mpr fun _ _ P hP =>
    (pubGapComplexity_le_depth hP.toPublicCoin).trans P.depth_toPublicCoin_le

/-- A deterministic protocol computing `f` solves `f` with any thresholds `α ≤ 1` and `0 ≤ β`. -/
theorem privGapComplexity_le_protocol {α β : ℝ} {f : X → Y → Bool}
    (hα : α ≤ 1) (hβ : 0 ≤ β) :
    privGapComplexity α β f ≤ Protocol.ecomplexityFun f := by
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  let P : PrivateCoin 0 0 X Y Bool := p.comap Prod.fst Prod.fst
  have hP : PrivSolvesGap P α β f := by
    constructor <;> intro x y hf
    · have hrun : ∀ r : BitString 0 × BitString 0, P.run (x, r.1) (y, r.2) = true := by
        intro r
        simp [P, hp, hf]
      have huniv : {r : BitString 0 × BitString 0 | P.run (x, r.1) (y, r.2) = true} = Set.univ := by
        ext r; simp [hrun r]
      rw [privAcceptProb, huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe,
        ENNReal.toReal_one]
      exact hα
    · have hrun : ∀ r : BitString 0 × BitString 0, P.run (x, r.1) (y, r.2) ≠ true := by
        intro r
        simp [P, hp, hf]
      have hempty : {r : BitString 0 × BitString 0 | P.run (x, r.1) (y, r.2) = true} = ∅ := by
        ext r; simp [hrun r]
      rw [privAcceptProb, hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact hβ
  exact (privGapComplexity_le_depth hP).trans (by simp [P])

/-- Precomposing inputs does not increase `pubGapComplexity`. -/
theorem pubGapComplexity_comap_le (α β : ℝ) (f : X → Y → Bool) (g : X' → X) (h : Y' → Y) :
    pubGapComplexity α β (fun x y => f (g x) (h y)) ≤ pubGapComplexity α β f := by
  refine le_pubGapComplexity_iff.mpr fun μ hμ => ?_
  let μ' : PublicCoin X' Y' Bool := μ.map (Protocol.comap g h)
  have hμ' : PubSolvesGap μ' α β (fun x y => f (g x) (h y)) := by
    constructor <;> intro x y hf
    · simpa [μ', pubAcceptProb_map, pubAcceptProb] using hμ.1 (g x) (h y) hf
    · simpa [μ', pubAcceptProb_map, pubAcceptProb] using hμ.2 (g x) (h y) hf
  refine (pubGapComplexity_le_depth hμ').trans ?_
  refine PMF.maxCost_map_le Protocol.depth Protocol.depth (Protocol.comap g h) μ ?_
  intro p _
  simp

/-- Precomposing inputs does not increase `privGapComplexity`. -/
theorem privGapComplexity_comap_le (α β : ℝ) (f : X → Y → Bool) (g : X' → X) (h : Y' → Y) :
    privGapComplexity α β (fun x y => f (g x) (h y)) ≤ privGapComplexity α β f := by
  refine le_privGapComplexity_iff.mpr fun a b P hP => ?_
  let P' : PrivateCoin a b X' Y' Bool := P.comap (Prod.map g id) (Prod.map h id)
  have hP' : PrivSolvesGap P' α β (fun x y => f (g x) (h y)) := by
    constructor <;> intro x y hf
    · simpa [P', privAcceptProb] using hP.1 (g x) (h y) hf
    · simpa [P', privAcceptProb] using hP.2 (g x) (h y) hf
  exact (privGapComplexity_le_depth hP').trans (by simp [P'])

/-- Mixing a public-coin protocol with automatic rejection scales its acceptance probabilities by
`p ∈ [0, 1]` without increasing depth. -/
noncomputable def pubRejectWith (μ : PublicCoin X Y Bool) (p : I) : PublicCoin X Y Bool :=
  (PMF.coin p).bind fun b => if b then μ else PMF.pure (Protocol.output false)

/-- Depth does not increase under `pubRejectWith`. -/
theorem depth_pubRejectWith_le (μ : PublicCoin X Y Bool) (p : I) :
    (pubRejectWith μ p).depth ≤ μ.depth := by
  refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
  rw [pubRejectWith, PMF.mem_support_bind_iff] at hq
  obtain ⟨b, _, hqb⟩ := hq
  cases b
  · rw [ite_eq_right Bool.false_ne_true, PMF.mem_support_pure_iff] at hqb
    simp [hqb]
  · rw [ite_eq_left rfl] at hqb
    exact PublicCoin.depth_le_depth hqb

/-- Acceptance probability under `pubRejectWith` scales by `p`. -/
theorem pubAcceptProb_pubRejectWith (μ : PublicCoin X Y Bool) (p : I) (x : X) (y : Y) :
    pubAcceptProb (pubRejectWith μ p) x y = (p : ℝ) * pubAcceptProb μ x y := by
  rw [pubAcceptProb_eq_map_true, pubAcceptProb_eq_map_true, pubRejectWith, PMF.map_bind,
    PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_map, Protocol.run_output, PMF.pure_apply,
    Bool.true_eq_false, mul_zero, add_zero, ENNReal.toReal_mul, PMF.coin_apply_toReal]

/-- Scaling down thresholds by a factor `p ∈ (0, 1]` does not increase `pubGapComplexity`. -/
theorem pubGapComplexity_scale_le {α β : ℝ} {f : X → Y → Bool} (p : I) :
    pubGapComplexity ((p : ℝ) * α) ((p : ℝ) * β) f ≤ pubGapComplexity α β f := by
  refine le_pubGapComplexity_iff.mpr fun μ hμ => ?_
  have hsol : PubSolvesGap (pubRejectWith μ p) ((p : ℝ) * α) ((p : ℝ) * β) f := by
    constructor <;> intro x y hf
    · rw [pubAcceptProb_pubRejectWith]
      exact mul_le_mul_of_nonneg_left (hμ.1 x y hf) p.2.1
    · rw [pubAcceptProb_pubRejectWith]
      exact mul_le_mul_of_nonneg_left (hμ.2 x y hf) p.2.1
  exact (pubGapComplexity_le_depth hsol).trans (depth_pubRejectWith_le μ p)

/-- A non-constant Boolean function requires depth at least `1` for any `(α, β)`-protocol
with `β < α`. -/
theorem one_le_depth_of_pubSolvesGap {μ : PublicCoin X Y Bool} {α β : ℝ} {f : X → Y → Bool}
    (hμ : PubSolvesGap μ α β f) (hβα : β < α)
    (h1 : ∃ x y, f x y = true) (h0 : ∃ x y, f x y = false) :
    1 ≤ μ.depth := by
  by_contra hlt
  push Not at hlt
  have hdepth0 : μ.depth ≤ (0 : ℕ) := by
    cases h : μ.depth with
    | top => simp [h] at hlt
    | coe d =>
      rw [h] at hlt
      have hd : d < 1 := Nat.cast_lt.mp hlt
      exact_mod_cast Nat.le_of_lt_succ hd
  have hconst : ∀ p ∈ μ.support, ∀ x y x' y', p.run x y = p.run x' y' := by
    intro p hp x y x' y'
    have hpd : p.depth ≤ 0 := Nat.cast_le.mp ((PublicCoin.depth_le_depth hp).trans hdepth0)
    cases p with
    | output z => rfl
    | alice _ _ _ | bob _ _ _ => simp at hpd
  obtain ⟨x₁, y₁, h₁⟩ := h1
  obtain ⟨x₀, y₀, h₀⟩ := h0
  have heq : pubAcceptProb μ x₁ y₁ = pubAcceptProb μ x₀ y₀ := by
    unfold pubAcceptProb
    congr 1
    exact PMF.toOuterMeasure_apply_eq_of_inter_support_eq μ <| Set.ext fun p => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hp, hs⟩ => ⟨hconst p hs x₁ y₁ x₀ y₀ ▸ hp, hs⟩,
        fun ⟨hp, hs⟩ => ⟨hconst p hs x₀ y₀ x₁ y₁ ▸ hp, hs⟩⟩
  linarith [hμ.1 x₁ y₁ h₁, hμ.2 x₀ y₀ h₀]

/-! ### AND-amplification -/

/-- `k`-fold AND-amplification of a public-coin protocol: run `k` independent copies and accept
iff all `k` copies accept (Section 1.2). -/
noncomputable def pubAndAmplify (μ : PublicCoin X Y Bool) (k : ℕ) : PublicCoin X Y Bool :=
  (PMF.iid μ k).map fun ps => Protocol.runAll ps fun out => decide (∀ i, out i = true)

/-- Depth bound for `k`-fold public-coin AND-amplification. -/
theorem depth_pubAndAmplify_le {μ : PublicCoin X Y Bool} {d : ℕ}
    (hμ : μ.depth ≤ d) (k : ℕ) :
    (pubAndAmplify μ k).depth ≤ k * d := by
  refine PMF.maxCost_map_le_of_le Protocol.depth _ (PMF.iid μ k) fun ps hps => ?_
  refine Protocol.depth_runAll_le fun i => ?_
  exact Nat.cast_le.mp ((PublicCoin.depth_le_depth ((PMF.mem_support_iid_iff μ ps).mp hps i)).trans
    hμ)

/-- Acceptance probability of `k`-fold public-coin AND-amplification is the `k`-th power. -/
theorem pubAcceptProb_pubAndAmplify (μ : PublicCoin X Y Bool) (k : ℕ) (x : X) (y : Y) :
    pubAcceptProb (pubAndAmplify μ k) x y = pubAcceptProb μ x y ^ k := by
  rw [pubAcceptProb_eq_map_true, pubAcceptProb_eq_map_true, pubAndAmplify, PMF.map_comp]
  have hcomp :
      ((fun p : Protocol X Y Bool => p.run x y) ∘
        fun ps : Fin k → Protocol X Y Bool =>
          Protocol.runAll ps fun out => decide (∀ i, out i = true)) =
      (fun v : Fin k → Bool => decide (∀ i, v i = true)) ∘
        fun ps : Fin k → Protocol X Y Bool => fun i => (ps i).run x y := by
    funext ps
    simp
  rw [hcomp, ← PMF.map_comp, ← PMF.iid_map μ (fun p => p.run x y) k, PMF.map_apply]
  rw [tsum_eq_single (fun _ : Fin k => true) (fun v hv => by
    have hnot : ¬∀ i, v i = true := fun h => hv (funext h)
    simp [hnot])]
  simp [PMF.iid_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]

/-- Public-coin AND-amplification raises both thresholds `α` and `β` to the `k`-th power. -/
theorem PubSolvesGap.andAmplify {μ : PublicCoin X Y Bool} {α β : ℝ} {f : X → Y → Bool}
    (hμ : PubSolvesGap μ α β f) (hα : 0 ≤ α) (k : ℕ) :
    PubSolvesGap (pubAndAmplify μ k) (α ^ k) (β ^ k) f := by
  constructor <;> intro x y hf
  · rw [pubAcceptProb_pubAndAmplify]
    exact pow_le_pow_left₀ hα (hμ.1 x y hf) k
  · rw [pubAcceptProb_pubAndAmplify]
    exact pow_le_pow_left₀ (pubAcceptProb_nonneg μ x y) (hμ.2 x y hf) k

/-- Public-coin complexity scales by at most `k` under `k`-fold AND-amplification. -/
theorem pubGapComplexity_pow_le {α β : ℝ} {f : X → Y → Bool} (hα : 0 ≤ α) (k : ℕ) :
    pubGapComplexity (α ^ k) (β ^ k) f ≤ k * pubGapComplexity α β f := by
  cases h : pubGapComplexity α β f using ENat.recTopCoe with
  | top =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : PubSolvesGap (PMF.pure (Protocol.output true)) 1 1 f := by
        constructor <;> intro x y _ <;> simp [pubAcceptProb_pure]
      have hle : pubGapComplexity 1 1 f ≤ 0 := by
        exact (pubGapComplexity_le_depth h0).trans (by simp)
      simpa using hle
    · simp [hk.ne']
  | coe d =>
    obtain ⟨μ, hμ, hd⟩ := pubGapComplexity_le_iff.mp h.le
    exact (pubGapComplexity_le_depth (hμ.andAmplify hα k)).trans
      ((depth_pubAndAmplify_le hd k).trans (by simp))

/-- Split a `BitString (k * m)` into `k` independent `BitString m` blocks. -/
private def splitBitString (k m : ℕ) : BitString (k * m) ≃ (Fin k → BitString m) :=
  (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv).symm.trans (Equiv.curry (Fin k) (Fin m) Bool)

/-- `k`-fold AND-amplification of a private-coin protocol: run `k` independent copies on disjoint
blocks of private coins and accept iff all `k` copies accept (Section 1.2). -/
def privAndAmplify {a b : ℕ} (P : PrivateCoin a b X Y Bool) (k : ℕ) :
    PrivateCoin (k * a) (k * b) X Y Bool :=
  Protocol.runAll
    (fun i : Fin k =>
      P.comap
        (fun xr : X × BitString (k * a) => (xr.1, splitBitString k a xr.2 i))
        (fun yr : Y × BitString (k * b) => (yr.1, splitBitString k b yr.2 i)))
    (fun out => decide (∀ i, out i = true))

/-- Depth bound for `k`-fold private-coin AND-amplification. -/
theorem depth_privAndAmplify_le {a b : ℕ} (P : PrivateCoin a b X Y Bool) (k : ℕ) :
    (privAndAmplify P k).depth ≤ k * P.depth :=
  Protocol.depth_runAll_le fun _ => by simp

/-- Acceptance probability of `k`-fold private-coin AND-amplification is the `k`-th power. -/
theorem privAcceptProb_privAndAmplify {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (k : ℕ) (x : X) (y : Y) :
    privAcceptProb (privAndAmplify P k) x y = privAcceptProb P x y ^ k := by
  classical
  let e : BitString (k * a) × BitString (k * b) ≃ (Fin k → BitString a × BitString b) :=
    { toFun := fun r i => (splitBitString k a r.1 i, splitBitString k b r.2 i)
      invFun := fun s => ((splitBitString k a).symm (fun i => (s i).1),
        (splitBitString k b).symm (fun i => (s i).2))
      left_inv := fun ⟨r₁, r₂⟩ => Prod.ext ((splitBitString k a).symm_apply_apply r₁)
        ((splitBitString k b).symm_apply_apply r₂)
      right_inv := fun s => funext fun i => Prod.ext
        (congrFun ((splitBitString k a).apply_symm_apply fun j => (s j).1) i)
        (congrFun ((splitBitString k b).apply_symm_apply fun j => (s j).2) i) }
  rw [privAcceptProb_eq_card, privAcceptProb_eq_card, div_pow]
  have hcard_denom : (2 : ℝ) ^ (k * a) * 2 ^ (k * b) = (2 ^ a * 2 ^ b) ^ k := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k a, mul_comm k b]
  rw [hcard_denom]
  congr 1
  have hbij :
      (Finset.univ.filter fun r : BitString (k * a) × BitString (k * b) =>
          (privAndAmplify P k).run (x, r.1) (y, r.2) = true).card =
      (Finset.univ.filter fun s : Fin k → BitString a × BitString b =>
          ∀ i, P.run (x, (s i).1) (y, (s i).2) = true).card := by
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, privAndAmplify,
        Protocol.run_runAll, Protocol.run_comap, decide_eq_true_eq] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact e.injective h
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, privAndAmplify,
        Protocol.run_runAll, Protocol.run_comap, decide_eq_true_eq] at hs ⊢
      intro i
      have hi := congrFun (e.apply_symm_apply s) i
      simpa [e, hi] using hs i
  rw [hbij]
  let S : Finset (BitString a × BitString b) :=
    Finset.univ.filter fun r => P.run (x, r.1) (y, r.2) = true
  have hpi :
      (Finset.univ.filter fun s : Fin k → BitString a × BitString b =>
          ∀ i, P.run (x, (s i).1) (y, (s i).2) = true) =
        Fintype.piFinset (fun _ : Fin k => S) := by
    ext s
    simp [S]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow]

/-- Private-coin AND-amplification raises both thresholds `α` and `β` to the `k`-th power. -/
theorem PrivSolvesGap.andAmplify {a b : ℕ} {P : PrivateCoin a b X Y Bool} {α β : ℝ}
    {f : X → Y → Bool} (hP : PrivSolvesGap P α β f) (hα : 0 ≤ α) (k : ℕ) :
    PrivSolvesGap (privAndAmplify P k) (α ^ k) (β ^ k) f := by
  constructor <;> intro x y hf
  · rw [privAcceptProb_privAndAmplify]
    exact pow_le_pow_left₀ hα (hP.1 x y hf) k
  · rw [privAcceptProb_privAndAmplify]
    exact pow_le_pow_left₀ (privAcceptProb_nonneg P x y) (hP.2 x y hf) k

/-- Private-coin complexity scales by at most `k` under `k`-fold AND-amplification. -/
theorem privGapComplexity_pow_le {α β : ℝ} {f : X → Y → Bool} (hα : 0 ≤ α) (k : ℕ) :
    privGapComplexity (α ^ k) (β ^ k) f ≤ k * privGapComplexity α β f := by
  cases h : privGapComplexity α β f using ENat.recTopCoe with
  | top =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : PrivSolvesGap (Protocol.output true : PrivateCoin 0 0 X Y Bool) 1 1 f := by
        constructor <;> intro x y _ <;> simp [privAcceptProb]
      have hle : privGapComplexity 1 1 f ≤ 0 :=
        (privGapComplexity_le_depth h0).trans (by simp)
      simpa using hle
    · simp [hk.ne']
  | coe d =>
    obtain ⟨a, b, P, hP, hd⟩ := privGapComplexity_le_iff.mp h.le
    refine (privGapComplexity_le_depth (hP.andAmplify hα k)).trans ?_
    exact_mod_cast (depth_privAndAmplify_le P k).trans (Nat.mul_le_mul_left k hd)

/-! ### SBP, USBP, and the corruption bound -/

/-- The restricted small bounded-error communication complexity
`SBP(f) := inf_{0 < α ≤ 1} (R^{pub}_{α, α/2}(f) + log₂(1 / α))` (Section 1.2). -/
noncomputable def sbpComplexity (f : X → Y → Bool) : ℝ :=
  sInf {c : ℝ | ∃ (α : ℝ) (d : ℕ), 0 < α ∧ α ≤ 1 ∧
    pubGapComplexity α (α / 2) f ≤ d ∧ c = (d : ℝ) + Real.logb 2 (1 / α)}

/-- The unrestricted small bounded-error communication complexity
`USBP(f) := inf_{0 < α ≤ 1} R^{priv}_{α, α/2}(f)` (Section 1.2). -/
noncomputable def usbpComplexity (f : X → Y → Bool) : ℕ∞ :=
  ⨅ (α : ℝ) (_ : 0 < α) (_ : α ≤ 1), privGapComplexity α (α / 2) f

/-- Every element in the defining set of `sbpComplexity` is nonnegative. -/
theorem sbpComplexity_set_bddBelow (f : X → Y → Bool) :
    BddBelow {c : ℝ | ∃ (α : ℝ) (d : ℕ), 0 < α ∧ α ≤ 1 ∧
      pubGapComplexity α (α / 2) f ≤ d ∧ c = (d : ℝ) + Real.logb 2 (1 / α)} := by
  refine ⟨0, ?_⟩
  rintro c ⟨α, d, hα0, hα1, -, rfl⟩
  have hlog : 0 ≤ Real.logb 2 (1 / α) :=
    Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
  positivity

/-- For finite `X`, the defining set of `sbpComplexity` is nonempty (via the trivial protocol). -/
theorem sbpComplexity_set_nonempty [Finite X] (f : X → Y → Bool) :
    {c : ℝ | ∃ (α : ℝ) (d : ℕ), 0 < α ∧ α ≤ 1 ∧
      pubGapComplexity α (α / 2) f ≤ d ∧ c = (d : ℝ) + Real.logb 2 (1 / α)}.Nonempty := by
  have := Fintype.ofFinite X
  refine ⟨(Nat.clog 2 (Fintype.card X) + 1 : ℕ), 1, Nat.clog 2 (Fintype.card X) + 1,
    zero_lt_one, le_rfl, ?_, by simp⟩
  exact (pubGapComplexity_le_privGapComplexity 1 (1 / 2) f).trans
    ((privGapComplexity_le_protocol le_rfl (by norm_num)).trans
      (by simpa using Protocol.ecomplexityFun_le_clog_card_succ f))

/-- `sbpComplexity f` is nonnegative. -/
theorem sbpComplexity_nonneg (f : X → Y → Bool) : 0 ≤ sbpComplexity f :=
  Real.sInf_nonneg fun _ ⟨α, _, hα0, hα1, _, hc⟩ => by
    rw [hc]
    have hlog : 0 ≤ Real.logb 2 (1 / α) :=
      Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
    positivity

/-- Upper-bound introduction rule for `sbpComplexity`. -/
theorem sbpComplexity_le {f : X → Y → Bool} {α : ℝ} {d : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : pubGapComplexity α (α / 2) f ≤ d) :
    sbpComplexity f ≤ (d : ℝ) + Real.logb 2 (1 / α) :=
  csInf_le (sbpComplexity_set_bddBelow f) ⟨α, d, hα0, hα1, hd, rfl⟩

/-- Lower-bound introduction rule for `sbpComplexity` on finite `X`. -/
theorem le_sbpComplexity [Finite X] {f : X → Y → Bool} {c : ℝ}
    (h : ∀ (α : ℝ) (d : ℕ), 0 < α → α ≤ 1 → pubGapComplexity α (α / 2) f ≤ d →
      c ≤ (d : ℝ) + Real.logb 2 (1 / α)) :
    c ≤ sbpComplexity f :=
  le_csInf (sbpComplexity_set_nonempty f) fun _ ⟨α, d, hα0, hα1, hd, hrfl⟩ =>
    hrfl ▸ h α d hα0 hα1 hd

/-- Precomposing inputs does not increase `sbpComplexity`. -/
theorem sbpComplexity_comap_le [Finite X] (f : X → Y → Bool)
    (g : X' → X) (h : Y' → Y) :
    sbpComplexity (fun x y => f (g x) (h y)) ≤ sbpComplexity f :=
  le_sbpComplexity fun α _ hα0 hα1 hd =>
    sbpComplexity_le hα0 hα1 ((pubGapComplexity_comap_le α (α / 2) f g h).trans hd)

/-- Upper-bound introduction rule for `usbpComplexity`. -/
theorem usbpComplexity_le {f : X → Y → Bool} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    usbpComplexity f ≤ privGapComplexity α (α / 2) f :=
  iInf_le_of_le α (iInf_le_of_le hα0 (iInf_le_of_le hα1 le_rfl))

/-- Lower-bound introduction rule for `usbpComplexity`. -/
theorem le_usbpComplexity_iff {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ usbpComplexity f ↔
      ∀ α : ℝ, 0 < α → α ≤ 1 → k ≤ privGapComplexity α (α / 2) f := by
  simp [usbpComplexity]

/-- Precomposing inputs does not increase `usbpComplexity`. -/
theorem usbpComplexity_comap_le (f : X → Y → Bool) (g : X' → X) (h : Y' → Y) :
    usbpComplexity (fun x y => f (g x) (h y)) ≤ usbpComplexity f :=
  le_usbpComplexity_iff.mpr fun α hα0 hα1 =>
    (usbpComplexity_le hα0 hα1).trans (privGapComplexity_comap_le α (α / 2) f g h)

/-- Deterministic trivial upper bound on `usbpComplexity` for `n`-bit inputs. -/
theorem usbpComplexity_le_succ {n : ℕ} (f : BitString n → Y → Bool) :
    usbpComplexity f ≤ n + 1 :=
  (usbpComplexity_le zero_lt_one le_rfl).trans
    ((privGapComplexity_le_protocol le_rfl (by norm_num)).trans (Protocol.ecomplexityFun_le_succ f))

/-- Deterministic trivial upper bound on `sbpComplexity` for `n`-bit inputs. -/
theorem sbpComplexity_le_succ {n : ℕ} (f : BitString n → Y → Bool) :
    sbpComplexity f ≤ (n : ℝ) + 1 := by
  have h := sbpComplexity_le (f := f) (α := 1) (d := n + 1) zero_lt_one le_rfl
    ((pubGapComplexity_le_privGapComplexity 1 (1 / 2) f).trans
      ((privGapComplexity_le_protocol le_rfl (by norm_num)).trans
        (by simpa using Protocol.ecomplexityFun_le_succ f)))
  simpa using h

/-! ### Corruption bound definitions (Section 3) -/

/-- A distribution `μ` on `X × Y` is *balanced* with respect to `f` if
`μ(f⁻¹(1)) = 1 / 2` (equivalently `μ(f⁻¹(0)) = 1 / 2`). -/
@[expose] def IsBalanced (μ : PMF (X × Y)) (f : X → Y → Bool) : Prop :=
  (μ.toOuterMeasure {q | f q.1 q.2 = true}).toReal = 1 / 2

/-- Characterization of `IsBalanced` in terms of the `1`-input outer measure. -/
theorem isBalanced_iff {μ : PMF (X × Y)} {f : X → Y → Bool} :
    IsBalanced μ f ↔ (μ.toOuterMeasure {q | f q.1 q.2 = true}).toReal = 1 / 2 :=
  Iff.rfl

/-- On a balanced distribution, the `1`-inputs have measure `1 / 2`. -/
theorem IsBalanced.measure_true {μ : PMF (X × Y)} {f : X → Y → Bool} (hμ : IsBalanced μ f) :
    (μ.toOuterMeasure {q | f q.1 q.2 = true}).toReal = 1 / 2 :=
  hμ

/-- On a balanced distribution, the `0`-inputs also have measure `1 / 2`. -/
theorem IsBalanced.measure_false {μ : PMF (X × Y)} {f : X → Y → Bool} (hμ : IsBalanced μ f) :
    (μ.toOuterMeasure {q | f q.1 q.2 = false}).toReal = 1 / 2 := by
  have hcomp := PMF.toOuterMeasure_toReal_add_compl μ {q : X × Y | f q.1 q.2 = true}
  have heq : {q : X × Y | f q.1 q.2 = true}ᶜ = {q | f q.1 q.2 = false} := by
    ext q; cases f q.1 q.2 <;> simp
  rw [heq, hμ] at hcomp
  linarith

/-- Measure of a combinatorial rectangle `A ×ˢ B` under `μ`. -/
@[expose] noncomputable def rectMass (μ : PMF (X × Y))
    (A : Finset X) (B : Finset Y) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal

/-- Measure of the `b`-inputs inside a rectangle `A ×ˢ B` under `μ`. -/
@[expose] noncomputable def rectMassOf (μ : PMF (X × Y))
    (f : X → Y → Bool) (b : Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if f x y = b then (μ (x, y)).toReal else 0

/-- `rectMass` expanded as a double finite sum. -/
theorem rectMass_eq_sum (μ : PMF (X × Y)) (A : Finset X) (B : Finset Y) :
    rectMass μ A B = ∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal :=
  rfl

/-- `rectMassOf` expanded as a filtered double finite sum. -/
theorem rectMassOf_eq_sum (μ : PMF (X × Y)) (f : X → Y → Bool) (b : Bool)
    (A : Finset X) (B : Finset Y) :
    rectMassOf μ f b A B = ∑ x ∈ A, ∑ y ∈ B, if f x y = b then (μ (x, y)).toReal else 0 :=
  rfl

/-- `rectMass` of an empty-row rectangle is `0`. -/
@[simp] theorem rectMass_empty_left (μ : PMF (X × Y)) (B : Finset Y) :
    rectMass μ ∅ B = 0 := by
  simp [rectMass]

/-- `rectMassOf` of an empty-row rectangle is `0`. -/
@[simp] theorem rectMassOf_empty_left (μ : PMF (X × Y)) (f : X → Y → Bool) (b : Bool)
    (B : Finset Y) :
    rectMassOf μ f b ∅ B = 0 := by
  simp [rectMassOf]

/-- `rectMass` of a singleton rectangle `{x} × {y}`. -/
@[simp] theorem rectMass_singleton (μ : PMF (X × Y)) (x : X) (y : Y) :
    rectMass μ {x} {y} = (μ (x, y)).toReal := by
  simp [rectMass]

/-- `rectMassOf` of a singleton rectangle `{x} × {y}`. -/
@[simp] theorem rectMassOf_singleton (μ : PMF (X × Y)) (f : X → Y → Bool) (b : Bool)
    (x : X) (y : Y) :
    rectMassOf μ f b {x} {y} = if f x y = b then (μ (x, y)).toReal else 0 := by
  simp [rectMassOf]

/-- `rectMass` of a single-row rectangle `{x} × B`. -/
theorem rectMass_singleton_left (μ : PMF (X × Y)) (x : X) (B : Finset Y) :
    rectMass μ {x} B = ∑ y ∈ B, (μ (x, y)).toReal := by
  simp [rectMass]

/-- `rectMassOf` of a single-row rectangle `{x} × B`. -/
theorem rectMassOf_singleton_left (μ : PMF (X × Y)) (f : X → Y → Bool) (b : Bool)
    (x : X) (B : Finset Y) :
    rectMassOf μ f b {x} B = ∑ y ∈ B, if f x y = b then (μ (x, y)).toReal else 0 := by
  simp [rectMassOf]

/-- `rectMass` splits into its `1`-input and `0`-input parts. -/
theorem rectMass_eq_add (μ : PMF (X × Y))
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    rectMass μ A B = rectMassOf μ f true A B + rectMassOf μ f false A B := by
  simp only [rectMass, rectMassOf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases f x y <;> simp

/-- `rectMass` is nonnegative. -/
theorem rectMass_nonneg (μ : PMF (X × Y))
    (A : Finset X) (B : Finset Y) :
    0 ≤ rectMass μ A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- `rectMassOf` is nonnegative. -/
theorem rectMassOf_nonneg (μ : PMF (X × Y))
    (f : X → Y → Bool) (b : Bool) (A : Finset X) (B : Finset Y) :
    0 ≤ rectMassOf μ f b A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- A rectangle `A ×ˢ B` is *`η`-biased* (1-biased when `η = 1 / 8`) with respect to `f` and `μ`
if `μ(R ∩ f⁻¹(0)) ≤ η * μ(R)` (Section 3). -/
@[expose] def IsBiasedRect (μ : PMF (X × Y)) (f : X → Y → Bool)
    (η : ℝ) (A : Finset X) (B : Finset Y) : Prop :=
  rectMassOf μ f false A B ≤ η * rectMass μ A B

/-- Characterization of `IsBiasedRect`. -/
theorem isBiasedRect_iff {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    {A : Finset X} {B : Finset Y} :
    IsBiasedRect μ f η A B ↔ rectMassOf μ f false A B ≤ η * rectMass μ A B :=
  Iff.rfl

/-- An empty-row rectangle is `η`-biased for every `η`. -/
theorem isBiasedRect_empty_left (μ : PMF (X × Y)) (f : X → Y → Bool) (η : ℝ) (B : Finset Y) :
    IsBiasedRect μ f η ∅ B := by
  simp [IsBiasedRect]

/-- Maximum `μ`-mass of an `η`-biased rectangle for `f`. -/
@[expose] noncomputable def maxBiasedRectMass (μ : PMF (X × Y))
    (f : X → Y → Bool) (η : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ (A : Finset X) (B : Finset Y), IsBiasedRect μ f η A B ∧ m = rectMass μ A B}

/-- The `η`-corruption bound `Corr_η(f) := sup_{balanced μ} log₂(1 / max_{η-biased R} μ(R))`
(Section 3; `η = 1 / 8` is the paper's canonical `Corr(f)`). -/
@[expose] noncomputable def corrBoundWith (η : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup {c : ℝ | ∃ μ : PMF (X × Y), IsBalanced μ f ∧
    c = Real.logb 2 (1 / maxBiasedRectMass μ f η)}

/-- The canonical corruption bound `Corr(f) := Corr_{1/8}(f)` (Section 3). -/
@[expose] noncomputable def corrBound (f : X → Y → Bool) : ℝ :=
  corrBoundWith (1 / 8) f

/-- `corrBound f` equals `corrBoundWith (1 / 8) f`. -/
theorem corrBound_eq_corrBoundWith (f : X → Y → Bool) :
    corrBound f = corrBoundWith (1 / 8) f :=
  rfl

/-- If no balanced distribution exists for `f`, then `corrBoundWith η f = 0`. -/
theorem corrBoundWith_eq_zero_of_no_balanced {η : ℝ} {f : X → Y → Bool}
    (h : ¬∃ μ : PMF (X × Y), IsBalanced μ f) :
    corrBoundWith η f = 0 := by
  have hempty : {c : ℝ | ∃ μ : PMF (X × Y), IsBalanced μ f ∧
      c = Real.logb 2 (1 / maxBiasedRectMass μ f η)} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun μ hμ _ => h ⟨μ, hμ⟩
  rw [corrBoundWith, hempty, Real.sSup_empty]

/-! ### Public-coin UPP complexity (Footnote 1) -/

/-- A public-coin protocol `μ` solves `f` with unbounded error (`UPP^{pub}`) when on every
`1`-input its acceptance probability is `> 1 / 2` and on every `0`-input it is `< 1 / 2`. -/
@[expose] def PubSolvesUnbounded (μ : PublicCoin X Y Bool) (f : X → Y → Bool) : Prop :=
  ∀ x y, if f x y = true then (1 / 2 : ℝ) < pubAcceptProb μ x y else pubAcceptProb μ x y < 1 / 2

/-- Public-coin unbounded-error communication complexity `UPP^{pub}(f)` (Footnote 1). -/
@[expose] noncomputable def pubUppComplexity (f : X → Y → Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoin X Y Bool // PubSolvesUnbounded μ f}, μ.1.depth

/-! ### `ε`-UDISJ matrices and entrywise powers (Section 5) -/

/-- A `2^n × 2^n` real matrix indexed by subsets of `Fin n` is an *`ε`-UDISJ matrix* if every
disjoint pair has entry `1`, every uniquely intersecting pair has entry `1 - ε`, and all other
entries are nonnegative (Section 5). -/
@[expose] def IsEpsUDISJMatrix (n : ℕ) (ε : ℝ)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) : Prop :=
  (∀ x y, Disjoint x y → M x y = 1) ∧
    (∀ x y, (x ∩ y).card = 1 → M x y = 1 - ε) ∧
    (∀ x y, 0 ≤ M x y)

/-- The entrywise (Hadamard) `k`-th power of a matrix `M`. -/
@[expose] def hadamardPow {R m n : Type*} [Pow R ℕ] (M : Matrix m n R) (k : ℕ) : Matrix m n R :=
  Matrix.of fun i j => M i j ^ k

@[simp] theorem hadamardPow_apply {R m n : Type*} [Pow R ℕ]
    (M : Matrix m n R) (k : ℕ) (i : m) (j : n) :
    hadamardPow M k i j = M i j ^ k := by
  rw [hadamardPow]
  rfl

/-! ### Sparsification: `USBP(f) ≤ O(SBP(f) + log |X||Y|)` (Section 1.2) -/

/-- Multiplicative Chernoff sparsification for `(α, α/2)` public-coin protocols:
sampling `2^k` independent protocols from `μ` yields a private-coin `(3α/4, 5α/8)` protocol
of depth `≤ k + d` whenever `|X| |Y| * exp (-α * 2^k / 96) < 1`. -/
theorem exists_privSolvesGap_of_pubSolvesGap [Finite X] [Finite Y]
    {μ : PublicCoin X Y Bool} {α : ℝ} {f : X → Y → Bool} {d k : ℕ}
    (hμ : PubSolvesGap μ α (α / 2) f) (hα : 0 < α) (hd : μ.depth ≤ d)
    (hk : (Nat.card X : ℝ) * Nat.card Y * Real.exp (-(α * 2 ^ k / 96)) < 1) :
    ∃ P : PrivateCoin k 0 X Y Bool,
      PrivSolvesGap P (3 / 4 * α) (5 / 8 * α) f ∧ P.depth ≤ k + d := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let acc : Protocol X Y Bool → X × Y → Bool := fun p q => p.run q.1 q.2
  let ν : PMF (X × Y → Bool) := μ.map acc
  let S : PMF (BitString k → X × Y → Bool) := PMF.pi fun _ => ν
  have hcard : (Fintype.card (BitString k) : ℝ) = 2 ^ k := by simp
  have hmean_eq (q : X × Y) :
      ∑ s : X × Y → Bool, (ν s).toReal * (if s q = true then (1 : ℝ) else 0) =
        pubAcceptProb μ q.1 q.2 := by
    have hev : ν.toOuterMeasure {s | s q = true} = μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [pubAcceptProb, ← hev, PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun s _ => by by_cases hs : s q = true <;> simp [hs]
  let bad (q : X × Y) : Set (BitString k → X × Y → Bool) :=
    if f q.1 q.2 = true then
      {s | ∑ i, (if s i q = true then (1 : ℝ) else 0) ≤ (3 / 4 * α) * 2 ^ k}
    else
      {s | (5 / 8 * α) * 2 ^ k ≤ ∑ i, (if s i q = true then (1 : ℝ) else 0)}
  have hbad (q : X × Y) :
      (S.toOuterMeasure (bad q)).toReal ≤ Real.exp (-(α * 2 ^ k / 96)) := by
    have hscore : ∀ (_ : BitString k) (s : X × Y → Bool), s ∈ ν.support →
        (if s q = true then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := fun _ s _ => by
      split_ifs <;> norm_num
    by_cases hfq : f q.1 q.2 = true
    · simp only [bad, hfq, ite_true]
      have hμ_ge : 2 ^ k * α ≤ ∑ _i : BitString k, ∑ s, (ν s).toReal *
          (if s q = true then (1 : ℝ) else 0) := by
        simp only [hmean_eq q, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hμ.1 q.1 q.2 hfq) (by positivity)
      have hch := PMF.pi_sum_le_one_sub_mul (fun _ : BitString k => ν)
        (fun _ s => if s q = true then (1 : ℝ) else 0) hscore (μ := 2 ^ k * α) (δ := 1 / 4)
        hμ_ge (by norm_num)
      have heqset : {s : BitString k → X × Y → Bool |
          ∑ i, (if s i q = true then (1 : ℝ) else 0) ≤ (3 / 4 * α) * 2 ^ k} =
          {s | ∑ i, (if s i q = true then (1 : ℝ) else 0) ≤ (1 - 1 / 4) * (2 ^ k * α)} := by
        ext s; simp only [Set.mem_ofPred_eq]
        rw [show (3 / 4 * α) * (2 : ℝ) ^ k = (1 - 1 / 4) * (2 ^ k * α) by ring]
      rw [heqset]
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    · simp only [bad, hfq]
      have hfq' : f q.1 q.2 = false := Bool.eq_false_iff.mpr hfq
      have hμ_le : ∑ _i : BitString k, ∑ s, (ν s).toReal *
          (if s q = true then (1 : ℝ) else 0) ≤ 2 ^ k * (α / 2) := by
        simp only [hmean_eq q, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hμ.2 q.1 q.2 hfq') (by positivity)
      have hch := PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : BitString k => ν)
        (fun _ s => if s q = true then (1 : ℝ) else 0) hscore (μ := 2 ^ k * (α / 2)) (δ := 1 / 4)
        hμ_le (by norm_num) (by norm_num)
      have heqset : {s : BitString k → X × Y → Bool |
          (5 / 8 * α) * 2 ^ k ≤ ∑ i, (if s i q = true then (1 : ℝ) else 0)} =
          {s | (1 + 1 / 4) * (2 ^ k * (α / 2)) ≤ ∑ i, (if s i q = true then (1 : ℝ) else 0)} := by
        ext s; simp only [Set.mem_ofPred_eq]
        rw [show (5 / 8 * α) * (2 : ℝ) ^ k = (1 + 1 / 4) * (2 ^ k * (α / 2)) by ring]
      rw [heqset]
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
  have hunion : (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q)).toReal < 1 :=
    calc (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q)).toReal
        ≤ ∑ q : X × Y, (S.toOuterMeasure (bad q)).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le S Finset.univ bad
      _ ≤ ∑ _q : X × Y, Real.exp (-(α * 2 ^ k / 96)) := Finset.sum_le_sum fun q _ => hbad q
      _ = (Nat.card X : ℝ) * Nat.card Y * Real.exp (-(α * 2 ^ k / 96)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
            Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      _ < 1 := hk
  obtain ⟨s, hs, hgood⟩ : ∃ s ∈ S.support, s ∉ ⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  choose p hp hps using fun i : BitString k =>
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_pi_iff _ s).mp hs i)
  let P : PrivateCoin k 0 X Y Bool :=
    Protocol.aliceSend k Prod.snd fun m => (p m).comap Prod.fst Prod.fst
  refine ⟨P, ?_, Protocol.depth_aliceSend_le fun m => by
      simpa using (PublicCoin.depth_le_depth (hp m)).trans hd⟩
  have hprob (x : X) (y : Y) :
      privAcceptProb P x y =
        (2 ^ k : ℝ)⁻¹ * ∑ i : BitString k, if s i (x, y) = true then (1 : ℝ) else 0 := by
    rw [privAcceptProb, PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    simp only [P, Fintype.sum_unique, Set.mem_ofPred_eq, Protocol.run_aliceSend, Protocol.run_comap,
      PMF.uniformOfFintype_apply, Fintype.card_prod, BitString.card, pow_zero, mul_one,
      ENNReal.toReal_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (p i).run x y = s i (x, y) := congrFun (hps i) (x, y)
    rw [hi]
    split_ifs <;> simp
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  constructor <;> intro x y hxy
  · have hnb : s ∉ bad (x, y) := fun h => hgood (Set.mem_biUnion (Finset.mem_univ (x, y)) h)
    simp only [bad, hxy, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnb
    rw [hprob, le_inv_mul_iff₀ h2k, mul_comm]
    linarith
  · have hnb : s ∉ bad (x, y) := fun h => hgood (Set.mem_biUnion (Finset.mem_univ (x, y)) h)
    simp only [bad, hxy, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnb
    rw [hprob, inv_mul_le_iff₀ h2k, mul_comm]
    linarith

/-- Helper: `4 ^ n < exp (2 * n)` for `0 < n`. -/
private theorem four_pow_lt_exp_two_mul {n : ℕ} (hn : 0 < n) :
    (4 : ℝ) ^ n < Real.exp (2 * n) := by
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h4 (by norm_num) hn.ne'

/-- **Sparsification of SBP into USBP** (Section 1.2): for any Boolean function on `n`-bit inputs
(`n ≥ 1`), `USBP(f) ≤ 4 * SBP(f) + 4 * log₂ n + 36` (i.e., `USBP(f) ≤ O(SBP(f) + log n)`). -/
theorem usbpComplexity_le_sbpComplexity {n : ℕ} (hn : 0 < n)
    (f : BitString n → BitString n → Bool) :
    ((usbpComplexity f).toNat : ℝ) ≤ 4 * sbpComplexity f + 4 * Real.logb 2 n + 36 := by
  have husbp_ne_top : usbpComplexity f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1)) (usbpComplexity_le_succ f)
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp husbp_ne_top
  rw [← hu, ENat.toNat_natCast]
  suffices h : ((u : ℝ) - 4 * Real.logb 2 n - 36) / 4 ≤ sbpComplexity f by linarith
  refine le_sbpComplexity fun α d hα0 hα1 hd => ?_
  obtain ⟨μ, hμ, hμd⟩ := pubGapComplexity_le_iff.mp hd
  set m := ⌈192 * (n : ℝ) / α⌉₊ with hmdef
  set k := Nat.clog 2 m with hkdef
  have hT : 192 * (n : ℝ) / α ≤ (2 : ℝ) ^ k := by
    have h1 : 192 * (n : ℝ) / α ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_pow_clog one_lt_two m
    exact h1.trans h2
  have hTmul : 192 * (n : ℝ) ≤ α * 2 ^ k := by
    linarith [(div_le_iff₀ hα0).mp hT]
  have hcard : (Nat.card (BitString n) : ℝ) * Nat.card (BitString n) = 4 ^ n := by
    rw [Nat.card_eq_fintype_card, BitString.card]
    push_cast
    rw [← mul_pow]
    norm_num
  have hexp : (Nat.card (BitString n) : ℝ) * Nat.card (BitString n) *
      Real.exp (-(α * 2 ^ k / 96)) < 1 := by
    rw [hcard]
    calc (4 : ℝ) ^ n * Real.exp (-(α * 2 ^ k / 96))
        ≤ 4 ^ n * Real.exp (-(2 * n)) := by
          gcongr
          linarith
      _ < 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
          exact four_pow_lt_exp_two_mul hn
  obtain ⟨P, hP, hPdepth⟩ := exists_privSolvesGap_of_pubSolvesGap hμ hα0 hμd hexp
  have hamp := hP.andAmplify (by positivity) 4
  have hgap : (5 / 8 * α) ^ 4 ≤ (3 / 4 * α) ^ 4 / 2 := by
    have : (0 : ℝ) < α ^ 4 := by positivity
    nlinarith [show (5 / 8 * α) ^ 4 = (5 / 8) ^ 4 * α ^ 4 by ring,
      show (3 / 4 * α) ^ 4 = (3 / 4) ^ 4 * α ^ 4 by ring]
  have hP4 : PrivSolvesGap (privAndAmplify P 4) ((3 / 4 * α) ^ 4) ((3 / 4 * α) ^ 4 / 2) f :=
    hamp.mono le_rfl hgap
  have hu_le : u ≤ 4 * (k + d) := by
    have h1 : usbpComplexity f ≤ (privAndAmplify P 4).depth :=
      (usbpComplexity_le (by positivity)
        (pow_le_one₀ (by positivity) (by linarith))).trans (privGapComplexity_le_depth hP4)
    rw [← hu] at h1
    exact (Nat.cast_le.mp h1).trans
      ((depth_privAndAmplify_le P 4).trans (Nat.mul_le_mul_left 4 hPdepth))
  have hk_bound : (k : ℝ) ≤ Real.logb 2 (1 / α) + Real.logb 2 n + 9 := by
    have hgt1 : (1 : ℝ) < 192 * (n : ℝ) / α := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [lt_div_iff₀ hα0]
      nlinarith
    have hm1 : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast hgt1)
    have hceil_le : (m : ℝ) ≤ 192 * (n : ℝ) / α + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (m : ℝ) ≤ 256 * (n : ℝ) * (1 / α) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1a : (1 : ℝ) ≤ 1 / α := (one_le_div hα0).mpr hα1
      have hprod : (1 : ℝ) ≤ n * (1 / α) := by nlinarith
      calc (m : ℝ) ≤ 192 * n / α + 1 := hceil_le
        _ = 192 * (n * (1 / α)) + 1 := by ring
        _ ≤ 256 * n * (1 / α) := by nlinarith
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]
      have h1 : 0 ≤ Real.logb 2 (1 / α) := Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
      have h2' : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
      linarith
    · have hpow_lt : (2 : ℝ) ^ (k - 1) < (m : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm1
      have hpow_le : (2 : ℝ) ^ (k - 1) ≤ 256 * (n : ℝ) * (1 / α) := hpow_lt.le.trans h2
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hkpos, Nat.cast_one]
      rw [hk1] at hlog
      linarith
  have huR : (u : ℝ) ≤ 4 * (k + d) := by exact_mod_cast hu_le
  linarith

end Papers.toc_v012a009
