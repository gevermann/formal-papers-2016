module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, Chad Brown, "Internal
   Guidance for Satallax", arXiv:1605.09293, https://arxiv.org/abs/1605.09293. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive Bayesian Classifier with Commutative Monoids

This module formalizes Section 2 of Michael Färber and Chad Brown,
"Internal Guidance for Satallax" (`arXiv:1605.09293`, `main.tex:177-309`).

## Main definitions

- `Papers.arxiv_1605_09293.IsMonoidOp` and `IsCommMonoidOp`: monoid and commutative monoid
  operations matching the paper's Definition (`main.tex:260-265`), proved equivalent to Mathlib's
  `AddMonoid` and `AddCommMonoid`.
- `Papers.arxiv_1605_09293.PosNegCount`: the commutative monoid `(ℕ × ℕ, +₂)` of positive and
  negative occurrences (`main.tex:271-274`).
- `Papers.arxiv_1605_09293.Example`: a training triple `(F, l, o)` of features, label, and
  monoid occurrence (`main.tex:268-269`).
- `Papers.arxiv_1605_09293.labelOcc`, `coOcc`, `featDocCount`, `idf`: formal definitions of
  `D_l`, `D_{l,f}`, and `idf(f)` (`main.tex:284-288`).
- `Papers.arxiv_1605_09293.ClassifierTable` and `toClassifierTable`: precalculated classification
  data with `AddCommMonoid` structure and additive homomorphism from multisets of examples
  (`main.tex:305-308`, `main.tex:345-346`).
- `Papers.arxiv_1605_09293.relevance`, `posProbLabel`, `posProbFeatGivenLabel`, `posRelevance`:
  log-space IDF-weighted Naive Bayesian relevance and positive-example classifier
  (`main.tex:240-252`).
- `Papers.arxiv_1605_09293.confidence`, `posNegProbLabel`, `posNegProbFeatGivenLabel`,
  `posNegRelevance`: the positive/negative classifier (`main.tex:291-303`).

## Main results

- `naiveBayes_cond_eq`, `naiveBayes_cond_le_iff`, `naiveBayes_log_score_eq`,
  `naiveBayes_log_le_iff`: Bayes' rule under conditional independence of features and its
  order-preserving log-sum reduction (`main.tex:232-240`).
- `labelOccList_perm`, `coOccList_perm`, `idfList_perm`, and `noncomm_labelOccList_order_matters`:
  training-order invariance for commutative monoids and a sharp counterexample for non-commutative
  monoids (`main.tex:277-278`).
- `toClassifierTable`: additive homomorphism showing incremental updates and merging of
  classification data (`main.tex:305-308`).
- `confidence_nonneg`, `confidence_le_one`, `confidence_eq_zero_iff`, `confidence_eq_one_iff`,
  `coOcc_fst_le_labelOcc_fst`, `coOcc_snd_le_labelOcc_snd`, `posNegProbFeatGivenLabel_le_add`,
  and `posNegProbLabel_pos_iff`: algebraic and analytic bounds on the positive/negative
  classifier (`main.tex:291-303`).
-/

public section

namespace Papers.arxiv_1605_09293

open MeasureTheory ProbabilityTheory

/-! ### Section 2.2: Naive Bayesian Conditional Probability Derivation -/

section NaiveBayesDerivation

variable {Ω Feat : Type*} [MeasurableSpace Ω]

/-- Under the Naive Bayesian assumption that feature events `E f` (`f ∈ F`) are mutually
conditionally independent given a label event `L`, Bayes' rule factors `P(L | F)` as
`P(F)⁻¹ * (P(L) * ∏ f ∈ F, P(E f | L))` (`main.tex:232-235`). -/
theorem naiveBayes_cond_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    {L : Set Ω} (hL : MeasurableSet L)
    {F : Finset Feat} {E : Feat → Set Ω} (hE : ∀ f ∈ F, MeasurableSet (E f))
    (hIndep : iIndepSet E μ[|L]) :
    μ[L | ⋂ f ∈ F, E f] =
      (μ (⋂ f ∈ F, E f))⁻¹ * (μ L * ∏ f ∈ F, μ[E f | L]) := by
  have hFmeas : MeasurableSet (⋂ f ∈ F, E f) :=
    MeasurableSet.biInter (Finset.countable_toSet F) hE
  have hBayes :
      μ[L | ⋂ f ∈ F, E f] =
        (μ (⋂ f ∈ F, E f))⁻¹ * μ[⋂ f ∈ F, E f | L] * μ L :=
    cond_eq_inv_mul_cond_mul hFmeas hL μ
  have hProd : μ[⋂ f ∈ F, E f | L] = ∏ f ∈ F, μ[E f | L] := by
    rw [iIndepSet_iff] at hIndep
    exact hIndep F (fun f _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  rw [hBayes, hProd]
  ring

/-- Dropping the constant denominator `P(F)` preserves the ranking between any two labels `L₁`
and `L₂` whenever `P(F) > 0` (`main.tex:235`). -/
theorem naiveBayes_cond_le_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    {L₁ L₂ : Set Ω} (hL₁ : MeasurableSet L₁) (hL₂ : MeasurableSet L₂)
    {F : Finset Feat} {E : Feat → Set Ω} (hE : ∀ f ∈ F, MeasurableSet (E f))
    (hF0 : μ (⋂ f ∈ F, E f) ≠ 0)
    (hIndep₁ : iIndepSet E μ[|L₁]) (hIndep₂ : iIndepSet E μ[|L₂]) :
    μ[L₁ | ⋂ f ∈ F, E f] ≤ μ[L₂ | ⋂ f ∈ F, E f] ↔
      μ L₁ * ∏ f ∈ F, μ[E f | L₁] ≤ μ L₂ * ∏ f ∈ F, μ[E f | L₂] := by
  rw [naiveBayes_cond_eq μ hL₁ hE hIndep₁, naiveBayes_cond_eq μ hL₂ hE hIndep₂]
  have hFtop : μ (⋂ f ∈ F, E f) ≠ ⊤ := measure_ne_top μ _
  have hinv0 : (μ (⋂ f ∈ F, E f))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hFtop
  have hinvtop : (μ (⋂ f ∈ F, E f))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hF0
  exact ENNReal.mul_le_mul_iff_right hinv0 hinvtop

/-- Taking the logarithm turns the Naive Bayesian product `P(L) * ∏ f ∈ F, P(E f | L)` into the
sum of logarithms `log P(L) + ∑ f ∈ F, log P(E f | L)` (`main.tex:236`). -/
theorem naiveBayes_log_score_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    {L : Set Ω} {F : Finset Feat} {E : Feat → Set Ω}
    (hL0 : μ L ≠ 0) (hE0 : ∀ f ∈ F, μ[E f | L] ≠ 0) :
    Real.log ((μ L * ∏ f ∈ F, μ[E f | L]).toReal) =
      Real.log (μ L).toReal + ∑ f ∈ F, Real.log (μ[E f | L]).toReal := by
  have hLtop : μ L ≠ ⊤ := measure_ne_top μ L
  have hEtop : ∀ f ∈ F, μ[E f | L] ≠ ⊤ := fun f _ ↦ measure_ne_top μ[|L] (E f)
  have hLreal : (μ L).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hL0, hLtop⟩
  have hEreal : ∀ f ∈ F, (μ[E f | L]).toReal ≠ 0 := fun f hf ↦
    ENNReal.toReal_ne_zero.mpr ⟨hE0 f hf, hEtop f hf⟩
  have hProdReal : (∏ f ∈ F, μ[E f | L]).toReal = ∏ f ∈ F, (μ[E f | L]).toReal :=
    ENNReal.toReal_prod F (fun f ↦ μ[E f | L])
  have hProdNeZero : (∏ f ∈ F, (μ[E f | L]).toReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hEreal
  rw [ENNReal.toReal_mul, hProdReal, Real.log_mul hLreal hProdNeZero, Real.log_prod hEreal]

/-- Under conditional independence and strictly positive factor probabilities, comparing posterior
probabilities `P(L₁ | F) ≤ P(L₂ | F)` is equivalent to comparing log-sum scores
(`main.tex:232-239`). -/
theorem naiveBayes_log_le_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    {L₁ L₂ : Set Ω} (hL₁ : MeasurableSet L₁) (hL₂ : MeasurableSet L₂)
    {F : Finset Feat} {E : Feat → Set Ω} (hE : ∀ f ∈ F, MeasurableSet (E f))
    (hF0 : μ (⋂ f ∈ F, E f) ≠ 0)
    (hL₁0 : μ L₁ ≠ 0) (hL₂0 : μ L₂ ≠ 0)
    (hE₁0 : ∀ f ∈ F, μ[E f | L₁] ≠ 0) (hE₂0 : ∀ f ∈ F, μ[E f | L₂] ≠ 0)
    (hIndep₁ : iIndepSet E μ[|L₁]) (hIndep₂ : iIndepSet E μ[|L₂]) :
    μ[L₁ | ⋂ f ∈ F, E f] ≤ μ[L₂ | ⋂ f ∈ F, E f] ↔
      Real.log (μ L₁).toReal + ∑ f ∈ F, Real.log (μ[E f | L₁]).toReal ≤
        Real.log (μ L₂).toReal + ∑ f ∈ F, Real.log (μ[E f | L₂]).toReal := by
  rw [naiveBayes_cond_le_iff μ hL₁ hL₂ hE hF0 hIndep₁ hIndep₂]
  rw [← naiveBayes_log_score_eq μ hL₁0 hE₁0, ← naiveBayes_log_score_eq μ hL₂0 hE₂0]
  have htop₁ : μ L₁ * ∏ f ∈ F, μ[E f | L₁] ≠ ⊤ := by
    refine ENNReal.mul_ne_top (measure_ne_top μ L₁) ?_
    exact ENNReal.prod_ne_top (fun f _ ↦ measure_ne_top μ[|L₁] (E f))
  have htop₂ : μ L₂ * ∏ f ∈ F, μ[E f | L₂] ≠ ⊤ := by
    refine ENNReal.mul_ne_top (measure_ne_top μ L₂) ?_
    exact ENNReal.prod_ne_top (fun f _ ↦ measure_ne_top μ[|L₂] (E f))
  have hne₁ : μ L₁ * ∏ f ∈ F, μ[E f | L₁] ≠ 0 := by
    refine mul_ne_zero hL₁0 ?_
    exact Finset.prod_ne_zero_iff.mpr hE₁0
  have hne₂ : μ L₂ * ∏ f ∈ F, μ[E f | L₂] ≠ 0 := by
    refine mul_ne_zero hL₂0 ?_
    exact Finset.prod_ne_zero_iff.mpr hE₂0
  have hpos₁ : 0 < (μ L₁ * ∏ f ∈ F, μ[E f | L₁]).toReal :=
    ENNReal.toReal_pos hne₁ htop₁
  have hpos₂ : 0 < (μ L₂ * ∏ f ∈ F, μ[E f | L₂]).toReal :=
    ENNReal.toReal_pos hne₂ htop₂
  rw [Real.log_le_log_iff hpos₁ hpos₂, ENNReal.toReal_le_toReal htop₁ htop₂]

/-- The log-space IDF-weighted Naive Bayesian relevance function
`r(l, F) = log P(l) + ∑ f ∈ F, log (idf f) * log P(f | l)` (`main.tex:240`). -/
noncomputable def relevance {Feat Label : Type*} (probLabel : Label → ℝ)
    (probFeatGivenLabel : Label → Feat → ℝ) (idfFn : Feat → ℝ)
    (l : Label) (F : Finset Feat) : ℝ :=
  Real.log (probLabel l) + ∑ f ∈ F, Real.log (idfFn f) * Real.log (probFeatGivenLabel l f)

/-- Evaluating `relevance` on the empty feature set returns `log P(l)` (`main.tex:240`,
`main.tex:649-653`). -/
@[simp]
theorem relevance_empty {Feat Label : Type*} (probLabel : Label → ℝ)
    (probFeatGivenLabel : Label → Feat → ℝ) (idfFn : Feat → ℝ) (l : Label) :
    relevance probLabel probFeatGivenLabel idfFn l ∅ = Real.log (probLabel l) := by
  simp [relevance]

/-- When every feature has unit log-IDF weight (`idf f = exp 1`) and all probabilities are
positive, `relevance l F` equals `log (P(l) * ∏ f ∈ F, P(f | l))` (`main.tex:235-240`). -/
theorem relevance_eq_log_prod_of_unit_weight {Feat Label : Type*}
    {probLabel : Label → ℝ} {probFeatGivenLabel : Label → Feat → ℝ} {idfFn : Feat → ℝ}
    {l : Label} {F : Finset Feat}
    (hidf : ∀ f ∈ F, idfFn f = Real.exp 1)
    (hl : probLabel l ≠ 0) (hf : ∀ f ∈ F, probFeatGivenLabel l f ≠ 0) :
    relevance probLabel probFeatGivenLabel idfFn l F =
      Real.log (probLabel l * ∏ f ∈ F, probFeatGivenLabel l f) := by
  unfold relevance
  have hsum :
      ∑ f ∈ F, Real.log (idfFn f) * Real.log (probFeatGivenLabel l f) =
        ∑ f ∈ F, Real.log (probFeatGivenLabel l f) := by
    refine Finset.sum_congr rfl fun f hmem ↦ ?_
    rw [hidf f hmem, Real.log_exp, one_mul]
  rw [hsum, Real.log_mul hl (Finset.prod_ne_zero_iff.mpr hf), Real.log_prod hf]

end NaiveBayesDerivation

/-! ### Section 2.3: Monoids and Generalised Classifiers -/

section MonoidDefinition

/-- A binary operation `add` on `M` defines a monoid `(M, +)` if there exists a neutral element
`0 ∈ M` such that `(x + y) + z = x + (y + z)` and `x + 0 = 0 + x = x` for all `x, y, z ∈ M`
(`main.tex:260-263`). -/
def IsMonoidOp {M : Type*} (add : M → M → M) : Prop :=
  ∃ zero : M,
    (∀ x y z, add (add x y) z = add x (add y z)) ∧
    (∀ x, add x zero = x) ∧
    (∀ x, add zero x = x)

/-- A monoid operation `(M, +)` is commutative if additionally `x + y = y + x` for all `x, y ∈ M`
(`main.tex:263-264`). -/
def IsCommMonoidOp {M : Type*} (add : M → M → M) : Prop :=
  IsMonoidOp add ∧ ∀ x y, add x y = add y x

/-- The neutral element of a monoid operation is unique (`main.tex:261-263`). -/
theorem isMonoidOp_zero_unique {M : Type*} {add : M → M → M} {z₁ z₂ : M}
    (hz₁ : ∀ x, add x z₁ = x) (hz₂ : ∀ x, add z₂ x = x) : z₁ = z₂ := by
  calc
    z₁ = add z₂ z₁ := (hz₂ z₁).symm
    _ = z₂ := hz₁ z₂

/-- Every Mathlib `AddMonoid` satisfies the paper's Definition of a monoid (`main.tex:260-263`). -/
theorem isMonoidOp_of_addMonoid (M : Type*) [AddMonoid M] :
    IsMonoidOp (fun x y : M ↦ x + y) :=
  ⟨0, add_assoc, add_zero, zero_add⟩

/-- Every Mathlib `AddCommMonoid` satisfies the paper's Definition of a commutative monoid
(`main.tex:260-265`). -/
theorem isCommMonoidOp_of_addCommMonoid (M : Type*) [AddCommMonoid M] :
    IsCommMonoidOp (fun x y : M ↦ x + y) :=
  ⟨isMonoidOp_of_addMonoid M, add_comm⟩

/-- Conversely, any `(M, add)` satisfying `IsMonoidOp` canonically yields a Mathlib `AddMonoid`
whose addition is `add` (`main.tex:260-263`). -/
@[instance_reducible]
noncomputable def addMonoidOfIsMonoidOp {M : Type*} {add : M → M → M}
    (h : IsMonoidOp add) : AddMonoid M :=
  let zero := Classical.choose h
  let hspec := Classical.choose_spec h
  let nsmulFn : ℕ → M → M := fun n x ↦ Nat.rec zero (fun _ acc ↦ add acc x) n
  { add := add
    add_assoc := hspec.1
    zero := zero
    zero_add := hspec.2.2
    add_zero := hspec.2.1
    nsmul := nsmulFn
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl }

/-- The addition operation of `addMonoidOfIsMonoidOp h` is `add`. -/
theorem addMonoidOfIsMonoidOp_add {M : Type*} {add : M → M → M}
    (h : IsMonoidOp add) (x y : M) :
    (addMonoidOfIsMonoidOp h).add x y = add x y := by
  unfold addMonoidOfIsMonoidOp
  rfl

/-- Any `(M, add)` satisfying `IsCommMonoidOp` canonically yields a Mathlib `AddCommMonoid`
whose addition is `add` (`main.tex:260-265`). -/
@[instance_reducible]
noncomputable def addCommMonoidOfIsCommMonoidOp {M : Type*} {add : M → M → M}
    (h : IsCommMonoidOp add) : AddCommMonoid M :=
  { addMonoidOfIsMonoidOp h.1 with add_comm := h.2 }

/-- The addition operation of `addCommMonoidOfIsCommMonoidOp h` is `add`. -/
theorem addCommMonoidOfIsCommMonoidOp_add {M : Type*} {add : M → M → M}
    (h : IsCommMonoidOp add) (x y : M) :
    (addCommMonoidOfIsCommMonoidOp h).add x y = add x y := by
  unfold addCommMonoidOfIsCommMonoidOp addMonoidOfIsMonoidOp
  rfl

/-- The pair monoid `(ℕ × ℕ, +₂)` of positive and negative label occurrences
(`main.tex:271-274`). -/
abbrev PosNegCount : Type := ℕ × ℕ

/-- Addition on `PosNegCount` is pairwise addition `(p₁, n₁) + (p₂, n₂) = (p₁ + p₂, n₁ + n₂)`
(`main.tex:273`). -/
theorem posNeg_add_eq (a b : PosNegCount) :
    a + b = (a.1 + b.1, a.2 + b.2) :=
  rfl

/-- The neutral element of `PosNegCount` is `(0, 0)` (`main.tex:274`). -/
theorem posNeg_zero_eq : (0 : PosNegCount) = (0, 0) :=
  rfl

/-- `(ℕ × ℕ, +₂)` is a commutative monoid (`main.tex:271-274`). -/
theorem posNeg_isCommMonoidOp :
    IsCommMonoidOp (fun a b : PosNegCount ↦ a + b) :=
  isCommMonoidOp_of_addCommMonoid PosNegCount

end MonoidDefinition

/-! ### Training Examples, Classification Data, and Order-Invariance -/

/-- A generalized training example `(F, l, o)` pairing a finite feature set `F`, a label `l`,
and an occurrence element `o` in a monoid `M` (`main.tex:268-269`). -/
@[ext]
structure Example (Feat Label M : Type*) where
  /-- Feature set `F` characterizing the prover state. -/
  features : Finset Feat
  /-- Label `l` (e.g. a clause or proposition). -/
  label : Label
  /-- Label occurrence value `o ∈ M`. -/
  occurrence : M

section ClassificationDataDefs

variable {Feat Label M : Type*}

/-- Total occurrences `D_l = ∑ { o | (F, l', o) ∈ D, l = l' }` of label `l` in a multiset `D`
of training examples (`main.tex:285`). -/
def labelOcc [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (l : Label) : M :=
  ((D.filter fun e ↦ e.label = l).map Example.occurrence).sum

/-- Co-occurrences `D_{l,f} = ∑ { o | (F, l', o) ∈ D, l = l', f ∈ F }` of label `l` with
feature `f` in a multiset `D` of training examples (`main.tex:286`). -/
def coOcc [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (l : Label) (f : Feat) : M :=
  ((D.filter fun e ↦ e.label = l ∧ f ∈ e.features).map Example.occurrence).sum

/-- Number of training examples in `D` containing feature `f`, i.e. the denominator
`|{(F, l', o) ∈ D | f ∈ F}|` of `idf(f)` (`main.tex:287`). -/
def featDocCount [DecidableEq Feat]
    (D : Multiset (Example Feat Label M)) (f : Feat) : ℕ :=
  (D.filter fun e ↦ f ∈ e.features).card

/-- Inverse document frequency `idf(f) = |D| / |{(F, l', o) ∈ D | f ∈ F}|` (`main.tex:287`). -/
noncomputable def idf [DecidableEq Feat]
    (D : Multiset (Example Feat Label M)) (f : Feat) : ℝ :=
  (D.card : ℝ) / (featDocCount D f : ℝ)

/-- Ordered list version of `D_l`, defined over any (not necessarily commutative) `AddMonoid`. -/
def labelOccList [DecidableEq Label] [AddMonoid M]
    (L : List (Example Feat Label M)) (l : Label) : M :=
  ((L.filter fun e ↦ decide (e.label = l)).map Example.occurrence).sum

/-- Ordered list version of `D_{l,f}`, defined over any `AddMonoid`. -/
def coOccList [DecidableEq Feat] [DecidableEq Label] [AddMonoid M]
    (L : List (Example Feat Label M)) (l : Label) (f : Feat) : M :=
  ((L.filter fun e ↦ decide (e.label = l ∧ f ∈ e.features)).map Example.occurrence).sum

/-- Ordered list version of the document count `|{(F, l', o) ∈ L | f ∈ F}|`. -/
def featDocCountList [DecidableEq Feat]
    (L : List (Example Feat Label M)) (f : Feat) : ℕ :=
  (L.filter fun e ↦ decide (f ∈ e.features)).length

/-- Ordered list version of `idf(f)`. -/
noncomputable def idfList [DecidableEq Feat]
    (L : List (Example Feat Label M)) (f : Feat) : ℝ :=
  (L.length : ℝ) / (featDocCountList L f : ℝ)

/-- Over a commutative monoid, `labelOccList` depends only on the underlying multiset of examples
(`main.tex:277-278`, `main.tex:285`). -/
theorem labelOccList_eq_labelOcc [DecidableEq Label] [AddCommMonoid M]
    (L : List (Example Feat Label M)) (l : Label) :
    labelOccList L l = labelOcc (L : Multiset (Example Feat Label M)) l := by
  induction L with
  | nil => simp [labelOccList, labelOcc]
  | cons e es ih =>
    unfold labelOccList labelOcc at ih ⊢
    by_cases h : e.label = l
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons,
        ← Multiset.cons_coe,
        Multiset.filter_cons_of_pos (p := fun x : Example Feat Label M ↦ x.label = l) _ h,
        Multiset.map_cons, Multiset.sum_cons, ih]
    · rw [List.filter_cons_of_neg (by simp [h]), ← Multiset.cons_coe,
        Multiset.filter_cons_of_neg (p := fun x : Example Feat Label M ↦ x.label = l) _ h, ih]

/-- Over a commutative monoid, `coOccList` depends only on the underlying multiset of examples
(`main.tex:277-278`, `main.tex:286`). -/
theorem coOccList_eq_coOcc [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (L : List (Example Feat Label M)) (l : Label) (f : Feat) :
    coOccList L l f = coOcc (L : Multiset (Example Feat Label M)) l f := by
  induction L with
  | nil => simp [coOccList, coOcc]
  | cons e es ih =>
    unfold coOccList coOcc at ih ⊢
    by_cases h : e.label = l ∧ f ∈ e.features
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons,
        ← Multiset.cons_coe,
        Multiset.filter_cons_of_pos
          (p := fun x : Example Feat Label M ↦ x.label = l ∧ f ∈ x.features) _ h,
        Multiset.map_cons, Multiset.sum_cons, ih]
    · rw [List.filter_cons_of_neg (by simp [h]), ← Multiset.cons_coe,
        Multiset.filter_cons_of_neg
          (p := fun x : Example Feat Label M ↦ x.label = l ∧ f ∈ x.features) _ h, ih]

/-- The list document count equals the multiset document count. -/
theorem featDocCountList_eq_featDocCount [DecidableEq Feat]
    (L : List (Example Feat Label M)) (f : Feat) :
    featDocCountList L f = featDocCount (L : Multiset (Example Feat Label M)) f := by
  induction L with
  | nil => simp [featDocCountList, featDocCount]
  | cons e es ih =>
    unfold featDocCountList featDocCount at ih ⊢
    by_cases h : f ∈ e.features
    · rw [List.filter_cons_of_pos (by simp [h]), List.length_cons,
        ← Multiset.cons_coe,
        Multiset.filter_cons_of_pos (p := fun x : Example Feat Label M ↦ f ∈ x.features) _ h,
        Multiset.card_cons, ih]
    · rw [List.filter_cons_of_neg (by simp [h]), ← Multiset.cons_coe,
        Multiset.filter_cons_of_neg (p := fun x : Example Feat Label M ↦ f ∈ x.features) _ h, ih]

/-- The list IDF equals the multiset IDF. -/
theorem idfList_eq_idf [DecidableEq Feat]
    (L : List (Example Feat Label M)) (f : Feat) :
    idfList L f = idf (L : Multiset (Example Feat Label M)) f := by
  unfold idfList idf
  rw [featDocCountList_eq_featDocCount, Multiset.coe_card]

/-- Training-order invariance: for a commutative monoid, permuting the training sequence leaves
`D_l` unchanged (`main.tex:277-278`). -/
theorem labelOccList_perm [DecidableEq Label] [AddCommMonoid M]
    {L₁ L₂ : List (Example Feat Label M)} (h : L₁.Perm L₂) (l : Label) :
    labelOccList L₁ l = labelOccList L₂ l := by
  rw [labelOccList_eq_labelOcc, labelOccList_eq_labelOcc, Multiset.coe_eq_coe.mpr h]

/-- Training-order invariance: for a commutative monoid, permuting the training sequence leaves
`D_{l,f}` unchanged (`main.tex:277-278`). -/
theorem coOccList_perm [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    {L₁ L₂ : List (Example Feat Label M)} (h : L₁.Perm L₂) (l : Label) (f : Feat) :
    coOccList L₁ l f = coOccList L₂ l f := by
  rw [coOccList_eq_coOcc, coOccList_eq_coOcc, Multiset.coe_eq_coe.mpr h]

/-- Training-order invariance: permuting the training sequence leaves `idf(f)` unchanged
(`main.tex:277-278`). -/
theorem idfList_perm [DecidableEq Feat]
    {L₁ L₂ : List (Example Feat Label M)} (h : L₁.Perm L₂) (f : Feat) :
    idfList L₁ f = idfList L₂ f := by
  rw [idfList_eq_idf, idfList_eq_idf, Multiset.coe_eq_coe.mpr h]

/-- Sharpness of the commutativity requirement: over the non-commutative monoid
`FreeAddMonoid (Fin 2)`, there exist permuted training sequences with distinct `labelOccList`
values (`main.tex:277-278`). -/
theorem noncomm_labelOccList_order_matters :
    ∃ L₁ L₂ : List (Example (Fin 1) (Fin 1) (FreeAddMonoid (Fin 2))),
      L₁.Perm L₂ ∧ labelOccList L₁ 0 ≠ labelOccList L₂ 0 := by
  let e₀ : Example (Fin 1) (Fin 1) (FreeAddMonoid (Fin 2)) := ⟨{0}, 0, FreeAddMonoid.of 0⟩
  let e₁ : Example (Fin 1) (Fin 1) (FreeAddMonoid (Fin 2)) := ⟨{0}, 0, FreeAddMonoid.of 1⟩
  refine ⟨[e₀, e₁], [e₁, e₀], List.Perm.swap e₁ e₀ [], ?_⟩
  intro heq
  have hlist :
      (labelOccList [e₀, e₁] 0).toList = (labelOccList [e₁, e₀] 0).toList :=
    congrArg FreeAddMonoid.toList heq
  have h01 : (labelOccList [e₀, e₁] 0).toList = [0, 1] := by
    simp [labelOccList, e₀, e₁]
  have h10 : (labelOccList [e₁, e₀] 0).toList = [1, 0] := by
    simp [labelOccList, e₀, e₁]
  rw [h01, h10] at hlist
  have h0eq1 : (0 : Fin 2) = 1 := (List.cons.inj hlist).1
  exact absurd h0eq1 (by decide)

/-! ### Algebraic Properties of Classification Data and Incremental Updates -/

/-- `labelOcc` on the empty multiset is `0`. -/
@[simp]
theorem labelOcc_zero [DecidableEq Label] [AddCommMonoid M] (l : Label) :
    labelOcc (0 : Multiset (Example Feat Label M)) l = 0 := by
  simp [labelOcc]

/-- `labelOcc` is additive under multiset union (`main.tex:305-308`, `main.tex:454-455`). -/
@[simp]
theorem labelOcc_add [DecidableEq Label] [AddCommMonoid M]
    (D₁ D₂ : Multiset (Example Feat Label M)) (l : Label) :
    labelOcc (D₁ + D₂) l = labelOcc D₁ l + labelOcc D₂ l := by
  simp [labelOcc, Multiset.filter_add]

/-- `labelOcc` of a single training example `(F, l', o)`. -/
@[simp]
theorem labelOcc_singleton [DecidableEq Label] [AddCommMonoid M]
    (e : Example Feat Label M) (l : Label) :
    labelOcc ({e} : Multiset (Example Feat Label M)) l =
      if e.label = l then e.occurrence else 0 := by
  unfold labelOcc
  have hcons : ({e} : Multiset (Example Feat Label M)) = e ::ₘ 0 := rfl
  rw [hcons]
  by_cases h : e.label = l
  · rw [Multiset.filter_cons_of_pos (p := fun x : Example Feat Label M ↦ x.label = l) _ h]
    simp [h]
  · rw [Multiset.filter_cons_of_neg (p := fun x : Example Feat Label M ↦ x.label = l) _ h]
    simp [h]

/-- `coOcc` on the empty multiset is `0`. -/
@[simp]
theorem coOcc_zero [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (l : Label) (f : Feat) :
    coOcc (0 : Multiset (Example Feat Label M)) l f = 0 := by
  simp [coOcc]

/-- `coOcc` is additive under multiset union (`main.tex:305-308`, `main.tex:454-455`). -/
@[simp]
theorem coOcc_add [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D₁ D₂ : Multiset (Example Feat Label M)) (l : Label) (f : Feat) :
    coOcc (D₁ + D₂) l f = coOcc D₁ l f + coOcc D₂ l f := by
  simp [coOcc, Multiset.filter_add]

/-- `coOcc` of a single training example `(F, l', o)`. -/
@[simp]
theorem coOcc_singleton [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (e : Example Feat Label M) (l : Label) (f : Feat) :
    coOcc ({e} : Multiset (Example Feat Label M)) l f =
      if e.label = l ∧ f ∈ e.features then e.occurrence else 0 := by
  unfold coOcc
  have hcons : ({e} : Multiset (Example Feat Label M)) = e ::ₘ 0 := rfl
  rw [hcons]
  by_cases h : e.label = l ∧ f ∈ e.features
  · rw [Multiset.filter_cons_of_pos
      (p := fun x : Example Feat Label M ↦ x.label = l ∧ f ∈ x.features) _ h]
    simp [h]
  · rw [Multiset.filter_cons_of_neg
      (p := fun x : Example Feat Label M ↦ x.label = l ∧ f ∈ x.features) _ h]
    simp [h]

/-- `featDocCount` on the empty multiset is `0`. -/
@[simp]
theorem featDocCount_zero [DecidableEq Feat] (f : Feat) :
    featDocCount (0 : Multiset (Example Feat Label M)) f = 0 := by
  simp [featDocCount]

/-- `featDocCount` is additive under multiset union. -/
@[simp]
theorem featDocCount_add [DecidableEq Feat]
    (D₁ D₂ : Multiset (Example Feat Label M)) (f : Feat) :
    featDocCount (D₁ + D₂) f = featDocCount D₁ f + featDocCount D₂ f := by
  simp [featDocCount, Multiset.filter_add]

/-- `featDocCount` of a single training example. -/
@[simp]
theorem featDocCount_singleton [DecidableEq Feat]
    (e : Example Feat Label M) (f : Feat) :
    featDocCount ({e} : Multiset (Example Feat Label M)) f =
      if f ∈ e.features then 1 else 0 := by
  unfold featDocCount
  have hcons : ({e} : Multiset (Example Feat Label M)) = e ::ₘ 0 := rfl
  rw [hcons]
  by_cases h : f ∈ e.features
  · rw [Multiset.filter_cons_of_pos (p := fun x : Example Feat Label M ↦ f ∈ x.features) _ h]
    simp [h]
  · rw [Multiset.filter_cons_of_neg (p := fun x : Example Feat Label M ↦ f ∈ x.features) _ h]
    simp [h]

/-- Document count of any feature never exceeds the total number of examples. -/
theorem featDocCount_le_card [DecidableEq Feat]
    (D : Multiset (Example Feat Label M)) (f : Feat) :
    featDocCount D f ≤ D.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

/-- Whenever a feature appears in at least one example, `idf(f) ≥ 1` (`main.tex:287`). -/
theorem one_le_idf [DecidableEq Feat]
    {D : Multiset (Example Feat Label M)} {f : Feat} (hf : 0 < featDocCount D f) :
    1 ≤ idf D f := by
  unfold idf
  have hpos : (0 : ℝ) < (featDocCount D f : ℝ) := Nat.cast_pos.mpr hf
  rw [one_le_div hpos]
  exact Nat.cast_le.mpr (featDocCount_le_card D f)

/-- Whenever a feature appears in at least one example, `log (idf(f)) ≥ 0` (`main.tex:240`). -/
theorem log_idf_nonneg [DecidableEq Feat]
    {D : Multiset (Example Feat Label M)} {f : Feat} (hf : 0 < featDocCount D f) :
    0 ≤ Real.log (idf D f) :=
  Real.log_nonneg (one_le_idf hf)

/-- Precalculated classification data `(totalCount, D_l, D_{l,f}, featDocCount)` enabling fast
classification and incremental updates (`main.tex:305-308`, `main.tex:345-346`). -/
@[ext]
structure ClassifierTable (Feat Label M : Type*) where
  /-- Total number of training examples `|D|`. -/
  totalCount : ℕ
  /-- Aggregated occurrences `D_l` per label. -/
  labelOccMap : Label → M
  /-- Aggregated co-occurrences `D_{l,f}` per label and feature. -/
  coOccMap : Label → Feat → M
  /-- Number of examples containing each feature `f`. -/
  featDocCountMap : Feat → ℕ

/-- Componentwise addition on `ClassifierTable` (`main.tex:306-308`, `main.tex:345-346`). -/
instance [AddCommMonoid M] : AddCommMonoid (ClassifierTable Feat Label M) where
  zero := ⟨0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0⟩
  add a b :=
    ⟨a.totalCount + b.totalCount,
      fun l ↦ a.labelOccMap l + b.labelOccMap l,
      fun l f ↦ a.coOccMap l f + b.coOccMap l f,
      fun f ↦ a.featDocCountMap f + b.featDocCountMap f⟩
  nsmul n a :=
    ⟨n * a.totalCount,
      fun l ↦ n • a.labelOccMap l,
      fun l f ↦ n • a.coOccMap l f,
      fun f ↦ n * a.featDocCountMap f⟩
  nsmul_zero _ :=
    ClassifierTable.ext (Nat.zero_mul _)
      (funext fun _ ↦ zero_smul _ _)
      (funext fun _ ↦ funext fun _ ↦ zero_smul _ _)
      (funext fun _ ↦ Nat.zero_mul _)
  nsmul_succ _ _ :=
    ClassifierTable.ext (Nat.add_one_mul _ _)
      (funext fun _ ↦ succ_nsmul _ _)
      (funext fun _ ↦ funext fun _ ↦ succ_nsmul _ _)
      (funext fun _ ↦ Nat.add_one_mul _ _)
  add_assoc _ _ _ :=
    ClassifierTable.ext (add_assoc _ _ _)
      (funext fun _ ↦ add_assoc _ _ _)
      (funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
      (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ :=
    ClassifierTable.ext (Nat.zero_add _)
      (funext fun _ ↦ zero_add _)
      (funext fun _ ↦ funext fun _ ↦ zero_add _)
      (funext fun _ ↦ Nat.zero_add _)
  add_zero _ :=
    ClassifierTable.ext (Nat.add_zero _)
      (funext fun _ ↦ add_zero _)
      (funext fun _ ↦ funext fun _ ↦ add_zero _)
      (funext fun _ ↦ Nat.add_zero _)
  add_comm _ _ :=
    ClassifierTable.ext (Nat.add_comm _ _)
      (funext fun _ ↦ add_comm _ _)
      (funext fun _ ↦ funext fun _ ↦ add_comm _ _)
      (funext fun _ ↦ Nat.add_comm _ _)

@[simp]
theorem ClassifierTable.zero_totalCount [AddCommMonoid M] :
    (0 : ClassifierTable Feat Label M).totalCount = 0 := by
  rfl

@[simp]
theorem ClassifierTable.zero_labelOccMap [AddCommMonoid M] (l : Label) :
    (0 : ClassifierTable Feat Label M).labelOccMap l = 0 := by
  rfl

@[simp]
theorem ClassifierTable.zero_coOccMap [AddCommMonoid M] (l : Label) (f : Feat) :
    (0 : ClassifierTable Feat Label M).coOccMap l f = 0 := by
  rfl

@[simp]
theorem ClassifierTable.zero_featDocCountMap [AddCommMonoid M] (f : Feat) :
    (0 : ClassifierTable Feat Label M).featDocCountMap f = 0 := by
  rfl

@[simp]
theorem ClassifierTable.add_totalCount [AddCommMonoid M]
    (a b : ClassifierTable Feat Label M) :
    (a + b).totalCount = a.totalCount + b.totalCount := by
  rfl

@[simp]
theorem ClassifierTable.add_labelOccMap [AddCommMonoid M]
    (a b : ClassifierTable Feat Label M) (l : Label) :
    (a + b).labelOccMap l = a.labelOccMap l + b.labelOccMap l := by
  rfl

@[simp]
theorem ClassifierTable.add_coOccMap [AddCommMonoid M]
    (a b : ClassifierTable Feat Label M) (l : Label) (f : Feat) :
    (a + b).coOccMap l f = a.coOccMap l f + b.coOccMap l f := by
  rfl

@[simp]
theorem ClassifierTable.add_featDocCountMap [AddCommMonoid M]
    (a b : ClassifierTable Feat Label M) (f : Feat) :
    (a + b).featDocCountMap f = a.featDocCountMap f + b.featDocCountMap f := by
  rfl

/-- Inverse document frequency computed directly from precalculated classification data
(`main.tex:287`, `main.tex:305`). -/
noncomputable def ClassifierTable.idf (T : ClassifierTable Feat Label M) (f : Feat) : ℝ :=
  (T.totalCount : ℝ) / (T.featDocCountMap f : ℝ)

/-- Computing precalculated classification data from a multiset of training examples is an
additive monoid homomorphism, enabling incremental addition of new training examples and
associative-commutative merging of classifiers (`main.tex:305-308`, `main.tex:345-346`). -/
def toClassifierTable [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M] :
    Multiset (Example Feat Label M) →+ ClassifierTable Feat Label M where
  toFun D := ⟨D.card, labelOcc D, coOcc D, featDocCount D⟩
  map_zero' := by
    ext l f <;> simp
  map_add' D₁ D₂ := by
    ext l f <;> simp

@[simp]
theorem toClassifierTable_totalCount [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) :
    (toClassifierTable D).totalCount = D.card := by
  unfold toClassifierTable
  rfl

@[simp]
theorem toClassifierTable_labelOccMap [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (l : Label) :
    (toClassifierTable D).labelOccMap l = labelOcc D l := by
  unfold toClassifierTable
  rfl

@[simp]
theorem toClassifierTable_coOccMap [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (l : Label) (f : Feat) :
    (toClassifierTable D).coOccMap l f = coOcc D l f := by
  unfold toClassifierTable
  rfl

@[simp]
theorem toClassifierTable_featDocCountMap [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (f : Feat) :
    (toClassifierTable D).featDocCountMap f = featDocCount D f := by
  unfold toClassifierTable
  rfl

/-- `idf` computed from `toClassifierTable D` agrees with `idf D`. -/
@[simp]
theorem toClassifierTable_idf [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (D : Multiset (Example Feat Label M)) (f : Feat) :
    (toClassifierTable D).idf f = idf D f := by
  unfold ClassifierTable.idf idf toClassifierTable
  rfl

/-- Incremental update law: inserting a single new training example `e` into `D` updates the
precalculated classification table by adding `toClassifierTable {e}` (`main.tex:306-308`). -/
theorem toClassifierTable_cons [DecidableEq Feat] [DecidableEq Label] [AddCommMonoid M]
    (e : Example Feat Label M) (D : Multiset (Example Feat Label M)) :
    toClassifierTable (e ::ₘ D) = toClassifierTable {e} + toClassifierTable D := by
  rw [← Multiset.singleton_add, map_add]

/-! ### Specialization to Positive-Only Examples (Section 2.2) -/

/-- Positive-example prior approximation `P(l) ≈ D_l` from FEMaLeCoP (`main.tex:246`). -/
def posProbLabel [DecidableEq Label]
    (D : Multiset (Example Feat Label ℕ)) (l : Label) : ℝ :=
  ((labelOcc D l : ℕ) : ℝ)

/-- Positive-example conditional probability approximation `P(f | l)` from FEMaLeCoP
(`main.tex:246-249`). -/
noncomputable def posProbFeatGivenLabel [DecidableEq Feat] [DecidableEq Label]
    (c : ℝ) (D : Multiset (Example Feat Label ℕ)) (l : Label) (f : Feat) : ℝ :=
  if coOcc D l f = 0 then c else ((coOcc D l f : ℕ) : ℝ) / ((labelOcc D l : ℕ) : ℝ)

/-- Positive-example Naive Bayesian relevance classifier (`main.tex:240-252`). -/
noncomputable def posRelevance [DecidableEq Feat] [DecidableEq Label]
    (c : ℝ) (D : Multiset (Example Feat Label ℕ)) (l : Label) (F : Finset Feat) : ℝ :=
  relevance (posProbLabel D) (posProbFeatGivenLabel c D) (idf D) l F

/-- When `M = ℕ` and every example has unit occurrence `1`, `D_l` equals the number of training
examples with label `l`, recovering Section 2.2 as a special case of Section 2.3
(`main.tex:250-251`, `main.tex:285`). -/
theorem labelOcc_nat_one_eq_card [DecidableEq Label]
    {D : Multiset (Example Feat Label ℕ)} (h1 : ∀ e ∈ D, e.occurrence = 1) (l : Label) :
    labelOcc D l = (D.filter fun e ↦ e.label = l).card := by
  unfold labelOcc
  have hmap :
      (D.filter fun e ↦ e.label = l).map Example.occurrence =
        Multiset.replicate (D.filter fun e ↦ e.label = l).card 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases Multiset.mem_map.mp hx with ⟨e, he, rfl⟩
    exact h1 e (Multiset.mem_of_mem_filter he)
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- When `M = ℕ` and every example has unit occurrence `1`, `D_{l,f}` equals the number of
training examples with label `l` containing feature `f` (`main.tex:249-250`, `main.tex:286`). -/
theorem coOcc_nat_one_eq_card [DecidableEq Feat] [DecidableEq Label]
    {D : Multiset (Example Feat Label ℕ)} (h1 : ∀ e ∈ D, e.occurrence = 1)
    (l : Label) (f : Feat) :
    coOcc D l f = (D.filter fun e ↦ e.label = l ∧ f ∈ e.features).card := by
  unfold coOcc
  have hmap :
      (D.filter fun e ↦ e.label = l ∧ f ∈ e.features).map Example.occurrence =
        Multiset.replicate (D.filter fun e ↦ e.label = l ∧ f ∈ e.features).card 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases Multiset.mem_map.mp hx with ⟨e, he, rfl⟩
    exact h1 e (Multiset.mem_of_mem_filter he)
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_one]

/-! ### Positive and Negative Example Classifier (Section 2.3) -/

/-- Confidence factor `|p - n| / (p + n)` measuring how consistently a label appears in a
single role (`main.tex:291`, `main.tex:296-303`). -/
noncomputable def confidence (p n : ℕ) : ℝ :=
  |(p : ℝ) - (n : ℝ)| / ((p : ℝ) + (n : ℝ))

/-- Confidence is always nonnegative (`main.tex:297-303`). -/
theorem confidence_nonneg (p n : ℕ) : 0 ≤ confidence p n := by
  unfold confidence
  positivity

/-- Confidence is always at most `1` (`main.tex:297-303`). -/
theorem confidence_le_one (p n : ℕ) : confidence p n ≤ 1 := by
  unfold confidence
  by_cases h : (p : ℝ) + (n : ℝ) = 0
  · rw [h, div_zero]
    norm_num
  · have hpos : (0 : ℝ) < (p : ℝ) + (n : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) n]

/-- Confidence is symmetric in positive and negative counts: `conf(p, n) = conf(n, p)`. -/
theorem confidence_symm (p n : ℕ) : confidence p n = confidence n p := by
  unfold confidence
  rw [abs_sub_comm, add_comm]

/-- Confidence is invariant under positive integer scaling: `conf(k * p, k * n) = conf(p, n)`. -/
theorem confidence_scale {k : ℕ} (hk : 0 < k) (p n : ℕ) :
    confidence (k * p) (k * n) = confidence p n := by
  unfold confidence
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  push_cast
  have h1 : (k : ℝ) * (p : ℝ) - (k : ℝ) * (n : ℝ) = (k : ℝ) * ((p : ℝ) - (n : ℝ)) := by ring
  have h2 : (k : ℝ) * (p : ℝ) + (k : ℝ) * (n : ℝ) = (k : ℝ) * ((p : ℝ) + (n : ℝ)) := by ring
  rw [h1, h2, abs_mul, abs_of_pos hkpos, mul_div_mul_left _ _ hkne]

/-- For a label with at least one occurrence (`0 < p + n`), confidence equals `0` if and only if
the label occurs equally often positively and negatively (`main.tex:300-301`). -/
theorem confidence_eq_zero_iff {p n : ℕ} (hpn : 0 < p + n) :
    confidence p n = 0 ↔ p = n := by
  unfold confidence
  have hpos : (0 : ℝ) < (p : ℝ) + (n : ℝ) := by exact_mod_cast hpn
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with habs | hzero
    · have hsub : (p : ℝ) - (n : ℝ) = 0 := abs_eq_zero.mp habs
      have heq : (p : ℝ) = (n : ℝ) := sub_eq_zero.mp hsub
      exact Nat.cast_injective heq
    · linarith
  · intro heq
    left
    simp [heq]

/-- For a label with at least one occurrence (`0 < p + n`), confidence equals `1` if and only if
the label occurs exclusively positively (`n = 0`) or exclusively negatively (`p = 0`)
(`main.tex:301-303`). -/
theorem confidence_eq_one_iff {p n : ℕ} (hpn : 0 < p + n) :
    confidence p n = 1 ↔ p = 0 ∨ n = 0 := by
  unfold confidence
  have hpos : (0 : ℝ) < (p : ℝ) + (n : ℝ) := by exact_mod_cast hpn
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor
  · intro habs
    rcases le_total (n : ℝ) (p : ℝ) with hnp | hpn'
    · rw [abs_of_nonneg (sub_nonneg.mpr hnp)] at habs
      have hn0 : (n : ℝ) = 0 := by linarith
      exact Or.inr (Nat.cast_eq_zero.mp hn0)
    · rw [abs_of_nonpos (sub_nonpos.mpr hpn')] at habs
      have hp0 : (p : ℝ) = 0 := by linarith
      exact Or.inl (Nat.cast_eq_zero.mp hp0)
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Label prior `P(l) = (|p - n| / (p + n)) * (c_p * p + c_n * n)` for the positive/negative
classifier (`main.tex:291`). -/
noncomputable def posNegProbLabel (cp cn : ℝ) (dl : PosNegCount) : ℝ :=
  confidence dl.1 dl.2 * (cp * (dl.1 : ℝ) + cn * (dl.2 : ℝ))

/-- Conditional feature likelihood `P(f | l)` for the positive/negative classifier: equals `c`
when `D_{l,f} = (0, 0)`, and `c_p * (p_f / p) + c_n * (n_f / n)` otherwise (`main.tex:292-295`). -/
noncomputable def posNegProbFeatGivenLabel (c cp cn : ℝ) (dl dlf : PosNegCount) : ℝ :=
  if dlf = 0 then c else cp * ((dlf.1 : ℝ) / (dl.1 : ℝ)) + cn * ((dlf.2 : ℝ) / (dl.2 : ℝ))

/-- Full positive/negative Naive Bayesian relevance score `r(l, F)` computed from classification
data `T : ClassifierTable Feat Label PosNegCount` (`main.tex:240`, `main.tex:291-295`). -/
noncomputable def posNegRelevanceFromTable (c cp cn : ℝ)
    (T : ClassifierTable Feat Label PosNegCount) (l : Label) (F : Finset Feat) : ℝ :=
  relevance
    (fun l' ↦ posNegProbLabel cp cn (T.labelOccMap l'))
    (fun l' f ↦ posNegProbFeatGivenLabel c cp cn (T.labelOccMap l') (T.coOccMap l' f))
    T.idf l F

/-- Full positive/negative Naive Bayesian relevance score `r(l, F)` directly on a multiset `D`
(`main.tex:240`, `main.tex:291-295`). -/
noncomputable def posNegRelevance [DecidableEq Feat] [DecidableEq Label]
    (c cp cn : ℝ) (D : Multiset (Example Feat Label PosNegCount))
    (l : Label) (F : Finset Feat) : ℝ :=
  posNegRelevanceFromTable c cp cn (toClassifierTable D) l F

/-- On the empty feature set (as used in the Satallax implementation, `main.tex:649-653`), the
positive/negative relevance score reduces to `log P(l)`. -/
@[simp]
theorem posNegRelevanceFromTable_empty (c cp cn : ℝ)
    (T : ClassifierTable Feat Label PosNegCount) (l : Label) :
    posNegRelevanceFromTable c cp cn T l ∅ =
      Real.log (posNegProbLabel cp cn (T.labelOccMap l)) :=
  relevance_empty _ _ _ _

/-- Positive co-occurrences `p_f` never exceed total positive occurrences `p`
(`main.tex:285-286`). -/
theorem coOcc_fst_le_labelOcc_fst [DecidableEq Feat] [DecidableEq Label]
    (D : Multiset (Example Feat Label PosNegCount)) (l : Label) (f : Feat) :
    (coOcc D l f).1 ≤ (labelOcc D l).1 := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons e D ih =>
    rw [← Multiset.singleton_add, coOcc_add, labelOcc_add, posNeg_add_eq, posNeg_add_eq]
    by_cases hl : e.label = l
    · by_cases hf : f ∈ e.features
      · simp [hl, hf]
        omega
      · simp [hl, hf]
        omega
    · simp [hl]
      omega

/-- Negative co-occurrences `n_f` never exceed total negative occurrences `n`
(`main.tex:285-286`). -/
theorem coOcc_snd_le_labelOcc_snd [DecidableEq Feat] [DecidableEq Label]
    (D : Multiset (Example Feat Label PosNegCount)) (l : Label) (f : Feat) :
    (coOcc D l f).2 ≤ (labelOcc D l).2 := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons e D ih =>
    rw [← Multiset.singleton_add, coOcc_add, labelOcc_add, posNeg_add_eq, posNeg_add_eq]
    by_cases hl : e.label = l
    · by_cases hf : f ∈ e.features
      · simp [hl, hf]
        omega
      · simp [hl, hf]
        omega
    · simp [hl]
      omega

/-- For nonnegative weights `c_p, c_n ≥ 0` and valid co-occurrence counts `p_f ≤ p, n_f ≤ n`
with `D_{l,f} ≠ (0, 0)`, the conditional likelihood satisfies `0 ≤ P(f | l) ≤ c_p + c_n`
(`main.tex:292-295`). -/
theorem posNegProbFeatGivenLabel_le_add {c cp cn : ℝ} (hcp : 0 ≤ cp) (hcn : 0 ≤ cn)
    {dl dlf : PosNegCount} (hpf : dlf.1 ≤ dl.1) (hnf : dlf.2 ≤ dl.2) (hne : dlf ≠ 0) :
    posNegProbFeatGivenLabel c cp cn dl dlf ≤ cp + cn := by
  unfold posNegProbFeatGivenLabel
  simp only [hne, ↓reduceIte]
  have h1 : (dlf.1 : ℝ) / (dl.1 : ℝ) ≤ 1 := by
    by_cases hp : dl.1 = 0
    · simp [hp]
    · have hppos : (0 : ℝ) < (dl.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      exact (div_le_one hppos).mpr (Nat.cast_le.mpr hpf)
  have h2 : (dlf.2 : ℝ) / (dl.2 : ℝ) ≤ 1 := by
    by_cases hn : dl.2 = 0
    · simp [hn]
    · have hnpos : (0 : ℝ) < (dl.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (div_le_one hnpos).mpr (Nat.cast_le.mpr hnf)
  have hm1 : cp * ((dlf.1 : ℝ) / (dl.1 : ℝ)) ≤ cp := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1 hcp
  have hm2 : cn * ((dlf.2 : ℝ) / (dl.2 : ℝ)) ≤ cn := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left h2 hcn
  linarith

/-- For any dataset `D`, nonnegative `c_p, c_n`, and feature with `D_{l,f} ≠ (0, 0)`,
`P(f | l) ≤ c_p + c_n`. -/
theorem posNegProbFeatGivenLabel_dataset_le_add [DecidableEq Feat] [DecidableEq Label]
    {c cp cn : ℝ} (hcp : 0 ≤ cp) (hcn : 0 ≤ cn)
    (D : Multiset (Example Feat Label PosNegCount)) (l : Label) (f : Feat)
    (hne : coOcc D l f ≠ 0) :
    posNegProbFeatGivenLabel c cp cn (labelOcc D l) (coOcc D l f) ≤ cp + cn :=
  posNegProbFeatGivenLabel_le_add hcp hcn
    (coOcc_fst_le_labelOcc_fst D l f) (coOcc_snd_le_labelOcc_snd D l f) hne

/-- For positive weights `c_p, c_n > 0`, `P(l) > 0` holds if and only if `p ≠ n`
(so confidence is nonzero and `log P(l)` is taken at a strictly positive argument)
(`main.tex:291`, `main.tex:297-303`). -/
theorem posNegProbLabel_pos_iff {cp cn : ℝ} (hcp : 0 < cp) (hcn : 0 < cn) (dl : PosNegCount) :
    0 < posNegProbLabel cp cn dl ↔ dl.1 ≠ dl.2 := by
  unfold posNegProbLabel
  constructor
  · intro hpos heq
    have hconf : confidence dl.1 dl.2 = 0 := by
      unfold confidence
      simp [heq]
    rw [hconf, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hsum : 0 < dl.1 + dl.2 := by omega
    have hconf_pos : 0 < confidence dl.1 dl.2 := by
      refine lt_of_le_of_ne (confidence_nonneg dl.1 dl.2) ?_
      intro h0
      exact hne ((confidence_eq_zero_iff hsum).mp h0.symm)
    have hlin_pos : 0 < cp * (dl.1 : ℝ) + cn * (dl.2 : ℝ) := by
      have hp0 : 0 ≤ (dl.1 : ℝ) := Nat.cast_nonneg _
      have hn0 : 0 ≤ (dl.2 : ℝ) := Nat.cast_nonneg _
      rcases Nat.eq_zero_or_pos dl.1 with hp | hp
      · have hn : 0 < dl.2 := by omega
        have hn' : (0 : ℝ) < (dl.2 : ℝ) := Nat.cast_pos.mpr hn
        nlinarith
      · have hp' : (0 : ℝ) < (dl.1 : ℝ) := Nat.cast_pos.mpr hp
        nlinarith
    exact mul_pos hconf_pos hlin_pos

end ClassificationDataDefs

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Section 2: a concrete multi-example dataset over `PosNegCount`
(including the paper's `(F, l, (1, 2))` example from `main.tex:275`) exhibiting strictly positive
document counts, `idf > 1`, `0 < confidence < 1`, and strictly positive `posNegProbLabel`. -/
theorem naiveBayes_nonvacuity :
    ∃ (D : Multiset (Example (Fin 2) (Fin 2) PosNegCount)),
      labelOcc D 0 = (1, 2) ∧
      coOcc D 0 0 = (1, 2) ∧
      1 < idf D 0 ∧
      0 < confidence (labelOcc D 0).1 (labelOcc D 0).2 ∧
      confidence (labelOcc D 0).1 (labelOcc D 0).2 < 1 ∧
      0 < posNegProbLabel 2 1 (labelOcc D 0) := by
  let e₁ : Example (Fin 2) (Fin 2) PosNegCount := ⟨{0}, 0, (1, 2)⟩
  let e₂ : Example (Fin 2) (Fin 2) PosNegCount := ⟨{1}, 1, (3, 0)⟩
  let D : Multiset (Example (Fin 2) (Fin 2) PosNegCount) := {e₁, e₂}
  have hocc : labelOcc D 0 = (1, 2) := by
    have hD : D = ({e₁} : Multiset _) + {e₂} := by rfl
    rw [hD, labelOcc_add, labelOcc_singleton, labelOcc_singleton]
    simp [e₁, e₂]
  have hco : coOcc D 0 0 = (1, 2) := by
    have hD : D = ({e₁} : Multiset _) + {e₂} := by rfl
    rw [hD, coOcc_add, coOcc_singleton, coOcc_singleton]
    simp [e₁, e₂]
  have hidf : 1 < idf D 0 := by
    have hD : D = ({e₁} : Multiset _) + {e₂} := by rfl
    have hcard : D.card = 2 := by simp [hD]
    have hcnt : featDocCount D 0 = 1 := by
      rw [hD, featDocCount_add, featDocCount_singleton, featDocCount_singleton]
      simp [e₁, e₂]
    unfold idf
    rw [hcard, hcnt]
    norm_num
  refine ⟨D, hocc, hco, hidf, ?_, ?_, ?_⟩
  · rw [hocc]
    unfold confidence
    norm_num
  · rw [hocc]
    unfold confidence
    norm_num
  · rw [hocc, posNegProbLabel_pos_iff (by norm_num) (by norm_num)]
    decide

end Papers.arxiv_1605_09293

end
