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
public import Mathlib.Data.Sym.Card

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Method of Types and Sanov's Large Deviation Theorem

Formalization of the Appendix ("The Method of Types" and "Large Deviation Theory") of Khizar
Qureshi, *Applications of Information Theory: Statistics and Statistical Mechanics*
(`arXiv:1603.02589v1`), built directly on `TauCeti.Probability.empiricalTypes`,
`TauCeti.Probability.typeClass`, `TauCeti.Probability.finiteShannonEntropy`,
`TauCeti.Probability.sanovRate`, and `TauCeti.Probability.hasLDP_empiricalMeasure`.

## Main declarations

* `Papers.arxiv_1603_02589.ncard_empiricalTypes_eq_choose`: exact stars-and-bars count
  $|\mathcal{P}_{n+1}(\alpha)| = \binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}$ for a nonempty
  finite alphabet $\alpha$ (Lemma 3, Eq. (29)).
* `Papers.arxiv_1603_02589.typeClass_ncard_bounds`: two-sided combinatorial cardinality bounds
  $\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}^{-1} \exp((n + 1) H(P)) \le |T_{n+1}(P)| \le
  \exp((n + 1) H(P))$ for any $(n + 1)$-type $P$ (Lemma 4, Eq. (31)).
* `Papers.arxiv_1603_02589.pi_singleton_ratio_eq_exp_neg_sanovRate` and
  `Papers.arxiv_1603_02589.pi_typeClass_choose_bounds`: exact likelihood ratio
  $P^{n+1}(\{x\}) / Q^{n+1}(\{x\}) = \exp(-(n + 1) D(Q \Vert P))$ on $T_{n+1}(Q)$ and sharp
  type-class probability bounds under $P^{n+1}$ (Lemma 5, Eq. (36)).
* `Papers.arxiv_1603_02589.prob_sanovRate_ge_le`: finite-sample empirical divergence tail bound
  $P^{\otimes(n+1)}(D(\hat{P}_{n+1} \Vert P) \ge \delta) \le
  \binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1} \exp(-(n + 1)\delta)$ (Corollary 6, Eq. (38)).
* `Papers.arxiv_1603_02589.sanov_theorem_of_closure_interior`: Sanov's large deviation limit
  $-\frac{1}{n + 1} \log P^{\otimes(n+1)}(\hat{P}_{n+1} \in S) \to \inf_{Q \in S} D(Q \Vert P)$
  for any subset $S$ satisfying $\overline{S} = \overline{\mathrm{int}(S)}$ and any
  strictly positive distribution $P$ on $\alpha$ (Theorem 7, Eq. (40)).

## Source correspondence

- Appendix, "The Method of Types" & "Large Deviation Theory"
  (`Information_Theory_20151115-copy.tex`, lines 272–388):
  - Empirical distribution & type class (Eq. (28), lines 280–284): bridged to
    `TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.Probability.empiricalTypes`,
    `TauCeti.Probability.typeClass`.
  - Lemma 3 (Eq. (29), lines 285–297): `ncard_empiricalTypes_eq_choose`.
  - Lemma 4 (Eq. (31), lines 298–331): `typeClass_ncard_bounds`.
  - Lemma 5 (Eq. (36), lines 333–352): `pi_singleton_ratio_eq_exp_neg_sanovRate`,
    `pi_typeClass_choose_bounds`.
  - Corollary 6 (Eq. (38), lines 353–369): `prob_sanovRate_ge_le`.
  - Theorem 7 (Sanov's Theorem, Eq. (40), lines 371–387): `sanov_theorem_of_closure_interior`.

## Formalization notes

- Natural logarithm `Real.log` and `Real.exp` are used throughout (matching Mathlib's
  `InformationTheory.klDiv` and `TauCeti.Probability.sanovRate`), whereas the source TeX mixes
  base-$2$ exponentials $2^{nH}$, $2^{-nD}$ with $\log$.
- Lemma 3 (Eq. (29)) requires `Nonempty α` so that $|\alpha| - 1$ does not underflow in `ℕ`.
- In Lemma 5 (Eq. (36), line 338), the source writes $P(\mathcal{T}_p^n)$ as a typographical slip
  for $P^n(\mathcal{T}_Q^n)$.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_02589

/-! ### 1. Exact Stars-and-Bars Counting of Empirical Types (Lemma 3, Eq. 29) -/

section CountingTypes

private def tupleToSym {α : Type*} (n : ℕ) (x : Fin (n + 1) → α) : Sym α (n + 1) :=
  ⟨Multiset.ofList (List.ofFn x), by simp⟩

private lemma count_tupleToSym {α : Type*} [DecidableEq α] (n : ℕ) (x : Fin (n + 1) → α)
    (a : α) :
    Multiset.count a (tupleToSym n x : Multiset α) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card := by
  have h1 : Multiset.count a (tupleToSym n x : Multiset α) = List.count a (List.ofFn x) :=
    Multiset.coe_count a (List.ofFn x)
  rw [h1, List.count_ofFn]

private lemma empiricalMeasureOfFintype_eq_iff_tupleToSym_eq {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (n : ℕ) (x y : Fin (n + 1) → α) :
    TauCeti.Probability.empiricalMeasureOfFintype x =
      TauCeti.Probability.empiricalMeasureOfFintype y ↔
        tupleToSym n x = tupleToSym n y := by
  classical
  constructor
  · intro h
    ext a
    rw [count_tupleToSym, count_tupleToSym]
    have ha : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) {a} =
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure α) {a} := by rw [h]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a)] at ha
    have hcard_x : ∑ i : Fin (n + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) (x i) =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card : ℝ≥0∞) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxa : x i = a <;> simp [hxa]
    have hcard_y : ∑ i : Fin (n + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) (y i) =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ y i = a).card : ℝ≥0∞) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hya : y i = a <;> simp [hya]
    rw [hcard_x, hcard_y] at ha
    exact_mod_cast (ENNReal.mul_right_inj (by simp) (by simp)).mp ha
  · intro h
    refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun a ↦ ?_)
    have hc : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card =
        (Finset.univ.filter fun i : Fin (n + 1) ↦ y i = a).card := by
      rw [← count_tupleToSym n x a, ← count_tupleToSym n y a, h]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a)]
    congr 1
    have hcard_x : ∑ i : Fin (n + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) (x i) =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card : ℝ≥0∞) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxa : x i = a <;> simp [hxa]
    have hcard_y : ∑ i : Fin (n + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) (y i) =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ y i = a).card : ℝ≥0∞) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hya : y i = a <;> simp [hya]
    rw [hcard_x, hcard_y, hc]

private lemma surjective_tupleToSym {α : Type*} (n : ℕ) :
    Function.Surjective (tupleToSym (α := α) n) := by
  rintro ⟨m, hm⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  have hl : l.length = n + 1 := by simpa using hm
  let f : Fin (n + 1) → α := fun i ↦ l[i.1]'(by omega)
  refine ⟨f, Subtype.ext ?_⟩
  have hof : List.ofFn f = l := List.ext_getElem (by simp [f, hl]) fun i hi1 hi2 ↦ by
    rw [List.getElem_ofFn]
  change (↑(List.ofFn f) : Multiset α) = ↑l
  rw [hof]

private noncomputable def empiricalTypesEquivSym {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) :
    TauCeti.Probability.empiricalTypes α n ≃ Sym α (n + 1) := by
  classical
  refine Equiv.ofBijective
    (fun ν ↦ tupleToSym n (Classical.choose ν.2)) ⟨?_, ?_⟩
  · intro ν₁ ν₂ h
    apply Subtype.ext
    rw [← Classical.choose_spec ν₁.2, ← Classical.choose_spec ν₂.2]
    exact (empiricalMeasureOfFintype_eq_iff_tupleToSym_eq n _ _).mpr h
  · intro s
    obtain ⟨x, rfl⟩ := surjective_tupleToSym n s
    refine ⟨⟨TauCeti.Probability.empiricalMeasureOfFintype x, ⟨x, rfl⟩⟩, ?_⟩
    exact (empiricalMeasureOfFintype_eq_iff_tupleToSym_eq n _ _).mp
      (Classical.choose_spec (⟨x, rfl⟩ :
        TauCeti.Probability.empiricalMeasureOfFintype x ∈
          TauCeti.Probability.empiricalTypes α n))

/-- **Lemma 3 (Number of empirical types, Eq. 29)**: on a nonempty finite alphabet $\alpha$, the
set $\mathcal{P}_{n+1}(\alpha)$ of $(n + 1)$-types has exact stars-and-bars cardinality
$\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}$. -/
theorem ncard_empiricalTypes_eq_choose {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (n : ℕ) :
    (TauCeti.Probability.empiricalTypes α n).ncard =
      ((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) := by
  classical
  have hfin := TauCeti.Probability.finite_empiricalTypes (α := α) n
  let _ : Fintype (TauCeti.Probability.empiricalTypes α n) := hfin.fintype
  have hcard1 : (TauCeti.Probability.empiricalTypes α n).ncard =
      Fintype.card (TauCeti.Probability.empiricalTypes α n) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun ν ↦ hfin.mem_toFinset)
  rw [hcard1, Fintype.card_congr (empiricalTypesEquivSym n), Sym.card_sym_eq_choose]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hsub : Fintype.card α + (n + 1) - 1 - (n + 1) = Fintype.card α - 1 := by omega
  rw [← Nat.choose_symm (by omega : n + 1 ≤ Fintype.card α + (n + 1) - 1), hsub,
    add_comm (Fintype.card α) (n + 1)]

end CountingTypes

/-! ### 2. Type-Class Cardinality and Likelihood Bounds (Lemmas 4 & 5, Eqs. 31 & 36) -/

section TypeClassBounds

private lemma choose_empiricalTypes_pos {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) :
    0 < ((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  exact Nat.choose_pos (by omega)

/-- **Lemma 4 (Size of a type class, Eq. 31)**: for every $(n + 1)$-type
$P \in \mathcal{P}_{n+1}(\alpha)$, the cardinality $|T_{n+1}(P)|$ satisfies
$\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}^{-1} \exp((n + 1) H(P)) \le |T_{n+1}(P)| \le
\exp((n + 1) H(P))$. -/
theorem typeClass_ncard_bounds {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) {P : ProbabilityMeasure α}
    (hP : P ∈ TauCeti.Probability.empiricalTypes α n) :
    (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ)⁻¹ *
        Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) ≤
      ((TauCeti.Probability.typeClass n P).ncard : ℝ) ∧
    ((TauCeti.Probability.typeClass n P).ncard : ℝ) ≤
      Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) := by
  classical
  have hfin_tc : (TauCeti.Probability.typeClass n P).Finite := Set.toFinite _
  have hfin_et := TauCeti.Probability.finite_empiricalTypes (α := α) n
  let mP := Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)
  have hsingleton : ∀ x ∈ TauCeti.Probability.typeClass n P,
      mP {x} = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) *
        TauCeti.Probability.finiteShannonEntropy P))) := by
    intro x hx
    have hx_eq : TauCeti.Probability.empiricalMeasureOfFintype x = P := hx
    have hlog := TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate P
      (x := x) (hx_eq ▸ Measure.AbsolutelyContinuous.rfl)
    rw [hx_eq, TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, add_zero] at hlog
    have hmul : -((n + 1 : ℝ) : EReal) * (TauCeti.Probability.finiteShannonEntropy P : EReal) =
        ((-(n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_mul]
    rw [hlog.2, hmul, EReal.exp_coe]
    congr 2; ring
  have htc_coe : TauCeti.Probability.typeClass n P = hfin_tc.toFinset := hfin_tc.coe_toFinset.symm
  have hmass_tc : mP (TauCeti.Probability.typeClass n P) =
      (hfin_tc.toFinset.card : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) *
          TauCeti.Probability.finiteShannonEntropy P))) := by
    conv_lhs => rw [htc_coe]
    rw [← sum_measure_singleton,
      Finset.sum_congr rfl fun x hx ↦ hsingleton x (hfin_tc.mem_toFinset.mp hx),
      Finset.sum_const, nsmul_eq_mul]
  have hncard_tc : (TauCeti.Probability.typeClass n P).ncard = hfin_tc.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hfin_tc
  rw [hncard_tc]
  have hub_enn : (hfin_tc.toFinset.card : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) *
        TauCeti.Probability.finiteShannonEntropy P))) ≤ 1 := by
    rw [← hmass_tc]; dsimp only [mP]; exact prob_le_one
  have hexp_pos : 0 < Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) :=
    Real.exp_pos _
  have hub : (hfin_tc.toFinset.card : ℝ) ≤
      Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) := by
    have hub_real : (hfin_tc.toFinset.card : ℝ) *
        Real.exp (-((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P)) ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hub_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_one] at h1
    rw [Real.exp_neg, mul_inv_le_iff₀ hexp_pos, one_mul] at hub_real
    exact hub_real
  have huniv : (Set.univ : Set (Fin (n + 1) → α)) =
      ⋃ Q ∈ hfin_et.toFinset, TauCeti.Probability.typeClass n Q := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨TauCeti.Probability.empiricalMeasureOfFintype x,
      hfin_et.mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩
  have hsum_le : (1 : ℝ≥0∞) ≤
      (hfin_et.toFinset.card : ℝ≥0∞) * mP (TauCeti.Probability.typeClass n P) := by
    rw [← measure_univ (μ := mP), huniv,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ TauCeti.Probability.disjoint_typeClass hne)
        (fun _ _ ↦ .of_discrete)]
    dsimp only [mP]
    exact (Finset.sum_le_sum fun Q _ ↦
      TauCeti.Probability.pi_typeClass_le_pi_typeClass_self hP Q).trans_eq (by simp)
  have hcard_et : hfin_et.toFinset.card =
      ((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_et, ncard_empiricalTypes_eq_choose n]
  have hchoose_pos : (0 : ℝ) <
      (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) :=
    Nat.cast_pos.mpr (choose_empiricalTypes_pos n)
  have hlow_real : (1 : ℝ) ≤
      (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) *
        ((hfin_tc.toFinset.card : ℝ) *
          Real.exp (-((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P))) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) hsum_le
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, hcard_et, hmass_tc,
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    exact h1
  have hlow : (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ)⁻¹ *
      Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) ≤
      (hfin_tc.toFinset.card : ℝ) := by
    rw [inv_mul_le_iff₀ hchoose_pos]
    have hmul := mul_le_mul_of_nonneg_right hlow_real hexp_pos.le
    calc Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P)
        = 1 * Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P) :=
            (one_mul _).symm
      _ ≤ _ := hmul
      _ = (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) *
            (hfin_tc.toFinset.card : ℝ) *
            (Real.exp (-((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P)) *
              Real.exp ((n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy P)) := by ring
      _ = (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) *
            (hfin_tc.toFinset.card : ℝ) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact ⟨hlow, hub⟩

/-- **Lemma 5 (Part 1, Likelihood ratio on a type class, Eq. 36)**: for any distribution $P$ on
$\alpha$, any $(n + 1)$-type $Q$ with $Q \ll P$, and any sequence $x \in T_{n+1}(Q)$,
$\frac{P^{n+1}(\{x\})}{Q^{n+1}(\{x\})} = \exp(-(n + 1) D(Q \Vert P))$. -/
theorem pi_singleton_ratio_eq_exp_neg_sanovRate {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : ProbabilityMeasure α) {n : ℕ}
    {x : Fin (n + 1) → α} (hx : x ∈ TauCeti.Probability.typeClass n Q)
    (hac : (Q : Measure α) ≪ (P : Measure α)) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α)) {x}).toReal /
      (Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure α)) {x}).toReal =
      Real.exp (-((n + 1 : ℝ)) * (TauCeti.Probability.sanovRate P Q).toReal) := by
  cases nonempty_fintype α
  have hx_eq : TauCeti.Probability.empiricalMeasureOfFintype x = Q := hx
  have hP := TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate P
    (x := x) (hx_eq ▸ hac)
  have hQ := TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate Q
    (x := x) (hx_eq ▸ Measure.AbsolutelyContinuous.rfl)
  rw [hx_eq] at hP hQ
  have hP_real : (Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α)) {x}).toReal =
      Real.exp (-((n + 1 : ℝ)) * (TauCeti.Probability.finiteShannonEntropy Q +
        (TauCeti.Probability.sanovRate P Q).toReal)) := by
    have h2 := hP.2
    rw [← EReal.coe_ennreal_toReal hP.1.ne,
      show -((n + 1 : ℝ) : EReal) * ((TauCeti.Probability.finiteShannonEntropy Q : EReal) +
        ((TauCeti.Probability.sanovRate P Q).toReal : EReal)) =
        ((-(n + 1 : ℝ) * (TauCeti.Probability.finiteShannonEntropy Q +
          (TauCeti.Probability.sanovRate P Q).toReal) : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul],
      EReal.exp_coe] at h2
    rw [h2, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hQ_real : (Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure α)) {x}).toReal =
      Real.exp (-((n + 1 : ℝ)) * TauCeti.Probability.finiteShannonEntropy Q) := by
    have h2 := hQ.2
    rw [TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, add_zero,
      show -((n + 1 : ℝ) : EReal) * (TauCeti.Probability.finiteShannonEntropy Q : EReal) =
        ((-(n + 1 : ℝ) * TauCeti.Probability.finiteShannonEntropy Q : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_mul],
      EReal.exp_coe] at h2
    rw [h2, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [hP_real, hQ_real, ← Real.exp_sub]
  congr 1; ring

/-- **Lemma 5 (Part 2, Sharp type-class probability bounds, Eq. 36)**: for any distribution $P$ on
$\alpha$ and any $(n + 1)$-type $Q \in \mathcal{P}_{n+1}(\alpha)$,
$\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}^{-1} \exp(-(n + 1) D(Q \Vert P)) \le
P^{n+1}(T_{n+1}(Q)) \le \exp(-(n + 1) D(Q \Vert P))$. -/
theorem pi_typeClass_choose_bounds {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ProbabilityMeasure α) {n : ℕ}
    {Q : ProbabilityMeasure α} (hQ : Q ∈ TauCeti.Probability.empiricalTypes α n) :
    (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ≥0∞)⁻¹ *
        EReal.exp (-((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate P Q : EReal)) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α)) (TauCeti.Probability.typeClass n Q) ∧
    Measure.pi (fun _ : Fin (n + 1) ↦ (P : Measure α)) (TauCeti.Probability.typeClass n Q) ≤
      EReal.exp (-((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate P Q : EReal)) := by
  refine ⟨?_, TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate P Q n⟩
  by_cases hac : (Q : Measure α) ≪ (P : Measure α)
  swap
  · rw [TauCeti.Probability.sanovRate_of_not_ac hac, EReal.coe_ennreal_top,
      EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
      EReal.exp_bot, mul_zero]
    exact bot_le
  classical
  have hfin_tc : (TauCeti.Probability.typeClass n Q).Finite := Set.toFinite _
  let mP := Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)
  have hlt := (TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate P
    (x := Classical.choose hQ) ((Classical.choose_spec hQ).symm ▸ hac)).1
  rw [Classical.choose_spec hQ] at hlt
  set D := (TauCeti.Probability.sanovRate P Q).toReal
  set H := TauCeti.Probability.finiteShannonEntropy Q
  have htc_coe : TauCeti.Probability.typeClass n Q = hfin_tc.toFinset := hfin_tc.coe_toFinset.symm
  have hmass_tc : mP (TauCeti.Probability.typeClass n Q) =
      (hfin_tc.toFinset.card : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * (H + D))) := by
    conv_lhs => rw [htc_coe]
    rw [← sum_measure_singleton]
    have hterm : ∀ x ∈ hfin_tc.toFinset,
        mP {x} = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * (H + D))) := fun x hx ↦ by
      have hx_eq : TauCeti.Probability.empiricalMeasureOfFintype x = Q := hfin_tc.mem_toFinset.mp hx
      have h1 := (TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate P
        (x := x) (hx_eq ▸ hac)).2
      rw [hx_eq, ← EReal.coe_ennreal_toReal hlt.ne,
        show -((n + 1 : ℝ) : EReal) * ((H : EReal) + (D : EReal)) =
          ((-(n + 1 : ℝ) * (H + D) : ℝ) : EReal) by
          rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul],
        EReal.exp_coe] at h1
      exact h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have htc_low := (typeClass_ncard_bounds n hQ).1
  rw [Set.ncard_eq_toFinset_card _ hfin_tc] at htc_low
  have hchoose_pos : (0 : ℝ) <
      (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ) :=
    Nat.cast_pos.mpr (choose_empiricalTypes_pos n)
  rw [← EReal.coe_ennreal_toReal hlt.ne,
    show -((n + 1 : ℝ) : EReal) * (D : EReal) = ((-(n + 1 : ℝ) * D : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_mul],
    EReal.exp_coe]
  dsimp only [mP] at hmass_tc
  rw [hmass_tc]
  have hreal_ineq : (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ)⁻¹ *
      Real.exp (-((n + 1 : ℝ)) * D) ≤
      (hfin_tc.toFinset.card : ℝ) * Real.exp (-((n + 1 : ℝ)) * (H + D)) := by
    calc (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ)⁻¹ *
          Real.exp (-((n + 1 : ℝ)) * D)
        = ((((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ)⁻¹ *
            Real.exp ((n + 1 : ℝ) * H)) * Real.exp (-((n + 1 : ℝ)) * (H + D)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (hfin_tc.toFinset.card : ℝ) *
            Real.exp (-((n + 1 : ℝ)) * (H + D)) :=
          mul_le_mul_of_nonneg_right htc_low (Real.exp_nonneg _)
  have henn := ENNReal.ofReal_le_ofReal hreal_ineq
  rwa [ENNReal.ofReal_mul (inv_nonneg.mpr hchoose_pos.le),
    ENNReal.ofReal_inv_of_pos hchoose_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at henn

end TypeClassBounds

/-! ### 3. Empirical Divergence Tail Bound and Sanov's Theorem (Corollary 6 & Theorem 7) -/

section SanovConsequences

/-- **Corollary 6 (Finite-sample Sanov divergence tail bound, Eq. 38)**: for an i.i.d. sample of
size $n + 1$ drawn from $P$ on $\alpha$ and every $\delta \ge 0$,
$P(D(\hat{P}_{n+1} \Vert P) \ge \delta) \le
\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1} \exp(-(n + 1)\delta)$. -/
theorem prob_sanovRate_ge_le {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P_Ω : Measure Ω}
    {X : ℕ → Ω → α} {P : ProbabilityMeasure α} (hind : iIndepFun X P_Ω)
    (hX : ∀ k, HasLaw (X k) (P : Measure α) P_Ω) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P_Ω.map (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n))
        {Q : ProbabilityMeasure α | ENNReal.ofReal δ ≤ TauCeti.Probability.sanovRate P Q} ≤
      (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) := by
  classical
  have hmeas_sing :
      ∀ Q : ProbabilityMeasure α, MeasurableSet ({Q} : Set (ProbabilityMeasure α)) := by
    intro Q
    have heq_set : ({Q} : Set (ProbabilityMeasure α)) =
        ⋂ a : α, (fun μ : ProbabilityMeasure α ↦ (μ : Measure α) {a}) ⁻¹'
          {(Q : Measure α) {a}} := by
      ext μ
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h a ↦ by rw [h], fun h ↦ ProbabilityMeasure.toMeasure_injective
        (Measure.ext_of_singleton h)⟩
    rw [heq_set]
    exact MeasurableSet.iInter fun a ↦
      ((Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe)
        (measurableSet_singleton _)
  have hmeas_fin : ∀ {S : Set (ProbabilityMeasure α)}, S.Finite → MeasurableSet S := by
    intro S hS
    have heqS : S = ⋃ Q ∈ hS.toFinset, ({Q} : Set (ProbabilityMeasure α)) := by ext Q; simp
    rw [heqS]
    exact Finset.measurableSet_biUnion _ fun Q _ ↦ hmeas_sing Q
  let Γ : Set (ProbabilityMeasure α) := {Q | ENNReal.ofReal δ ≤ TauCeti.Probability.sanovRate P Q}
  let R := TauCeti.Probability.empiricalTypes α n
  have hR_fin : R.Finite := TauCeti.Probability.finite_empiricalTypes n
  have hsub_fin : (Γ ∩ R).Finite := hR_fin.subset inter_subset_right
  have h_eq_pi : P_Ω.map (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)).map
        TauCeti.Probability.empiricalMeasureOfFintype := by
    have h_fn : (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) =
        TauCeti.Probability.empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := by
      ext1 ω
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [TauCeti.Probability.empiricalMeasure_toMeasure, Function.comp_apply,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
    have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
    rw [h_fn, ← AEMeasurable.map_map_of_aemeasurable
      TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable,
      hpi.map_eq]
  rw [h_eq_pi]
  let mP := Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)
  let fn : (Fin (n + 1) → α) → ProbabilityMeasure α :=
    TauCeti.Probability.empiricalMeasureOfFintype
  have hcompl0 : mP.map fn Rᶜ = 0 := by
    rw [Measure.map_apply TauCeti.Probability.measurable_empiricalMeasureOfFintype
      (hmeas_fin hR_fin).compl, show fn ⁻¹' Rᶜ = ∅ by ext x; simp [fn, R], measure_empty]
  have hmap_le : mP.map fn Γ ≤ ∑ Q ∈ hsub_fin.toFinset, mP (TauCeti.Probability.typeClass n Q) :=
    ((measure_mono fun ν hν ↦ if hR : ν ∈ R then Or.inl ⟨hν, hR⟩ else Or.inr hR).trans
      (measure_union_le (Γ ∩ R) Rᶜ)).trans_eq <| by
        rw [hcompl0, add_zero,
          Measure.map_apply TauCeti.Probability.measurable_empiricalMeasureOfFintype
            (hmeas_fin hsub_fin),
          show fn ⁻¹' (Γ ∩ R) = ⋃ Q ∈ hsub_fin.toFinset, TauCeti.Probability.typeClass n Q by
            ext; simp [fn, TauCeti.Probability.typeClass_def],
          measure_biUnion_finset (fun _ _ _ _ hne ↦ TauCeti.Probability.disjoint_typeClass hne)
            (fun _ _ ↦ .of_discrete)]
  have hterm_le : ∀ Q ∈ hsub_fin.toFinset,
      mP (TauCeti.Probability.typeClass n Q) ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) := by
    intro Q hQ
    have hQΓ : ENNReal.ofReal δ ≤ TauCeti.Probability.sanovRate P Q :=
      (hsub_fin.mem_toFinset.mp hQ).1
    have h1 := TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate P Q n
    have hexp_le :
        EReal.exp (-((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate P Q : EReal)) ≤
          ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) := by
      have hmul_le : -((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate P Q : EReal) ≤
          ((-(n + 1 : ℝ) * δ : ℝ) : EReal) := by
        rw [show ((-(n + 1 : ℝ) * δ : ℝ) : EReal) =
            -((n + 1 : ℝ) : EReal) * ((ENNReal.ofReal δ : ℝ≥0∞) : EReal) by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hδ, ← EReal.coe_neg, ← EReal.coe_mul]]
        rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ) : EReal))]
        exact EReal.mul_le_mul_of_nonpos_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hQΓ)
          (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
      exact (EReal.exp_monotone hmul_le).trans_eq (EReal.exp_coe _)
    exact h1.trans hexp_le
  have hcard_le : (hsub_fin.toFinset.card : ℝ≥0∞) ≤
      (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ≥0∞) := by
    have h1 : hsub_fin.toFinset.card ≤ hR_fin.toFinset.card :=
      Finset.card_le_card fun Q hQ ↦ hR_fin.mem_toFinset.mpr (hsub_fin.mem_toFinset.mp hQ).2
    rw [← Set.ncard_eq_toFinset_card _ hR_fin, ncard_empiricalTypes_eq_choose n] at h1
    exact_mod_cast h1
  calc mP.map fn Γ
      ≤ ∑ Q ∈ hsub_fin.toFinset, mP (TauCeti.Probability.typeClass n Q) := hmap_le
    _ ≤ ∑ _Q ∈ hsub_fin.toFinset, ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) :=
        Finset.sum_le_sum hterm_le
    _ = (hsub_fin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n + 1) + Fintype.card α - 1).choose (Fintype.card α - 1) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * δ)) :=
        mul_le_mul_of_nonneg_right hcard_le bot_le

private lemma sanovRate_eq_ofReal_sum_of_pos {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : ProbabilityMeasure α)
    (hP : ∀ a : α, (P : Measure α) {a} ≠ 0) :
    TauCeti.Probability.sanovRate P Q = ENNReal.ofReal (∑ a : α,
      (Q : Measure α).real {a} *
        Real.log ((Q : Measure α).real {a} / (P : Measure α).real {a})) := by
  rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP]
  simp [probReal_univ]

private lemma continuous_sanovRate_of_pos {α : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    (P : ProbabilityMeasure α) (hP : ∀ a : α, (P : Measure α) {a} ≠ 0) :
    Continuous (TauCeti.Probability.sanovRate P) := by
  cases nonempty_fintype α
  have heq : TauCeti.Probability.sanovRate P = fun Q : ProbabilityMeasure α ↦
      ENNReal.ofReal (∑ a : α, ((Q : Measure α).real {a} * Real.log ((Q : Measure α).real {a}) -
        (Q : Measure α).real {a} * Real.log ((P : Measure α).real {a}))) := by
    ext Q
    rw [sanovRate_eq_ofReal_sum_of_pos P Q hP]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hQa : (Q : Measure α) {a} = 0
    · simp [measureReal_def, hQa]
    · have hQpos : (Q : Measure α).real {a} ≠ 0 := by
        rw [measureReal_def]; exact (ENNReal.toReal_pos hQa (measure_ne_top _ _)).ne'
      have hPpos : (P : Measure α).real {a} ≠ 0 := by
        rw [measureReal_def]; exact (ENNReal.toReal_pos (hP a) (measure_ne_top _ _)).ne'
      rw [Real.log_div hQpos hPpos]; ring
  rw [heq]
  refine ENNReal.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun a _ ↦ ?_)
  have hatom : Continuous (fun Q : ProbabilityMeasure α ↦ (Q : Measure α).real {a}) := by
    have h1 : (fun Q : ProbabilityMeasure α ↦ (Q : Measure α).real {a}) =
        fun Q : ProbabilityMeasure α ↦
          ∫ x, ({a} : Set α).indicator (1 : α → ℝ) x ∂(Q : Measure α) := by
      ext Q
      change (Q : Measure α).real {a} =
        ∫ x, ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) x ∂(Q : Measure α)
      rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton a), smul_eq_mul, mul_one]
    rw [h1]
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      ⟨⟨fun x ↦ ({a} : Set α).indicator (1 : α → ℝ) x, continuous_of_discreteTopology⟩,
        1, fun x y ↦ by by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]⟩
  exact (Real.continuous_mul_log.comp hatom).sub (hatom.mul continuous_const)

private lemma sInf_sanovRate_interior_eq_sInf_closure {α : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    (P : ProbabilityMeasure α) (hP : ∀ a : α, (P : Measure α) {a} ≠ 0)
    {S : Set (ProbabilityMeasure α)} (hS : closure S = closure (interior S)) :
    sInf (TauCeti.Probability.sanovRate P '' interior S) =
      sInf (TauCeti.Probability.sanovRate P '' closure S) := by
  have hcont := continuous_sanovRate_of_pos P hP
  refine le_antisymm ?_ ?_
  · rw [hS, le_sInf_iff]
    rintro _ ⟨Q, hQ, rfl⟩
    have hne : (𝓝 Q ⊓ 𝓟 (interior S)).NeBot := ⟨mem_closure_iff_nhds_ne_bot.mp hQ⟩
    have hlim : Tendsto (TauCeti.Probability.sanovRate P) (𝓝 Q ⊓ 𝓟 (interior S))
        (𝓝 (TauCeti.Probability.sanovRate P Q)) :=
      (hcont.tendsto Q).mono_left inf_le_left
    exact ge_of_tendsto hlim (eventually_inf_principal.mpr
      (Eventually.of_forall fun x hx ↦ sInf_le ⟨x, hx, rfl⟩))
  · exact sInf_le_sInf (Set.image_mono (interior_subset.trans subset_closure))

/-- **Theorem 7 (Sanov's Theorem, Eq. 40)**: let $S$ be a nonempty set of probability
distributions on a nonempty finite discrete Borel space $\alpha$ whose closure equals the closure
of its interior ($\overline{S} = \overline{\mathrm{int}(S)}$). For an i.i.d. sequence
drawn from a strictly positive distribution $P$ on $\alpha$,
$-\frac{1}{n + 1} \log P^{\otimes(n+1)}(\hat{P}_{n+1} \in S) \to \inf_{Q \in S} D(Q \Vert P)$.
-/
theorem sanov_theorem_of_closure_interior {α Ω : Type*} [Finite α] [Nonempty α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {X : ℕ → Ω → α} {P : ProbabilityMeasure α} (hP : ∀ a : α, (P : Measure α) {a} ≠ 0)
    (hind : iIndepFun X P_Ω) (hX : ∀ k, HasLaw (X k) (P : Measure α) P_Ω)
    {S : Set (ProbabilityMeasure α)} (hne : S.Nonempty)
    (hS : closure S = closure (interior S)) :
    Tendsto (fun n : ℕ ↦
      -(((n + 1 : ℝ))⁻¹) * Real.log
        (((P_Ω.map (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n)) S).toReal))
      atTop (𝓝 ((sInf (TauCeti.Probability.sanovRate P '' S)).toReal)) := by
  cases nonempty_fintype α
  have hldp := TauCeti.Probability.hasLDP_empiricalMeasure hind hX
  let μ_n : ℕ → Measure (ProbabilityMeasure α) :=
    fun n ↦ P_Ω.map (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n)
  have h_sInf_int_eq : sInf (TauCeti.Probability.sanovRate P '' interior S) =
      sInf (TauCeti.Probability.sanovRate P '' S) := by
    refine le_antisymm ?_ (sInf_le_sInf (Set.image_mono interior_subset))
    rw [sInf_sanovRate_interior_eq_sInf_closure P hP hS]
    exact sInf_le_sInf (Set.image_mono subset_closure)
  have h_sInf_cl_eq : sInf (TauCeti.Probability.sanovRate P '' closure S) =
      sInf (TauCeti.Probability.sanovRate P '' S) := by
    rw [← sInf_sanovRate_interior_eq_sInf_closure P hP hS, h_sInf_int_eq]
  obtain ⟨Q₀, hQ₀⟩ := hne
  have h_sInf_lt_top : sInf (TauCeti.Probability.sanovRate P '' S) < ∞ := by
    refine lt_of_le_of_lt (sInf_le ⟨Q₀, hQ₀, rfl⟩) ?_
    rw [sanovRate_eq_ofReal_sum_of_pos P Q₀ hP]; exact ENNReal.ofReal_lt_top
  set I_star := (sInf (TauCeti.Probability.sanovRate P '' S)).toReal
  have h_upper : limsup (fun n : ℕ ↦
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop ≤
      (-(I_star : EReal)) := by
    have h1 := hldp.upper_bound (closure S) isClosed_closure
    have h2 : limsup (fun n : ℕ ↦
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop ≤
        limsup (fun n : ℕ ↦
          (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n (closure S))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono subset_closure))
          (EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg))
    refine h2.trans (h1.trans_eq ?_)
    rw [← sInf_image, h_sInf_cl_eq, ← EReal.coe_ennreal_toReal h_sInf_lt_top.ne]
  have h_lower : -(I_star : EReal) ≤ liminf (fun n : ℕ ↦
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop := by
    have h1 := hldp.lower_bound (interior S) isOpen_interior
    have h2 : liminf (fun n : ℕ ↦
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n (interior S))) atTop ≤
        liminf (fun n : ℕ ↦
          (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono interior_subset))
          (EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg))
    refine (Eq.trans_le ?_ h1).trans h2
    rw [← sInf_image, h_sInf_int_eq, ← EReal.coe_ennreal_toReal h_sInf_lt_top.ne]
  have h_ereal : Tendsto (fun n : ℕ ↦
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop
      (𝓝 (-(I_star : EReal))) :=
    tendsto_of_le_liminf_of_limsup_le h_lower h_upper
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < μ_n n S := by
    have hbot : (⊥ : EReal) < -(I_star : EReal) := by
      rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _
    filter_upwards [(tendsto_order.mp h_ereal).1 ⊥ hbot] with n hn
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))] at hn
    exact lt_irrefl _ hn
  have h_ereal_neg : Tendsto (fun n : ℕ ↦
      -(((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ_n n S)) atTop
      (𝓝 (I_star : EReal)) := by
    have hneg := (continuous_neg.tendsto _).comp h_ereal
    rw [neg_neg] at hneg
    exact hneg.congr fun n ↦ by dsimp only [Function.comp_def]; rw [neg_mul]
  rw [← EReal.tendsto_coe]
  refine h_ereal_neg.congr' ?_
  filter_upwards [hev_pos] with n hn_pos
  have hmeas_ne_top : μ_n n S ≠ ⊤ := measure_ne_top _ _
  have hspd : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
    push_cast; rfl
  rw [hspd, ENNReal.log_pos_real hn_pos.ne' hmeas_ne_top, ← EReal.coe_neg, ← EReal.coe_mul]

end SanovConsequences

end Papers.arxiv_1603_02589
