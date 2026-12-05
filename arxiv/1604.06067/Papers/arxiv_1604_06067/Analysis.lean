module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_1604_06067.BlockedCuckoo
public import Papers.arxiv_1604_06067.Defs
public import Papers.arxiv_1604_06067.FilterGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the Simplified Cuckoo Filter (Section 4: Lemmas 4.1–4.2 and Theorem 4.3)

Formalization of Section 4 (`main.tex:150-209`) of David Eppstein,
*"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`).

## Main results

* `Papers.arxiv_1604_06067.overfullSubtable_prob_le_exp` and
  `Papers.arxiv_1604_06067.anyOverfullSubtable_prob_le_pow_neg`: multiplicative Chernoff tail
  bound via `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` (`main.tex:161-166`).
* `Papers.arxiv_1604_06067.lemma_even_distribution` (and `_exact_load`): **Lemma 4.1**
  (`main.tex:172-177`), showing that for `f ≥ log₂ ((log₂ n) / b) + C`, the probability of any
  overfull subtable is at most `n ^ (-s)`.
* `Papers.arxiv_1604_06067.lemma_subtable_failure`, `_slice`, `_mul_nonOverfull`, `_insertion`:
  **Lemma 4.2 (`lem:subtable-failure`, `main.tex:194-197`)**, showing that for `f > (s * log₂ n)
  / b`
  and `n` sufficiently large, the failure probability in any non-overfull subtable (and for any
  element's insertion without overfull subtables) is at most `n ^ (-s)`.
* `Papers.arxiv_1604_06067.theorem_overall_failure`, `_exact_load`, `_of_blockSize`:
  **Theorem 4.3** (`main.tex:203-206`), showing that creating a simplified cuckoo filter for `n`
  elements at load factor `1 - δ - δ²` fails with probability at most `2 * n ^ (-s)` when
  `f > (s + 1) * (log₂ n) / b` and `n` is sufficiently large.
* `Papers.arxiv_1604_06067.witness_section4_main_theorems`: unconditional non-degenerate
  joint-hypothesis witness instantiating Lemma 4.1, Lemma 4.2, and Theorem 4.3 simultaneously.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset

/-! ### Helper lemmas connecting subtable projections and `Real.logb 2` -/

private theorem subtableOf_filterHashEquiv_symm {n M f : ℕ}
    (q : Fin n → Fin M) (d : Fin n → DistinctPair (2 ^ f)) (i : Fin n) :
    subtableOf (((filterHashEquiv n M f).symm (q, d)) i).1 = q i := by
  have h := congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply
    (q i, ((localFPEquivDistinctPair f).symm (d i)).1))
  exact h

private theorem subtableLoad_filterHashEquiv_symm {n M f : ℕ}
    (q : Fin n → Fin M) (d : Fin n → DistinctPair (2 ^ f)) (s : Fin M) :
    subtableLoad ((filterHashEquiv n M f).symm (q, d)) s =
      (Finset.univ.filter fun i : Fin n => q i = s).card := by
  rw [subtableLoad_eq_card, subtableElements_eq_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, subtableOf_filterHashEquiv_symm]

private theorem hasOverfullSubtable_filterHashEquiv_symm {n M f : ℕ} (b : ℕ) (δ : ℝ)
    (q : Fin n → Fin M) (d : Fin n → DistinctPair (2 ^ f)) :
    HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ↔
      ∃ s : Fin M, (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ) <
        ((Finset.univ.filter fun i : Fin n => q i = s).card : ℝ) := by
  simp only [hasOverfullSubtable_iff, isOverfullSubtable_iff, subtableLoad_filterHashEquiv_symm]

private theorem subtableSuccess_of_not_mem_image {n M f : ℕ} (b : ℕ)
    (q : Fin n → Fin M) (d : Fin n → DistinctPair (2 ^ f)) {s : Fin M}
    (hs : s ∉ Finset.univ.image q) :
    SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s := by
  rw [subtableSuccess_iff]
  have hempty : ∀ i : { i : Fin n // i ∈ subtableElements
      ((filterHashEquiv n M f).symm (q, d)) s }, False := by
    rintro ⟨i, hi⟩
    rw [mem_subtableElements_iff, subtableOf_filterHashEquiv_symm] at hi
    exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  refine ⟨fun i => False.elim (hempty i), fun i => False.elim (hempty i), fun c => ?_⟩
  have hcard : (Finset.univ.filter fun i : { i : Fin n // i ∈ subtableElements
      ((filterHashEquiv n M f).symm (q, d)) s } =>
      (False.elim (hempty i) : Fin (2 ^ f)) = c).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact False.elim (hempty i)
  rw [hcard]
  exact Nat.zero_le b

private theorem subtable_indicator_mean {M f : ℕ} [NeZero M] (hf : 1 ≤ f) (s : Fin M) :
    have : Nonempty (Fin (M * 2 ^ f) × NonzeroFP f) :=
      ⟨(⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩,
        (nonempty_nonzeroFP hf).some)⟩
    ∑ p : Fin (M * 2 ^ f) × NonzeroFP f,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f) p).toReal) *
        (if subtableOf p.1 = s then (1 : ℝ) else 0) = (1 : ℝ) / (M : ℝ) := by
  intro hne
  have hrew : (∑ p : Fin (M * 2 ^ f) × NonzeroFP f,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f) p).toReal) *
        (if subtableOf p.1 = s then (1 : ℝ) else 0)) =
      ∑ p : Fin (M * 2 ^ f) × NonzeroFP f,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f) p).toReal) *
        (if p ∈ ({ p : Fin (M * 2 ^ f) × NonzeroFP f | subtableOf p.1 = s })
          then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun _ _ => by simp only [Set.mem_ofPred_eq]
  rw [hrew, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcard_num :
      (Finset.univ.filter fun p : Fin (M * 2 ^ f) × NonzeroFP f => subtableOf p.1 = s).card =
        2 ^ f * (2 ^ f - 1) := by
    have hbij :
        (Finset.univ.filter fun p : Fin (M * 2 ^ f) × NonzeroFP f => subtableOf p.1 = s).card =
        (Finset.univ : Finset (Fin (2 ^ f) × NonzeroFP f)).card := by
      refine Finset.card_nbij (fun p => (localCellOf p.1, p.2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 : localCellOf a.1 = localCellOf b.1 := (Prod.mk.inj hab).1
        have h2 : a.2 = b.2 := (Prod.mk.inj hab).2
        have hc : a.1 = b.1 := (cellEquivSubtableLocal M f).injective
          (Prod.ext (ha.trans hb.symm) h1)
        exact Prod.ext hc h2
      · rintro ⟨r, fp⟩ _
        let c := (cellEquivSubtableLocal M f).symm (s, r)
        have hc : cellEquivSubtableLocal M f c = (s, r) :=
          (cellEquivSubtableLocal M f).apply_symm_apply (s, r)
        refine ⟨(c, fp), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, congrArg Prod.fst hc⟩)
        · exact Prod.ext (congrArg Prod.snd hc) rfl
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_nonzeroFP]
  have hcard_den : Fintype.card (Fin (M * 2 ^ f) × NonzeroFP f) = M * (2 ^ f * (2 ^ f - 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_nonzeroFP, mul_assoc]
  rw [hcard_num, hcard_den]
  simp only [Nat.cast_mul]
  have h2f_pos : (0 : ℝ) < (2 ^ f : ℕ) := by exact_mod_cast Nat.two_pow_pos f
  have hfp_pos : (0 : ℝ) < (2 ^ f - 1 : ℕ) := by
    have : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
    exact_mod_cast (by omega : 0 < 2 ^ f - 1)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  field_simp [hM_pos.ne', h2f_pos.ne', hfp_pos.ne']

private theorem two_pow_rpow_logb {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ Real.logb 2 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

private theorem subtables_le_n_of_exact_load {δ : ℝ} {b n M f : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : cuckooBlockThreshold δ ≤ (b : ℝ))
    (hload : (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2) :
    M ≤ n := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  have h1d : (1 / 4 : ℝ) ≤ 1 - δ - δ ^ 2 := by nlinarith
  have hbf : (1 : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) := by
    have hbR : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · omega
  · have hden_pos : (0 : ℝ) < (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
      have hM : (0 : ℝ) < M := by exact_mod_cast hMpos
      have h2f : (0 : ℝ) < (2 ^ f : ℕ) := by exact_mod_cast Nat.two_pow_pos f
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      rw [Nat.cast_mul]
      positivity
    have hn_eq : (n : ℝ) = (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
      have := (div_eq_iff hden_pos.ne').mp hload
      linarith
    have hMle : (M : ℝ) ≤ ((M * 2 ^ f : ℕ) : ℝ) := by
      have : M ≤ M * 2 ^ f := Nat.le_mul_of_pos_right M (Nat.two_pow_pos f)
      exact_mod_cast this
    have hMn : (M : ℝ) ≤ (n : ℝ) := by
      calc (M : ℝ) ≤ ((M * 2 ^ f : ℕ) : ℝ) := hMle
        _ = 1 * ((M * 2 ^ f : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ ((1 - δ - δ ^ 2) * (b : ℝ)) * ((M * 2 ^ f : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hbf (Nat.cast_nonneg _)
        _ = (n : ℝ) := hn_eq.symm
    exact_mod_cast hMn

/-! ### Section 4.1: Even distribution into subtables (Lemma 4.1, `main.tex:154-177`) -/

/-- **Chernoff bound for a single subtable being overfull (`main.tex:161`)**:
for `0 < δ ≤ 1 / 2` and load factor `n / (b * M * 2 ^ f) ≤ 1 - δ - δ²`, any fixed subtable `s`
is overfull (load `> (1 - δ) * 2 ^ f * b`) with probability at most
`exp (-(δ ^ 4 * (2 ^ f * b) / 3))` (using
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`). -/
theorem overfullSubtable_prob_le_exp {δ : ℝ} {b n M f : ℕ} [NeZero M]
    (hf : 1 ≤ f) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hload : (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) (s : Fin M) :
    ((uniformFilterPMF n M f hf).toOuterMeasure { h | IsOverfullSubtable b δ h s }).toReal ≤
      Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) := by
  have hCell : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have hFP : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  have h1d_pos : 0 < 1 - δ - δ ^ 2 := by nlinarith
  have h1d_le1 : 1 - δ - δ ^ 2 ≤ 1 := by nlinarith
  set μ : ℝ := (1 - δ - δ ^ 2) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ)
  set η : ℝ := δ ^ 2 / (1 - δ - δ ^ 2)
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one h1d_pos]
    nlinarith
  have h1ημ : (1 + η) * μ = (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ) := by
    dsimp only [η, μ]
    field_simp [h1d_pos.ne']
    ring
  let p := fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f)
  let score : Fin n → (Fin (M * 2 ^ f) × NonzeroFP f) → ℝ :=
    fun _ x => if subtableOf x.1 = s then (1 : ℝ) else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean : ∑ i : Fin n, ∑ a : Fin (M * 2 ^ f) × NonzeroFP f,
      ((p i a).toReal) * score i a ≤ μ := by
    have heach : ∀ i : Fin n,
        ∑ a : Fin (M * 2 ^ f) × NonzeroFP f, ((p i a).toReal) * score i a = (1 : ℝ) / (M : ℝ) :=
      fun _ => subtable_indicator_mean hf s
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    rw [div_le_iff₀ hM_pos]
    rw [Nat.cast_mul] at hload
    dsimp only [μ]
    linarith
  have hsub : { h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f | IsOverfullSubtable b δ h s } ⊆
      { h | (1 + η) * μ ≤ ∑ i : Fin n, score i (h i) } := by
    intro h hh
    rw [Set.mem_ofPred_eq, isOverfullSubtable_iff] at hh
    rw [Set.mem_ofPred_eq, h1ημ]
    have hsum : (∑ i : Fin n, score i (h i)) = (subtableLoad h s : ℝ) := by
      rw [subtableLoad_eq_card, subtableElements_eq_filter]
      simp only [score, Finset.sum_boole]
    rw [hsum]
    exact hh.le
  have hchernoff :=
    Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore hmean hη0 hη1
  have hmono :
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | IsOverfullSubtable b δ h s }).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        { h | (1 + η) * μ ≤ ∑ i : Fin n, score i (h i) }).toReal := by
    rw [uniformFilterPMF_eq_pi n M f hf]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (Cslib.Probability.PMF.pi p).toOuterMeasure) hsub)
  have hexp_le : Real.exp (-(η ^ 2 * μ / 3)) ≤
      Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) := by
    apply Real.exp_le_exp.mpr
    have hrew : η ^ 2 * μ / 3 =
        (δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3) / (1 - δ - δ ^ 2) := by
      dsimp only [η, μ]
      field_simp [h1d_pos.ne']
    rw [hrew, neg_le_neg_iff]
    have hnum_nonneg : 0 ≤ δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3 := by positivity
    rw [le_div_iff₀ h1d_pos]
    nlinarith
  exact (hmono.trans hchernoff).trans hexp_le

/-- Union bound over all `M` subtables: `Pr[HasOverfullSubtable] ≤ M * exp (-(δ⁴ * 2^f * b / 3))`.
-/
theorem anyOverfullSubtable_prob_le_mul_exp {δ : ℝ} {b n M f : ℕ} [NeZero M]
    (hf : 1 ≤ f) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hload : (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) :
    ((uniformFilterPMF n M f hf).toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal ≤
      (M : ℝ) * Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) := by
  let μp := uniformFilterPMF n M f hf
  have hcover : { h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f | HasOverfullSubtable b δ h } ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin M)), { h | IsOverfullSubtable b δ h s } := by
    intro h hh
    obtain ⟨s, hs⟩ := (hasOverfullSubtable_iff b δ h).mp hh
    exact Set.mem_biUnion (Finset.mem_univ s) hs
  have h1 : μp.toOuterMeasure { h | HasOverfullSubtable b δ h } ≤
      ∑ s : Fin M, μp.toOuterMeasure { h | IsOverfullSubtable b δ h s } :=
    (MeasureTheory.measure_mono (μ := μp.toOuterMeasure) hcover).trans
      (MeasureTheory.measure_biUnion_finset_le (μ := μp.toOuterMeasure) Finset.univ _)
  have htop : (∑ s : Fin M, μp.toOuterMeasure { h | IsOverfullSubtable b δ h s }) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun s _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μp _
  calc (μp.toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal
      ≤ (∑ s : Fin M, μp.toOuterMeasure { h | IsOverfullSubtable b δ h s }).toReal :=
        ENNReal.toReal_mono htop h1
    _ = ∑ s : Fin M, (μp.toOuterMeasure { h | IsOverfullSubtable b δ h s }).toReal :=
        ENNReal.toReal_sum fun s _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μp _
    _ ≤ ∑ _s : Fin M, Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) :=
        Finset.sum_le_sum fun s _ => overfullSubtable_prob_le_exp hf hδ0 hδ1 hload s
    _ = (M : ℝ) * Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Explicit fingerprint threshold (`main.tex:165`)**: whenever
`f ≥ log₂ (3 * (s + 1) * ln n / (δ⁴ * b))` (with `M ≤ n`, `2 ≤ n`, `0 < δ ≤ 1 / 2`, `0 < s`,
`0 < b`), the probability of any overfull subtable is at most `n ^ (-s)`. -/
theorem anyOverfullSubtable_prob_le_pow_neg {δ s : ℝ} {b n M f : ℕ} [NeZero M]
    (hf : 1 ≤ f) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : 0 < b) (hn : 2 ≤ n)
    (hMn : M ≤ n) (hload : (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ))
    (hf_lb : Real.logb 2 (3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ))) ≤ (f : ℝ)) :
    ((uniformFilterPMF n M f hf).toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal ≤
      (n : ℝ) ^ (-s) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have harg_pos : 0 < 3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ)) := by positivity
  have h2f_ge : 3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ)) ≤ ((2 ^ f : ℕ) : ℝ) := by
    calc 3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ))
        = (2 : ℝ) ^ Real.logb 2 (3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ))) :=
          (two_pow_rpow_logb harg_pos).symm
      _ ≤ (2 : ℝ) ^ (f : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hf_lb
      _ = ((2 ^ f : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hexp_arg : (s + 1) * Real.log (n : ℝ) ≤ δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3 := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 4 * (b : ℝ))).mp h2f_ge
    linarith
  have hexp_le : Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) ≤
      (n : ℝ) ^ (-(s + 1)) := by
    have hrpow : (n : ℝ) ^ (-(s + 1)) = Real.exp (-(s + 1) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hrpow]
    exact Real.exp_le_exp.mpr (by linarith)
  have hM_le : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
  calc ((uniformFilterPMF n M f hf).toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal
      ≤ (M : ℝ) * Real.exp (-(δ ^ 4 * (((2 ^ f : ℕ) : ℝ) * (b : ℝ)) / 3)) :=
        anyOverfullSubtable_prob_le_mul_exp hf hδ0 hδ1 hload
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(s + 1)) :=
        mul_le_mul hM_le hexp_le (Real.exp_pos _).le hn_pos.le
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(s + 1)) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-s) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

/-- **Lemma 4.1 (Even distribution into subtables, `main.tex:172-177`)**:
for any constants `0 < δ ≤ 1 / 2`, `s > 0`, and `b ≥ 1`, there exists `C : ℝ` (depending only on
`δ, s`) such that whenever `f ≥ log₂ ((log₂ n) / b) + C`, `M ≤ n`, and
`n ≤ (1 - δ - δ²) * b * (M * 2 ^ f)`, the probability that a simplified cuckoo filter has any
overfull subtable is at most `n ^ (-s)`. -/
theorem lemma_even_distribution {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : 0 < b) :
    ∃ C : ℝ, ∀ {n M f : ℕ} [NeZero M], 2 ≤ n → (hf : 1 ≤ f) → M ≤ n →
      (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) →
      Real.logb 2 (Real.logb 2 (n : ℝ) / (b : ℝ)) + C ≤ (f : ℝ) →
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal ≤
        (n : ℝ) ^ (-s) := by
  refine ⟨Real.logb 2 (3 * (s + 1) * Real.log 2 / δ ^ 4), ?_⟩
  intro n M f _ hn hf hMn hload hf_lb
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hsum_eq :
      Real.logb 2 (Real.logb 2 (n : ℝ) / (b : ℝ)) +
        Real.logb 2 (3 * (s + 1) * Real.log 2 / δ ^ 4) =
      Real.logb 2 (3 * (s + 1) * Real.log (n : ℝ) / (δ ^ 4 * (b : ℝ))) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    rw [Real.logb]
    field_simp [hlog2_pos.ne', hb_pos.ne', hδ0.ne']
  rw [hsum_eq] at hf_lb
  exact anyOverfullSubtable_prob_le_pow_neg hf hδ0 hδ1 hs hb hn hMn hload hf_lb

/-- **Lemma 4.1 (exact load factor `n / (b * N) = 1 - δ - δ²`, `main.tex:157, 172-177`)**:
when `b ≥ 1 + ln (1 / δ) / (1 - ln 2)` and the load factor is exactly `1 - δ - δ²`, the bound
`M ≤ n` holds automatically and any overfull subtable occurs with probability at most `n ^ (-s)`.
-/
theorem lemma_even_distribution_exact_load {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ C : ℝ, ∀ {n M f : ℕ} [NeZero M], 2 ≤ n → (hf : 1 ≤ f) →
      (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2 →
      Real.logb 2 (Real.logb 2 (n : ℝ) / (b : ℝ)) + C ≤ (f : ℝ) →
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal ≤
        (n : ℝ) ^ (-s) := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  obtain ⟨C, hC⟩ := lemma_even_distribution hδ0 hδ1 hs (by omega : 0 < b)
  refine ⟨C, ?_⟩
  intro n M f _ hn hf hload hf_lb
  have hMn : M ≤ n := subtables_le_n_of_exact_load hδ0 hδ1 hb hload
  have hden_pos : (0 : ℝ) < (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
    have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    have h2f : (0 : ℝ) < (2 ^ f : ℕ) := by exact_mod_cast Nat.two_pow_pos f
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [Nat.cast_mul]; positivity
  have hle : (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
    have := (div_eq_iff hden_pos.ne').mp hload
    linarith
  exact hC hn hf hMn hle hf_lb

/-! ### Section 4.2: Failure probability within each subtable (Lemma 4.2, `main.tex:179-197`) -/

private theorem pow_neg_le_rpow_neg_of_logb_lt {b n f : ℕ} {s : ℝ}
    (hb : 0 < b) (hn : 2 ≤ n) (hf_lb : s * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ)) :
    (((2 ^ f : ℕ) : ℝ) ^ b)⁻¹ ≤ (n : ℝ) ^ (-s) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hmul : s * Real.logb 2 (n : ℝ) ≤ (b : ℝ) * (f : ℝ) := by
    have := (div_lt_iff₀ hb_pos).mp hf_lb
    linarith
  have hpow : (n : ℝ) ^ s ≤ ((2 ^ f : ℕ) : ℝ) ^ b := by
    calc (n : ℝ) ^ s = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ s := by rw [two_pow_rpow_logb hn_pos]
      _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * s) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (s * Real.logb 2 (n : ℝ)) := by rw [mul_comm]
      _ ≤ (2 : ℝ) ^ ((b : ℝ) * (f : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul
      _ = (2 : ℝ) ^ ((f * b : ℕ) : ℝ) := by push_cast; ring_nf
      _ = ((2 ^ f : ℕ) : ℝ) ^ b := by
          rw [Real.rpow_natCast, pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.rpow_neg hn_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos s) hpow

/-- **Lemma 4.2 — per-slice form (`lem:subtable-failure`, `main.tex:194-197`)**:
for any `0 < δ ≤ 1 / 2`, `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, and `s > 0`, there exists `n₀ ≥ 2`
such that for every `n ≥ n₀`, `M ≥ 1`, `f ≥ 1` with `f > (s * log₂ n) / b`, every fixed
non-overfull subtable assignment `q : Fin n → Fin M`, and every subtable `s₀ : Fin M`, the
probability over uniform intra-subtable distinct pairs that subtable `s₀` fails is at most
`n ^ (-s)`. -/
theorem lemma_subtable_failure_slice {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      s * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ∀ (q : Fin n → Fin M),
        (∀ t : Fin M, ((Finset.univ.filter fun i : Fin n => q i = t).card : ℝ) ≤
          (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ)) →
        ∀ s₀ : Fin M,
          have : Nonempty (DistinctPair (2 ^ f)) := nonempty_distinctPair (by
            have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
            omega)
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))).toOuterMeasure
            { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s₀ }).toReal ≤
            (n : ℝ) ^ (-s) := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  obtain ⟨m₀, hm₀2, hm₀⟩ := blockedCuckoo_failProb_le_pow_neg hδ0 hδ1 hb
  obtain ⟨K, hK⟩ := exists_nat_gt ((b : ℝ) * Real.logb 2 (m₀ : ℝ) / s)
  refine ⟨max 2 (2 ^ K), le_max_left _ _, ?_⟩
  intro n M f _ hn hf hf_lb q hq s₀ hDpos
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn2K : 2 ^ K ≤ n := le_trans (le_max_right _ _) hn
  have hm₀_le : m₀ ≤ 2 ^ f := by
    have hlogn : (K : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2K
      calc (K : ℝ) = Real.logb 2 ((2 : ℝ) ^ K) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (n : ℝ) := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
    have hlogm₀ : Real.logb 2 (m₀ : ℝ) < (f : ℝ) := by
      have h1 : (b : ℝ) * Real.logb 2 (m₀ : ℝ) / s < Real.logb 2 (n : ℝ) :=
        lt_of_lt_of_le hK hlogn
      have h2 : Real.logb 2 (m₀ : ℝ) < s * Real.logb 2 (n : ℝ) / (b : ℝ) := by
        have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        rw [lt_div_iff₀ hb0]
        have := (div_lt_iff₀ hs).mp h1
        linarith
      exact lt_trans h2 hf_lb
    have hm₀_lt : (m₀ : ℝ) < ((2 ^ f : ℕ) : ℝ) := by
      have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast (by omega : 0 < m₀)
      calc (m₀ : ℝ) = (2 : ℝ) ^ Real.logb 2 (m₀ : ℝ) := (two_pow_rpow_logb hm₀_pos).symm
        _ < (2 : ℝ) ^ (f : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlogm₀
        _ = ((2 ^ f : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have : m₀ < 2 ^ f := by exact_mod_cast hm₀_lt
    omega
  rw [subtableFailure_slice_prob_eq hf b q s₀]
  have h2f2 : 2 ≤ 2 ^ f := by
    have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
    omega
  have hr : ((Finset.univ.filter fun i : Fin n => q i = s₀).card : ℝ) ≤
      (1 - δ) * (b : ℝ) * ((2 ^ f : ℕ) : ℝ) := by
    have := hq s₀
    linarith
  have hkmw := hm₀ (2 ^ f) hm₀_le (Finset.univ.filter fun i : Fin n => q i = s₀).card hr h2f2
  exact hkmw.trans (pow_neg_le_rpow_neg_of_logb_lt (by omega) hn2 hf_lb)

/-- **Lemma 4.2 — conditional and joint forms (`lem:subtable-failure`, `main.tex:194-197`)**:
for `0 < δ ≤ 1 / 2`, `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, and `s > 0`, there exists `n₀ ≥ 2` such
that for all `n ≥ n₀`, `M ≥ 1`, `f ≥ 1` with `f > (s * log₂ n) / b`, and any fixed subtable
`s₀ : Fin M` (or the subtable of any fixed element `i₀ : Fin n`),
`Pr[¬ HasOverfullSubtable ∧ ¬ SubtableSuccess s₀] ≤ Pr[¬ HasOverfullSubtable] * n ^ (-s)`
(hence both the joint probability and the conditional probability given no overfull subtables are
at most `n ^ (-s)`). -/
theorem lemma_subtable_failure_mul_nonOverfull {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      s * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ∀ s₀ : Fin M,
        ((uniformFilterPMF n M f hf).toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SubtableSuccess b h s₀ }).toReal ≤
          ((uniformFilterPMF n M f hf).toOuterMeasure
            { h | ¬ HasOverfullSubtable b δ h }).toReal * (n : ℝ) ^ (-s) := by
  obtain ⟨n₀, hn₀2, hslice⟩ := lemma_subtable_failure_slice hδ0 hδ1 hs hb
  refine ⟨n₀, hn₀2, ?_⟩
  intro n M f _ hn hf hf_lb s₀
  have hDpos : Nonempty (DistinctPair (2 ^ f)) := nonempty_distinctPair (by
    have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf; omega)
  rw [uniformFilterPMF_prob_eq_avg hf, uniformFilterPMF_prob_eq_avg hf,
    div_mul_eq_mul_div]
  simp only [Set.mem_ofPred_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hq : ∀ t : Fin M, ((Finset.univ.filter fun i : Fin n => q i = t).card : ℝ) ≤
      (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ)
  · have hno : ∀ d : Fin n → DistinctPair (2 ^ f),
        ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) := by
      intro d
      rw [hasOverfullSubtable_filterHashEquiv_symm]
      push Not
      exact hq
    have h1 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) } = Set.univ := by
      ext d; simp [hno d]
    have h2 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
          ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s₀ } =
        { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s₀ } := by
      ext d; simp [hno d]
    have huniv : ((Cslib.Probability.PMF.uniformOfFintype
        (Fin n → DistinctPair (2 ^ f))).toOuterMeasure Set.univ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
      exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [h1, h2, huniv, one_mul]
    exact hslice hn hf hf_lb q hq s₀
  · have hover : ∀ d : Fin n → DistinctPair (2 ^ f),
        HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) := by
      intro d
      rw [hasOverfullSubtable_filterHashEquiv_symm]
      push Not at hq
      exact hq
    have h0 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
          ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s₀ } = ∅ := by
      ext d; simp [hover d]
    rw [h0, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- **Lemma 4.2 (`lem:subtable-failure`, `main.tex:194-197`) — insertion-failure form**:
for any element `i₀ : Fin n`, the probability that no subtable is overfull and inserting `i₀`
fails (its subtable `subtableOf (h i₀).1` fails) is at most
`Pr[¬ HasOverfullSubtable] * n ^ (-s)` (and therefore at most `n ^ (-s)` both jointly and
conditioned on no overfull subtables). -/
theorem lemma_subtable_failure_insertion {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      s * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ∀ i₀ : Fin n,
        ((uniformFilterPMF n M f hf).toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h ∧
            ¬ SubtableSuccess b h (subtableOf (h i₀).1) }).toReal ≤
          ((uniformFilterPMF n M f hf).toOuterMeasure
            { h | ¬ HasOverfullSubtable b δ h }).toReal * (n : ℝ) ^ (-s) := by
  obtain ⟨n₀, hn₀2, hslice⟩ := lemma_subtable_failure_slice hδ0 hδ1 hs hb
  refine ⟨n₀, hn₀2, ?_⟩
  intro n M f _ hn hf hf_lb i₀
  have hDpos : Nonempty (DistinctPair (2 ^ f)) := nonempty_distinctPair (by
    have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf; omega)
  rw [uniformFilterPMF_prob_eq_avg hf, uniformFilterPMF_prob_eq_avg hf,
    div_mul_eq_mul_div]
  simp only [Set.mem_ofPred_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hq : ∀ t : Fin M, ((Finset.univ.filter fun i : Fin n => q i = t).card : ℝ) ≤
      (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ)
  · have hno : ∀ d : Fin n → DistinctPair (2 ^ f),
        ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) := by
      intro d; rw [hasOverfullSubtable_filterHashEquiv_symm]; push Not; exact hq
    have h1 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) } = Set.univ := by
      ext d; simp [hno d]
    have h2 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
          ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d))
            (subtableOf (((filterHashEquiv n M f).symm (q, d)) i₀).1) } =
        { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) (q i₀) } := by
      ext d; simp [hno d, subtableOf_filterHashEquiv_symm]
    have huniv : ((Cslib.Probability.PMF.uniformOfFintype
        (Fin n → DistinctPair (2 ^ f))).toOuterMeasure Set.univ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
      exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [h1, h2, huniv, one_mul]
    exact hslice hn hf hf_lb q hq (q i₀)
  · have hover : ∀ d : Fin n → DistinctPair (2 ^ f),
        HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) := by
      intro d; rw [hasOverfullSubtable_filterHashEquiv_symm]; push Not at hq; exact hq
    have h0 :
        { d : Fin n → DistinctPair (2 ^ f) |
          ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
          ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d))
            (subtableOf (((filterHashEquiv n M f).symm (q, d)) i₀).1) } = ∅ := by
      ext d; simp [hover d]
    rw [h0, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- **Lemma 4.2 (`lem:subtable-failure`, `main.tex:194-197`) — conditional probability bound**:
conditioned on no overfull subtables (whenever that event has positive probability), the failure
probability for element `i₀`'s insertion is at most `n ^ (-s)`. -/
theorem lemma_subtable_failure {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      s * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ∀ i₀ : Fin n,
        0 < ((uniformFilterPMF n M f hf).toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h }).toReal →
        ((uniformFilterPMF n M f hf).toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h ∧
            ¬ SubtableSuccess b h (subtableOf (h i₀).1) }).toReal /
        ((uniformFilterPMF n M f hf).toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h }).toReal ≤ (n : ℝ) ^ (-s) := by
  obtain ⟨n₀, hn₀2, hmul⟩ := lemma_subtable_failure_insertion hδ0 hδ1 hs hb
  refine ⟨n₀, hn₀2, fun hn hf hf_lb i₀ hpos => ?_⟩
  rw [div_le_iff₀ hpos]
  exact (hmul hn hf hf_lb i₀).trans_eq (mul_comm _ _)

/-! ### Section 4.3: Overall failure probability (Theorem 4.3, `main.tex:199-206`) -/

private theorem logb_logb_add_le_linear {s C : ℝ} {b : ℕ} (hs : 0 < s) (hb : 0 < b) :
    ∃ n₁ : ℕ, 2 ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n →
      Real.logb 2 (Real.logb 2 (n : ℝ) / (b : ℝ)) + C ≤
        (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := (s + 1) * Real.log 2 / 2
  have ht_pos : 0 < t := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (b : ℝ) * (C - Real.log t / Real.log 2) / (s + 1))
  refine ⟨max 2 (2 ^ K), le_max_left _ _, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn2K : 2 ^ K ≤ n := le_trans (le_max_right _ _) hn
  have hlogn_ge : (K : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2K
    calc (K : ℝ) = Real.logb 2 ((2 : ℝ) ^ K) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (n : ℝ) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  set L : ℝ := Real.logb 2 (n : ℝ) / (b : ℝ)
  have hL_pos : 0 < L := by
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact div_pos (div_pos hlogn_pos hlog2_pos) hb_pos
  have hlogL : Real.log L ≤ t * L - Real.log t := by
    have h1 : Real.log (t * L) ≤ t * L - 1 := Real.log_le_sub_one_of_pos (mul_pos ht_pos hL_pos)
    rw [Real.log_mul ht_pos.ne' hL_pos.ne'] at h1
    linarith
  have hlogbL : Real.logb 2 L ≤ ((s + 1) / 2) * L - Real.log t / Real.log 2 := by
    rw [Real.logb]
    calc Real.log L / Real.log 2
        ≤ (t * L - Real.log t) / Real.log 2 := div_le_div_of_nonneg_right hlogL hlog2_pos.le
      _ = (t / Real.log 2) * L - Real.log t / Real.log 2 := by ring
      _ = ((s + 1) / 2) * L - Real.log t / Real.log 2 := by
          dsimp only [t]; field_simp [hlog2_pos.ne']
  have htail : C - Real.log t / Real.log 2 ≤ ((s + 1) / 2) * L := by
    have hlt : 2 * (b : ℝ) * (C - Real.log t / Real.log 2) / (s + 1) < Real.logb 2 (n : ℝ) :=
      lt_of_lt_of_le hK hlogn_ge
    have hs1 : 0 < s + 1 := by linarith
    have hmul := (div_lt_iff₀ hs1).mp hlt
    dsimp only [L]
    rw [show ((s + 1) / 2) * (Real.logb 2 (n : ℝ) / (b : ℝ)) =
        (s + 1) * Real.logb 2 (n : ℝ) / (2 * (b : ℝ)) by ring, le_div_iff₀ (by positivity)]
    linarith
  have : ((s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ)) = (s + 1) * L := by dsimp only [L]; ring
  rw [this]
  linarith

/-- **Theorem 4.3 (Overall failure probability of the simplified cuckoo filter,
`main.tex:203-206`)**:
for any `0 < δ ≤ 1 / 2`, block size `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, and any constant `s > 0`,
there exists `n₀ ≥ 2` such that for every `n ≥ n₀`, `M ≥ 1`, `f ≥ 1` with `M ≤ n`, load factor
`n / (b * M * 2 ^ f) ≤ 1 - δ - δ²`, and `f > (s + 1) * (log₂ n) / b`, creating the simplified
cuckoo filter for `n` elements fails with probability at most `2 * n ^ (-s)` (`= O(1 / n ^ s)`).
-/
theorem theorem_overall_failure {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) → M ≤ n →
      (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) →
      (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | ¬ SimplifiedCuckooSuccess b h }).toReal ≤
        2 * (n : ℝ) ^ (-s) := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  obtain ⟨C, hEven⟩ := lemma_even_distribution hδ0 hδ1 hs (by omega : 0 < b)
  obtain ⟨n₁, hn₁2, hlog⟩ := logb_logb_add_le_linear (C := C) hs (by omega : 0 < b)
  obtain ⟨n₂, hn₂2, hslice⟩ :=
    lemma_subtable_failure_slice hδ0 hδ1 (show 0 < s + 1 by linarith) hb
  refine ⟨max n₁ n₂, le_trans hn₁2 (le_max_left _ _), ?_⟩
  intro n M f _ hn hf hMn hload hf_lb
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge2 : 2 ≤ n := le_trans hn₁2 hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let μp := uniformFilterPMF n M f hf
  -- Split failure into: (1) some subtable is overfull, or (2) no overfull subtable & some fails.
  have hcover : { h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f | ¬ SimplifiedCuckooSuccess b h } ⊆
      { h | HasOverfullSubtable b δ h } ∪
        { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h } := by
    intro h hh
    by_cases ho : HasOverfullSubtable b δ h
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hh⟩
  have hsplit : (μp.toOuterMeasure { h | ¬ SimplifiedCuckooSuccess b h }).toReal ≤
      (μp.toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal +
      (μp.toOuterMeasure
        { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h }).toReal := by
    have h1 : μp.toOuterMeasure { h | ¬ SimplifiedCuckooSuccess b h } ≤
        μp.toOuterMeasure { h | HasOverfullSubtable b δ h } +
        μp.toOuterMeasure { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h } :=
      (MeasureTheory.measure_mono (μ := μp.toOuterMeasure) hcover).trans
        (MeasureTheory.measure_union_le _ _)
    have htop :
        μp.toOuterMeasure { h | HasOverfullSubtable b δ h } +
        μp.toOuterMeasure
          { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h } ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μp _,
         Cslib.Probability.PMF.toOuterMeasure_ne_top μp _⟩
    calc (μp.toOuterMeasure _).toReal
        ≤ (μp.toOuterMeasure { h | HasOverfullSubtable b δ h } +
            μp.toOuterMeasure
              { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h }).toReal :=
          ENNReal.toReal_mono htop h1
      _ = _ := ENNReal.toReal_add
          (Cslib.Probability.PMF.toOuterMeasure_ne_top μp _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top μp _)
  -- Part 1: overfull probability `≤ n ^ (-s)` via Lemma 4.1.
  have hpart1 : (μp.toOuterMeasure { h | HasOverfullSubtable b δ h }).toReal ≤ (n : ℝ) ^ (-s) :=
    hEven hn_ge2 hf hMn hload ((hlog n hn1).trans hf_lb.le)
  -- Part 2: non-overfull failure probability `≤ n ^ (-s)` via union bound over nonempty subtables.
  have hpart2 :
      (μp.toOuterMeasure
        { h | ¬ HasOverfullSubtable b δ h ∧ ¬ SimplifiedCuckooSuccess b h }).toReal ≤
      (n : ℝ) ^ (-s) := by
    have hDpos : Nonempty (DistinctPair (2 ^ f)) := nonempty_distinctPair (by
      have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf; omega)
    dsimp only [μp]
    rw [uniformFilterPMF_prob_eq_avg hf]
    simp only [Set.mem_ofPred_eq]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin M) : ℝ) := by
      have : Nonempty (Fin n → Fin M) := ⟨fun _ => ⟨0, NeZero.pos M⟩⟩
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    have heach_q : ∀ q : Fin n → Fin M,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))).toOuterMeasure
          { d | ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
                ¬ SimplifiedCuckooSuccess b ((filterHashEquiv n M f).symm (q, d)) }).toReal ≤
          (n : ℝ) ^ (-s) := by
      intro q
      let ν := Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))
      by_cases hq : ∀ t : Fin M, ((Finset.univ.filter fun i : Fin n => q i = t).card : ℝ) ≤
          (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ)
      · have hsub_q :
            { d : Fin n → DistinctPair (2 ^ f) |
              ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
              ¬ SimplifiedCuckooSuccess b ((filterHashEquiv n M f).symm (q, d)) } ⊆
            ⋃ t ∈ (Finset.univ.image q),
              { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) t } := by
          intro d hd
          have hfail : ¬ SimplifiedCuckooSuccess b ((filterHashEquiv n M f).symm (q, d)) := hd.2
          rw [simplifiedCuckooSuccess_iff_forall_subtableSuccess] at hfail
          push Not at hfail
          obtain ⟨t, ht⟩ := hfail
          have ht_img : t ∈ Finset.univ.image q := by
            by_contra hnot
            exact ht (subtableSuccess_of_not_mem_image b q d hnot)
          exact Set.mem_biUnion ht_img ht
        have h1 : ν.toOuterMeasure _ ≤
            ∑ t ∈ Finset.univ.image q,
              ν.toOuterMeasure
                { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) t } :=
          (MeasureTheory.measure_mono (μ := ν.toOuterMeasure) hsub_q).trans
            (MeasureTheory.measure_biUnion_finset_le (μ := ν.toOuterMeasure) _ _)
        have htop : (∑ t ∈ Finset.univ.image q,
            ν.toOuterMeasure { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) t }) ≠
            ⊤ := ENNReal.sum_ne_top.mpr fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top ν _
        have himg_le : ((Finset.univ.image q).card : ℝ) ≤ (n : ℝ) := by
          have : (Finset.univ.image q).card ≤ n :=
            (Finset.card_image_le).trans (by simp)
          exact_mod_cast this
        calc (ν.toOuterMeasure _).toReal
            ≤ (∑ t ∈ Finset.univ.image q,
                ν.toOuterMeasure
                  { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) t }).toReal :=
              ENNReal.toReal_mono htop h1
          _ = ∑ t ∈ Finset.univ.image q,
                (ν.toOuterMeasure
                  { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) t }).toReal :=
              ENNReal.toReal_sum fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top ν _
          _ ≤ ∑ _t ∈ Finset.univ.image q, (n : ℝ) ^ (-(s + 1)) :=
              Finset.sum_le_sum fun t _ => hslice hn2 hf hf_lb q hq t
          _ = ((Finset.univ.image q).card : ℝ) * (n : ℝ) ^ (-(s + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-(s + 1)) :=
              mul_le_mul_of_nonneg_right himg_le (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(s + 1)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (-s) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      · have hover : ∀ d : Fin n → DistinctPair (2 ^ f),
            HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) := by
          intro d; rw [hasOverfullSubtable_filterHashEquiv_symm]; push Not at hq; exact hq
        have h0 :
            { d : Fin n → DistinctPair (2 ^ f) |
              ¬ HasOverfullSubtable b δ ((filterHashEquiv n M f).symm (q, d)) ∧
              ¬ SimplifiedCuckooSuccess b ((filterHashEquiv n M f).symm (q, d)) } = ∅ := by
          ext d; simp [hover d]
        rw [h0, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact Real.rpow_nonneg hn_pos.le _
    calc ∑ q : Fin n → Fin M, _
        ≤ ∑ _q : Fin n → Fin M, (n : ℝ) ^ (-s) := Finset.sum_le_sum fun q _ => heach_q q
      _ = (Fintype.card (Fin n → Fin M) : ℝ) * (n : ℝ) ^ (-s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-s) * (Fintype.card (Fin n → Fin M) : ℝ) := mul_comm _ _
  linarith

/-- **Theorem 4.3 — exact load factor form (`main.tex:203-206`)**:
when the load factor is `n / (b * M * 2 ^ f) = 1 - δ - δ²`, `M ≤ n` holds automatically and
creating the simplified cuckoo filter fails with probability at most `2 * n ^ (-s)`. -/
theorem theorem_overall_failure_exact_load {δ s : ℝ} {b : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hs : 0 < s) (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2 →
      (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | ¬ SimplifiedCuckooSuccess b h }).toReal ≤
        2 * (n : ℝ) ^ (-s) := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  obtain ⟨n₀, hn₀2, hmain⟩ := theorem_overall_failure hδ0 hδ1 hs hb
  refine ⟨n₀, hn₀2, ?_⟩
  intro n M f _ hn hf hload hf_lb
  have hMn : M ≤ n := subtables_le_n_of_exact_load hδ0 hδ1 hb hload
  have hden_pos : (0 : ℝ) < (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
    have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    have h2f : (0 : ℝ) < (2 ^ f : ℕ) := by exact_mod_cast Nat.two_pow_pos f
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [Nat.cast_mul]; positivity
  have hle : (n : ℝ) ≤ (1 - δ - δ ^ 2) * (b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ) := by
    have := (div_eq_iff hden_pos.ne').mp hload
    linarith
  exact hmain hn hf hMn hle hf_lb

/-- **Theorem 4.3 — parameterized directly by block size `b ≥ 4` (`main.tex:203-206`)**:
for any `b ≥ 4` and `s > 0`, setting `δ = exp (-(b - 1) * (1 - ln 2)) ∈ (0, 1 / 2]` achieves
`b = 1 + ln (1 / δ) / (1 - ln 2)` and failure probability `≤ 2 * n ^ (-s)` at load factor
`1 - δ - δ²` for all `f > (s + 1) * (log₂ n) / b` and `n` sufficiently large. -/
theorem theorem_overall_failure_of_blockSize {b : ℕ} (hb : 4 ≤ b) {s : ℝ} (hs : 0 < s) :
    let δ : ℝ := Real.exp (-((b : ℝ) - 1) * (1 - Real.log 2))
    0 < δ ∧ δ ≤ 1 / 2 ∧ cuckooBlockThreshold δ = (b : ℝ) ∧
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {n M f : ℕ} [NeZero M], n₀ ≤ n → (hf : 1 ≤ f) →
      (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2 →
      (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) →
      ((uniformFilterPMF n M f hf).toOuterMeasure { h | ¬ SimplifiedCuckooSuccess b h }).toReal ≤
        2 * (n : ℝ) ^ (-s) := by
  intro δ
  have hln2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hc_pos : 0 < 1 - Real.log 2 := by linarith
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 / 2 := by
    have hbR : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hle : -((b : ℝ) - 1) * (1 - Real.log 2) ≤ -Real.log 2 := by nlinarith
    calc δ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
      _ = 1 / 2 := by rw [Real.exp_log (by norm_num), one_div]
  have hthresh : cuckooBlockThreshold δ = (b : ℝ) := by
    rw [cuckooBlockThreshold_eq, one_div, Real.log_inv]
    dsimp only [δ]
    rw [Real.log_exp]
    field_simp [hc_pos.ne']
    ring
  exact ⟨hδ0, hδ1, hthresh, theorem_overall_failure_exact_load hδ0 hδ1 hs hthresh.le⟩

/-! ### Unconditional non-degenerate joint-hypothesis witness for Section 4 -/

/-- **Non-degenerate joint-hypothesis witness for Lemma 4.1, Lemma 4.2, and Theorem 4.3**:
for concrete `δ = 1 / 4`, `b = 6` (`> 1 + ln 4 / (1 - ln 2) ≈ 5.517`), `s = 1`, and any threshold
`n₀ ≥ 2`, there exist explicit `n ≥ n₀`, `M = 2` subtables, and fingerprint width `f ≥ 10` with
exact load factor `n / (b * M * 2 ^ f) = 11 / 16 = 1 - δ - δ²` and `f > (s + 1) * (log₂ n) / b`,
so the hypotheses of `lemma_even_distribution_exact_load`, `lemma_subtable_failure`, and
`theorem_overall_failure_exact_load` are jointly satisfied on genuinely non-trivial filters. -/
theorem witness_section4_main_theorems :
    let δ : ℝ := 1 / 4
    let b : ℕ := 6
    let s : ℝ := 1
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < s ∧ cuckooBlockThreshold δ ≤ (b : ℝ) ∧
    ∀ n₀ : ℕ, ∃ (n M f : ℕ) (_ : NeZero M),
      n₀ ≤ n ∧ 2 ≤ M ∧ 4 ≤ f ∧ M ≤ n ∧
      (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2 ∧
      (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) := by
  intro δ b s
  have hln2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hthresh : cuckooBlockThreshold δ ≤ (b : ℝ) := by
    rw [cuckooBlockThreshold_eq]
    dsimp only [δ, b]
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
      rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    have hc : 0 < 1 - Real.log 2 := by linarith
    have hdiv : 2 * Real.log 2 / (1 - Real.log 2) ≤ 5 := by
      rw [div_le_iff₀ hc]; linarith
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, hthresh, ?_⟩
  intro n₀
  let f : ℕ := max 10 (n₀ + 4)
  let M : ℕ := 2
  let n : ℕ := 132 * 2 ^ (f - 4)
  have hf10 : 10 ≤ f := le_max_left _ _
  have hfn₀ : n₀ + 4 ≤ f := le_max_right _ _
  have hn_ge : n₀ ≤ n := by
    have h2pow : f - 4 < 2 ^ (f - 4) := Nat.lt_two_pow_self
    dsimp only [n]
    omega
  have hMn : M ≤ n := by
    have : 1 ≤ 2 ^ (f - 4) := Nat.one_le_two_pow
    dsimp only [M, n]
    omega
  have hload : (n : ℝ) / ((b : ℝ) * ((M * 2 ^ f : ℕ) : ℝ)) = 1 - δ - δ ^ 2 := by
    have hpow : (2 ^ f : ℕ) = 16 * 2 ^ (f - 4) := by
      have : f = 4 + (f - 4) := by omega
      nth_rw 1 [this]
      rw [Nat.pow_add]
    dsimp only [n, M, b, δ]
    rw [hpow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    have h2pos : ((2 ^ (f - 4) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.two_pow_pos (f - 4)).ne'
    push_cast
    field_simp [h2pos]
    norm_num
  have hlog : (s + 1) * Real.logb 2 (n : ℝ) / (b : ℝ) < (f : ℝ) := by
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (f + 4 : ℕ) := by
      have h132 : 132 < 2 ^ 8 := by decide
      have hnat : 132 * 2 ^ (f - 4) < 2 ^ (f + 4) := by
        calc 132 * 2 ^ (f - 4) < 2 ^ 8 * 2 ^ (f - 4) :=
              Nat.mul_lt_mul_of_pos_right h132 (Nat.two_pow_pos _)
          _ = 2 ^ (8 + (f - 4)) := (Nat.pow_add 2 8 (f - 4)).symm
          _ = 2 ^ (f + 4) := by congr 1; omega
      have hcast : ((n : ℕ) : ℝ) < ((2 ^ (f + 4) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < 132 * 2 ^ (f - 4) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      exact_mod_cast this
    have hlog_lt : Real.logb 2 (n : ℝ) < (f : ℝ) + 4 := by
      calc Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (f + 4 : ℕ)) :=
            Real.logb_lt_logb (by norm_num) hn_pos hn_lt
        _ = ((f + 4 : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ = (f : ℝ) + 4 := by push_cast; ring
    have hfR : (10 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf10
    dsimp only [s, b]
    linarith
  exact ⟨n, M, f, ⟨by decide⟩, hn_ge, by decide, by omega, hMn, hload, hlog⟩

end Papers.arxiv_1604_06067
