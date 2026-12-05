module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1610_03418.SRWUniform
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Counterexamples, Impossibility Results, and Spider Tree Separation

This module formalizes the path and tree impossibility theorems and the 10-vertex spider tree
counterexample from Sections 1, 2, and 4 of Ewa J. Infeld, *Uniform Avoidance Coupling of
Simple Random Walks* (`arXiv:1610.03418v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1610_03418.pathGraph_degree_pos`,
  `Papers.arxiv_1610_03418.not_isSRWAvoidanceCoupling_pathGraph`,
  `Papers.arxiv_1610_03418.not_exists_isSRWAvoidanceCoupling_pathGraph`: no avoidance coupling
  of two simple random walks exists on `SimpleGraph.pathGraph n` for `2 ≤ n`.
* `Papers.arxiv_1610_03418.not_admitsUniformSRWAvoidanceCoupling_of_isTree`: no finite tree
  admits a uniform avoidance coupling of two simple random walks.
* `Papers.arxiv_1610_03418.spiderTree3`,
  `Papers.arxiv_1610_03418.spiderOrigKernel_center_marginal_sum`,
  `Papers.arxiv_1610_03418.not_exists_srw_marginals_spiderOrig`,
  `Papers.arxiv_1610_03418.spiderOrigMeasure_center_marginals`,
  `Papers.arxiv_1610_03418.isMarkovianAvoidanceProcess_spiderRepaired`,
  `Papers.arxiv_1610_03418.spiderRepaired_stationary_marginals`,
  `Papers.arxiv_1610_03418.spiderRepaired_pair_succ_fstCoord`,
  `Papers.arxiv_1610_03418.spiderRepaired_prefixLaw_three_four`,
  `Papers.arxiv_1610_03418.not_isMarkovChainWithKernel_spiderRepaired`: the 10-vertex spider
  tree avoidance process, disproof of the `(3/4, 1/4)` weights, and repaired `(3/5, 2/5)` process.

## Source correspondence

* `uac2.tex:184-201` (Example 1.5): `not_exists_isSRWAvoidanceCoupling_pathGraph`.
* `uac2.tex:242-290` (Example 2.1): `spiderTree3`, `spiderOrigKernel_center_marginal_sum`,
  `isMarkovianAvoidanceProcess_spiderRepaired`, `spiderRepaired_stationary_marginals`,
  `spiderRepaired_pair_succ_fstCoord`, `not_isMarkovChainWithKernel_spiderRepaired`.
* `uac2.tex:478-483` (Theorem 4.7): `not_admitsUniformSRWAvoidanceCoupling_of_isTree`.

## Formalization notes

In Example 2.1 (`uac2.tex:266`), the printed weights `(3/4, 1/4)` from `((i, 1), (j, 2))`
(`i ≠ j`) force the sum of the two tokens' center stationary probabilities to equal `1/4` (`1/8`
per token in `spiderOrigMeasure_center_marginals`), refuting `1/6` (`uac2.tex:268, 286`).
Replacing `(3/4, 1/4)` by `(3/5, 2/5)` restores exact simple random walk stationary and one-step
marginals while keeping history correlation (`3/5 ≠ 1/2`, `spiderRepaired_prefixLaw_three_four`).
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-- Every vertex of `SimpleGraph.pathGraph n` for `2 ≤ n` has positive degree. -/
theorem pathGraph_degree_pos {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    0 < (SimpleGraph.pathGraph n).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  by_cases hv : v.val = 0
  · exact ⟨⟨1, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (SimpleGraph.pathGraph_adj.mpr (by simp [hv]))⟩
  · refine ⟨⟨v.val - 1, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
    rw [SimpleGraph.pathGraph_adj]; simp; omega

private theorem ae_adj_of_isMarkovChainWithKernel_srw {Ω V : Type*} [MeasurableSpace Ω]
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) {P : Measure Ω} {X : ℕ → Ω → V}
    (hP : IsProbabilityMeasure P) (hmc : IsMarkovChainWithKernel P (G.srwKernel hdeg) X) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, G.Adj (X t ω) (X (t + 1) ω) := by
  rcases (isMarkovChainWithKernel_iff P (G.srwKernel hdeg) X).mp hmc with ⟨hX, hlaw⟩
  have h0 : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr hP
  rw [ae_all_iff]; intro t
  have hpair := HasLaw.pair_succ_markovChainLaw (P.map (X 0)) (G.srwKernel hdeg) hlaw t
  let E : Set (V × V) := {q : V × V | ¬ G.Adj q.1 q.2}
  have hmeas : MeasurableSet E := E.to_countable.measurableSet
  have hz : P {ω | ¬ G.Adj (X t ω) (X (t + 1) ω)} = 0 := by
    change P ((fun ω ↦ (X t ω, X (t + 1) ω)) ⁻¹' E) = 0
    rw [← Measure.map_apply ((hX t).prodMk (hX (t + 1))) hmeas, hpair.map_eq,
      ← Measure.tsum_indicator_apply_singleton _ E hmeas]
    refine tsum_eq_zero_iff.mpr fun ⟨u, v⟩ ↦ ?_
    by_cases huv : ¬ G.Adj u v
    · rw [Set.indicator_of_mem huv,
        show ({(u, v)} : Set (V × V)) = {u} ×ˢ {v} by ext; simp [Prod.ext_iff],
        Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton v),
        lintegral_singleton, G.srwKernel_apply_singleton_of_not_adj hdeg huv, zero_mul]
    · exact Set.indicator_of_notMem huv _
  exact ae_iff.mpr (by simpa [Classical.not_not] using hz)

/-- No two processes `X, Y` on `(Ω, P)` form an avoidance coupling of simple random walks on
`SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem not_isSRWAvoidanceCoupling_pathGraph {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    (hdeg : ∀ v : Fin n, 0 < (SimpleGraph.pathGraph n).degree v) (P : Measure Ω)
    (X Y : ℕ → Ω → Fin n) : ¬ IsSRWAvoidanceCoupling (SimpleGraph.pathGraph n) hdeg P X Y := by
  intro h; rw [isSRWAvoidanceCoupling_iff, isAvoidanceCoupling_iff, isCouplingOfKernels_iff] at h
  rcases h with ⟨⟨hP, hXmc, hYmc⟩, havoid⟩
  rcases (isMarkovChainWithKernel_iff P _ X).mp hXmc with ⟨hXm, hXlaw⟩
  have hconn : (SimpleGraph.pathGraph n).Connected := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      SimpleGraph.connected_pathGraph_add_one (n - 1)
  have hirr : Kernel.IsIrreducible Measure.count ((SimpleGraph.pathGraph n).srwKernel hdeg) :=
    (SimpleGraph.pathGraph n).isIrreducible_count_srwKernel_of_preconnected hdeg
      hconn.preconnected
  let v0 : Fin n := ⟨0, by omega⟩; let vlast : Fin n := ⟨n - 1, by omega⟩
  have hae_visit : ∀ᵐ ω ∂P, (∃ t, X t ω = v0) ∧ (∃ t, X t ω = vlast) := by
    have hm : ∀ y : Fin n, MeasurableSet {p : ℕ → Fin n | ∃ t, p t = y} := fun y ↦ by
      rw [show {p : ℕ → Fin n | ∃ t, p t = y} =
        ⋃ t, (fun p : ℕ → Fin n ↦ p t) ⁻¹' {y} by ext; simp]
      exact MeasurableSet.iUnion fun t ↦
        (measurableSet_singleton y).preimage (measurable_pi_apply t)
    refine (ae_map_iff (measurable_pi_iff.mpr hXm).aemeasurable ((hm v0).inter (hm vlast))).mp ?_
    rw [hXlaw.map_eq]
    filter_upwards [(Kernel.isRecurrent_of_finite (κ := (SimpleGraph.pathGraph n).srwKernel hdeg)
      v0).ae_forall_infinite_setOf_eq (P.map (X 0))] with path hinf
      using ⟨(hinf v0).nonempty, (hinf vlast).nonempty⟩
  obtain ⟨ω, hω_av, hω_X, hω_Y, ⟨t0, ht0⟩, ⟨tlast, htlast⟩⟩ := (havoid.and
    ((ae_adj_of_isMarkovChainWithKernel_srw hdeg hP hXmc).and
      ((ae_adj_of_isMarkovChainWithKernel_srw hdeg hP hYmc).and hae_visit))).exists
  have hord : ∀ t, ((X t ω).val < (Y t ω).val ↔ (X 0 ω).val < (Y 0 ω).val) := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hx := SimpleGraph.pathGraph_adj.mp (hω_X t)
      have hy := SimpleGraph.pathGraph_adj.mp (hω_Y t)
      have h0 : (X t ω).val ≠ (Y t ω).val := fun e ↦ (hω_av t).1 (Fin.ext e)
      have h1 : (X (t + 1) ω).val ≠ (Y t ω).val := fun e ↦ (hω_av t).2 (Fin.ext e)
      have h2 : (X (t + 1) ω).val ≠ (Y (t + 1) ω).val := fun e ↦ (hω_av (t + 1)).1 (Fin.ext e)
      omega
  have hne0 : (X 0 ω).val ≠ (Y 0 ω).val := fun heq ↦ (hω_av 0).1 (Fin.ext heq)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have := (hord tlast).mpr hlt; have := (Y tlast ω).isLt
    have : (X tlast ω).val = n - 1 := congrArg Fin.val htlast; omega
  · have : ¬ (X t0 ω).val < (Y t0 ω).val := by rw [hord t0]; omega
    have : (X t0 ω).val ≠ (Y t0 ω).val := fun e ↦ (hω_av t0).1 (Fin.ext e)
    have : (X t0 ω).val = 0 := congrArg Fin.val ht0; omega

/-- No probability space `(Ω, P)` and processes `X, Y : ℕ → Ω → Fin n` form an avoidance coupling
of two simple random walks on `SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem not_exists_isSRWAvoidanceCoupling_pathGraph {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 0 < (SimpleGraph.pathGraph n).degree v) :
    ¬ ∃ (P : Measure Ω) (X Y : ℕ → Ω → Fin n),
      IsSRWAvoidanceCoupling (SimpleGraph.pathGraph n) hdeg P X Y :=
  fun ⟨P, X, Y, h⟩ ↦ not_isSRWAvoidanceCoupling_pathGraph hn hdeg P X Y h

private noncomputable def treeUniquePath {V : Type*} {G : SimpleGraph V} (htree : G.IsTree)
    (u v : V) : G.Walk u v := (htree.existsUnique_path u v).choose

private theorem eq_treeUniquePath_of_isPath {V : Type*} {G : SimpleGraph V} (htree : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p = treeUniquePath htree u v :=
  (htree.existsUnique_path u v).choose_spec.2 p hp

private theorem notMem_treeUniquePath_iff {V : Type*} {G : SimpleGraph V} (htree : G.IsTree)
    (u v b : V) : b ∉ (treeUniquePath htree u v).support ↔ ∃ w : G.Walk u v, b ∉ w.support := by
  classical
  refine ⟨fun hb ↦ ⟨treeUniquePath htree u v, hb⟩, fun ⟨w, hbw⟩ ↦ ?_⟩
  rw [← eq_treeUniquePath_of_isPath htree w.bypass_isPath]
  exact fun hb ↦ hbw (w.support_bypass_subset_support hb)

/-- **No uniform avoidance coupling of simple random walks on a finite tree**. -/
theorem not_admitsUniformSRWAvoidanceCoupling_of_isTree
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] (htree : G.IsTree) :
    ¬ AdmitsUniformSRWAvoidanceCoupling G := by
  classical
  intro hadm; rcases (admitsUniformSRWAvoidanceCoupling_iff G).mp hadm with ⟨hdeg, s, T, _, h⟩
  have huac := (isUniformSRWAvoidanceCoupling_iff G hdeg s T).mp h
  have hsprob : IsProbabilityMeasure s :=
    ((isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess).1
  let esc : V → V → Finset V := fun x y ↦
    Finset.univ.filter fun z ↦ x ∉ (treeUniquePath htree z y).support
  let supp : Finset (V × V) := Finset.univ.filter fun q ↦ s {q} ≠ 0
  obtain ⟨q0, _, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun q : V × V ↦ s {q}) (by simp)
  obtain ⟨⟨x, y⟩, hxy_mem, hmin⟩ := supp.exists_min_image (fun q ↦ (esc q.1 q.2).card)
    ⟨q0, Finset.mem_filter.mpr ⟨Finset.mem_univ q0, hq0⟩⟩
  have hxy : s {(x, y)} ≠ 0 := (Finset.mem_filter.mp hxy_mem).2
  have hp_path : (treeUniquePath htree x y).IsPath := (htree.existsUnique_path x y).choose_spec.1
  cases hp : treeUniquePath htree x y with
  | nil => exact h.ne_of_measure_ne_zero hxy rfl
  | @cons _ x₁ _ hadj p₁ =>
    rw [hp, SimpleGraph.Walk.cons_isPath_iff] at hp_path
    have hx₁_ne_y : x₁ ≠ y := fun heq ↦ h.not_adj_of_measure_ne_zero hxy (heq ▸ hadj)
    have hfst := huac.tsum_fst_eq hxy x₁
    rw [G.srwKernel_apply_singleton_of_adj hdeg hadj, tsum_fintype] at hfst
    obtain ⟨y', _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hfst]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    have hs' : s {(x₁, y')} ≠ 0 :=
      h.isMarkovianAvoidanceProcess.measure_singleton_ne_zero_of_step hxy ht
    have hyadj : G.Adj y y' := (h.adj_and_not_adj_of_step hxy ht).2.1
    have hssub : esc x₁ y' ⊂ esc x y := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x₁, ?_, by simp [esc, SimpleGraph.Walk.start_mem_support]⟩
        simp only [esc, Finset.mem_filter, Finset.mem_univ, true_and, notMem_treeUniquePath_iff]
        exact ⟨p₁, hp_path.2⟩
      · intro z hz
        simp only [esc, Finset.mem_filter, Finset.mem_univ, true_and,
          notMem_treeUniquePath_iff] at hz ⊢
        rcases hz with ⟨w, hx₁_notMem⟩
        let w' : G.Walk z y := w.concat hyadj.symm
        refine ⟨w', fun hx_mem ↦ ?_⟩
        have hx₁_notMem_w' : x₁ ∉ w'.support := by simp [w', hx₁_notMem, hx₁_ne_y]
        let u : G.Walk x y := w'.dropUntil x hx_mem
        have hx₁_bp : x₁ ∉ u.bypass.support := fun hmem ↦ hx₁_notMem_w'
          (SimpleGraph.Walk.support_dropUntil_subset_support w' hx_mem
            (u.support_bypass_subset_support hmem))
        rw [eq_treeUniquePath_of_isPath htree u.bypass_isPath, hp] at hx₁_bp
        exact hx₁_bp (by simp)
    exact (Finset.card_lt_card hssub).not_ge
      (hmin (x₁, y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩))

private noncomputable def natRatioPMF {α : Type*} [Fintype α] (w : α → ℕ) (den : ℕ)
    (hden : 0 < den) (hsum : ∑ a, w a = den) : PMF α :=
  PMF.ofFintype (fun a ↦ (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hden.ne') (ENNReal.natCast_ne_top _)])

private theorem natRatioPMF_toMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℕ) (den : ℕ) (hden : 0 < den)
    (hsum : ∑ a, w a = den) (a : α) :
    (natRatioPMF w den hden hsum).toMeasure {a} = (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact PMF.ofFintype_apply _ a

private theorem natRatio_mul (a d₁ b d₂ : ℕ) :
    ((a : ℝ≥0∞) * (d₁ : ℝ≥0∞)⁻¹) * ((b : ℝ≥0∞) * (d₂ : ℝ≥0∞)⁻¹) =
      ((a * b : ℕ) : ℝ≥0∞) * ((d₁ * d₂ : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]; ring

private theorem natRatio_scale (a d k : ℕ) (hk : 0 < k) :
    ((k * a : ℕ) : ℝ≥0∞) * ((k * d : ℕ) : ℝ≥0∞)⁻¹ = (a : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (k : ℝ≥0∞) (a : ℝ≥0∞), mul_assoc, ← mul_assoc (k : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _), one_mul]

private theorem measure_map_fst_singleton {α β : Type*} [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure (α × β)) (x : α) :
    (μ.map Prod.fst) {x} = ∑ y : β, μ {(x, y)} := by
  cases nonempty_fintype α
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
    ← Measure.tsum_indicator_apply_singleton μ _
      ((measurableSet_singleton x).preimage measurable_fst),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem measure_map_snd_singleton {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure (α × β)) (y : β) :
    (μ.map Prod.snd) {y} = ∑ x : α, μ {(x, y)} := by
  cases nonempty_fintype β
  rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
    ← Measure.tsum_indicator_apply_singleton μ _
      ((measurableSet_singleton y).preimage measurable_snd),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy']
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Computable boolean adjacency predicate for the 10-vertex spider tree `spiderTree3`. -/
def spiderAdjB (u v : Fin 10) : Bool :=
  let e := fun a b : Fin 10 ↦
    (a == 0 && (b == 1 || b == 4 || b == 7)) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
      (a == 4 && b == 5) || (a == 5 && b == 6) || (a == 7 && b == 8) || (a == 8 && b == 9)
  e u v || e v u

/-- The 10-vertex spider tree with center `0` and three rays `0 - 1 - 2 - 3`, `0 - 4 - 5 - 6`,
`0 - 7 - 8 - 9`. -/
def spiderTree3 : SimpleGraph (Fin 10) where
  Adj u v := spiderAdjB u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun v h ↦ by revert v h; decide⟩

instance instDecidableRelSpiderTree3Adj : DecidableRel spiderTree3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (spiderAdjB u v = true))

private def spiderDegList : Fin 10 → ℕ
  | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2 | 8 => 2 | 9 => 1

private theorem spiderTree3_adj_iff (u v : Fin 10) :
    spiderTree3.Adj u v ↔ spiderAdjB u v = true := Iff.rfl

private theorem spiderTree3_degree_eq (v : Fin 10) :
    spiderTree3.degree v = spiderDegList v := by
  have heq :
      spiderTree3.neighborFinset v = Finset.univ.filter (fun w ↦ spiderAdjB v w = true) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, spiderTree3_adj_iff, Finset.mem_filter,
      eq_true (Finset.mem_univ w), true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq]
  fin_cases v <;> rfl

/-- Every vertex of `spiderTree3` has positive degree. -/
theorem spiderTree3_degree_pos (v : Fin 10) : 0 < spiderTree3.degree v := by
  rw [spiderTree3_degree_eq]; fin_cases v <;> decide

/-- `spiderTree3` is a tree (`Connected` with `9` edges on `10` vertices). -/
theorem spiderTree3_isTree : spiderTree3.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card, ← Set.toFinset_card,
    Nat.card_eq_fintype_card]
  have hedge : spiderTree3.edgeSet.toFinset.card * 2 = 18 := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges spiderTree3
    rw [show ∑ v : Fin 10, spiderTree3.degree v = ∑ v : Fin 10, spiderDegList v from
      Finset.sum_congr rfl fun v _ ↦ spiderTree3_degree_eq v,
      show spiderTree3.edgeFinset = spiderTree3.edgeSet.toFinset from by ext; simp] at h
    exact h.symm.trans (by decide)
  have hcard : spiderTree3.edgeSet.toFinset.card + 1 = Fintype.card (Fin 10) := by
    rw [Fintype.card_fin]; omega
  have hadj : ∀ a b : Fin 10, spiderAdjB a b = true → spiderTree3.Reachable a b :=
    fun _ _ h ↦ SimpleGraph.Adj.reachable ((spiderTree3_adj_iff _ _).mpr h)
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable spiderTree3).mpr ⟨0, fun v ↦ ?_⟩,
    hcard⟩
  fin_cases v
  · exact .refl 0
  · exact hadj 0 1 rfl
  · exact (hadj 0 1 rfl).trans (hadj 1 2 rfl)
  · exact ((hadj 0 1 rfl).trans (hadj 1 2 rfl)).trans (hadj 2 3 rfl)
  · exact hadj 0 4 rfl
  · exact (hadj 0 4 rfl).trans (hadj 4 5 rfl)
  · exact ((hadj 0 4 rfl).trans (hadj 4 5 rfl)).trans (hadj 5 6 rfl)
  · exact hadj 0 7 rfl
  · exact (hadj 0 7 rfl).trans (hadj 7 8 rfl)
  · exact ((hadj 0 7 rfl).trans (hadj 7 8 rfl)).trans (hadj 8 9 rfl)

private def spiderDepth (v : Fin 10) : ℕ := if v = 0 then 0 else (v.val - 1) % 3 + 1
private def spiderBranch (v : Fin 10) : ℕ := (v.val - 1) / 3
private def spiderInward (v : Fin 10) : Fin 10 :=
  if spiderDepth v ≤ 1 then 0 else ⟨v.val - 1, by omega⟩
private def spiderOutward (v : Fin 10) : Fin 10 :=
  if h : v.val + 1 < 10 then ⟨v.val + 1, h⟩ else v

private def spiderStepNum (num den : ℕ) (q q' : Fin 10 × Fin 10) : ℕ :=
  let x := q.1; let y := q.2
  if x = 0 ∧ spiderDepth y = 3 then
    if spiderDepth q'.1 = 1 ∧ q'.2 = spiderInward y then den else 0
  else if spiderDepth x = 3 ∧ y = 0 then
    if q'.1 = spiderInward x ∧ spiderDepth q'.2 = 1 then den else 0
  else if spiderDepth x = 1 ∧ spiderDepth y = 2 then
    if spiderBranch x = spiderBranch y then if q' = (0, spiderOutward y) then 3 * den else 0
    else if q' = (spiderOutward x, spiderInward y) then 3 * num
    else if q' = (0, spiderOutward y) then 3 * (den - num) else 0
  else if spiderDepth x = 2 ∧ spiderDepth y = 1 then
    if spiderBranch x = spiderBranch y then if q' = (spiderOutward x, 0) then 3 * den else 0
    else if q' = (spiderInward x, spiderOutward y) then 3 * num
    else if q' = (spiderOutward x, 0) then 3 * (den - num) else 0
  else if q' = (0, 3) then 3 * den else 0

/-- Joint transition kernel on `spiderTree3` using the printed `(3/4, 1/4)` weights. -/
noncomputable def spiderOrigKernel : Kernel (Fin 10 × Fin 10) (Fin 10 × Fin 10) :=
  Kernel.ofPMF fun q ↦ natRatioPMF (spiderStepNum 3 4 q) 12 (by decide)
    (by revert q; rw [Prod.forall]; simp_rw [Fintype.sum_prod_type]; decide)

/-- `spiderOrigKernel` is a Markov kernel. -/
instance instIsMarkovKernelSpiderOrigKernel : IsMarkovKernel spiderOrigKernel := by
  dsimp [spiderOrigKernel]; infer_instance

private theorem spiderOrigKernel_singleton (q q' : Fin 10 × Fin 10) :
    spiderOrigKernel q {q'} = (spiderStepNum 3 4 q q' : ℝ≥0∞) * ((12 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [spiderOrigKernel, Kernel.ofPMF_apply, natRatioPMF_toMeasure_singleton]

private def spiderOrigPotential (q : Fin 10 × Fin 10) : ℕ :=
  if spiderDepth q.1 + spiderDepth q.2 = 3 then
    if q.1 = 0 ∨ q.2 = 0 then 0 else if spiderBranch q.1 = spiderBranch q.2 then 1 else 4
  else 1

private def spiderTypeAInd (q : Fin 10 × Fin 10) : ℕ :=
  if spiderDepth q.1 + spiderDepth q.2 = 3 ∧ (q.1 = 0 ∨ q.2 = 0) then 1 else 0

/-- **Universal disproof of the `(3/4, 1/4)` center stationary marginal**: under *every*
invariant probability measure `s` of `spiderOrigKernel`,
`(s.map Prod.fst) {0} + (s.map Prod.snd) {0} = 1 / 4` (hence cannot equal `1 / 6 + 1 / 6`). -/
theorem spiderOrigKernel_center_marginal_sum (s : Measure (Fin 10 × Fin 10))
    [IsProbabilityMeasure s] (hinv : spiderOrigKernel.Invariant s) :
    (s.map Prod.fst) {0} + (s.map Prod.snd) {0} = (4 : ℝ≥0∞)⁻¹ := by
  have hinv_sum : ∀ q', ∑ q, s {q} * spiderOrigKernel q {q'} = s {q'} := fun q' ↦ by
    have h := Kernel.invariant_iff_singleton.mp hinv q'; rwa [tsum_fintype] at h
  have hinact : ∀ q' : Fin 10 × Fin 10, spiderTypeAInd q' = 0 → (q'.1 = 0 ∨ q'.2 = 0) →
      s {q'} = 0 := fun q' hA h0 ↦ by
    rw [← hinv_sum q']; refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hz : spiderStepNum 3 4 q q' = 0 := by revert q q' hA h0; simp_rw [Prod.forall]; decide
    simp [spiderOrigKernel_singleton, hz]
  have hcenter : ∑ q, s {q} * (spiderTypeAInd q : ℝ≥0∞) =
      (s.map Prod.fst) {0} + (s.map Prod.snd) {0} := by
    rw [measure_map_fst_singleton, measure_map_snd_singleton, Fintype.sum_prod_type]
    have hsp : ∀ x y : Fin 10, s {(x, y)} * (spiderTypeAInd (x, y) : ℝ≥0∞) =
        (if x = 0 then s {(0, y)} else 0) + (if y = 0 then s {(x, 0)} else 0) := fun x y ↦ by
      by_cases hA : spiderTypeAInd (x, y) = 0
      · rw [hA, Nat.cast_zero, mul_zero]
        by_cases hx : x = 0
        · subst hx; rw [hinact (0, y) hA (Or.inl rfl)]
          by_cases hy : y = 0
          · subst hy; simp [hinact (0, 0) hA (Or.inl rfl)]
          · simp [hy]
        · by_cases hy : y = 0
          · subst hy; rw [hinact (x, 0) hA (Or.inr rfl)]; simp [hx]
          · simp [hx, hy]
      · have h1 : spiderTypeAInd (x, y) = 1 ∧ ¬ (x = 0 ∧ y = 0) ∧ (x = 0 ∨ y = 0) := by
          revert x y hA; decide
        rcases h1 with ⟨he1, hnot, hx | hy⟩ <;> simp_all
    simp_rw [hsp, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
    · rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun y _ hy ↦ by simp [hy]) (by simp)]; simp
  have hpois : ∀ q : Fin 10 × Fin 10,
      (∑ q', spiderStepNum 3 4 q q' * spiderOrigPotential q') + 12 =
        12 * spiderOrigPotential q + 48 * spiderTypeAInd q := by
    intro q; revert q; rw [Prod.forall]; simp_rw [Fintype.sum_prod_type]; decide
  have hstep : ∀ q : Fin 10 × Fin 10,
      (∑ q', 12 * (s {q} * spiderOrigKernel q {q'} * (spiderOrigPotential q' : ℝ≥0∞))) +
        12 * s {q} = 12 * (s {q} * (spiderOrigPotential q : ℝ≥0∞)) +
        48 * (s {q} * (spiderTypeAInd q : ℝ≥0∞)) := fun q ↦ by
    have hp := congrArg (fun n : ℕ ↦ s {q} * (n : ℝ≥0∞)) (hpois q)
    have h12 : ∀ q', 12 * spiderOrigKernel q {q'} = (spiderStepNum 3 4 q q' : ℝ≥0∞) := fun q' ↦ by
      rw [spiderOrigKernel_singleton, Nat.cast_ofNat, mul_comm _ (12 : ℝ≥0∞)⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc (∑ q', 12 * (s {q} * spiderOrigKernel q {q'} * (spiderOrigPotential q' : ℝ≥0∞))) +
          12 * s {q}
        = s {q} *
            (((∑ q', spiderStepNum 3 4 q q' * spiderOrigPotential q') + 12 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_add, mul_add, Nat.cast_ofNat, mul_comm 12 (s {q}), Nat.cast_sum,
            Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Nat.cast_mul, ← h12 q']; ring
      _ = 12 * (s {q} * (spiderOrigPotential q : ℝ≥0∞)) +
          48 * (s {q} * (spiderTypeAInd q : ℝ≥0∞)) := by
          rw [hp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]; ring
  have hsum := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ hstep q
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, show ∑ q : Fin 10 × Fin 10, s {q} = 1 by simp, mul_one, hcenter,
    Finset.sum_comm] at hsum
  have hinv_pot : ∑ q', ∑ q, 12 * (s {q} * spiderOrigKernel q {q'} *
      (spiderOrigPotential q' : ℝ≥0∞)) = 12 * ∑ q', s {q'} * (spiderOrigPotential q' : ℝ≥0∞) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, hinv_sum q']
  rw [hinv_pot] at hsum
  have hfin : (12 : ℝ≥0∞) * ∑ q, s {q} * (spiderOrigPotential q : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr fun q _ ↦
      ENNReal.mul_ne_top (measure_ne_top s _) (ENNReal.natCast_ne_top _))
  have h48 : 48 * ((s.map Prod.fst) {0} + (s.map Prod.snd) {0}) = 12 :=
    (ENNReal.add_right_inj hfin).mp (by simpa [add_comm] using hsum.symm)
  rw [← one_mul ((s.map Prod.fst) {0} + _),
    ← ENNReal.inv_mul_cancel (a := 48) (by norm_num) (by norm_num), mul_assoc, h48,
    show (48 : ℝ≥0∞) = 12 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- No invariant probability measure of `spiderOrigKernel` gives both tokens the simple random
walk stationary distribution `(18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure`. -/
theorem not_exists_srw_marginals_spiderOrig :
    ¬ ∃ s : Measure (Fin 10 × Fin 10), IsProbabilityMeasure s ∧ spiderOrigKernel.Invariant s ∧
      s.map Prod.fst = (18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure ∧
      s.map Prod.snd = (18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure := by
  rintro ⟨s, hs, hinv, hfst, hsnd⟩
  have hsum := spiderOrigKernel_center_marginal_sum s hinv
  rw [hfst, hsnd, smul_apply, smul_eq_mul, spiderTree3.degreeMeasure_singleton,
    spiderTree3_degree_eq 0] at hsum
  have hfalse := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at hfalse
  norm_num [spiderDegList] at hfalse

private def spiderOrigStatNum (q : Fin 10 × Fin 10) : ℕ :=
  if spiderDepth q.1 + spiderDepth q.2 = 3 then
    if q.1 = 0 ∨ q.2 = 0 then 3 else if spiderBranch q.1 = spiderBranch q.2 then 1 else 4
  else 0

/-- Symmetric stationary probability measure of `spiderOrigKernel`. -/
noncomputable def spiderOrigMeasure : Measure (Fin 10 × Fin 10) :=
  (natRatioPMF spiderOrigStatNum 72 (by decide)
    (by rw [Fintype.sum_prod_type]; decide)).toMeasure

/-- `(spiderOrigMeasure, spiderOrigKernel)` is a stationary Markovian avoidance process whose two
marginals at center vertex `0` equal `1 / 8` (rather than `1 / 6`). -/
theorem spiderOrigMeasure_center_marginals :
    IsMarkovianAvoidanceProcess spiderOrigMeasure spiderOrigKernel ∧
      (spiderOrigMeasure.map Prod.fst) {0} = (8 : ℝ≥0∞)⁻¹ ∧
      (spiderOrigMeasure.map Prod.snd) {0} = (8 : ℝ≥0∞)⁻¹ := by
  have hs : ∀ q, spiderOrigMeasure {q} = (spiderOrigStatNum q : ℝ≥0∞) * ((72 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun q ↦ natRatioPMF_toMeasure_singleton _ 72 _ _ q
  have hsprob : IsProbabilityMeasure spiderOrigMeasure := by
    dsimp [spiderOrigMeasure]; infer_instance
  have hav : ∀ x y z : Fin 10,
      spiderOrigStatNum (x, y) = 0 ∨ spiderStepNum 3 4 (x, y) (y, z) = 0 := by decide
  refine ⟨(isMarkovianAvoidanceProcess_iff _ _).mpr ⟨hsprob,
    Kernel.invariant_iff_singleton.mpr fun q' ↦ ?_,
    fun x ↦ by rw [hs, show spiderOrigStatNum (x, x) = 0 by fin_cases x <;> decide]; simp,
    fun x y z hxy ↦ ?_⟩, ?_, ?_⟩
  · rw [tsum_fintype]; simp_rw [hs, spiderOrigKernel_singleton, natRatio_mul]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ x, spiderOrigStatNum x * spiderStepNum 3 4 x q') = 12 * spiderOrigStatNum q' by
        revert q'; rw [Prod.forall]; simp_rw [Fintype.sum_prod_type]; decide,
      show (72 * 12 : ℕ) = 12 * 72 by decide, natRatio_scale _ _ 12 (by decide)]
  · rcases hav x y z with h0 | h0
    · exact absurd (by simp [hs, h0]) hxy
    · simp [spiderOrigKernel_singleton, h0]
  · rw [measure_map_fst_singleton]; simp_rw [hs]; rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ y : Fin 10, spiderOrigStatNum (0, y)) = 9 * 1 by decide,
      show (72 : ℕ) = 9 * 8 by decide, natRatio_scale 1 8 9 (by decide)]; norm_num
  · rw [measure_map_snd_singleton]; simp_rw [hs]; rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ x : Fin 10, spiderOrigStatNum (x, 0)) = 9 * 1 by decide,
      show (72 : ℕ) = 9 * 8 by decide, natRatio_scale 1 8 9 (by decide)]; norm_num

private def spiderRepairedStatNum (q : Fin 10 × Fin 10) : ℕ :=
  if spiderDepth q.1 + spiderDepth q.2 = 3 then
    if q.1 = 0 ∨ q.2 = 0 then 6 else if spiderBranch q.1 = spiderBranch q.2 then 2 else 5
  else 0

/-- Repaired stationary distribution on `spiderTree3` (`1/18`, `1/54`, and `5/108`). -/
noncomputable def spiderRepairedMeasure : Measure (Fin 10 × Fin 10) :=
  (natRatioPMF spiderRepairedStatNum 108 (by decide)
    (by rw [Fintype.sum_prod_type]; decide)).toMeasure

/-- Repaired joint transition kernel on `spiderTree3` with distinct-branch weights `(3/5, 2/5)`.
-/
noncomputable def spiderRepairedKernel : Kernel (Fin 10 × Fin 10) (Fin 10 × Fin 10) :=
  Kernel.ofPMF fun q ↦ natRatioPMF (spiderStepNum 3 5 q) 15 (by decide)
    (by revert q; rw [Prod.forall]; simp_rw [Fintype.sum_prod_type]; decide)

/-- `spiderRepairedKernel` is a Markov kernel. -/
instance instIsMarkovKernelSpiderRepairedKernel : IsMarkovKernel spiderRepairedKernel := by
  dsimp [spiderRepairedKernel]; infer_instance

private theorem spiderRepairedMeasure_singleton (q : Fin 10 × Fin 10) :
    spiderRepairedMeasure {q} = (spiderRepairedStatNum q : ℝ≥0∞) * ((108 : ℕ) : ℝ≥0∞)⁻¹ :=
  natRatioPMF_toMeasure_singleton _ 108 _ _ q

private theorem spiderRepairedKernel_singleton (q q' : Fin 10 × Fin 10) :
    spiderRepairedKernel q {q'} = (spiderStepNum 3 5 q q' : ℝ≥0∞) * ((15 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [spiderRepairedKernel, Kernel.ofPMF_apply, natRatioPMF_toMeasure_singleton]

/-- `(spiderRepairedMeasure, spiderRepairedKernel)` is a stationary Markovian avoidance process.
-/
theorem isMarkovianAvoidanceProcess_spiderRepaired :
    IsMarkovianAvoidanceProcess spiderRepairedMeasure spiderRepairedKernel := by
  have hsprob : IsProbabilityMeasure spiderRepairedMeasure := by
    dsimp [spiderRepairedMeasure]; infer_instance
  have hav : ∀ x y z : Fin 10,
      spiderRepairedStatNum (x, y) = 0 ∨ spiderStepNum 3 5 (x, y) (y, z) = 0 := by decide
  rw [isMarkovianAvoidanceProcess_iff]
  refine ⟨hsprob, Kernel.invariant_iff_singleton.mpr fun q' ↦ ?_,
    fun x ↦ by rw [spiderRepairedMeasure_singleton,
      show spiderRepairedStatNum (x, x) = 0 by fin_cases x <;> decide]; simp,
    fun x y z hxy ↦ ?_⟩
  · rw [tsum_fintype]
    simp_rw [spiderRepairedMeasure_singleton, spiderRepairedKernel_singleton, natRatio_mul]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ q, spiderRepairedStatNum q * spiderStepNum 3 5 q q') =
          15 * spiderRepairedStatNum q' by
        revert q'; rw [Prod.forall]; simp_rw [Fintype.sum_prod_type]; decide,
      show (108 * 15 : ℕ) = 15 * 108 by decide, natRatio_scale _ _ 15 (by decide)]
  · rcases hav x y z with h0 | h0
    · exact absurd (by simp [spiderRepairedMeasure_singleton, h0]) hxy
    · simp [spiderRepairedKernel_singleton, h0]

/-- Both coordinate marginals of `spiderRepairedMeasure` equal
`(18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure`. -/
theorem spiderRepaired_stationary_marginals :
    spiderRepairedMeasure.map Prod.fst = (18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure ∧
      spiderRepairedMeasure.map Prod.snd = (18 : ℝ≥0∞)⁻¹ • spiderTree3.degreeMeasure := by
  constructor <;> refine Measure.ext_of_singleton fun v ↦ ?_
  · rw [measure_map_fst_singleton, smul_apply, smul_eq_mul, spiderTree3.degreeMeasure_singleton,
      spiderTree3_degree_eq]
    simp_rw [spiderRepairedMeasure_singleton]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ y : Fin 10, spiderRepairedStatNum (v, y)) = 6 * spiderDegList v by
        fin_cases v <;> decide,
      show (108 : ℕ) = 6 * 18 by decide, natRatio_scale _ 18 6 (by decide), mul_comm]; norm_num
  · rw [measure_map_snd_singleton, smul_apply, smul_eq_mul, spiderTree3.degreeMeasure_singleton,
      spiderTree3_degree_eq]
    simp_rw [spiderRepairedMeasure_singleton]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ x : Fin 10, spiderRepairedStatNum (x, v)) = 6 * spiderDegList v by
        fin_cases v <;> decide,
      show (108 : ℕ) = 6 * 18 by decide, natRatio_scale _ 18 6 (by decide), mul_comm]; norm_num

private theorem spiderStepNum_row_sum (x x' : Fin 10) :
    ∑ y : Fin 10, ∑ y' : Fin 10,
        spiderRepairedStatNum (x, y) * spiderStepNum 3 5 (x, y) (x', y') =
      90 * (if spiderAdjB x x' = true then 1 else 0) := by
  revert x x'; decide

/-- At every time `t : ℕ`, the one-step pair distribution `(fstCoord t, fstCoord (t + 1))` under
`markovChainLaw spiderRepairedMeasure spiderRepairedKernel` matches `spiderTree3.srwKernel`. -/
theorem spiderRepaired_pair_succ_fstCoord (t : ℕ) :
    (markovChainLaw spiderRepairedMeasure spiderRepairedKernel).map
        (fun ω ↦ (fstCoord t ω, fstCoord (t + 1) ω)) =
      (spiderRepairedMeasure.map Prod.fst) ⊗ₘ spiderTree3.srwKernel spiderTree3_degree_pos := by
  rcases (isMarkovianAvoidanceProcess_iff _ _).mp isMarkovianAvoidanceProcess_spiderRepaired with
    ⟨hsprob, hinv, _⟩
  have hcomp : (fun ω : ℕ → Fin 10 × Fin 10 ↦ (fstCoord t ω, fstCoord (t + 1) ω)) =
      (fun p : (Fin 10 × Fin 10) × (Fin 10 × Fin 10) ↦ (p.1.1, p.2.1)) ∘
        (fun ω ↦ (ω t, ω (t + 1))) := by funext ω; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), markovChainLaw_map_pair_succ,
    markovChainLaw_map_eval_of_invariant hinv t]
  refine Measure.ext_of_singleton fun ⟨x, x'⟩ ↦ ?_
  let A : Set ((Fin 10 × Fin 10) × (Fin 10 × Fin 10)) :=
    (fun p : (Fin 10 × Fin 10) × (Fin 10 × Fin 10) ↦ (p.1.1, p.2.1)) ⁻¹' {(x, x')}
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    ← Measure.tsum_indicator_apply_singleton _ A A.to_countable.measurableSet, tsum_fintype,
    Fintype.sum_prod_type]
  have hpair : ∀ q q' : Fin 10 × Fin 10,
      (spiderRepairedMeasure ⊗ₘ spiderRepairedKernel) {(q, q')} =
        ((spiderRepairedStatNum q * spiderStepNum 3 5 q q' : ℕ) : ℝ≥0∞) *
          ((108 * 15 : ℕ) : ℝ≥0∞)⁻¹ := fun q q' ↦ by
    rw [show ({(q, q')} : Set _) = {q} ×ˢ {q'} by ext; simp [Prod.ext_iff],
      Measure.compProd_apply_prod (measurableSet_singleton q) (measurableSet_singleton q'),
      lintegral_singleton, mul_comm, spiderRepairedMeasure_singleton,
      spiderRepairedKernel_singleton, natRatio_mul]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · have hinner : ∀ y : Fin 10,
        ∑ x2 : Fin 10, ∑ y' : Fin 10,
          A.indicator (fun p ↦ (spiderRepairedMeasure ⊗ₘ spiderRepairedKernel) {p})
            ((x, y), (x2, y')) =
        ∑ y' : Fin 10, ((spiderRepairedStatNum (x, y) * spiderStepNum 3 5 (x, y) (x', y') : ℕ) :
          ℝ≥0∞) * ((108 * 15 : ℕ) : ℝ≥0∞)⁻¹ := fun y ↦ by
      rw [Finset.sum_eq_single x']
      · exact Finset.sum_congr rfl fun y' _ ↦ by
          rw [Set.indicator_of_mem (rfl : ((x, y), (x', y')) ∈ A), hpair]
      · intro z _ hz; exact Finset.sum_eq_zero fun y' _ ↦
          Set.indicator_of_notMem (fun (h : (x, z) = (x, x')) ↦ hz (Prod.mk.inj h).2) _
      · intro h; exact absurd (Finset.mem_univ x') h
    simp_rw [hinner, ← Finset.sum_mul, ← Nat.cast_sum, spiderStepNum_row_sum]
    rw [show ({(x, x')} : Set (Fin 10 × Fin 10)) = {x} ×ˢ {x'} by ext; simp [Prod.ext_iff],
      Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton x'),
      lintegral_singleton, spiderRepaired_stationary_marginals.1, smul_apply, smul_eq_mul,
      spiderTree3.degreeMeasure_singleton,
      show (108 * 15 : ℕ) = 90 * 18 by decide, natRatio_scale _ 18 90 (by decide)]
    by_cases hadj : spiderTree3.Adj x x'
    · rw [ite_eq_left (spiderTree3_adj_iff x x' |>.mp hadj),
        spiderTree3.srwKernel_apply_singleton_of_adj spiderTree3_degree_pos hadj]
      have hd : (spiderTree3.degree x : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (spiderTree3_degree_pos x).ne'
      rw [Nat.cast_one, one_mul, Nat.cast_ofNat, mul_left_comm,
        ENNReal.inv_mul_cancel hd (ENNReal.natCast_ne_top _), mul_one]
    · rw [ite_eq_right (fun h ↦ hadj ((spiderTree3_adj_iff x x').mpr h)),
        spiderTree3.srwKernel_apply_singleton_of_not_adj spiderTree3_degree_pos hadj]; simp
  · intro z _ hz
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z' _ ↦ Finset.sum_eq_zero
      fun y' _ ↦ Set.indicator_of_notMem (fun h : (z, z') = (x, x') ↦ hz (Prod.mk.inj h).1) _
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **History correlation on `spiderTree3`**: `![3, 2, 1]` has probability `1 / 45` (vs. `1 / 36`
for SRW) and `![3, 2, 1, 2]` has probability `1 / 75 = (1 / 45) * (3 / 5)` (`3 / 5 ≠ 1 / 2`). -/
theorem spiderRepaired_prefixLaw_three_four :
    prefixLaw (markovChainLaw spiderRepairedMeasure spiderRepairedKernel) fstCoord 3
        {![3, 2, 1]} = (45 : ℝ≥0∞)⁻¹ ∧
      prefixLaw (markovChainLaw spiderRepairedMeasure spiderRepairedKernel) fstCoord 4
        {![3, 2, 1, 2]} = (75 : ℝ≥0∞)⁻¹ := by
  have hz3 : ∀ y0 y1 y2 : Fin 10, (y0 = 0 ∧ y1 = 4 ∧ y2 = 5) ∨ (y0 = 0 ∧ y1 = 7 ∧ y2 = 8) ∨
      spiderRepairedStatNum (3, y0) * (spiderStepNum 3 5 (3, y0) (2, y1) *
        spiderStepNum 3 5 (2, y1) (1, y2)) = 0 := by decide
  have hz4a : ∀ y3 : Fin 10, y3 = 4 ∨ spiderStepNum 3 5 (1, 5) (2, y3) = 0 := by decide
  have hz4b : ∀ y3 : Fin 10, y3 = 7 ∨ spiderStepNum 3 5 (1, 8) (2, y3) = 0 := by decide
  constructor
  · rw [prefixLaw_fstCoord_singleton, tsum_fintype]
    let S3 : Finset (Fin 3 → Fin 10) := {![0, 4, 5], ![0, 7, 8]}
    rw [← Finset.sum_subset (Finset.subset_univ S3)]
    · rw [Finset.sum_pair (fun h ↦ by have := congrFun h 1; norm_num at this)]
      simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        Matrix.cons_val, spiderRepairedMeasure_singleton, spiderRepairedKernel_singleton,
        natRatio_mul]
      rw [show spiderRepairedStatNum (3, 0) * (spiderStepNum 3 5 (3, 0) (2, 4) *
          spiderStepNum 3 5 (2, 4) (1, 5)) = 270 by decide,
        show spiderRepairedStatNum (3, 0) * (spiderStepNum 3 5 (3, 0) (2, 7) *
          spiderStepNum 3 5 (2, 7) (1, 8)) = 270 by decide,
        ← add_mul, show ((270 : ℕ) : ℝ≥0∞) + (270 : ℕ) = ((540 * 1 : ℕ) : ℝ≥0∞) by norm_num,
        show (108 * (15 * 15) : ℕ) = 540 * 45 by decide, natRatio_scale 1 45 540 (by decide)]
      norm_num
    · intro ys _ hys
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hys
      simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        Matrix.cons_val, spiderRepairedMeasure_singleton, spiderRepairedKernel_singleton,
        natRatio_mul]
      rcases hz3 (ys 0) (ys 1) (ys 2) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | hzero
      · exact absurd (by ext i; fin_cases i <;> simp [h0, h1, h2]) hys.1
      · exact absurd (by ext i; fin_cases i <;> simp [h0, h1, h2]) hys.2
      · simp [hzero]
  · rw [prefixLaw_fstCoord_singleton, tsum_fintype]
    let S4 : Finset (Fin 4 → Fin 10) := {![0, 4, 5, 4], ![0, 7, 8, 7]}
    have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
    have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    rw [← Finset.sum_subset (Finset.subset_univ S4)]
    · rw [Finset.sum_pair (fun h ↦ by have := congrFun h 1; norm_num at this)]
      simp only [Fin.prod_univ_three, hc2, hs2, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
        Fin.succ_one_eq_two, Matrix.cons_val, spiderRepairedMeasure_singleton,
        spiderRepairedKernel_singleton, natRatio_mul]
      rw [show spiderRepairedStatNum (3, 0) * (spiderStepNum 3 5 (3, 0) (2, 4) *
            spiderStepNum 3 5 (2, 4) (1, 5) * spiderStepNum 3 5 (1, 5) (2, 4)) = 2430 by decide,
        show spiderRepairedStatNum (3, 0) * (spiderStepNum 3 5 (3, 0) (2, 7) *
            spiderStepNum 3 5 (2, 7) (1, 8) * spiderStepNum 3 5 (1, 8) (2, 7)) = 2430 by decide,
        ← add_mul, show ((2430 : ℕ) : ℝ≥0∞) + (2430 : ℕ) = ((4860 * 1 : ℕ) : ℝ≥0∞) by norm_num,
        show (108 * (15 * 15 * 15) : ℕ) = 4860 * 75 by decide,
        natRatio_scale 1 75 4860 (by decide)]
      norm_num
    · intro ys _ hys
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hys
      simp only [Fin.prod_univ_three, hc2, hs2, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
        Fin.succ_one_eq_two, Matrix.cons_val, spiderRepairedMeasure_singleton,
        spiderRepairedKernel_singleton, natRatio_mul]
      rcases hz3 (ys 0) (ys 1) (ys 2) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | hzero
      · rcases hz4a (ys 3) with h3 | hz4
        · exact absurd (by ext i; fin_cases i <;> simp [h0, h1, h2, h3]) hys.1
        · simp [h2, hz4]
      · rcases hz4b (ys 3) with h3 | hz4
        · exact absurd (by ext i; fin_cases i <;> simp [h0, h1, h2, h3]) hys.2
        · simp [h2, hz4]
      · have hprod : spiderRepairedStatNum (3, ys 0) * (spiderStepNum 3 5 (3, ys 0) (2, ys 1) *
            spiderStepNum 3 5 (2, ys 1) (1, ys 2) *
            spiderStepNum 3 5 (1, ys 2) (2, ys 3)) = 0 := by
          calc _ = (spiderRepairedStatNum (3, ys 0) * (spiderStepNum 3 5 (3, ys 0) (2, ys 1) *
              spiderStepNum 3 5 (2, ys 1) (1, ys 2))) *
              spiderStepNum 3 5 (1, ys 2) (2, ys 3) := by ring
            _ = 0 := by rw [hzero, zero_mul]
        simp [hprod]

/-- `fstCoord` under `markovChainLaw spiderRepairedMeasure spiderRepairedKernel` is not a Markov
chain for `spiderTree3.srwKernel`. -/
theorem not_isMarkovChainWithKernel_spiderRepaired :
    ¬ IsMarkovChainWithKernel (markovChainLaw spiderRepairedMeasure spiderRepairedKernel)
      (spiderTree3.srwKernel spiderTree3_degree_pos) fstCoord := by
  intro hmc
  have hsprob : IsProbabilityMeasure spiderRepairedMeasure :=
    ((isMarkovianAvoidanceProcess_iff _ _).mp isMarkovianAvoidanceProcess_spiderRepaired).1
  rcases (isMarkovChainWithKernel_iff _ _ _).mp hmc with ⟨hX, hlaw⟩
  rw [markovChainLaw_map_fstCoord_zero] at hlaw
  have hfst_prob : IsProbabilityMeasure (spiderRepairedMeasure.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hsprob
  have h3 := (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (spiderRepairedMeasure.map Prod.fst) (spiderTree3.srwKernel spiderTree3_degree_pos)
    (fun n ↦ (hX n).aemeasurable)).mp hlaw 2 ![3, 2, 1]
  have hadj32 : spiderTree3.Adj 3 2 := (spiderTree3_adj_iff 3 2).mpr rfl
  have hadj21 : spiderTree3.Adj 2 1 := (spiderTree3_adj_iff 2 1).mpr rfl
  rw [spiderRepaired_prefixLaw_three_four.1, spiderRepaired_stationary_marginals.1] at h3
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val, smul_apply, smul_eq_mul, spiderTree3.degreeMeasure_singleton] at h3
  rw [spiderTree3.srwKernel_apply_singleton_of_adj spiderTree3_degree_pos hadj32,
    spiderTree3.srwKernel_apply_singleton_of_adj spiderTree3_degree_pos hadj21,
    spiderTree3_degree_eq 3, spiderTree3_degree_eq 2] at h3
  norm_num [spiderDegList] at h3
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h3; norm_num at h3

/-- `(spiderRepairedMeasure, spiderRepairedKernel)` is not a Markovian avoidance coupling of
simple random walks on `spiderTree3`. -/
theorem not_isSRWMarkovianAvoidanceCoupling_spiderRepaired :
    ¬ IsSRWMarkovianAvoidanceCoupling spiderTree3 spiderTree3_degree_pos
      spiderRepairedMeasure spiderRepairedKernel := by
  rw [isSRWMarkovianAvoidanceCoupling_iff, isMarkovianAvoidanceCoupling_iff,
    isCouplingOfKernels_iff]
  exact fun ⟨_, _, hX, _⟩ ↦ not_isMarkovChainWithKernel_spiderRepaired hX

end Papers.arxiv_1610_03418
