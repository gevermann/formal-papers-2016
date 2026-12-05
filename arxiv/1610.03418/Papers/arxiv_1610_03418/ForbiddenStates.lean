module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1610_03418.SRWUniform
public import TauCeti.Combinatorics.Network.Hoffman

import Mathlib.Combinatorics.Hall.Finite

/-!
# Forbidden States and Integer Network Flow Characterization

Section 7 of Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random Walks*
(`arXiv:1610.03418v1`), characterizing finite graphs admitting a uniform avoidance coupling via
the inductive forbidden-state closure and an integer maximum-flow test under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1610_03418.IsForbiddenState`, `Papers.arxiv_1610_03418.forbiddenStates`:
  semantic forbidden pairs assigned zero stationary mass in every uniform avoidance coupling.
* `Papers.arxiv_1610_03418.HasAllowedStepCoupling`,
  `Papers.arxiv_1610_03418.hasAllowedStepCoupling_iff_exists_pmf`,
  `Papers.arxiv_1610_03418.hasAllowedStepCoupling_iff_hall`,
  `Papers.arxiv_1610_03418.hasAllowedStepCoupling_iff_exists_neighborSet_equiv`: one-step test
  outside `F'` and step-`PMF`, weighted Hall, and equal-degree bijection equivalences.
* `Papers.arxiv_1610_03418.forbiddenGen`, `Papers.arxiv_1610_03418.forbiddenClosure`,
  `Papers.arxiv_1610_03418.forbiddenClosure_subset_forbiddenStates`,
  `Papers.arxiv_1610_03418.admitsUniformSRWAvoidanceCoupling_iff_forbiddenClosure_ne_univ`,
  `Papers.arxiv_1610_03418.forbiddenClosure_eq_univ_of_isTree`: generations `F_i`, closure `F`,
  soundness, completeness, and tree elimination.
* `Papers.arxiv_1610_03418.forbiddenGenFinset`, `Papers.arxiv_1610_03418.stepFlowCapacity`,
  `Papers.arxiv_1610_03418.hasAllowedStepCoupling_iff_exists_maxFlow_val_eq_lcm`,
  `Papers.arxiv_1610_03418.shortestAugmentation_steps_le_lcm`: `Finset` generations, `lcm`
  integer flow network, and polynomial-time augmentation and round bounds.

## Source correspondence

* `uac2.tex:607-612`: `IsForbiddenState`, `forbiddenStates`, `isForbiddenState_diag`,
  `isForbiddenState_of_adj`.
* `uac2.tex:618-628`: `HasAllowedStepCoupling`, `forbiddenGen`, `forbiddenClosure`,
  `mem_forbiddenGen_one_of_degree_eq_one`.
* `uac2.tex:630-642`: `forbiddenClosure_subset_forbiddenStates`,
  `forbiddenClosure_eq_univ_of_isTree`,
  `admitsUniformSRWAvoidanceCoupling_iff_forbiddenClosure_ne_univ`.
* `uac2.tex:644-660`: `forbiddenGenFinset`, `stepFlowCapacity`,
  `hasAllowedStepCoupling_iff_exists_maxFlow_val_eq_lcm`, `shortestAugmentation_steps_le_lcm`,
  `exists_shortestAugmentation_chain_le_lcm`, `forbiddenClosure_eq_forbiddenGen_choose_sub_edges`,
  `cycleGraph8_zero_four_erratum_counterexample`, `forbiddenClosure_eq_univ_of_exists_forall_mem`,
  `forbiddenGen_one_eq_univ_of_exists_degree_eq_card_sub_one`,
  `forbiddenClosure_eq_univ_of_exists_degree_eq_card_sub_one`.

## Formalization notes

* `uac2.tex:651`: step 3 places internal arcs on pairs in `N(x) × N(y)` "currently in
  `\mathcal{F}'`", whereas `uac2.tex:623` places arcs on `(x', y') ∉ F_i`. On `cycleGraph 8` at
  `(0, 4)`, `(0, 4)` is not forbidden yet `N(0) × N(4)` is disjoint from `F₀`, so arcs in `F₀`
  give max flow `0 < 2` while arcs outside `F₀` give `2`
  (`cycleGraph8_zero_four_erratum_counterexample`).
* `uac2.tex:655`: for `N = n.choose 2 - m`, `∑_{i=0}^N (N - i) = N * (N + 1) / 2` ends with
  `= O(n^2)`; when `m = O(n)` it is `Θ(n^4)` (`sum_range_sub_eq_mul_div_two`), still polynomial.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section SemanticForbidden
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A pair `p` is a *forbidden state* for `G` if every UAC `(s, T)` on `G` assigns `s {p} = 0`. -/
def IsForbiddenState (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) : Prop :=
  ∀ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V)) (T : Kernel (V × V) (V × V)),
    IsMarkovKernel T → IsUniformSRWAvoidanceCoupling G hdeg s T → s {p} = 0

theorem isForbiddenState_def (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    IsForbiddenState G p = ∀ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
      (T : Kernel (V × V) (V × V)), IsMarkovKernel T →
        IsUniformSRWAvoidanceCoupling G hdeg s T → s {p} = 0 := by rfl

@[simp] theorem isForbiddenState_iff (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    IsForbiddenState G p ↔ ∀ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
      (T : Kernel (V × V) (V × V)), IsMarkovKernel T →
        IsUniformSRWAvoidanceCoupling G hdeg s T → s {p} = 0 := Iff.rfl

/-- The set of all semantic forbidden states of `G`. -/
def forbiddenStates (G : SimpleGraph V) [G.LocallyFinite] : Set (V × V) :=
  {p | IsForbiddenState G p}

theorem forbiddenStates_def (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenStates G = {p | IsForbiddenState G p} := by rfl

@[simp] theorem mem_forbiddenStates_iff (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    p ∈ forbiddenStates G ↔ IsForbiddenState G p := Iff.rfl

/-- Every diagonal pair `(x, x)` is a forbidden state. -/
theorem isForbiddenState_diag (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    IsForbiddenState G (x, x) := fun _ _ _ _ h ↦
  by_contra fun hne ↦ h.ne_of_measure_ne_zero hne rfl

/-- Every adjacent vertex pair `(x, y)` is a forbidden state. -/
theorem isForbiddenState_of_adj {G : SimpleGraph V} [G.LocallyFinite] {x y : V}
    (hadj : G.Adj x y) : IsForbiddenState G (x, y) := fun _ _ _ _ h ↦
  by_contra fun hne ↦ h.not_adj_of_measure_ne_zero hne hadj

/-- All pairs of `G` are forbidden iff `G` admits no uniform avoidance coupling. -/
theorem forbiddenStates_eq_univ_iff_not_admits (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenStates G = Set.univ ↔ ¬ AdmitsUniformSRWAvoidanceCoupling G := by
  rw [Set.eq_univ_iff_forall, admitsUniformSRWAvoidanceCoupling_iff]
  simp only [mem_forbiddenStates_iff, isForbiddenState_iff]
  refine ⟨fun hall ⟨hdeg, s, T, hT, h⟩ ↦ ?_, fun hn _ hd s T hT h ↦ (hn ⟨hd, s, T, hT, h⟩).elim⟩
  have := ((isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess).1
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ p : V × V, s {p} ≠ 0 by simp)
  exact hp (hall p hdeg s T hT h)

end SemanticForbidden

section StepCoupling
variable {V : Type*}

/-- Local one-step coupling test for `p = (x, y)` outside `F'` with uniform neighbor marginals. -/
def HasAllowedStepCoupling (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Set (V × V)) (p : V × V) : Prop :=
  0 < G.degree p.1 ∧ 0 < G.degree p.2 ∧ ∃ f : G.neighborSet p.1 → G.neighborSet p.2 → ℝ,
    TauCeti.IsEdgeSupportedCoupling
      (fun (u : G.neighborSet p.1) (v : G.neighborSet p.2) ↦ ((u : V), (v : V)) ∉ F')
      (fun _ ↦ (G.degree p.1 : ℝ)⁻¹) (fun _ ↦ (G.degree p.2 : ℝ)⁻¹) f

theorem hasAllowedStepCoupling_def (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Set (V × V)) (p : V × V) : HasAllowedStepCoupling G F' p =
      (0 < G.degree p.1 ∧ 0 < G.degree p.2 ∧ ∃ f : G.neighborSet p.1 → G.neighborSet p.2 → ℝ,
        TauCeti.IsEdgeSupportedCoupling
          (fun (u : G.neighborSet p.1) (v : G.neighborSet p.2) ↦ ((u : V), (v : V)) ∉ F')
          (fun _ ↦ (G.degree p.1 : ℝ)⁻¹) (fun _ ↦ (G.degree p.2 : ℝ)⁻¹) f) := by rfl

@[simp] theorem hasAllowedStepCoupling_iff (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Set (V × V)) (p : V × V) : HasAllowedStepCoupling G F' p ↔
      0 < G.degree p.1 ∧ 0 < G.degree p.2 ∧ ∃ f : G.neighborSet p.1 → G.neighborSet p.2 → ℝ,
        TauCeti.IsEdgeSupportedCoupling
          (fun (u : G.neighborSet p.1) (v : G.neighborSet p.2) ↦ ((u : V), (v : V)) ∉ F')
          (fun _ ↦ (G.degree p.1 : ℝ)⁻¹) (fun _ ↦ (G.degree p.2 : ℝ)⁻¹) f := Iff.rfl

/-- Shrinking the forbidden set `F'` preserves `HasAllowedStepCoupling`. -/
theorem HasAllowedStepCoupling.anti {G : SimpleGraph V} [G.LocallyFinite] {F₁ F₂ : Set (V × V)}
    (hF : F₁ ⊆ F₂) {p : V × V} (hp : HasAllowedStepCoupling G F₂ p) :
    HasAllowedStepCoupling G F₁ p := by
  rcases (hasAllowedStepCoupling_iff G F₂ p).mp hp with ⟨hx, hy, f, hf⟩
  exact (hasAllowedStepCoupling_iff G F₁ p).mpr ⟨hx, hy, f, hf.mono_rel fun _ _ h h1 ↦ h (hF h1)⟩

/-- When `F'` is symmetric under `Prod.swap`, `HasAllowedStepCoupling G F'` is also symmetric. -/
theorem hasAllowedStepCoupling_swap_iff (G : SimpleGraph V) [G.LocallyFinite] {F' : Set (V × V)}
    (hF : ∀ q : V × V, q.swap ∈ F' ↔ q ∈ F') (p : V × V) :
    HasAllowedStepCoupling G F' p.swap ↔ HasAllowedStepCoupling G F' p := by
  suffices ∀ q : V × V, HasAllowedStepCoupling G F' q → HasAllowedStepCoupling G F' q.swap from
    ⟨fun h ↦ by simpa using this p.swap h, this p⟩
  rintro ⟨x, y⟩ h; rcases (hasAllowedStepCoupling_iff G F' (x, y)).mp h with ⟨hx, hy, f, hf⟩
  exact (hasAllowedStepCoupling_iff G F' (y, x)).mpr
    ⟨hy, hx, Function.swap f, hf.symm.mono_rel fun v u hvu hm ↦ hvu ((hF (u, v)).mp hm)⟩

private theorem sum_neighborSet_inv_degree (G : SimpleGraph V) [G.LocallyFinite] {x : V}
    (hx : 0 < G.degree x) : (∑ _ : G.neighborSet x, (G.degree x : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hx.ne')]

private theorem map_ofFintype_fst_eq_srwPMF {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {a b : V} (g : G.neighborSet a → G.neighborSet b → ℝ)
    (hg0 : ∀ u v, 0 ≤ g u v) (hgsum : ∀ u, ∑ v, g u v = (G.degree a : ℝ)⁻¹)
    (hgtot : ∑ uv : G.neighborSet a × G.neighborSet b, ENNReal.ofReal (g uv.1 uv.2) = 1) :
    (PMF.ofFintype (fun uv : G.neighborSet a × G.neighborSet b ↦ ENNReal.ofReal (g uv.1 uv.2))
      hgtot).map (fun uv ↦ (uv.1 : V)) = G.srwPMF hdeg a := by
  classical
  ext u; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, G.srwPMF_apply]
  by_cases hu : G.Adj a u
  · rw [ite_eq_left hu, Finset.sum_eq_single ⟨u, (G.mem_neighborSet a u).mpr hu⟩
      (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h : u = _ ↦
        hne (Subtype.ext h.symm)) (by simp)]
    simp [← ENNReal.ofReal_sum_of_nonneg fun v' _ ↦ hg0 _ v', hgsum _,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (hdeg a))]
  · rw [ite_eq_right hu]; exact Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right fun h : u = u' ↦ hu (h ▸ u'.2)

private theorem sum_neighborSet_toReal_eq {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (q' : PMF (V × V)) {z₁ z₂ : V}
    (h2 : ∀ p : V × V, q' p ≠ 0 → G.Adj z₂ p.2) (hm : q'.map Prod.fst = G.srwPMF hdeg z₁)
    (u : G.neighborSet z₁) :
    (∑ v : G.neighborSet z₂, (q' (u, v)).toReal) = (G.degree z₁ : ℝ)⁻¹ := by
  classical
  let emb : G.neighborSet z₂ ↪ V × V :=
    ⟨fun v ↦ (u.1, v.1), fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2⟩
  have hmu := congrArg (fun m : PMF V ↦ (m u.1).toReal) hm
  rw [PMF.map_apply, G.srwPMF_apply_of_adj hdeg u.2, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    tsum_eq_sum (s := Finset.univ.map emb)] at hmu
  · rw [Finset.sum_map] at hmu
    have hterm : ∀ v : G.neighborSet z₂,
        (if (u : V) = (emb v).1 then q' (emb v) else 0) = q' (u.1, v.1) :=
      fun _ ↦ ite_eq_left rfl
    simp_rw [hterm] at hmu
    rwa [← ENNReal.toReal_sum fun (_ : G.neighborSet z₂) _ ↦ q'.apply_ne_top _]
  · rintro ⟨u', v'⟩ hp; by_cases heq : u.1 = u'
    · subst heq; rw [ite_eq_left rfl]; by_contra hne
      exact hp (Finset.mem_map.mpr ⟨⟨v', h2 (u.1, v') hne⟩, Finset.mem_univ _, rfl⟩)
    · exact ite_eq_right heq

/-- Equivalence between `HasAllowedStepCoupling G F' (x, y)` and a step `PMF` on `V × V` supported
on neighbor pairs outside `F'` with simple random walk marginals. -/
theorem hasAllowedStepCoupling_iff_exists_pmf (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (F' : Set (V × V)) (x y : V) :
    HasAllowedStepCoupling G F' (x, y) ↔ ∃ q : PMF (V × V),
      (∀ u v, q (u, v) ≠ 0 → G.Adj x u ∧ G.Adj y v ∧ (u, v) ∉ F') ∧
      q.map Prod.fst = G.srwPMF hdeg x ∧ q.map Prod.snd = G.srwPMF hdeg y := by
  classical
  rw [hasAllowedStepCoupling_iff]; constructor
  · rintro ⟨_, _, f, hf⟩
    have htot : ∑ uv : G.neighborSet x × G.neighborSet y, ENNReal.ofReal (f uv.1 uv.2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun uv _ ↦ hf.nonneg uv.1 uv.2, Fintype.sum_prod_type,
        hf.sum_sum_eq_sum_left, sum_neighborSet_inv_degree G (hdeg x), ENNReal.ofReal_one]
    have htot' : ∑ vu : G.neighborSet y × G.neighborSet x,
        ENNReal.ofReal (Function.swap f vu.1 vu.2) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; simpa [Fintype.sum_prod_type] using htot
    let q₀ := PMF.ofFintype
      (fun uv : G.neighborSet x × G.neighborSet y ↦ ENNReal.ofReal (f uv.1 uv.2)) htot
    refine ⟨q₀.map (fun uv ↦ (uv.1.1, uv.2.1)), fun u v hne ↦ ?_,
      by rw [PMF.map_comp]; exact map_ofFintype_fst_eq_srwPMF hdeg f hf.nonneg hf.sum_right htot,
      (show (q₀.map (fun uv ↦ (uv.1.1, uv.2.1))).map Prod.snd =
          (PMF.ofFintype (fun vu : G.neighborSet y × G.neighborSet x ↦
            ENNReal.ofReal (Function.swap f vu.1 vu.2)) htot').map (fun vu ↦ (vu.1 : V)) by
        ext v; rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
          Fintype.sum_prod_type_right, Fintype.sum_prod_type]; rfl).trans
        (map_ofFintype_fst_eq_srwPMF hdeg (Function.swap f) (fun _ _ ↦ hf.nonneg _ _)
          hf.sum_left htot')⟩
    rw [PMF.map_apply, tsum_fintype] at hne
    obtain ⟨⟨u', v'⟩, _, huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [ne_eq, ite_eq_right_iff, not_forall, Prod.ext_iff, q₀, PMF.ofFintype_apply,
      ENNReal.ofReal_eq_zero, not_le] at huv
    rcases huv with ⟨⟨rfl, rfl⟩, hpos⟩
    exact ⟨u'.2, v'.2, fun hm ↦ lt_irrefl 0 (hf.eq_zero_of_not_rel (not_not.mpr hm) ▸ hpos)⟩
  · rintro ⟨q, hsupp, hfst, hsnd⟩
    have hsw : ∀ u v, (q.map Prod.swap) (u, v) = q (v, u) := fun u v ↦ by
      rw [PMF.map_apply, tsum_eq_single (v, u)]
      · exact ite_eq_left rfl
      · rintro ⟨a, b⟩ h; exact ite_eq_right fun he ↦ h (by cases he; rfl)
    refine ⟨hdeg x, hdeg y, fun u v ↦ (q (u, v)).toReal, fun _ _ ↦ ENNReal.toReal_nonneg,
      fun u v hn ↦ by simp [show q (u, v) = 0 from by_contra fun hne ↦ (hsupp u v hne).2.2
        (of_not_not hn)],
      fun u ↦ sum_neighborSet_toReal_eq hdeg q (fun p hp ↦ (hsupp p.1 p.2 hp).2.1) hfst u,
      fun v ↦ by
        have hswap_fst : (q.map Prod.swap).map Prod.fst = G.srwPMF hdeg y := by
          rw [PMF.map_comp]; exact hsnd
        simpa [hsw] using sum_neighborSet_toReal_eq hdeg (q.map Prod.swap)
          (fun p hp ↦ (hsupp p.2 p.1 (by rwa [← hsw p.1 p.2])).1) hswap_fst v⟩

/-- Closed-pair weighted Hall characterization of `HasAllowedStepCoupling`. -/
theorem hasAllowedStepCoupling_iff_forall_finset_le
    (G : SimpleGraph V) [G.LocallyFinite] (F' : Set (V × V)) (x y : V) :
    HasAllowedStepCoupling G F' (x, y) ↔ 0 < G.degree x ∧ 0 < G.degree y ∧
      ∀ A ⊆ G.neighborFinset x, ∀ B ⊆ G.neighborFinset y,
        (∀ u ∈ A, ∀ v ∈ G.neighborFinset y, (u, v) ∉ F' → v ∈ B) →
          A.card * G.degree y ≤ B.card * G.degree x := by
  classical
  rw [hasAllowedStepCoupling_iff]; refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  rw [TauCeti.exists_isEdgeSupportedCoupling_iff (fun _ ↦ by positivity) (fun _ ↦ by positivity)]
  have hdx : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr hx
  have hdy : (0 : ℝ) < G.degree y := Nat.cast_pos.mpr hy
  let emb (z : V) : G.neighborSet z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmc : ∀ {z : V} {S : Finset V}, S ⊆ G.neighborFinset z →
      (Finset.univ.filter fun w : G.neighborSet z ↦ (w : V) ∈ S).card = S.card := fun hS ↦ by
    rw [← Finset.card_map (emb _)]; congr 1; ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ hm,
      fun hm ↦ ⟨⟨w, (G.mem_neighborFinset _ w).mp (hS hm)⟩, hm, rfl⟩⟩
  refine ⟨fun ⟨_, hhall⟩ A hA B hB hAB ↦ ?_, fun hhall ↦ ⟨by
    rw [sum_neighborSet_inv_degree G hx, sum_neighborSet_inv_degree G hy], fun A' B' hAB' ↦ ?_⟩⟩
  · have hle := hhall (Finset.univ.filter fun u ↦ (u : V) ∈ A)
      (Finset.univ.filter fun v ↦ (v : V) ∈ B) fun u hu v hnF ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hAB u hu v ((G.mem_neighborFinset y v).mpr v.2) hnF
    simp only [Finset.sum_const, nsmul_eq_mul, hmc hA, hmc hB, ← div_eq_mul_inv,
      div_le_div_iff₀ hdx hdy] at hle; exact_mod_cast hle
  · have hnat := hhall (A'.map (emb x)) (fun u hu ↦ by
        rcases Finset.mem_map.mp hu with ⟨u', _, rfl⟩; exact (G.mem_neighborFinset x u').mpr u'.2)
      (B'.map (emb y)) (fun v hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨v', _, rfl⟩; exact (G.mem_neighborFinset y v').mpr v'.2)
      fun u hu v hv hnF ↦ by
        rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
        exact Finset.mem_map.mpr ⟨_, hAB' u' hu' ⟨v, (G.mem_neighborFinset y v).mp hv⟩ hnF, rfl⟩
    simp only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_div_iff₀ hdx hdy]
    simpa [emb] using (Nat.cast_le (α := ℝ)).mpr hnat

/-- Weighted Hall neighborhood inequality for `HasAllowedStepCoupling`. -/
theorem hasAllowedStepCoupling_iff_hall
    (G : SimpleGraph V) [G.LocallyFinite] (F' : Set (V × V)) [DecidablePred (· ∈ F')] (x y : V) :
    HasAllowedStepCoupling G F' (x, y) ↔ 0 < G.degree x ∧ 0 < G.degree y ∧
      ∀ A ⊆ G.neighborFinset x,
        A.card * G.degree y ≤
          ({v ∈ G.neighborFinset y | ∃ u ∈ A, (u, v) ∉ F'}).card * G.degree x := by
  rw [hasAllowedStepCoupling_iff_forall_finset_le]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h A hA ↦ h A hA _ (Finset.filter_subset _ _)
      fun u hu v hv hnF ↦ Finset.mem_filter.mpr ⟨hv, u, hu, hnF⟩,
     fun h A hA B _ hAB ↦ (h A hA).trans <| Nat.mul_le_mul_right _ <| Finset.card_le_card
      fun v hv ↦ by rcases Finset.mem_filter.mp hv with ⟨hvy, u, hu, hn⟩; exact hAB u hu v hvy hn⟩

/-- Equal-degree characterization of `HasAllowedStepCoupling` via `F'`-avoiding bijections. -/
theorem hasAllowedStepCoupling_iff_exists_neighborSet_equiv
    {G : SimpleGraph V} [G.LocallyFinite] (F' : Set (V × V)) {x y : V}
    (hdeg_eq : G.degree x = G.degree y) (hx : 0 < G.degree x) :
    HasAllowedStepCoupling G F' (x, y) ↔ ∃ e : G.neighborSet x ≃ G.neighborSet y,
      ∀ u : G.neighborSet x, ((u : V), (e u : V)) ∉ F' := by
  classical
  have hy : 0 < G.degree y := hdeg_eq ▸ hx
  let embX : G.neighborSet x ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embY : G.neighborSet y ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · intro h
    let t (u : G.neighborSet x) :=
      Finset.univ.filter fun v : G.neighborSet y ↦ ((u : V), (v : V)) ∉ F'
    obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp
      fun s ↦ by
        have hineq := ((hasAllowedStepCoupling_iff_hall G F' x y).mp h).2.2 (s.map embX)
          fun u hu ↦ by
            rcases Finset.mem_map.mp hu with ⟨u', _, rfl⟩
            exact (G.mem_neighborFinset x u').mpr u'.2
        rw [hdeg_eq, Nat.mul_le_mul_right_iff hy, Finset.card_map] at hineq
        refine hineq.trans ?_
        rw [← Finset.card_map embY]
        exact Finset.card_le_card fun v hv ↦ by
          rcases Finset.mem_filter.mp hv with ⟨hvy, _, huA, hnF⟩
          rcases Finset.mem_map.mp huA with ⟨u', hu's, rfl⟩
          exact Finset.mem_map.mpr ⟨⟨v, (G.mem_neighborFinset y v).mp hvy⟩,
            Finset.mem_biUnion.mpr ⟨u', hu's, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnF⟩⟩,
            rfl⟩
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [G.card_neighborSet_eq_degree, G.card_neighborSet_eq_degree, hdeg_eq]⟩),
      fun u ↦ by simpa [t] using hft u⟩
  · rintro ⟨e, he⟩; rw [hasAllowedStepCoupling_iff]
    refine ⟨hx, hy, fun u v ↦ if e u = v then (G.degree x : ℝ)⁻¹ else 0,
      ⟨fun _ _ ↦ by dsimp only; split_ifs <;> positivity,
       fun u v hnot ↦ ite_eq_right fun h : e u = v ↦ he u (h ▸ of_not_not hnot),
       fun _ ↦ by simp, fun v ↦ ?_⟩⟩
    rw [← hdeg_eq, Finset.sum_eq_single (e.symm v)
      (fun u _ hne ↦ ite_eq_right fun h ↦ hne (e.injective (by simp [h]))) (by simp)]; simp

end StepCoupling

section ForbiddenClosure
variable {V : Type*}

/-- The `i`-th generation forbidden vertex pairs `F_i` of `G`. -/
def forbiddenGen (G : SimpleGraph V) [G.LocallyFinite] : ℕ → Set (V × V)
  | 0 => {p | p.1 = p.2 ∨ G.Adj p.1 p.2}
  | i + 1 => forbiddenGen G i ∪ {p | ¬ HasAllowedStepCoupling G (forbiddenGen G i) p}

theorem forbiddenGen_zero (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenGen G 0 = {p | p.1 = p.2 ∨ G.Adj p.1 p.2} := by rfl

theorem forbiddenGen_succ (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) :
    forbiddenGen G (i + 1) =
      forbiddenGen G i ∪ {p | ¬ HasAllowedStepCoupling G (forbiddenGen G i) p} := by rfl

@[simp] theorem mem_forbiddenGen_zero_iff (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    p ∈ forbiddenGen G 0 ↔ p.1 = p.2 ∨ G.Adj p.1 p.2 := Iff.rfl

@[simp] theorem mem_forbiddenGen_succ_iff (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ)
    (p : V × V) : p ∈ forbiddenGen G (i + 1) ↔
      p ∈ forbiddenGen G i ∨ ¬ HasAllowedStepCoupling G (forbiddenGen G i) p := Iff.rfl

/-- `forbiddenGen G` is monotone in the generation index. -/
theorem forbiddenGen_mono (G : SimpleGraph V) [G.LocallyFinite] : Monotone (forbiddenGen G) :=
  monotone_nat_of_le_succ fun i _ hp ↦ (mem_forbiddenGen_succ_iff G i _).mpr (Or.inl hp)

/-- Every generation `forbiddenGen G i` is symmetric under `Prod.swap`. -/
theorem swap_mem_forbiddenGen_iff (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (p : V × V) :
    p.swap ∈ forbiddenGen G i ↔ p ∈ forbiddenGen G i := by
  induction i generalizing p with
  | zero =>
    simp only [mem_forbiddenGen_zero_iff, Prod.fst_swap, Prod.snd_swap, eq_comm]
    exact or_congr_right (G.adj_comm _ _)
  | succ i ih => simp only [mem_forbiddenGen_succ_iff, ih p, hasAllowedStepCoupling_swap_iff G ih p]

/-- The inductive forbidden-state closure `F = ⋃ i, forbiddenGen G i`. -/
def forbiddenClosure (G : SimpleGraph V) [G.LocallyFinite] : Set (V × V) :=
  ⋃ i, forbiddenGen G i

theorem forbiddenClosure_def (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenClosure G = ⋃ i : ℕ, forbiddenGen G i := by rfl

@[simp] theorem mem_forbiddenClosure_iff (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    p ∈ forbiddenClosure G ↔ ∃ i : ℕ, p ∈ forbiddenGen G i := Set.mem_iUnion

/-- Every generation `forbiddenGen G i` is contained in `forbiddenClosure G`. -/
theorem subset_forbiddenClosure (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) :
    forbiddenGen G i ⊆ forbiddenClosure G := fun _ hp ↦ (mem_forbiddenClosure_iff G _).mpr ⟨i, hp⟩

/-- `forbiddenClosure G` is symmetric under `Prod.swap`. -/
theorem swap_mem_forbiddenClosure_iff (G : SimpleGraph V) [G.LocallyFinite] (p : V × V) :
    p.swap ∈ forbiddenClosure G ↔ p ∈ forbiddenClosure G := by
  simp_rw [mem_forbiddenClosure_iff, swap_mem_forbiddenGen_iff]

/-- Every pair outside `forbiddenClosure G` consists of distinct non-adjacent vertices. -/
theorem ne_and_not_adj_of_notMem_forbiddenClosure {G : SimpleGraph V} [G.LocallyFinite]
    {p : V × V} (hp : p ∉ forbiddenClosure G) : p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
  have h0 : p ∉ forbiddenGen G 0 := fun h ↦ hp (subset_forbiddenClosure G 0 h)
  rwa [mem_forbiddenGen_zero_iff, not_or] at h0

/-- Stabilization of `forbiddenGen G` at `r` forces `forbiddenClosure G = forbiddenGen G r`. -/
theorem forbiddenClosure_eq_of_forbiddenGen_eq (G : SimpleGraph V) [G.LocallyFinite] {r : ℕ}
    (hr : forbiddenGen G (r + 1) = forbiddenGen G r) : forbiddenClosure G = forbiddenGen G r := by
  have hge : ∀ k, forbiddenGen G (r + k) = forbiddenGen G r := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, forbiddenGen_succ, ih, ← forbiddenGen_succ, hr]
  refine Set.Subset.antisymm (fun p hp ↦ ?_) (subset_forbiddenClosure G r)
  rcases (mem_forbiddenClosure_iff G p).mp hp with ⟨i, hi⟩
  exact if hir : i ≤ r then forbiddenGen_mono G hir hi
    else by rwa [← Nat.add_sub_of_le (Nat.le_of_not_le hir), hge] at hi

/-- `forbiddenClosure G = F_0` iff every non-adjacent distinct pair passes at `F_0`. -/
theorem forbiddenClosure_eq_forbiddenGen_zero_iff (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenClosure G = forbiddenGen G 0 ↔
      ∀ x y : V, x ≠ y → ¬ G.Adj x y → HasAllowedStepCoupling G (forbiddenGen G 0) (x, y) := by
  refine ⟨fun heq x y hne hnadj ↦ ?_, fun hall ↦ forbiddenClosure_eq_of_forbiddenGen_eq G
    (Set.Subset.antisymm (fun ⟨x, y⟩ hm ↦ ?_) (forbiddenGen_mono G (Nat.zero_le 1)))⟩
  · have hn1 : (x, y) ∉ forbiddenGen G 1 := fun hm ↦
      ((mem_forbiddenGen_zero_iff G (x, y)).mp (heq ▸ subset_forbiddenClosure G 1 hm)).elim
        hne hnadj
    rw [mem_forbiddenGen_succ_iff, not_or, Classical.not_not] at hn1; exact hn1.2
  · exact ((mem_forbiddenGen_succ_iff G 0 (x, y)).mp hm).elim id fun hfail ↦ by_contra fun hn0 ↦
      by rw [mem_forbiddenGen_zero_iff, not_or] at hn0; exact hfail (hall x y hn0.1 hn0.2)

/-- If `G.degree x = 1`, `G.Adj x y`, and `G.Adj y z`, then `(x, z)` and `(z, x)` lie in `F_1`. -/
theorem mem_forbiddenGen_one_of_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {x y z : V} (hx : G.degree x = 1) (hxy : G.Adj x y) (hyz : G.Adj y z) :
    (x, z) ∈ forbiddenGen G 1 ∧ (z, x) ∈ forbiddenGen G 1 := by
  suffices (x, z) ∈ forbiddenGen G 1 from ⟨this, (swap_mem_forbiddenGen_iff G 1 (x, z)).mpr this⟩
  rw [mem_forbiddenGen_succ_iff]; right; rw [hasAllowedStepCoupling_iff]; rintro ⟨_, hz, f, hf⟩
  have huniq : ∀ u : G.neighborSet x, (u : V) = y := fun u ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree x ▸ hx)
    exact (Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset x u).mpr u.2)).trans
      (Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset x y).mpr hxy)).symm
  have h0 : (∑ u : G.neighborSet x, f u ⟨y, hyz.symm⟩) = 0 := Finset.sum_eq_zero fun u _ ↦
    hf.eq_zero_of_not_rel (by rw [Classical.not_not, mem_forbiddenGen_zero_iff, huniq u]; simp)
  exact (inv_ne_zero (Nat.cast_ne_zero.mpr hz.ne')) ((hf.sum_left ⟨y, hyz.symm⟩).symm.trans h0)

/-- If all pairs `(x, y)` lie in `F_i` and `G.Adj x' x`, all `(x', z)` lie in `F_{i+1}`. -/
theorem forall_mem_forbiddenGen_succ_of_adj {G : SimpleGraph V} [G.LocallyFinite] {i : ℕ}
    {x x' : V} (hx : ∀ y : V, (x, y) ∈ forbiddenGen G i) (hadj : G.Adj x' x) (z : V) :
    (x', z) ∈ forbiddenGen G (i + 1) := by
  rw [mem_forbiddenGen_succ_iff]; right; rw [hasAllowedStepCoupling_iff]
  rintro ⟨hx'deg, _, f, hf⟩
  have h0 : (∑ v : G.neighborSet z, f ⟨x, hadj⟩ v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ hf.eq_zero_of_not_rel (not_not.mpr (hx v))
  exact (inv_ne_zero (Nat.cast_ne_zero.mpr hx'deg.ne')) ((hf.sum_right ⟨x, hadj⟩).symm.trans h0)

/-- On a finite graph, `forbiddenGen G` stabilizes in at most `n.choose 2 - m` rounds. -/
theorem forbiddenClosure_eq_forbiddenGen_choose_sub_edges [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenClosure G = forbiddenGen G ((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
  classical
  let N := (Fintype.card V).choose 2 - G.edgeSet.ncard
  let C (i : ℕ) : Finset (V × V) := Finset.univ.filter fun p ↦ p ∉ forbiddenGen G i
  have hC0 : (C 0).card = 2 * N := by
    let diag : Finset (V × V) := Finset.univ.map ⟨fun v ↦ (v, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let adjP : Finset (V × V) :=
      Finset.univ.map ⟨SimpleGraph.Dart.toProd (G := G), SimpleGraph.Dart.toProd_injective⟩
    have hdisj : Disjoint diag adjP := Finset.disjoint_left.mpr fun _ hp hadj ↦ by
      rcases Finset.mem_map.mp hp with ⟨v, _, rfl⟩
      rcases Finset.mem_map.mp hadj with ⟨d, _, hd⟩; rcases Prod.mk.inj hd with ⟨h1, h2⟩
      exact G.loopless.irrefl v (by simpa [h1, h2] using d.adj)
    have hpart : diag ∪ adjP = (C 0)ᶜ := Finset.ext fun ⟨u, v⟩ ↦ by
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl,
        Function.Embedding.coeFn_mk, Prod.ext_iff, Finset.mem_filter, Classical.not_not,
        mem_forbiddenGen_zero_iff, diag, adjP, C]
      exact or_congr ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun h ↦ ⟨u, rfl, h⟩⟩
        ⟨fun ⟨d, h1, h2⟩ ↦ h1 ▸ h2 ▸ d.adj, fun h ↦ ⟨⟨(u, v), h⟩, rfl, rfl⟩⟩
    have htot := Finset.card_add_card_compl (C 0)
    rw [← hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_prod, G.dart_card_eq_twice_card_edges,
      ← show G.edgeSet.ncard = G.edgeFinset.card by
        rw [Set.ncard_eq_toFinset_card', show G.edgeSet.toFinset = G.edgeFinset by ext; simp]]
      at htot
    have hsq : Fintype.card V * Fintype.card V =
        Fintype.card V + 2 * (Fintype.card V).choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      cases Fintype.card V <;> simp [Nat.mul_add, Nat.add_mul]; ring
    dsimp [N]; omega
  have hstep : ∀ i, forbiddenGen G (i + 1) ≠ forbiddenGen G i →
      (C (i + 1)).card + 2 ≤ (C i).card := fun i hne ↦ by
    have hsub : C (i + 1) ⊆ C i := fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ p, fun h ↦ (Finset.mem_filter.mp hp).2 (forbiddenGen_mono G i.le_succ h)⟩
    obtain ⟨p, hp⟩ : (C i \ C (i + 1)).Nonempty := Finset.sdiff_nonempty.mpr fun hsub' ↦ hne <|
      Set.ext fun p ↦ ⟨fun h1 ↦ by_contra fun h0 ↦ (Finset.mem_filter.mp (hsub'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h0⟩))).2 h1, fun h ↦ forbiddenGen_mono G
        i.le_succ h⟩
    have hne_sw : p ≠ p.swap := fun heq ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      (forbiddenGen_mono G i.zero_le ((mem_forbiddenGen_zero_iff G p).mpr
        (Or.inl (congrArg Prod.fst heq))))
    have hsw : p.swap ∈ C i \ C (i + 1) := by
      simpa only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        swap_mem_forbiddenGen_iff, C] using hp
    have h2 := Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hsw⟩)
    rw [Finset.card_pair hne_sw] at h2; have := Finset.card_sdiff_add_card_eq_card hsub; omega
  by_cases hex : ∃ r ≤ N, forbiddenGen G (r + 1) = forbiddenGen G r
  · rcases hex with ⟨r, hrN, hr⟩
    exact Set.Subset.antisymm ((forbiddenClosure_eq_of_forbiddenGen_eq G hr) ▸
      forbiddenGen_mono G hrN) (subset_forbiddenClosure G N)
  · push Not at hex
    have hle : ∀ i ≤ N, (C i).card + 2 * i ≤ 2 * N := fun i hi ↦ by
      induction i with
      | zero => simp [hC0]
      | succ i ih =>
        have := ih (Nat.le_of_succ_le hi); have := hstep i (hex i (Nat.le_of_succ_le hi)); omega
    have hCN : (C N).card = 0 := by have := hle N le_rfl; omega
    have huniv : forbiddenGen G N = Set.univ := Set.eq_univ_iff_forall.mpr fun p ↦ by_contra
      fun hp ↦ Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩) hCN
    exact (hex N le_rfl (Set.Subset.antisymm (huniv.symm ▸ Set.subset_univ _)
      (forbiddenGen_mono G N.le_succ))).elim

/-- On any finite graph, `forbiddenClosure G` equals `forbiddenGen G (Fintype.card V ^ 2)`. -/
theorem forbiddenClosure_eq_forbiddenGen_card_sq [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenClosure G = forbiddenGen G (Fintype.card V ^ 2) := by
  refine Set.Subset.antisymm ?_ (subset_forbiddenClosure G _)
  rw [forbiddenClosure_eq_forbiddenGen_choose_sub_edges G, Nat.choose_two_right, sq]
  exact forbiddenGen_mono G ((Nat.sub_le _ _).trans ((Nat.div_le_self _ 2).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))

/-- Every pair outside `forbiddenClosure G` passes the step test at `forbiddenClosure G`. -/
theorem hasAllowedStepCoupling_of_notMem_forbiddenClosure [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {p : V × V} (hp : p ∉ forbiddenClosure G) :
    HasAllowedStepCoupling G (forbiddenClosure G) p := by
  cases nonempty_fintype V
  have hp' : p ∉ forbiddenGen G (Fintype.card V ^ 2 + 1) :=
    fun h ↦ hp (subset_forbiddenClosure G _ h)
  rw [mem_forbiddenGen_succ_iff, not_or, Classical.not_not] at hp'
  exact (forbiddenClosure_eq_forbiddenGen_card_sq G) ▸ hp'.2

/-- On any finite tree, `forbiddenClosure G` is all of `V × V`. -/
theorem forbiddenClosure_eq_univ_of_isTree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (htree : G.IsTree) : forbiddenClosure G = Set.univ := by
  classical
  cases nonempty_fintype V; by_contra hne
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ p ∉ forbiddenClosure G
  let treeComp (p : V × V) : Set V := {w : V | ∃ q : G.Walk p.2 w, p.1 ∉ q.support}
  obtain ⟨⟨x, y⟩, hxyS, hmin⟩ := S.exists_min_image (fun p ↦ (treeComp p).ncard)
    (let ⟨p₀, hp₀⟩ := Set.nonempty_compl.mpr hne
     ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩)
  have hxy : (x, y) ∉ forbiddenClosure G := (Finset.mem_filter.mp hxyS).2
  obtain ⟨hne_xy, hnadj_xy⟩ := ne_and_not_adj_of_notMem_forbiddenClosure hxy
  obtain ⟨P, hP, _⟩ := htree.existsUnique_path x y
  cases P with
  | nil => exact hne_xy rfl
  | @cons _ x' _ hxx' P' =>
    rcases (SimpleGraph.Walk.cons_isPath_iff hxx' P').mp hP with ⟨_, hxP'⟩
    rcases (hasAllowedStepCoupling_iff G (forbiddenClosure G) (x, y)).mp
      (hasAllowedStepCoupling_of_notMem_forbiddenClosure hxy) with ⟨hxdeg, _, f, hf⟩
    obtain ⟨⟨y', (hyy' : G.Adj y y')⟩, hfy'⟩ : ∃ v, f ⟨x', hxx'⟩ v ≠ 0 := by
      by_contra! hall
      have h0 : (∑ v : G.neighborSet y, f ⟨x', hxx'⟩ v) = 0 := Finset.sum_eq_zero fun v _ ↦ hall v
      exact (inv_ne_zero (Nat.cast_ne_zero.mpr hxdeg.ne'))
        ((hf.sum_right ⟨x', hxx'⟩).symm.trans h0)
    have hsub : treeComp (x', y') ⊆ treeComp (x, y) := fun w ⟨q, hq⟩ ↦ by
      have hx'q₀ : x' ∉ (SimpleGraph.Walk.cons hyy' q).support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨fun h ↦ hnadj_xy (h ▸ hxx'), hq⟩
      refine ⟨SimpleGraph.Walk.cons hyy' q, fun hxq₀ ↦ ?_⟩
      let q₀ := SimpleGraph.Walk.cons hyy' q
      let Q : G.Path x y := ⟨((q₀.takeUntil x hxq₀).toPath : G.Walk y x).reverse,
        ((q₀.takeUntil x hxq₀).toPath.2).reverse⟩
      have hx'Q : x' ∈ Q.1.support := by
        rw [@Subsingleton.elim _ (htree.isAcyclic.subsingleton_path x y) Q
          ⟨SimpleGraph.Walk.cons hxx' P', hP⟩]; simp [P'.start_mem_support]
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx'Q
      exact hx'q₀ (SimpleGraph.Walk.support_takeUntil_subset_support q₀ hxq₀
        (SimpleGraph.Walk.support_toPath_subset_support _ hx'Q))
    exact Nat.not_lt.mpr (hmin (x', y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hm ↦ hfy' (hf.eq_zero_of_not_rel (not_not.mpr hm))⟩))
      (Set.ncard_lt_ncard ⟨hsub, fun h ↦
        (fun ⟨q, hq⟩ ↦ hq q.end_mem_support) (h ⟨P'.reverse, by simpa using hxP'⟩)⟩
        (Set.toFinite _))

/-- On a connected finite graph, eliminating all pairs `(x, y)` for one `x` forces `F = univ`. -/
theorem forbiddenClosure_eq_univ_of_exists_forall_mem [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected)
    (h : ∃ x : V, ∀ y : V, (x, y) ∈ forbiddenClosure G) : forbiddenClosure G = Set.univ := by
  cases nonempty_fintype V
  have hwalk : ∀ {a b} (w : G.Walk a b) {i}, (∀ y, (b, y) ∈ forbiddenGen G i) →
      ∀ y, (a, y) ∈ forbiddenGen G (i + w.length) := by
    intro a b w; induction w with
    | nil => intro _ hb y; exact hb y
    | @cons _ _ _ huv _ ih =>
      intro _ hb y; simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc] using
        forall_mem_forbiddenGen_succ_of_adj (ih hb) huv y
  rcases h with ⟨x, hx⟩; rw [Set.eq_univ_iff_forall]; rintro ⟨z, y⟩; obtain ⟨w⟩ := hconn z x
  exact subset_forbiddenClosure G _
    (hwalk w (fun y' ↦ (forbiddenClosure_eq_forbiddenGen_card_sq G) ▸ hx y') y)

/-- Any finite graph with a vertex of degree `Fintype.card V - 1` satisfies `F_1 = Set.univ`. -/
theorem forbiddenGen_one_eq_univ_of_exists_degree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (h : ∃ x : V, G.degree x = Fintype.card V - 1) :
    forbiddenGen G 1 = Set.univ := by
  classical
  rcases h with ⟨x, hx⟩
  have hadj_all : ∀ z ≠ x, G.Adj x z := fun z hzx ↦ by
    have heq := Finset.eq_of_subset_of_card_le (t := ({x} : Finset V)ᶜ)
      (fun z hz ↦ Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun h ↦
        G.loopless.irrefl z (h ▸ (G.mem_neighborFinset x z).mp hz)))
      (by rw [Finset.card_compl, Finset.card_singleton, G.card_neighborFinset_eq_degree, hx])
    exact (G.mem_neighborFinset x z).mp (heq ▸ by simp [hzx])
  have hx0 : ∀ y, (x, y) ∈ forbiddenGen G 0 := fun y ↦
    if hxy : x = y then (mem_forbiddenGen_zero_iff G _).mpr (Or.inl hxy)
    else (mem_forbiddenGen_zero_iff G _).mpr (Or.inr (hadj_all y (Ne.symm hxy)))
  rw [Set.eq_univ_iff_forall]; rintro ⟨z, y⟩
  exact if hzx : z = x then forbiddenGen_mono G (Nat.zero_le 1) (hzx ▸ hx0 y)
    else forall_mem_forbiddenGen_succ_of_adj hx0 (hadj_all z hzx).symm y

/-- Any finite graph with a vertex of degree `Fintype.card V - 1` satisfies `F = Set.univ`. -/
theorem forbiddenClosure_eq_univ_of_exists_degree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (h : ∃ x : V, G.degree x = Fintype.card V - 1) :
    forbiddenClosure G = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _)
    ((forbiddenGen_one_eq_univ_of_exists_degree_eq_card_sub_one h) ▸ subset_forbiddenClosure G 1)

section SoundnessAndCompleteness
variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Soundness**: every pair in `forbiddenClosure G` is a semantic forbidden state. -/
theorem forbiddenClosure_subset_forbiddenStates (G : SimpleGraph V) [G.LocallyFinite] :
    forbiddenClosure G ⊆ forbiddenStates G := by
  suffices ∀ i, forbiddenGen G i ⊆ forbiddenStates G from
    fun p hp ↦ let ⟨i, hi⟩ := (mem_forbiddenClosure_iff G p).mp hp; this i hi
  intro i; induction i with
  | zero =>
    rintro ⟨x, y⟩ h0; rw [mem_forbiddenStates_iff]
    rcases (mem_forbiddenGen_zero_iff G (x, y)).mp h0 with heq | hadj
    · dsimp only at heq; exact heq ▸ isForbiddenState_diag G x
    · exact isForbiddenState_of_adj hadj
  | succ i ih =>
    rintro ⟨x, y⟩ hsucc
    refine ((mem_forbiddenGen_succ_iff G i (x, y)).mp hsucc).elim (fun hi ↦ ih hi) fun hfail ↦ ?_
    rw [mem_forbiddenStates_iff, isForbiddenState_iff]; intro hdeg s T hT h; by_contra hxy
    apply hfail; rw [hasAllowedStepCoupling_iff_exists_pmf G hdeg]
    let q : PMF (V × V) := PMF.ofFintype (fun p ↦ T (x, y) {p}) (by simp)
    have huac := (isUniformSRWAvoidanceCoupling_iff G hdeg s T).mp h
    refine ⟨q, fun u v hne ↦ ?_, ?_, ?_⟩
    · rw [PMF.ofFintype_apply] at hne; have hst := h.adj_and_not_adj_of_step hxy hne
      exact ⟨hst.1, hst.2.1, fun hm ↦
        h.isMarkovianAvoidanceProcess.measure_singleton_ne_zero_of_step hxy hne
          ((mem_forbiddenStates_iff G (u, v)).mp (ih hm) hdeg s T hT h)⟩
    · ext u; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single u
        (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun heq ↦ hne heq.symm)
        (by simp)]
      simp only [ite_true, q, PMF.ofFintype_apply]
      rw [← tsum_fintype (L := SummationFilter.unconditional V), huac.tsum_fst_eq hxy u,
        G.srwKernel_apply_singleton]
    · ext v; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right, Finset.sum_eq_single v
        (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun heq ↦ hne heq.symm)
        (by simp)]
      simp only [ite_true, q, PMF.ofFintype_apply]
      rw [← tsum_fintype (L := SummationFilter.unconditional V), huac.tsum_snd_eq hxy v,
        G.srwKernel_apply_singleton]

/-- On any finite tree, all vertex pairs are semantic forbidden states. -/
theorem forbiddenStates_eq_univ_of_isTree {G : SimpleGraph V} [G.LocallyFinite]
    (htree : G.IsTree) : forbiddenStates G = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _)
    ((forbiddenClosure_eq_univ_of_isTree htree) ▸ forbiddenClosure_subset_forbiddenStates G)

/-- **Completeness**: if `forbiddenClosure G ≠ Set.univ` and vertex degrees are positive, `G`
admits a uniform avoidance coupling of two simple random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_forbiddenClosure_ne_univ
    {G : SimpleGraph V} [G.LocallyFinite] (hne : forbiddenClosure G ≠ Set.univ)
    (hdeg : ∀ v, 0 < G.degree v) : AdmitsUniformSRWAvoidanceCoupling G := by
  classical
  let S : Set (V × V) := (forbiddenClosure G)ᶜ
  have hex : ∀ q ∈ S, ∃ μ : PMF (V × V),
      (∀ u v, μ (u, v) ≠ 0 → G.Adj q.1 u ∧ G.Adj q.2 v ∧ (u, v) ∈ S) ∧
      μ.map Prod.fst = G.srwPMF hdeg q.1 ∧ μ.map Prod.snd = G.srwPMF hdeg q.2 :=
    fun q hq ↦ (hasAllowedStepCoupling_iff_exists_pmf G hdeg (forbiddenClosure G) q.1 q.2).mp
      (hasAllowedStepCoupling_of_notMem_forbiddenClosure hq)
  let p (q : V × V) : PMF (V × V) := if hq : q ∈ S then (hex q hq).choose else PMF.pure q
  obtain ⟨s, hs, _⟩ := exists_isUniformSRWAvoidanceCoupling_of_closedSet G hdeg
    (Set.nonempty_compl.mpr hne) (fun _ hq ↦ ne_and_not_adj_of_notMem_forbiddenClosure hq) p
    (fun q hq ⟨u, v⟩ huv ↦ by
      dsimp [p] at huv; rw [dite_eq_left hq] at huv; exact ((hex q hq).choose_spec.1 u v huv).2.2)
    (fun q hq ↦ by dsimp [p]; rw [dite_eq_left hq]; exact (hex q hq).choose_spec.2.1)
    (fun q hq ↦ by dsimp [p]; rw [dite_eq_left hq]; exact (hex q hq).choose_spec.2.2)
  exact (admitsUniformSRWAvoidanceCoupling_iff G).mpr ⟨hdeg, s, Kernel.ofPMF p, inferInstance, hs⟩

/-- Necessary and sufficient condition `forbiddenClosure G ≠ Set.univ` for positive-degree `G`. -/
theorem admitsUniformSRWAvoidanceCoupling_iff_forbiddenClosure_ne_univ
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) :
    AdmitsUniformSRWAvoidanceCoupling G ↔ forbiddenClosure G ≠ Set.univ :=
  ⟨fun hadm heq ↦ (forbiddenStates_eq_univ_iff_not_admits G).mp (Set.Subset.antisymm
    (Set.subset_univ _) (heq ▸ forbiddenClosure_subset_forbiddenStates G)) hadm,
   fun hne ↦ admitsUniformSRWAvoidanceCoupling_of_forbiddenClosure_ne_univ hne hdeg⟩

/-- Connected graphs with a vertex `x` whose pairs `(x, y)` are all forbidden admit no UAC. -/
theorem not_admitsUniformSRWAvoidanceCoupling_of_exists_forall_isForbiddenState
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (h : ∃ x : V, ∀ y : V, IsForbiddenState G (x, y)) :
    ¬ AdmitsUniformSRWAvoidanceCoupling G := by
  rcases h with ⟨x, hx⟩; rw [admitsUniformSRWAvoidanceCoupling_iff]
  rintro ⟨hdeg, s, T, hT, huac⟩
  have hsprob := ((isMarkovianAvoidanceProcess_iff s T).mp huac.isMarkovianAvoidanceProcess).1
  have : IsProbabilityMeasure (s.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hsprob
  have : Kernel.IsIrreducible Measure.count (G.srwKernel hdeg) :=
    G.isIrreducible_count_srwKernel_of_preconnected hdeg hconn.preconnected
  have hpos : 0 < (s.map Prod.fst) {x} := (((isSRWMarkovianAvoidanceCoupling_iff G hdeg s T).mp
    huac.isSRWMarkovianAvoidanceCoupling).invariant_fst).apply_singleton_pos_of_isIrreducible x
  refine hpos.ne' ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
    ← Measure.tsum_indicator_apply_singleton s _
      ((measurableSet_singleton x).preimage measurable_fst)]
  refine tsum_eq_zero_iff.mpr fun ⟨u, y⟩ ↦ ?_
  by_cases hux : u = x
  · subst hux; simp [(isForbiddenState_iff G (u, y)).mp (hx y) hdeg s T hT huac]
  · simp [hux]

/-- Any finite graph with a vertex of degree `Fintype.card V - 1` admits no UAC. -/
theorem not_admitsUniformSRWAvoidanceCoupling_of_exists_degree_eq_card_sub_one
    {G : SimpleGraph V} [G.LocallyFinite] (h : ∃ x : V, G.degree x = Fintype.card V - 1) :
    ¬ AdmitsUniformSRWAvoidanceCoupling G :=
  (forbiddenStates_eq_univ_iff_not_admits G).mp <| Set.Subset.antisymm (Set.subset_univ _) <|
    ((forbiddenClosure_eq_univ_of_exists_degree_eq_card_sub_one h) ▸
      forbiddenClosure_subset_forbiddenStates G)

end SoundnessAndCompleteness
end ForbiddenClosure

section NetworkFlow

/-- Executable `Finset` realization of `forbiddenGen G` on a finite decidable graph. -/
def forbiddenGenFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] : ℕ → Finset (V × V)
  | 0 => Finset.univ.filter fun p ↦ p.1 = p.2 ∨ G.Adj p.1 p.2
  | i + 1 => forbiddenGenFinset G i ∪ Finset.univ.filter fun p ↦
      ¬ (0 < G.degree p.1 ∧ 0 < G.degree p.2 ∧ ∀ A ∈ (G.neighborFinset p.1).powerset,
        A.card * G.degree p.2 ≤
          ({v ∈ G.neighborFinset p.2 | ∃ u ∈ A, (u, v) ∉ forbiddenGenFinset G i}).card *
            G.degree p.1)

@[simp] theorem coe_forbiddenGenFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] (i : ℕ) :
    (forbiddenGenFinset G i : Set (V × V)) = forbiddenGen G i := by
  induction i with
  | zero => ext p; simp [forbiddenGenFinset, mem_forbiddenGen_zero_iff]
  | succ i ih =>
    ext ⟨x, y⟩; rw [forbiddenGenFinset, Finset.coe_union, Set.mem_union,
      mem_forbiddenGen_succ_iff, ← ih, hasAllowedStepCoupling_iff_hall]
    simp [Finset.mem_powerset]

section StepNetwork
variable {V : Type*}

/-- Directed bipartite arrow type from `G.neighborSet x` to `G.neighborSet y` outside `F'`. -/
@[expose] def StepInternalHom (G : SimpleGraph V) (F' : Finset (V × V)) (x y : V) :
    (G.neighborSet x ⊕ G.neighborSet y) → (G.neighborSet x ⊕ G.neighborSet y) → Type
  | Sum.inl u, Sum.inr v => PLift (((u : V), (v : V)) ∉ F')
  | _, _ => Empty

/-- Finite hom-set instance for `StepInternalHom`. -/
instance instFintypeStepInternalHom [DecidableEq V] (G : SimpleGraph V)
    (F' : Finset (V × V)) (x y : V) :
    ∀ w₁ w₂ : G.neighborSet x ⊕ G.neighborSet y, Fintype (StepInternalHom G F' x y w₁ w₂)
  | Sum.inl u, Sum.inr v => inferInstanceAs (Fintype (PLift (((u : V), (v : V)) ∉ F')))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Fintype Empty)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Fintype Empty)
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Fintype Empty)

private abbrev mkStepArc {G : SimpleGraph V} {F' : Finset (V × V)} {x y : V}
    {u : G.neighborSet x} {v : G.neighborSet y} (h : ((u : V), (v : V)) ∉ F') :
    StepInternalHom G F' x y (Sum.inl u) (Sum.inr v) := PLift.up h

/-- Internal arc capacity `G.degree y` on each allowed pair `(u, v) ∉ F'`. -/
def stepInternalCap (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) : TauCeti.Assignment (StepInternalHom G F' x y) ℤ :=
  fun _ _ _ ↦ (G.degree y : ℤ)

/-- Integer supply-demand vector `-(lcm / d(x))` on `N(x)` and `+(lcm / d(y))` on `N(y)`. -/
def stepDemand (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    (G.neighborSet x ⊕ G.neighborSet y) → ℤ
  | Sum.inl _ => -((Nat.lcm (G.degree x) (G.degree y) / G.degree x : ℕ) : ℤ)
  | Sum.inr _ => ((Nat.lcm (G.degree x) (G.degree y) / G.degree y : ℕ) : ℤ)

/-- Integer `lcm`-scaled source-sink flow network for testing `(x, y)` outside `F'`. -/
def stepFlowCapacity (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) : TauCeti.Assignment
      (TauCeti.AuxTerminalHom (StepInternalHom G F' x y) Finset.univ Finset.univ) ℤ :=
  TauCeti.excessCapacity (stepInternalCap G F' x y) (stepDemand G x y)

private theorem sum_max_stepDemand (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    (∑ w, max (stepDemand G x y w) 0) = (Nat.lcm (G.degree x) (G.degree y) : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hl : ∀ u : G.neighborSet x, max (stepDemand G x y (Sum.inl u)) 0 = 0 :=
    fun _ ↦ max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hr : ∀ v : G.neighborSet y, max (stepDemand G x y (Sum.inr v)) 0 =
      ((Nat.lcm (G.degree x) (G.degree y) / G.degree y : ℕ) : ℤ) :=
    fun _ ↦ max_eq_left (Nat.cast_nonneg _)
  simp only [hl, hr, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
    G.card_neighborSet_eq_degree, nsmul_eq_mul]
  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_lcm_right (G.degree x) (G.degree y))

private theorem sum_stepDemand_eq_zero (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    (∑ w, stepDemand G x y w) = 0 := by
  rw [Fintype.sum_sum_type]; simp only [stepDemand, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
  have hx := Nat.mul_div_cancel' (Nat.dvd_lcm_left (G.degree x) (G.degree y))
  have hy := Nat.mul_div_cancel' (Nat.dvd_lcm_right (G.degree x) (G.degree y))
  exact_mod_cast (by omega : -((G.degree x * (Nat.lcm (G.degree x) (G.degree y) / G.degree x) :
    ℕ) : ℤ) + (G.degree y * (Nat.lcm (G.degree x) (G.degree y) / G.degree y) : ℕ) = 0)

section FlowBounds
variable [DecidableEq V]

/-- Every integer flow on `stepFlowCapacity G F' x y` has value `≤ lcm(d(x), d(y))`. -/
theorem stepFlow_val_le_lcm (G : SimpleGraph V) [G.LocallyFinite] (F' : Finset (V × V)) (x y : V)
    (f : TauCeti.Flow (stepFlowCapacity G F' x y) (Sum.inr false) (Sum.inr true)) :
    f.val ≤ (Nat.lcm (G.degree x) (G.degree y) : ℤ) :=
  (TauCeti.Flow.val_le_sum_max f).trans_eq (sum_max_stepDemand G x y)

private theorem sum_stepInternalHom_eq (G : SimpleGraph V) (F' : Finset (V × V)) (x y : V)
    (g : TauCeti.Assignment (StepInternalHom G F' x y) ℤ)
    (u : G.neighborSet x) (v : G.neighborSet y) :
    (∑ e : StepInternalHom G F' x y (Sum.inl u) (Sum.inr v), g e) =
      if h : ((u : V), (v : V)) ∉ F' then g (mkStepArc h) else 0 := by
  by_cases h : ((u : V), (v : V)) ∉ F'
  · rw [dite_eq_left h]
    have : Unique (StepInternalHom G F' x y (Sum.inl u) (Sum.inr v)) :=
      ⟨⟨mkStepArc h⟩, fun ⟨_⟩ ↦ rfl⟩
    exact Fintype.sum_unique _
  · rw [dite_eq_right h]
    have : IsEmpty (StepInternalHom G F' x y (Sum.inl u) (Sum.inr v)) := ⟨fun e ↦ h e.down⟩
    exact Fintype.sum_empty _

private theorem excessAt_stepInternal_inl (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) (g : TauCeti.Assignment (StepInternalHom G F' x y) ℤ)
    (u : G.neighborSet x) : TauCeti.excessAt g (Sum.inl u) =
      -∑ v : G.neighborSet y, if h : ((u : V), (v : V)) ∉ F' then g (mkStepArc h) else 0 := by
  have h1 : ∀ u' : G.neighborSet x,
      (∑ e : StepInternalHom G F' x y (Sum.inl u') (Sum.inl u), g e) = 0 := fun u' ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inl u') (Sum.inl u)) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  have h2 : ∀ v : G.neighborSet y,
      (∑ e : StepInternalHom G F' x y (Sum.inr v) (Sum.inl u), g e) = 0 := fun v ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inr v) (Sum.inl u)) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  have h3 : ∀ u' : G.neighborSet x,
      (∑ e : StepInternalHom G F' x y (Sum.inl u) (Sum.inl u'), g e) = 0 := fun u' ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inl u) (Sum.inl u')) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  rw [TauCeti.excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [h1, h2, h3, sum_stepInternalHom_eq]

private theorem excessAt_stepInternal_inr (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) (g : TauCeti.Assignment (StepInternalHom G F' x y) ℤ)
    (v : G.neighborSet y) : TauCeti.excessAt g (Sum.inr v) =
      ∑ u : G.neighborSet x, if h : ((u : V), (v : V)) ∉ F' then g (mkStepArc h) else 0 := by
  have h1 : ∀ v' : G.neighborSet y,
      (∑ e : StepInternalHom G F' x y (Sum.inr v') (Sum.inr v), g e) = 0 := fun v' ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inr v') (Sum.inr v)) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  have h2 : ∀ u : G.neighborSet x,
      (∑ e : StepInternalHom G F' x y (Sum.inr v) (Sum.inl u), g e) = 0 := fun u ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inr v) (Sum.inl u)) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  have h3 : ∀ v' : G.neighborSet y,
      (∑ e : StepInternalHom G F' x y (Sum.inr v) (Sum.inr v'), g e) = 0 := fun v' ↦ by
    let _ : IsEmpty (StepInternalHom G F' x y (Sum.inr v) (Sum.inr v')) :=
      inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _
  rw [TauCeti.excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [h1, h2, h3, sum_stepInternalHom_eq]

/-- **Integer network-flow characterization**: `(x, y)` passes the step test outside `F'` iff
`stepFlowCapacity G F' x y` admits a maximum integer flow of value `lcm(d(x), d(y))`. -/
theorem hasAllowedStepCoupling_iff_exists_maxFlow_val_eq_lcm
    (G : SimpleGraph V) [G.LocallyFinite] (F' : Finset (V × V)) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    HasAllowedStepCoupling G (F' : Set (V × V)) (x, y) ↔
      ∃ f : TauCeti.Flow (stepFlowCapacity G F' x y) (Sum.inr false) (Sum.inr true),
        f.IsMaximum ∧ f.val = (Nat.lcm (G.degree x) (G.degree y) : ℤ) := by
  let l := Nat.lcm (G.degree x) (G.degree y)
  have hl_real : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lcm_pos hx hy)
  have hb := sum_stepDemand_eq_zero G x y; have hmax := sum_max_stepDemand G x y
  have hlx := Nat.mul_div_cancel' (Nat.dvd_lcm_left (G.degree x) (G.degree y))
  have hly := Nat.mul_div_cancel' (Nat.dvd_lcm_right (G.degree x) (G.degree y))
  have hrx : (G.degree x : ℝ)⁻¹ * l = ((l / G.degree x : ℕ) : ℝ) :=
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hx.ne') |>.mpr (by exact_mod_cast hlx.symm)
  have hry : (G.degree y : ℝ)⁻¹ * l = ((l / G.degree y : ℕ) : ℝ) :=
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hy.ne') |>.mpr (by exact_mod_cast hly.symm)
  have hint_iff : HasAllowedStepCoupling G (F' : Set (V × V)) (x, y) ↔
      ∃ c : G.neighborSet x → G.neighborSet y → ℤ, TauCeti.IsEdgeSupportedCoupling
        (fun (u : G.neighborSet x) (v : G.neighborSet y) ↦ ((u : V), (v : V)) ∉ F')
        (fun _ ↦ ((l / G.degree x : ℕ) : ℤ)) (fun _ ↦ ((l / G.degree y : ℕ) : ℤ)) c := by
    rw [hasAllowedStepCoupling_iff, and_iff_right hx, and_iff_right hy,
      TauCeti.exists_isEdgeSupportedCoupling_iff (fun _ ↦ by positivity) (fun _ ↦ by positivity),
      TauCeti.exists_isEdgeSupportedCoupling_iff (fun _ ↦ Nat.cast_nonneg _)
        (fun _ ↦ Nat.cast_nonneg _)]
    refine and_congr ⟨fun _ ↦ ?_, fun _ ↦ by
        rw [sum_neighborSet_inv_degree G hx, sum_neighborSet_inv_degree G hy]⟩
      (forall_congr' fun A' ↦ forall_congr' fun B' ↦ imp_congr_right fun _ ↦ ?_)
    · simp only [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
      exact_mod_cast hlx.trans hly.symm
    · rw [← mul_le_mul_iff_of_pos_right hl_real]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, hrx, hry]; exact_mod_cast Iff.rfl
  rw [hint_iff]; constructor
  · rintro ⟨c, hc⟩
    let a : TauCeti.Assignment (StepInternalHom G F' x y) ℤ := fun w₁ w₂ e ↦
      match w₁, w₂, e with | Sum.inl u, Sum.inr v, _ => c u v
    have ha_Icc : a ∈ Set.Icc 0 (stepInternalCap G F' x y) :=
      ⟨fun w₁ w₂ e ↦ by cases w₁ <;> cases w₂ <;> cases e; exact hc.nonneg _ _,
       fun w₁ w₂ e ↦ by
        cases w₁ <;> cases w₂ <;> cases e; rename_i u v _
        exact ((Finset.single_le_sum (fun _ _ ↦ hc.nonneg u _) (Finset.mem_univ v)).trans
          (hc.sum_right u).le).trans (show ((l / G.degree x : ℕ) : ℤ) ≤ (G.degree y : ℤ) by
            exact_mod_cast Nat.div_le_of_le_mul (Nat.le_of_dvd (Nat.mul_pos hx hy)
              (Nat.lcm_dvd_mul _ _)))⟩
    have ha_exc : TauCeti.excessAt a = stepDemand G x y := by
      ext (u | v)
      · rw [excessAt_stepInternal_inl, stepDemand, neg_inj, ← hc.sum_right u]
        exact Finset.sum_congr rfl fun v _ ↦ by
          by_cases h : ((u : V), (v : V)) ∉ F'
          · simp [h, a]
          · rw [dite_eq_right h, hc.eq_zero_of_not_rel (by simpa using h)]
      · rw [excessAt_stepInternal_inr, stepDemand, ← hc.sum_left v]
        exact Finset.sum_congr rfl fun u _ ↦ by
          by_cases h : ((u : V), (v : V)) ∉ F'
          · simp [h, a]
          · rw [dite_eq_right h, hc.eq_zero_of_not_rel (by simpa using h)]
    let g := TauCeti.ExcessFlow.zeroAuxFlowEquiv hb ⟨a, ha_Icc, ha_exc⟩
    exact ⟨g.1, TauCeti.Flow.isMaximum_iff.mpr fun f' ↦ (g.2.trans hmax) ▸
      stepFlow_val_le_lcm G F' x y f', g.2.trans hmax⟩
  · rintro ⟨f, _, hfval⟩
    let ef := (TauCeti.ExcessFlow.zeroAuxFlowEquiv hb).symm ⟨f, hfval.trans hmax.symm⟩
    refine ⟨fun u v ↦ if h : ((u : V), (v : V)) ∉ F' then ef.val (mkStepArc h) else 0,
      ⟨fun u v ↦ by
        dsimp only
        by_cases h : ((u : V), (v : V)) ∉ F'
        · rw [dite_eq_left h]; exact ef.2.1.1 (Sum.inl u) (Sum.inr v) (mkStepArc h)
        · rw [dite_eq_right h],
       fun u v hnot ↦ dite_eq_right (by simpa using hnot),
       fun u ↦ by have hex := congrArg (· (Sum.inl u)) ef.2.2
                  rwa [excessAt_stepInternal_inl, stepDemand, neg_inj] at hex,
       fun v ↦ by have hex := congrArg (· (Sum.inr v)) ef.2.2
                  rwa [excessAt_stepInternal_inr, stepDemand] at hex⟩⟩

/-- **Polynomial-time inner-loop bound**: any chain of `k` shortest augmenting steps on
`stepFlowCapacity G F' x y` starting from a nonnegative integer flow has `k ≤ lcm(d(x), d(y))`. -/
theorem shortestAugmentation_steps_le_lcm (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) {k : ℕ}
    (seq : Fin (k + 1) →
      TauCeti.BoundedFlow 0 (stepFlowCapacity G F' x y) (Sum.inr false) (Sum.inr true))
    (h0 : 0 ≤ (seq 0).val)
    (hstep : ∀ i : Fin k, (seq i.castSucc).ShortestAugmentationStep (seq i.succ)) :
    k ≤ Nat.lcm (G.degree x) (G.degree y) := by
  have hmono : ∀ j : Fin (k + 1), (j : ℤ) ≤ (seq j).val := fun j ↦ by
    induction j using Fin.induction with
    | zero => simpa using h0
    | succ i ih =>
      have hlt := (hstep i).val_lt; simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast; omega
  have hlast_le : (k : ℤ) ≤ (seq (Fin.last k)).val := by simpa using hmono (Fin.last k)
  let fl : TauCeti.Flow (stepFlowCapacity G F' x y) (Sum.inr false) (Sum.inr true) :=
    TauCeti.Flow.equivBoundedFlow.symm ⟨seq (Fin.last k), (Nat.cast_nonneg k).trans hlast_le⟩
  have hfl_val : fl.val = (seq (Fin.last k)).val :=
    congrArg TauCeti.BoundedFlow.val (TauCeti.Flow.toBoundedFlow_equivBoundedFlow_symm_apply _)
  exact Int.ofNat_le.mp (hlast_le.trans (hfl_val ▸ stepFlow_val_le_lcm G F' x y fl))

/-- Edmonds--Karp shortest augmentation from zero reaches a maximum flow in `≤ lcm(d(x), d(y))`
steps. -/
theorem exists_shortestAugmentation_chain_le_lcm (G : SimpleGraph V) [G.LocallyFinite]
    (F' : Finset (V × V)) (x y : V) :
    ∃ (k : ℕ) (seq : Fin (k + 1) →
        TauCeti.BoundedFlow 0 (stepFlowCapacity G F' x y) (Sum.inr false) (Sum.inr true)),
      k ≤ Nat.lcm (G.degree x) (G.degree y) ∧ (seq 0).val = 0 ∧
      (∀ i : Fin k, (seq i.castSucc).ShortestAugmentationStep (seq i.succ)) ∧
      (seq (Fin.last k)).IsMaximum := by
  have hcap : 0 ≤ stepFlowCapacity G F' x y :=
    TauCeti.excessCapacity_nonneg (fun _ _ _ ↦ Nat.cast_nonneg _) _
  let f₀ := (TauCeti.Flow.zero hcap (s := Sum.inr false) (t := Sum.inr true)).toBoundedFlow
  obtain ⟨g, hrel, hgmax⟩ :=
    TauCeti.BoundedFlow.exists_reflTransGen_shortestAugmentationStep_isMaximum f₀
  have hchain : ∀ {h}, Relation.ReflTransGen TauCeti.BoundedFlow.ShortestAugmentationStep f₀ h →
      ∃ (k : ℕ) (seq : Fin (k + 1) → _), seq 0 = f₀ ∧ seq (Fin.last k) = h ∧
        ∀ i : Fin k, (seq i.castSucc).ShortestAugmentationStep (seq i.succ) := by
    intro h hrt; induction hrt with
    | refl => exact ⟨0, fun _ ↦ f₀, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail _ c _ hbc ih =>
      rcases ih with ⟨k, seq, h0, hlast, hst⟩
      refine ⟨k + 1, Fin.snoc seq c, by simpa using h0, by simp, Fin.lastCases
        (by simpa [Fin.succ_last, hlast] using hbc) fun j ↦ ?_⟩
      have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
      rw [Fin.snoc_castSucc, hj, Fin.snoc_castSucc]; exact hst j
  obtain ⟨k, seq, h0, hlast, hst⟩ := hchain hrel
  have h0_val : (seq 0).val = 0 := h0 ▸ TauCeti.Flow.val_zero hcap
  exact ⟨k, seq, shortestAugmentation_steps_le_lcm G F' x y seq h0_val.symm.le hst, h0_val, hst,
    hlast ▸ hgmax⟩

end FlowBounds
end StepNetwork

/-- Exact outer-loop sum identity `∑_{i=0}^N (N - i) = N * (N + 1) / 2`. -/
theorem sum_range_sub_eq_mul_div_two (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), (N - i)) = N * (N + 1) / 2 := by
  have hrev := Finset.sum_range_reflect (fun i ↦ i) (N + 1)
  simp only [Nat.add_sub_cancel] at hrev
  rw [hrev, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

/-- **Counterexample for `uac2.tex:651`** on `SimpleGraph.cycleGraph 8` at `(0, 4)`: `(0, 4)` is
not forbidden and `stepFlowCapacity G F₀ 0 4` has maximum flow `2`, whereas placing arcs in `F₀`
(`stepFlowCapacity G F₀ᶜ 0 4`) forces every flow to have value `0`. -/
theorem cycleGraph8_zero_four_erratum_counterexample :
    let G := SimpleGraph.cycleGraph 8
    let F₀ := forbiddenGenFinset G 0
    ¬ IsForbiddenState G (0, 4) ∧ Nat.lcm (G.degree 0) (G.degree 4) = 2 ∧
      (∃ f : TauCeti.Flow (stepFlowCapacity G F₀ 0 4) (Sum.inr false) (Sum.inr true),
        f.IsMaximum ∧ f.val = 2) ∧
      (∀ f : TauCeti.Flow (stepFlowCapacity G F₀ᶜ 0 4) (Sum.inr false) (Sum.inr true),
        f.val = 0) := by
  let G := SimpleGraph.cycleGraph 8
  let F₀ := forbiddenGenFinset G 0
  have hdeg2 : ∀ v : Fin 8, G.degree v = 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hlcm : Nat.lcm (G.degree 0) (G.degree 4) = 2 := by rw [hdeg2 0, hdeg2 4]; decide
  have hdeg_pos : ∀ v : Fin 8, 0 < G.degree v := fun v ↦ by rw [hdeg2 v]; exact Nat.zero_lt_two
  have hadj_iff : ∀ u v : Fin 8, G.Adj u v ↔ v = u - 1 ∨ v = u + 1 := fun u v ↦ by
    change (SimpleGraph.cycleGraph (6 + 2)).Adj u v ↔ _
    rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj : ∀ u v : Fin 8, G.Adj 0 u → G.Adj 4 v → (u, v) ∉ F₀ := by
    intro u v hu hv hm
    rw [← Finset.mem_coe, coe_forbiddenGenFinset, mem_forbiddenGen_zero_iff, hadj_iff] at hm
    rw [hadj_iff] at hu hv
    revert u v hu hv hm; decide
  have hne4 : ∀ x : Fin 8, x ≠ x + 4 := by decide
  have hadj4 : ∀ x : Fin 8, ¬ G.Adj x (x + 4) := fun x ↦ by
    rw [hadj_iff]; revert x; decide
  have hadj_shift : ∀ x v : Fin 8, G.Adj x (v - 4) ↔ G.Adj (x + 4) v := fun x v ↦ by
    rw [hadj_iff, hadj_iff]; revert x v; decide
  have hnforb : ¬ IsForbiddenState G (0, 4) := by
    let μ : PMF (Fin 8 × Fin 8) := (PMF.uniformFintype (Fin 8)).map (fun x ↦ (x, x + 4))
    let p (q : Fin 8 × Fin 8) : PMF (Fin 8 × Fin 8) :=
      (G.srwPMF hdeg_pos q.1).map (fun u ↦ (u, u + 4))
    have hμ_app : ∀ a b : Fin 8, μ (a, b) = if b = a + 4 then (8 : ℝ≥0∞)⁻¹ else 0 := by
      intro a b; rw [PMF.map_apply, tsum_eq_single a]
      · simp [Prod.ext_iff]
      · intro x hx; exact ite_eq_right fun heq ↦ hx (Prod.mk.inj heq).1.symm
    have hinv : (Kernel.ofPMF p).Invariant μ.toMeasure := by
      rw [Kernel.invariant_iff_singleton]; rintro ⟨u, v⟩
      rw [tsum_fintype, Fintype.sum_prod_type,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ_app u v]
      simp only [Kernel.ofPMF_apply,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ_app]
      have hp_app : ∀ x : Fin 8, p (x, x + 4) (u, v) =
          if v = u + 4 then G.srwPMF hdeg_pos x u else 0 := fun x ↦ by
        rw [PMF.map_apply, tsum_eq_single u]
        · simp [Prod.ext_iff]
        · intro w hw; exact ite_eq_right fun he ↦ hw (Prod.mk.inj he).1.symm
      calc ∑ x : Fin 8, ∑ y : Fin 8,
            (if y = x + 4 then (8 : ℝ≥0∞)⁻¹ else 0) * p (x, y) (u, v)
          = ∑ x : Fin 8, (8 : ℝ≥0∞)⁻¹ * p (x, x + 4) (u, v) :=
            Finset.sum_congr rfl fun x _ ↦ by simp
        _ = if v = u + 4 then (8 : ℝ≥0∞)⁻¹ * ∑ x : Fin 8, G.srwPMF hdeg_pos x u else 0 := by
            by_cases hv : v = u + 4
            · subst hv; simp [hp_app, Finset.mul_sum]
            · simp [hv, hp_app]
        _ = if v = u + 4 then (8 : ℝ≥0∞)⁻¹ else 0 := by
            split_ifs
            · have hsym : ∀ x : Fin 8, G.srwPMF hdeg_pos x u = G.srwPMF hdeg_pos u x := fun x ↦ by
                simp [G.srwPMF_apply, hdeg2, G.adj_comm]
              simp_rw [hsym]
              rw [← tsum_fintype (L := SummationFilter.unconditional (Fin 8)),
                (G.srwPMF hdeg_pos u).tsum_coe, mul_one]
            · rfl
    have hnsupp : ∀ x y : Fin 8, μ.toMeasure {(x, y)} ≠ 0 → y = x + 4 := fun x y h ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ_app] at h
      by_contra hne; simp [hne] at h
    have hdiag : ∀ x : Fin 8, μ.toMeasure {(x, x)} = 0 := fun x ↦ by
      by_contra hne; exact hne4 x (hnsupp x x hne)
    have hstep : ∀ x y z : Fin 8, μ.toMeasure {(x, y)} ≠ 0 → Kernel.ofPMF p (x, y) {(y, z)} = 0 :=
      fun x y z hxy ↦ by
        obtain rfl := hnsupp x y hxy
        rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        dsimp only; split_ifs with he
        · obtain ⟨rfl, _⟩ := Prod.mk.inj he
          exact G.srwPMF_apply_of_not_adj hdeg_pos (hadj4 x)
        · rfl
    have hproc : IsMarkovianAvoidanceProcess μ.toMeasure (Kernel.ofPMF p) :=
      (isMarkovianAvoidanceProcess_iff _ _).mpr
        ⟨PMF.toMeasure.isProbabilityMeasure μ, hinv, hdiag, hstep⟩
    have huac : IsUniformSRWAvoidanceCoupling G hdeg_pos μ.toMeasure (Kernel.ofPMF p) := by
      rw [isUniformSRWAvoidanceCoupling_iff, isUniformAvoidanceCoupling_iff]
      refine ⟨hproc, fun x y hxy ↦ ?_⟩
      obtain rfl := hnsupp x y hxy
      rw [Kernel.ofPMF_apply, PMF.toMeasure_map Prod.fst _ measurable_fst,
        PMF.toMeasure_map Prod.snd _ measurable_snd, G.srwKernel_def, Kernel.ofPMF_apply,
        Kernel.ofPMF_apply]
      constructor
      · congr 1; dsimp only [p]; rw [PMF.map_comp]; exact PMF.map_id _
      · congr 1; ext v; dsimp only [p]; rw [PMF.map_comp, PMF.map_apply, tsum_eq_single (v - 4)]
        · simp only [G.srwPMF_apply, hdeg2, Function.comp_apply, sub_add_cancel, ↓reduceIte,
            hadj_shift x v]
        · intro u hu; exact ite_eq_right fun h ↦ hu (eq_sub_of_add_eq h.symm)
    intro hforb
    have hz : μ.toMeasure {(0, 4)} = 0 :=
      (isForbiddenState_iff G (0, 4)).mp hforb hdeg_pos μ.toMeasure (Kernel.ofPMF p)
        inferInstance huac
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ_app] at hz
    simp at hz
  have hgood : HasAllowedStepCoupling G (F₀ : Set (Fin 8 × Fin 8)) (0, 4) :=
    (hasAllowedStepCoupling_iff_exists_neighborSet_equiv (F₀ : Set (Fin 8 × Fin 8))
      (hdeg2 0 ▸ (hdeg2 4).symm) (hdeg_pos 0)).mpr
      ⟨Fintype.equivOfCardEq (by simp [G.card_neighborSet_eq_degree, hdeg2]),
        fun u ↦ hdisj u.1 _ u.2 (Subtype.prop _)⟩
  obtain ⟨f₀, hfmax, hfval⟩ := (hasAllowedStepCoupling_iff_exists_maxFlow_val_eq_lcm G F₀
    (hdeg_pos 0) (hdeg_pos 4)).mp hgood
  refine ⟨hnforb, hlcm, ⟨f₀, hfmax, hfval.trans (by exact_mod_cast hlcm)⟩,
    fun f ↦ le_antisymm ?_ f.val_nonneg⟩
  let S : Finset ((G.neighborSet 0 ⊕ G.neighborSet 4) ⊕ Bool) :=
    (Finset.univ.disjSum ∅).disjSum {false}
  refine (f.val_le_arrowSum (S := S) (by simp [S]) (by simp [S])).trans_eq ?_
  rw [TauCeti.arrowSum_def]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
    Finset.sum_eq_zero fun e _ ↦ ?_
  rcases a with (u | _) | (_ | _) <;> rcases b with (_ | v) | (_ | _) <;>
    simp [S] at ha hb
  · exact (e.down (Finset.mem_compl.mpr (hdisj u.1 v.1 u.2 v.2))).elim
  · rw [TauCeti.AuxTerminalHom.eq_sink e, stepFlowCapacity, TauCeti.excessCapacity_sink]
    exact max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))
  · rw [TauCeti.AuxTerminalHom.eq_source e, stepFlowCapacity, TauCeti.excessCapacity_source]
    exact max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))
  · exact (IsEmpty.false e).elim

end NetworkFlow
end Papers.arxiv_1610_03418
