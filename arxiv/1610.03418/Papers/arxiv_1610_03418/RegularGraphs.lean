module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1610_03418.ForbiddenStates
public import Papers.arxiv_1610_03418.GraphClasses

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Regular Graphs and Minimum-Entropy Uniform Avoidance Couplings

This module formalizes Section 8.2 (`uac2.tex:698-778`) of Ewa J. Infeld, *Uniform Avoidance
Coupling of Simple Random Walks* (`arXiv:1610.03418v1`) under standard Lean axioms. It constructs
uniform, minimum-entropy, and super-Markovian avoidance couplings on `(n - 2)`-regular and
`(n - 3)`-regular finite graphs (including the 6-vertex complement-matching example of Figure 4
and Remark 8.6), formalizes the 12-vertex 4-regular counterexample of Example 8.7 (Figure 5) whose
forbidden-state closure is `Set.univ` at generation `5`, and proves Lemma 8.8 showing that every
regular graph admitting a uniform avoidance coupling admits a minimum-entropy one.

## Main declarations & source correspondence

* `uac2.tex:698-715`, `uac2.tex:721` (`(n - 2)`-regular graphs & Figure 4): `complUniqueNonAdjFun`,
  `complUniqueNonAdjIso`, `complUniqueNonAdjIso_apply`, `complUniqueNonAdjIso_symm_eq`,
  `complUniqueNonAdjIso_ne_and_not_adj`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_regular_card_sub_two`,
  `admitsUniformSRWAvoidanceCoupling_of_regular_card_sub_two`,
  `isSRWStationarySuperMarkovianAvoidanceCoupling_of_regular_card_sub_two`,
  `isSRWSuperMarkovianAvoidanceCoupling_of_regular_card_sub_two_dirac`, `complMatchingGraph6`,
  `complMatchingGraph6_isRegularOfDegree`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_complMatchingGraph6`,
  `isSRWStationarySuperMarkovianAvoidanceCoupling_complMatchingGraph6`.
* `uac2.tex:719`, `uac2.tex:721` (`(n - 3)`-regular graphs & Remark 8.6):
  `exists_iso_ne_and_not_adj_of_regular_card_sub_three`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_regular_card_sub_three`,
  `admitsUniformSRWAvoidanceCoupling_of_regular_card_sub_three`,
  `isSRWStationarySuperMarkovianAvoidanceCoupling_of_regular_card_sub_three`,
  `isSRWSuperMarkovianAvoidanceCoupling_of_regular_card_sub_three_dirac`.
* `uac2.tex:724-770` (Example 8.7 & Figure 5): `fig5EdgeFinset`, `fig5Graph12`,
  `fig5Graph12_isRegularOfDegree`, `fig5Graph12_connected`, `fig5Graph12_not_adj_zero_one`,
  `zero_one_mem_forbiddenGen_one_fig5Graph12`, `forbiddenGen_five_fig5Graph12_eq_univ`,
  `forbiddenClosure_fig5Graph12_eq_univ`, `not_admitsUniformSRWAvoidanceCoupling_fig5Graph12`.
* `uac2.tex:772-778` (Lemma 8.8):
  `admitsUniformSRWAvoidanceCoupling_iff_admitsMinEntropyUniformSRWAvoidanceCoupling_of_isRegular`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability InformationTheory
open scoped ENNReal

/-! ### `(n - 2)`-Regular Graphs (Section 8.2 & Remark 8.6) -/

section RegularSubTwo

private theorem compl_degree_eq_one_of_regular_card_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) : Gᶜ.degree v = 1 := by
  have hcompl := hreg.compl v
  have hcard : 3 ≤ Fintype.card V := by omega
  omega

/-- For an `(n - 2)`-regular graph (`n ≥ 3`), the unique vertex distinct from and non-adjacent to
`v`. -/
noncomputable def complUniqueNonAdjFun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) : V :=
  (Gᶜ.degree_eq_one_iff_existsUnique_adj.mp
    (compl_degree_eq_one_of_regular_card_sub_two G hreg hpos v)).choose

theorem complUniqueNonAdjFun_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) :
    Gᶜ.Adj v (complUniqueNonAdjFun G hreg hpos v) :=
  (Gᶜ.degree_eq_one_iff_existsUnique_adj.mp
    (compl_degree_eq_one_of_regular_card_sub_two G hreg hpos v)).choose_spec.1

theorem complUniqueNonAdjFun_eq_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) {v w : V} (hadj : Gᶜ.Adj v w) :
    w = complUniqueNonAdjFun G hreg hpos v :=
  (Gᶜ.degree_eq_one_iff_existsUnique_adj.mp
    (compl_degree_eq_one_of_regular_card_sub_two G hreg hpos v)).choose_spec.2 w hadj

@[simp]
theorem complUniqueNonAdjFun_involutive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) :
    complUniqueNonAdjFun G hreg hpos (complUniqueNonAdjFun G hreg hpos v) = v :=
  (complUniqueNonAdjFun_eq_of_adj G hreg hpos
    (complUniqueNonAdjFun_adj G hreg hpos v).symm).symm

/-- Graph automorphism of an `(n - 2)`-regular graph (`n ≥ 3`) mapping each vertex to its unique
non-adjacent distinct partner. -/
noncomputable def complUniqueNonAdjIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) : G ≃g G where
  toFun := complUniqueNonAdjFun G hreg hpos
  invFun := complUniqueNonAdjFun G hreg hpos
  left_inv := complUniqueNonAdjFun_involutive G hreg hpos
  right_inv := complUniqueNonAdjFun_involutive G hreg hpos
  map_rel_iff' {u v} := by
    have hinv : Function.Injective (complUniqueNonAdjFun G hreg hpos) := fun a b hab ↦ by
      simpa using congrArg (complUniqueNonAdjFun G hreg hpos) hab
    have hc : ∀ a b : V, Gᶜ.Adj a b →
        Gᶜ.Adj (complUniqueNonAdjFun G hreg hpos a) (complUniqueNonAdjFun G hreg hpos b) := by
      intro a b hab
      obtain rfl := complUniqueNonAdjFun_eq_of_adj G hreg hpos hab
      rw [complUniqueNonAdjFun_involutive G hreg hpos a]
      exact (complUniqueNonAdjFun_adj G hreg hpos a).symm
    have hceqv :
        Gᶜ.Adj (complUniqueNonAdjFun G hreg hpos u) (complUniqueNonAdjFun G hreg hpos v) ↔
          Gᶜ.Adj u v :=
      ⟨fun h ↦ by
        simpa [complUniqueNonAdjFun_involutive G hreg hpos] using hc _ _ h, hc u v⟩
    have hadj_iff : ∀ a b : V, G.Adj a b ↔ ¬ Gᶜ.Adj a b ∧ a ≠ b := fun a b ↦
      ⟨fun h ↦ ⟨fun hca ↦ hca.2 h, G.ne_of_adj h⟩,
        fun ⟨hnc, hne⟩ ↦ by_contra fun ha ↦ hnc (compl_adj G a b |>.mpr ⟨hne, ha⟩)⟩
    simp only [Equiv.coe_fn_mk, hadj_iff]
    exact and_congr (not_congr hceqv) hinv.ne_iff

@[simp]
theorem complUniqueNonAdjIso_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) :
    complUniqueNonAdjIso G hreg hpos v = complUniqueNonAdjFun G hreg hpos v := by
  rfl

@[simp]
theorem complUniqueNonAdjIso_symm_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) :
    (complUniqueNonAdjIso G hreg hpos).symm = complUniqueNonAdjIso G hreg hpos := by
  rfl

/-- `complUniqueNonAdjIso` maps every vertex to a distinct non-adjacent vertex. -/
theorem complUniqueNonAdjIso_ne_and_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 2))
    (hpos : 0 < Fintype.card V - 2) (v : V) :
    complUniqueNonAdjIso G hreg hpos v ≠ v ∧
      ¬ G.Adj v (complUniqueNonAdjIso G hreg hpos v) := by
  have hadj := complUniqueNonAdjFun_adj G hreg hpos v
  rw [compl_adj] at hadj
  exact ⟨hadj.1.symm, hadj.2⟩

/-- Every `(n - 2)`-regular finite graph (`n ≥ 3`) admits a minimum-entropy uniform avoidance
coupling of simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_regular_card_sub_two
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 2)) (hpos : 0 < Fintype.card V - 2) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact admitsMinEntropyUniformSRWAvoidanceCoupling_of_iso G (fun v ↦ hreg v ▸ hpos)
    (complUniqueNonAdjIso G hreg hpos) (complUniqueNonAdjIso_ne_and_not_adj G hreg hpos)

/-- Every `(n - 2)`-regular finite graph (`n ≥ 3`) admits a uniform avoidance coupling of simple
random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_regular_card_sub_two
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 2)) (hpos : 0 < Fintype.card V - 2) :
    AdmitsUniformSRWAvoidanceCoupling G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact admitsUniformSRWAvoidanceCoupling_of_iso G (fun v ↦ hreg v ▸ hpos)
    (complUniqueNonAdjIso G hreg hpos) (complUniqueNonAdjIso_ne_and_not_adj G hreg hpos)

/-- **Remark 8.6** for `(n - 2)`-regular graphs (`n ≥ 3`): the unique-non-neighbor automorphism
yields a stationary super-Markovian avoidance coupling with turn kernels `isoStepF` and
`isoStepG`. -/
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_of_regular_card_sub_two
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 2)) (hpos : 0 < Fintype.card V - 2) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ hreg v ▸ hpos
    let φ := complUniqueNonAdjIso G hreg hpos
    IsSRWStationarySuperMarkovianAvoidanceCoupling G hdeg
      (isoCouplingMeasure G hdeg φ) (isoStepF G hdeg) (isoStepG φ) :=
  isSRWStationarySuperMarkovianAvoidanceCoupling_iso G (fun v ↦ hreg v ▸ hpos)
    (complUniqueNonAdjIso G hreg hpos) (complUniqueNonAdjIso_ne_and_not_adj G hreg hpos)

/-- **Remark 8.6** for `(n - 2)`-regular graphs (`n ≥ 3`): starting from any distinct non-adjacent
pair `(x₀, y₀)`, the SRW-plus-deterministic-non-neighbor process is a super-Markovian avoidance
coupling. -/
theorem isSRWSuperMarkovianAvoidanceCoupling_of_regular_card_sub_two_dirac
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 2)) (hpos : 0 < Fintype.card V - 2)
    {x₀ y₀ : V} (hne : x₀ ≠ y₀) (hnadj : ¬ G.Adj x₀ y₀) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ hreg v ▸ hpos
    let φ := complUniqueNonAdjIso G hreg hpos
    IsSRWSuperMarkovianAvoidanceCoupling G hdeg
      (markovChainLaw (Measure.dirac (x₀, y₀))
        (superMarkovianKernel (isoStepF G hdeg) (isoStepG φ)))
      (isoStepF G hdeg) (isoStepG φ) fstCoord sndCoord := by
  have hy₀ : y₀ = complUniqueNonAdjIso G hreg hpos x₀ := by
    rw [complUniqueNonAdjIso_apply]
    exact complUniqueNonAdjFun_eq_of_adj G hreg hpos ((compl_adj G x₀ y₀).mpr ⟨hne, hnadj⟩)
  subst hy₀
  exact isSRWSuperMarkovianAvoidanceCoupling_iso_dirac G (fun v ↦ hreg v ▸ hpos)
    (complUniqueNonAdjIso G hreg hpos) (complUniqueNonAdjIso_ne_and_not_adj G hreg hpos) x₀

/-- Concrete 6-vertex `4`-regular graph of Figure 4 (`uac2.tex:700-715`), obtained from `K_6` by
removing the perfect matching `{0-1, 2-3, 4-5}` in the complement. -/
def complMatchingGraph6 : SimpleGraph (Fin 6) :=
  (⊤ : SimpleGraph (Fin 6)) \ SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3), s(4, 5)}

@[simp]
theorem complMatchingGraph6_adj (u v : Fin 6) :
    complMatchingGraph6.Adj u v ↔
      u ≠ v ∧ s(u, v) ≠ s(0, 1) ∧ s(u, v) ≠ s(2, 3) ∧ s(u, v) ≠ s(4, 5) := by
  simp only [complMatchingGraph6, sdiff_adj, top_adj, fromEdgeSet_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_and]
  tauto

instance instDecidableRelComplMatchingGraph6Adj : DecidableRel complMatchingGraph6.Adj :=
  fun u v ↦ decidable_of_iff _ (complMatchingGraph6_adj u v).symm

/-- `complMatchingGraph6` is `4`-regular (`6 - 2 = 4`). -/
theorem complMatchingGraph6_isRegularOfDegree : complMatchingGraph6.IsRegularOfDegree 4 := by
  intro v; rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide

/-- Figure 4 witness: `complMatchingGraph6` admits a minimum-entropy uniform avoidance coupling of
simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_complMatchingGraph6 :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling complMatchingGraph6 :=
  admitsMinEntropyUniformSRWAvoidanceCoupling_of_regular_card_sub_two complMatchingGraph6
    complMatchingGraph6_isRegularOfDegree (by decide)

/-- Figure 4 witness: `complMatchingGraph6` admits a uniform avoidance coupling of simple random
walks. -/
theorem admitsUniformSRWAvoidanceCoupling_complMatchingGraph6 :
    AdmitsUniformSRWAvoidanceCoupling complMatchingGraph6 :=
  admitsUniformSRWAvoidanceCoupling_of_regular_card_sub_two complMatchingGraph6
    complMatchingGraph6_isRegularOfDegree (by decide)

/-- Figure 4 witness: `complMatchingGraph6` admits a stationary super-Markovian avoidance coupling
driven by `complUniqueNonAdjIso`. -/
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_complMatchingGraph6 :
    let hdeg : ∀ v, 0 < complMatchingGraph6.degree v :=
      fun v ↦ complMatchingGraph6_isRegularOfDegree v ▸ (by decide)
    let φ := complUniqueNonAdjIso complMatchingGraph6 complMatchingGraph6_isRegularOfDegree
      (by decide)
    IsSRWStationarySuperMarkovianAvoidanceCoupling complMatchingGraph6 hdeg
      (isoCouplingMeasure complMatchingGraph6 hdeg φ) (isoStepF complMatchingGraph6 hdeg)
      (isoStepG φ) :=
  isSRWStationarySuperMarkovianAvoidanceCoupling_of_regular_card_sub_two complMatchingGraph6
    complMatchingGraph6_isRegularOfDegree (by decide)

end RegularSubTwo

/-! ### `(n - 3)`-Regular Graphs (Section 8.2 & Remark 8.6) -/

section RegularSubThree

/-- **Automorphism of `(n - 3)`-regular graphs (`uac2.tex:719`)**: every `(n - 3)`-regular
finite graph (`n ≥ 4`) admits an automorphism `φ : G ≃g G` sending each vertex `v` to a distinct
non-adjacent vertex (its oriented cycle neighbor in `Gᶜ`). -/
theorem exists_iso_ne_and_not_adj_of_regular_card_sub_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (hpos : 0 < Fintype.card V - 3) :
    ∃ φ : G ≃g G, ∀ v : V, φ v ≠ v ∧ ¬ G.Adj v (φ v) := by
  classical
  have hcard4 : 4 ≤ Fintype.card V := by omega
  have hdeg2 : ∀ v : V, Gᶜ.degree v = 2 := fun v ↦ by
    have hc := hreg.compl v
    omega
  have hcyc : Gᶜ.IsCycles := fun v _ ↦ by
    rw [← Set.fintypeCard_eq_ncard, Gᶜ.card_neighborSet_eq_degree, hdeg2 v]
  have hn_nbr : ∀ v : V, (Gᶜ.neighborSet v).Nonempty := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Gᶜ.card_neighborFinset_eq_degree, hdeg2 v]; decide)
    exact ⟨w, (Gᶜ.mem_neighborFinset v w).mp hw⟩
  let v₀ (c : Gᶜ.ConnectedComponent) : V := c.nonempty_supp.some
  have hv₀ (c : Gᶜ.ConnectedComponent) : v₀ c ∈ c.supp := c.nonempty_supp.some_mem
  have hcex (c : Gᶜ.ConnectedComponent) :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hv₀ c) (hn_nbr (v₀ c))
  let p (c : Gᶜ.ConnectedComponent) : Gᶜ.Walk (v₀ c) (v₀ c) := (hcex c).choose
  have hp_cyc (c : Gᶜ.ConnectedComponent) : (p c).IsCycle := (hcex c).choose_spec.1
  have hp_verts (c : Gᶜ.ConnectedComponent) : (p c).toSubgraph.verts = c.supp :=
    (hcex c).choose_spec.2
  have hp_len (c : Gᶜ.ConnectedComponent) : 3 ≤ (p c).length := (hp_cyc c).isCircuit.three_le_length
  let _ (c : Gᶜ.ConnectedComponent) : NeZero (p c).length := ⟨by have := hp_len c; omega⟩
  have hinj (c : Gᶜ.ConnectedComponent) :
      Function.Injective (fun i : Fin (p c).length ↦ (p c).getVert i.val) := fun i j hij ↦ by
    have hinjOn := (hp_cyc c).getVert_injOn'
    exact Fin.ext (hinjOn (by simp only [Set.mem_ofPred_eq]; have := i.isLt; omega)
      (by simp only [Set.mem_ofPred_eq]; have := j.isLt; omega) hij)
  have hex_fin : ∀ (c : Gᶜ.ConnectedComponent) (v : V), v ∈ c.supp →
      ∃ i : Fin (p c).length, (p c).getVert i.val = v := fun c v hv ↦ by
    have hsupp : v ∈ (p c).support :=
      (SimpleGraph.Walk.mem_verts_toSubgraph (p c)).mp (hp_verts c ▸ hv)
    obtain ⟨n, hnv, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hsupp
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact ⟨⟨n, hlt⟩, hnv⟩
    · refine ⟨⟨0, by have := hp_len c; omega⟩, ?_⟩
      rwa [Walk.getVert_zero, ← Walk.getVert_length (p c)]
  have hadj_next : ∀ (c : Gᶜ.ConnectedComponent) (k : Fin (p c).length),
      Gᶜ.Adj ((p c).getVert k.val) ((p c).getVert (k + 1).val) := fun c k ↦ by
    have hadj := (p c).adj_getVert_succ k.isLt
    have hval : (k + 1 : Fin (p c).length).val = (k.val + 1) % (p c).length := by
      simp [Fin.val_add]
    by_cases hk : k.val + 1 < (p c).length
    · rwa [hval, Nat.mod_eq_of_lt hk]
    · have heq : k.val + 1 = (p c).length := by have := k.isLt; omega
      have hmod : (k.val + 1) % (p c).length = 0 := by rw [heq, Nat.mod_self]
      have hv0eq : (p c).getVert 0 = (p c).getVert (p c).length :=
        (Walk.getVert_zero (p c)).trans (Walk.getVert_length (p c)).symm
      rw [hval, hmod, hv0eq]
      simpa [heq] using hadj
  let idx (v : V) : Fin (p (Gᶜ.connectedComponentMk v)).length :=
    (hex_fin (Gᶜ.connectedComponentMk v) v ConnectedComponent.connectedComponentMk_mem).choose
  have hidx (v : V) : (p (Gᶜ.connectedComponentMk v)).getVert (idx v).val = v :=
    (hex_fin (Gᶜ.connectedComponentMk v) v ConnectedComponent.connectedComponentMk_mem).choose_spec
  let φFun (v : V) : V :=
    (p (Gᶜ.connectedComponentMk v)).getVert (idx v + 1).val
  let ψFun (v : V) : V :=
    (p (Gᶜ.connectedComponentMk v)).getVert (idx v - 1).val
  have hφ_adj : ∀ v : V, Gᶜ.Adj v (φFun v) := fun v ↦ by
    simpa only [hidx v, φFun] using hadj_next (Gᶜ.connectedComponentMk v) (idx v)
  have hψ_adj : ∀ v : V, Gᶜ.Adj v (ψFun v) := fun v ↦ by
    have h := hadj_next (Gᶜ.connectedComponentMk v) (idx v - 1)
    rw [sub_add_cancel, hidx v] at h
    exact h.symm
  have hφ_left : ∀ v : V, ψFun (φFun v) = v := fun v ↦ by
    have hcc : Gᶜ.connectedComponentMk (φFun v) = Gᶜ.connectedComponentMk v :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj (hφ_adj v)).symm
    have hsame : ∀ {c₁ c₂ : Gᶜ.ConnectedComponent} (hc : c₁ = c₂)
        {k₁ : Fin (p c₁).length} {k₂ : Fin (p c₂).length},
        (p c₁).getVert k₁.val = (p c₂).getVert k₂.val →
        (p c₁).getVert (k₁ - 1).val = (p c₂).getVert (k₂ - 1).val := by
      rintro c₁ c₂ rfl k₁ k₂ hget
      obtain rfl := hinj c₁ hget
      rfl
    have heq := hsame hcc (hidx (φFun v))
    rw [add_sub_cancel_right, hidx v] at heq
    exact heq
  have hφ_right : ∀ v : V, φFun (ψFun v) = v := fun v ↦ by
    have hcc : Gᶜ.connectedComponentMk (ψFun v) = Gᶜ.connectedComponentMk v :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj (hψ_adj v)).symm
    have hsame : ∀ {c₁ c₂ : Gᶜ.ConnectedComponent} (hc : c₁ = c₂)
        {k₁ : Fin (p c₁).length} {k₂ : Fin (p c₂).length},
        (p c₁).getVert k₁.val = (p c₂).getVert k₂.val →
        (p c₁).getVert (k₁ + 1).val = (p c₂).getVert (k₂ + 1).val := by
      rintro c₁ c₂ rfl k₁ k₂ hget
      obtain rfl := hinj c₁ hget
      rfl
    have heq := hsame hcc (hidx (ψFun v))
    rw [sub_add_cancel, hidx v] at heq
    exact heq
  have hne_φψ : ∀ v : V, φFun v ≠ ψFun v := fun v heq ↦ by
    have hk := hinj (Gᶜ.connectedComponentMk v) heq
    have hl := hp_len (Gᶜ.connectedComponentMk v)
    have hk' : (1 + 1 : Fin (p (Gᶜ.connectedComponentMk v)).length) = 0 := by
      have h0 := congrArg (· + (1 - idx v)) hk
      simpa [add_assoc, sub_eq_add_neg, add_left_comm, add_comm] using h0
    have h1 : (1 : Fin (p (Gᶜ.connectedComponentMk v)).length).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hval := congrArg Fin.val hk'
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
    omega
  have hnbr_eq : ∀ u : V, Gᶜ.neighborFinset u = {φFun u, ψFun u} := fun u ↦ by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hφ_adj u
      · exact hψ_adj u
    · rw [Finset.card_pair (hne_φψ u), Gᶜ.card_neighborFinset_eq_degree, hdeg2 u]
  have hc_fwd : ∀ {f g : V → V}, (∀ v, Gᶜ.Adj v (f v)) → (∀ v, f (g v) = v) →
      (∀ u, Gᶜ.neighborFinset u = {f u, g u}) →
      ∀ u v : V, Gᶜ.Adj u v → Gᶜ.Adj (f u) (f v) := by
    intro f g hf hfg hnbr u v huv
    have hvmem : v ∈ Gᶜ.neighborFinset u := (Gᶜ.mem_neighborFinset u v).mpr huv
    rw [hnbr u, Finset.mem_insert, Finset.mem_singleton] at hvmem
    rcases hvmem with rfl | rfl
    · exact hf (f u)
    · rw [hfg u]; exact (hf u).symm
  have hcadj_iff : ∀ u v : V, Gᶜ.Adj (φFun u) (φFun v) ↔ Gᶜ.Adj u v := fun u v ↦ by
    refine ⟨fun h ↦ ?_, hc_fwd hφ_adj hφ_right hnbr_eq u v⟩
    have hψ_nbr : ∀ x : V, Gᶜ.neighborFinset x = {ψFun x, φFun x} := fun x ↦ by
      rw [hnbr_eq x, Finset.pair_comm]
    have h2 := hc_fwd hψ_adj hφ_left hψ_nbr (φFun u) (φFun v) h
    rwa [hφ_left u, hφ_left v] at h2
  have hinj_φ : Function.Injective φFun := fun a b hab ↦ by
    have h := congrArg ψFun hab
    rwa [hφ_left a, hφ_left b] at h
  have hadj_iff : ∀ a b : V, G.Adj a b ↔ ¬ Gᶜ.Adj a b ∧ a ≠ b := fun a b ↦
    ⟨fun h ↦ ⟨fun hca ↦ hca.2 h, G.ne_of_adj h⟩,
      fun ⟨hnc, hne⟩ ↦ by_contra fun ha ↦ hnc (compl_adj G a b |>.mpr ⟨hne, ha⟩)⟩
  refine ⟨⟨⟨φFun, ψFun, hφ_left, hφ_right⟩, fun {u v} ↦ ?_⟩, fun v ↦ ?_⟩
  · simp only [Equiv.coe_fn_mk, hadj_iff]
    exact and_congr (not_congr (hcadj_iff u v)) hinj_φ.ne_iff
  · have hadj := hφ_adj v
    rw [compl_adj] at hadj
    exact ⟨hadj.1.symm, hadj.2⟩

/-- Every `(n - 3)`-regular finite graph (`n ≥ 4`) admits a minimum-entropy uniform avoidance
coupling of simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_regular_card_sub_three
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (hpos : 0 < Fintype.card V - 3) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨φ, hφ⟩ := exists_iso_ne_and_not_adj_of_regular_card_sub_three G hreg hpos
  exact admitsMinEntropyUniformSRWAvoidanceCoupling_of_iso G (fun v ↦ hreg v ▸ hpos) φ hφ

/-- Every `(n - 3)`-regular finite graph (`n ≥ 4`) admits a uniform avoidance coupling of simple
random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_regular_card_sub_three
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (hpos : 0 < Fintype.card V - 3) :
    AdmitsUniformSRWAvoidanceCoupling G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨φ, hφ⟩ := exists_iso_ne_and_not_adj_of_regular_card_sub_three G hreg hpos
  exact admitsUniformSRWAvoidanceCoupling_of_iso G (fun v ↦ hreg v ▸ hpos) φ hφ

/-- **Remark 8.6** for `(n - 3)`-regular graphs (`n ≥ 4`): orienting every cycle of `Gᶜ` produces
an automorphism `φ : G ≃g G` and a stationary super-Markovian avoidance coupling with turn kernels
`isoStepF` and `isoStepG φ`. -/
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_of_regular_card_sub_three
    {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (hpos : 0 < Fintype.card V - 3) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ hreg v ▸ hpos
    ∃ φ : G ≃g G, (∀ v : V, φ v ≠ v ∧ ¬ G.Adj v (φ v)) ∧
      IsSRWStationarySuperMarkovianAvoidanceCoupling G hdeg
        (isoCouplingMeasure G hdeg φ) (isoStepF G hdeg) (isoStepG φ) := by
  obtain ⟨φ, hφ⟩ := exists_iso_ne_and_not_adj_of_regular_card_sub_three G hreg hpos
  exact ⟨φ, hφ, isSRWStationarySuperMarkovianAvoidanceCoupling_iso G (fun v ↦ hreg v ▸ hpos) φ hφ⟩

/-- **Remark 8.6** for `(n - 3)`-regular graphs (`n ≥ 4`): starting from any state `(x₀, φ x₀)`
with `φ x₀` the clockwise neighbor of `x₀` in `Gᶜ`, the SRW-plus-deterministic-clockwise-step
process is a super-Markovian avoidance coupling. -/
theorem isSRWSuperMarkovianAvoidanceCoupling_of_regular_card_sub_three_dirac
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (hpos : 0 < Fintype.card V - 3) :
    let hdeg : ∀ v, 0 < G.degree v := fun v ↦ hreg v ▸ hpos
    ∃ φ : G ≃g G, (∀ v : V, φ v ≠ v ∧ ¬ G.Adj v (φ v)) ∧
      ∀ x₀ : V, IsSRWSuperMarkovianAvoidanceCoupling G hdeg
        (markovChainLaw (Measure.dirac (x₀, φ x₀))
          (superMarkovianKernel (isoStepF G hdeg) (isoStepG φ)))
        (isoStepF G hdeg) (isoStepG φ) fstCoord sndCoord := by
  obtain ⟨φ, hφ⟩ := exists_iso_ne_and_not_adj_of_regular_card_sub_three G hreg hpos
  exact ⟨φ, hφ, fun x₀ ↦
    isSRWSuperMarkovianAvoidanceCoupling_iso_dirac G (fun v ↦ hreg v ▸ hpos) φ hφ x₀⟩

end RegularSubThree

/-! ### 12-Vertex `4`-Regular Counterexample (Example 8.7, Figure 5) -/

section Fig5Example

/-- Edge set of the 12-vertex `4`-regular graph in Figure 5 (`uac2.tex:728-767`), with `0..11`
corresponding to labels `1..12`. -/
def fig5EdgeFinset : Finset (Sym2 (Fin 12)) :=
  { s(0, 2), s(0, 3), s(0, 4), s(0, 5),
    s(1, 6), s(1, 7), s(1, 8), s(1, 9),
    s(2, 6), s(2, 7), s(2, 8),
    s(3, 6), s(3, 7), s(3, 10),
    s(4, 6), s(4, 7), s(4, 11),
    s(5, 8), s(5, 9), s(5, 10),
    s(8, 11), s(9, 10), s(9, 11), s(10, 11) }

/-- The 12-vertex `4`-regular graph of Example 8.7 (Figure 5, `uac2.tex:726-770`). -/
def fig5Graph12 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromEdgeSet (fig5EdgeFinset : Set (Sym2 (Fin 12)))

@[simp]
theorem fig5Graph12_adj (u v : Fin 12) :
    fig5Graph12.Adj u v ↔ s(u, v) ∈ fig5EdgeFinset ∧ u ≠ v := by
  simp [fig5Graph12, fromEdgeSet_adj]

instance instDecidableRelFig5Graph12Adj : DecidableRel fig5Graph12.Adj :=
  fun u v ↦ decidable_of_iff _ (fig5Graph12_adj u v).symm

/-- `fig5Graph12` is `4`-regular. -/
theorem fig5Graph12_isRegularOfDegree : fig5Graph12.IsRegularOfDegree 4 := by
  intro v; rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide

/-- `fig5Graph12` is connected. -/
theorem fig5Graph12_connected : fig5Graph12.Connected := by
  have hadj : ∀ u v : Fin 12, fig5Graph12.Adj u v → fig5Graph12.Reachable u v :=
    fun _ _ h ↦ h.reachable
  have h02 : fig5Graph12.Reachable 0 2 := hadj 0 2 (by decide)
  have h03 : fig5Graph12.Reachable 0 3 := hadj 0 3 (by decide)
  have h04 : fig5Graph12.Reachable 0 4 := hadj 0 4 (by decide)
  have h05 : fig5Graph12.Reachable 0 5 := hadj 0 5 (by decide)
  have h06 : fig5Graph12.Reachable 0 6 := h02.trans (hadj 2 6 (by decide))
  have h07 : fig5Graph12.Reachable 0 7 := h02.trans (hadj 2 7 (by decide))
  have h08 : fig5Graph12.Reachable 0 8 := h02.trans (hadj 2 8 (by decide))
  have h09 : fig5Graph12.Reachable 0 9 := h05.trans (hadj 5 9 (by decide))
  have h010 : fig5Graph12.Reachable 0 10 := h05.trans (hadj 5 10 (by decide))
  have h011 : fig5Graph12.Reachable 0 11 := h04.trans (hadj 4 11 (by decide))
  have h01 : fig5Graph12.Reachable 0 1 := h06.trans (hadj 6 1 (by decide))
  have hreach : ∀ v : Fin 12, fig5Graph12.Reachable 0 v := fun v ↦ by
    fin_cases v <;> (first | exact Reachable.refl 0 | assumption)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Vertices `0` and `1` (labels `1` and `2`) are non-adjacent in `fig5Graph12`. -/
theorem fig5Graph12_not_adj_zero_one : ¬ fig5Graph12.Adj 0 1 := by decide

section Fig5Elimination

private def fig5Nbrs : Fin 12 → List (Fin 12)
  | 0 => [2, 3, 4, 5]
  | 1 => [6, 7, 8, 9]
  | 2 => [0, 6, 7, 8]
  | 3 => [0, 6, 7, 10]
  | 4 => [0, 6, 7, 11]
  | 5 => [0, 8, 9, 10]
  | 6 => [1, 2, 3, 4]
  | 7 => [1, 2, 3, 4]
  | 8 => [1, 2, 5, 11]
  | 9 => [1, 5, 10, 11]
  | 10 => [3, 5, 9, 11]
  | 11 => [4, 8, 9, 10]

private theorem fig5Nbrs_nodup (x : Fin 12) : (fig5Nbrs x).Nodup := by
  fin_cases x <;> decide

private theorem fig5Graph12_adj_iff_mem_fig5Nbrs (x u : Fin 12) :
    fig5Graph12.Adj x u ↔ u ∈ fig5Nbrs x := by
  revert x u; decide

private def fig5Bit (R : Fin 12 → Nat) (x y : Fin 12) : Bool :=
  Nat.testBit (R x) y.val

private def fig5PickSub : Nat → List (Fin 12) → List (Fin 12)
  | _, [] => []
  | m, a :: as => if m % 2 = 1 then a :: fig5PickSub (m / 2) as else fig5PickSub (m / 2) as

private theorem fig5PickSub_subset (m : Nat) (l : List (Fin 12)) :
    ∀ u ∈ fig5PickSub m l, u ∈ l := by
  induction l generalizing m with
  | nil => simp [fig5PickSub]
  | cons a as ih =>
    intro u hu
    dsimp [fig5PickSub] at hu
    split_ifs at hu with hm
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (m / 2) u hu')
    · exact List.mem_cons_of_mem a (ih (m / 2) u hu)

private theorem fig5PickSub_nodup (m : Nat) {l : List (Fin 12)} (hl : l.Nodup) :
    (fig5PickSub m l).Nodup := by
  induction l generalizing m with
  | nil => simp [fig5PickSub]
  | cons a as ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, has⟩
    dsimp [fig5PickSub]
    split_ifs
    · exact List.nodup_cons.mpr
        ⟨fun hm ↦ ha (fig5PickSub_subset (m / 2) as a hm), ih (m / 2) has⟩
    · exact ih (m / 2) has

private def fig5SubsetFails (R : Fin 12 → Nat) (x y : Fin 12) (m : Nat) : Bool :=
  let subA := fig5PickSub m (fig5Nbrs x)
  let subB := (fig5Nbrs y).filter fun v ↦ subA.any fun u ↦ !fig5Bit R u v
  subB.length < subA.length

private def fig5AnyMask (R : Fin 12 → Nat) (x y : Fin 12) : Nat → Bool
  | 0 => false
  | k + 1 => fig5SubsetFails R x y k || fig5AnyMask R x y k

private theorem exists_mask_of_fig5AnyMask (R : Fin 12 → Nat) (x y : Fin 12) :
    ∀ k, fig5AnyMask R x y k = true → ∃ m, fig5SubsetFails R x y m = true
  | 0, h => by simp [fig5AnyMask] at h
  | k + 1, h => by
    simp only [fig5AnyMask, Bool.or_eq_true] at h
    rcases h with hk | hrest
    · exact ⟨k, hk⟩
    · exact exists_mask_of_fig5AnyMask R x y k hrest

private theorem not_hasAllowedStepCoupling_of_fig5AnyMask
    (R : Fin 12 → Nat) {F' : Set (Fin 12 × Fin 12)}
    (hR : ∀ u v : Fin 12, fig5Bit R u v = true → (u, v) ∈ F')
    {x y : Fin 12} (hfail : fig5AnyMask R x y 16 = true) :
    ¬ HasAllowedStepCoupling fig5Graph12 F' (x, y) := by
  obtain ⟨m, hm⟩ := exists_mask_of_fig5AnyMask R x y 16 hfail
  let subA := fig5PickSub m (fig5Nbrs x)
  let subB := (fig5Nbrs y).filter fun v ↦ subA.any fun u ↦ !fig5Bit R u v
  have hlt : subB.length < subA.length := by simpa [fig5SubsetFails] using hm
  have hAnd : subA.Nodup := fig5PickSub_nodup m (fig5Nbrs_nodup x)
  have hBnd : subB.Nodup := (fig5Nbrs_nodup y).filter _
  rw [hasAllowedStepCoupling_iff_forall_finset_le]
  rintro ⟨_, _, hhall⟩
  have hA_sub : subA.toFinset ⊆ fig5Graph12.neighborFinset x := fun u hu ↦ by
    rw [mem_neighborFinset, fig5Graph12_adj_iff_mem_fig5Nbrs]
    exact fig5PickSub_subset m (fig5Nbrs x) u (List.mem_toFinset.mp hu)
  have hB_sub : subB.toFinset ⊆ fig5Graph12.neighborFinset y := fun v hv ↦ by
    rw [mem_neighborFinset, fig5Graph12_adj_iff_mem_fig5Nbrs]
    exact (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
  have hle := hhall subA.toFinset hA_sub subB.toFinset hB_sub fun u hu v hv hnF ↦ by
    rw [List.mem_toFinset] at hu ⊢
    rw [mem_neighborFinset, fig5Graph12_adj_iff_mem_fig5Nbrs] at hv
    refine List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨u, hu, ?_⟩⟩
    cases hb : fig5Bit R u v
    · rfl
    · exact absurd (hR u v hb) hnF
  rw [fig5Graph12_isRegularOfDegree x, fig5Graph12_isRegularOfDegree y,
    List.toFinset_card_of_nodup hAnd, List.toFinset_card_of_nodup hBnd] at hle
  omega

private def fig5Row0 : Fin 12 → Nat
  | 0 => 61 | 1 => 962 | 2 => 453 | 3 => 1225 | 4 => 2257 | 5 => 1825
  | 6 => 94 | 7 => 158 | 8 => 2342 | 9 => 3618 | 10 => 3624 | 11 => 3856

private def fig5Row1 : Fin 12 → Nat
  | 0 => 63 | 1 => 963 | 2 => 453 | 3 => 1225 | 4 => 2257 | 5 => 1825
  | 6 => 94 | 7 => 158 | 8 => 2342 | 9 => 3618 | 10 => 3624 | 11 => 3856

private def fig5Row2 : Fin 12 → Nat
  | 0 => 63 | 1 => 963 | 2 => 965 | 3 => 1481 | 4 => 2513 | 5 => 2017
  | 6 => 126 | 7 => 190 | 8 => 2366 | 9 => 3622 | 10 => 3624 | 11 => 3856

private def fig5Row3 : Fin 12 → Nat
  | 0 => 2111 | 1 => 1987 | 2 => 4037 | 3 => 1993 | 4 => 4049 | 5 => 2017
  | 6 => 2174 | 7 => 2238 | 8 => 3390 | 9 => 3646 | 10 => 3902 | 11 => 4053

private def fig5Row4 : Fin 12 → Nat
  | 0 => 3647 | 1 => 4051 | 2 => 4053 | 3 => 4057 | 4 => 4095 | 5 => 4081
  | 6 => 3710 | 7 => 3774 | 8 => 3902 | 9 => 4095 | 10 => 4095 | 11 => 4095

private def fig5Row5 : Fin 12 → Nat := fun _ ↦ 4095

private theorem fig5_step_bridge {i : ℕ} (R R' : Fin 12 → Nat)
    (hR : ∀ u v : Fin 12, fig5Bit R u v = true → (u, v) ∈ forbiddenGen fig5Graph12 i)
    (hstep : ∀ x y : Fin 12, fig5Bit R' x y = true →
      fig5Bit R x y = true ∨ fig5AnyMask R x y 16 = true) :
    ∀ u v : Fin 12, fig5Bit R' u v = true → (u, v) ∈ forbiddenGen fig5Graph12 (i + 1) := by
  intro u v huv
  rw [mem_forbiddenGen_succ_iff]
  rcases hstep u v huv with hprev | hfail
  · exact Or.inl (hR u v hprev)
  · exact Or.inr (not_hasAllowedStepCoupling_of_fig5AnyMask R hR hfail)

end Fig5Elimination

/-- `(0, 1) ∈ forbiddenGen fig5Graph12 1` (`uac2.tex:769`), witnessed by `A = {2, 3, 4}` and
`B = {8, 9}`. -/
theorem zero_one_mem_forbiddenGen_one_fig5Graph12 : (0, 1) ∈ forbiddenGen fig5Graph12 1 := by
  rw [mem_forbiddenGen_succ_iff]; right
  rw [hasAllowedStepCoupling_iff_forall_finset_le]
  rintro ⟨_, _, hhall⟩
  have hAB : ∀ u ∈ ({2, 3, 4} : Finset (Fin 12)),
      ∀ v ∈ fig5Graph12.neighborFinset 1, ¬ (u = v ∨ v ∈ fig5Nbrs u) →
      v ∈ ({8, 9} : Finset (Fin 12)) := by decide
  have hle := hhall ({2, 3, 4} : Finset (Fin 12)) (by decide) ({8, 9} : Finset (Fin 12))
    (by decide) (fun u hu v hv hnF ↦ by
      rw [mem_forbiddenGen_zero_iff, fig5Graph12_adj_iff_mem_fig5Nbrs] at hnF
      exact hAB u hu v hv hnF)
  revert hle; decide

/-- At generation `5`, every vertex pair of `fig5Graph12` is forbidden (`F_5 = Set.univ`). -/
theorem forbiddenGen_five_fig5Graph12_eq_univ : forbiddenGen fig5Graph12 5 = Set.univ := by
  have h0 : ∀ u v : Fin 12, fig5Bit fig5Row0 u v = true → (u, v) ∈ forbiddenGen fig5Graph12 0 := by
    have h0dec : ∀ u v : Fin 12, fig5Bit fig5Row0 u v = true → u = v ∨ v ∈ fig5Nbrs u := by decide
    intro u v huv
    rw [mem_forbiddenGen_zero_iff, fig5Graph12_adj_iff_mem_fig5Nbrs]
    exact h0dec u v huv
  have h1 := fig5_step_bridge fig5Row0 fig5Row1 h0 (by decide)
  have h2 := fig5_step_bridge fig5Row1 fig5Row2 h1 (by decide)
  have h3 := fig5_step_bridge fig5Row2 fig5Row3 h2 (by decide)
  have h4 := fig5_step_bridge fig5Row3 fig5Row4 h3 (by decide)
  have h5 := fig5_step_bridge fig5Row4 fig5Row5 h4 (by decide)
  have hall : ∀ u v : Fin 12, fig5Bit fig5Row5 u v = true := by decide
  rw [Set.eq_univ_iff_forall]
  rintro ⟨u, v⟩
  exact h5 u v (hall u v)

/-- The forbidden-state closure of `fig5Graph12` is `Set.univ`. -/
theorem forbiddenClosure_fig5Graph12_eq_univ : forbiddenClosure fig5Graph12 = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _)
    (forbiddenGen_five_fig5Graph12_eq_univ ▸ subset_forbiddenClosure fig5Graph12 5)

/-- **Example 8.7**: `fig5Graph12` is a `4`-regular connected graph on `12` vertices that does not
admit a uniform avoidance coupling of simple random walks. -/
theorem not_admitsUniformSRWAvoidanceCoupling_fig5Graph12 :
    ¬ AdmitsUniformSRWAvoidanceCoupling fig5Graph12 :=
  (admitsUniformSRWAvoidanceCoupling_iff_forbiddenClosure_ne_univ
    (fun v ↦ by rw [fig5Graph12_isRegularOfDegree v]; decide)).not.mpr
      (not_not.mpr forbiddenClosure_fig5Graph12_eq_univ)

end Fig5Example

/-! ### Minimum Entropy Equivalence for Regular Graphs (Lemma 8.8) -/

section RegularMinEntropy

private theorem srwPMF_eq_map_uniformFintype {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (x : V) :
    let _ : Nonempty (G.neighborSet x) :=
      let ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj x).mp (hdeg x)
      ⟨⟨w, (G.mem_neighborSet x w).mpr hw⟩⟩
    G.srwPMF hdeg x = (PMF.uniformFintype (G.neighborSet x)).map Subtype.val := by
  classical
  have _ : Nonempty (G.neighborSet x) :=
    let ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj x).mp (hdeg x)
    ⟨⟨w, (G.mem_neighborSet x w).mpr hw⟩⟩
  ext y
  rw [PMF.map_apply]
  by_cases hadj : G.Adj x y
  · rw [G.srwPMF_apply_of_adj hdeg hadj,
      tsum_eq_single (⟨y, (G.mem_neighborSet x y).mpr hadj⟩ : G.neighborSet x)]
    · simp only [ite_true, PMF.uniformFintype_apply]
      congr 2
      exact (G.card_neighborSet_eq_degree x).symm
    · intro u hu
      exact ite_eq_right fun hyu ↦ hu (Subtype.ext hyu.symm)
  · rw [G.srwPMF_apply_of_not_adj hdeg hadj]
    symm
    refine tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun (hyu : y = (u : V)) ↦
      hadj (by rw [hyu]; exact u.2)

private theorem map_uniformFintype_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    exact ite_eq_right fun hba ↦ ha (e.injective (by simpa using hba.symm))

/-- **Lemma 8.8 (`uac2.tex:772-778`)**: a finite `d`-regular graph admits a uniform avoidance
coupling of simple random walks if and only if it admits a minimum-entropy one. -/
theorem
    admitsUniformSRWAvoidanceCoupling_iff_admitsMinEntropyUniformSRWAvoidanceCoupling_of_isRegular
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    AdmitsUniformSRWAvoidanceCoupling G ↔ AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  classical
  refine ⟨fun hadm ↦ ?_, fun hmin ↦ ?_⟩
  · obtain ⟨hdeg, _, _, _, _⟩ := (admitsUniformSRWAvoidanceCoupling_iff G).mp hadm
    have hne : forbiddenClosure G ≠ Set.univ :=
      (admitsUniformSRWAvoidanceCoupling_iff_forbiddenClosure_ne_univ hdeg).mp hadm
    let S : Set (V × V) := (forbiddenClosure G)ᶜ
    have hS : S.Nonempty := Set.nonempty_compl.mpr hne
    have hne_nbr : ∀ v : V, Nonempty (G.neighborSet v) := fun v ↦
      let ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (hdeg v)
      ⟨⟨w, (G.mem_neighborSet v w).mpr hw⟩⟩
    have hex : ∀ q ∈ S, ∃ e : G.neighborSet q.1 ≃ G.neighborSet q.2,
        ∀ u : G.neighborSet q.1, ((u : V), (e u : V)) ∈ S := fun q hq ↦
      (hasAllowedStepCoupling_iff_exists_neighborSet_equiv (forbiddenClosure G)
        ((hreg q.1).trans (hreg q.2).symm) (hdeg q.1)).mp
        (hasAllowedStepCoupling_of_notMem_forbiddenClosure hq)
    let p (q : V × V) : PMF (V × V) :=
      if hq : q ∈ S then
        let _ : Nonempty (G.neighborSet q.1) := hne_nbr q.1
        (PMF.uniformFintype (G.neighborSet q.1)).map fun (u : G.neighborSet q.1) ↦
          ((u : V), ((hex q hq).choose u : V))
      else PMF.pure q
    obtain ⟨s, hs, hsupp⟩ := exists_isUniformSRWAvoidanceCoupling_of_closedSet G hdeg hS
      (fun _ hq ↦ ne_and_not_adj_of_notMem_forbiddenClosure hq) p
      (fun q hq q' hq' ↦ by
        dsimp only [p] at hq'
        rw [dite_eq_left hq] at hq'
        rw [PMF.map_apply] at hq'
        by_contra hq'S
        exact hq' (tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun heq ↦
          hq'S (by rw [heq]; exact (hex q hq).choose_spec u)))
      (fun q hq ↦ by
        dsimp only [p]
        rw [dite_eq_left hq, PMF.map_comp]
        exact srwPMF_eq_map_uniformFintype G hdeg q.1 |>.symm)
      (fun q hq ↦ by
        have _ : Nonempty (G.neighborSet q.1) := hne_nbr q.1
        have _ : Nonempty (G.neighborSet q.2) := hne_nbr q.2
        dsimp only [p]
        rw [dite_eq_left hq, PMF.map_comp,
          show (Prod.snd ∘ fun u : G.neighborSet q.1 ↦ ((u : V), ((hex q hq).choose u : V))) =
            Subtype.val ∘ (hex q hq).choose from rfl,
          ← PMF.map_comp, map_uniformFintype_equiv]
        exact (srwPMF_eq_map_uniformFintype G hdeg q.2).symm)
    refine (admitsMinEntropyUniformSRWAvoidanceCoupling_iff G).mpr
      ⟨hdeg, s, Kernel.ofPMF p, inferInstance,
        (isMinEntropyUniformSRWAvoidanceCoupling_iff G hdeg s (Kernel.ofPMF p)).mpr
          ⟨hs, fun x y hxy ↦ ?_⟩⟩
    have hqS : (x, y) ∈ S := hsupp (x, y) hxy
    have _ : Nonempty (G.neighborSet x) := hne_nbr x
    have hinj : Function.Injective
        (fun u : G.neighborSet x ↦ ((u : V), ((hex (x, y) hqS).choose u : V))) :=
      fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
    rw [Kernel.ofPMF_apply, shannonEntropyReal_toMeasure]
    dsimp only [p]
    rw [dite_eq_left hqS, pmfShannonEntropyReal_map_of_injective _ hinj,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (G.neighborSet x))).mpr rfl]
    have hcard : Fintype.card (G.neighborSet x) = G.degree x := by
      convert G.card_neighborSet_eq_degree x
    rw [hcard, hreg x, hreg y, max_self]
  · obtain ⟨hdeg, s, T, hT, hm⟩ := (admitsMinEntropyUniformSRWAvoidanceCoupling_iff G).mp hmin
    exact (admitsUniformSRWAvoidanceCoupling_iff G).mpr
      ⟨hdeg, s, T, hT, ((isMinEntropyUniformSRWAvoidanceCoupling_iff G hdeg s T).mp hm).1⟩

end RegularMinEntropy

end Papers.arxiv_1610_03418
