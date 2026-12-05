module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Set Reconstruction on the
   Hypercube", arXiv:1607.05675 (v2), https://arxiv.org/abs/1607.05675 (DOI:
   https://doi.org/10.19086/da.2108; Discrete Analysis 2017:17, 10 pp.). Original paper copyright
   (c) 2016-2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Count
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Set Reconstruction on the Hypercube: Core Definitions

This file formalizes Section 1 (Introduction and Definitions) of Luke Pebody's paper
*Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, Discrete Analysis 2017:17).

## Main declarations

- `Papers.arxiv_1607_05675.Hypercube`: the binary hypercube `ℤ₂ⁿ` modeled as `Fin n → ZMod 2`.
- `Papers.arxiv_1607_05675.setDeck` / `Papers.arxiv_1607_05675.mulSetDeck`: the `k`-deck of a
  subset `T ⊆ S` under an additive (resp. multiplicative) group action, as a multiset of
  `G`-orbits of `k`-element subsets of `T`, with its bijection characterization
  (`setDeck_eq_iff_exists_equiv`) and translation invariance (`setDeck_vadd`).
- `Papers.arxiv_1607_05675.IsSetIndistinguishable`,
  `Papers.arxiv_1607_05675.IsSetDistinguishable`,
  `Papers.arxiv_1607_05675.setDistinguishingNumber`: `k`-indistinguishability,
  `k`-distinguishability, and the distinguishing number `d_{G:S}(T₁, T₂) ∈ ℕ∞` (plus
  multiplicative counterparts).
- `Papers.arxiv_1607_05675.subsetReconNumber`, `Papers.arxiv_1607_05675.reconNumber`,
  `Papers.arxiv_1607_05675.addGroupReconNumber`, `Papers.arxiv_1607_05675.mulGroupReconNumber`,
  `Papers.arxiv_1607_05675.hypercubeReconNumber`: subset and action reconstruction numbers
  `r_{G:S}(T)`, `r(G:S)`, `r(G)`, and `r(ℤ₂ⁿ)`, with group-isomorphism invariance
  (`addGroupReconNumber_congr`).
- `Papers.arxiv_1607_05675.multisetDeck`,
  `Papers.arxiv_1607_05675.IsMultisetIndistinguishable`,
  `Papers.arxiv_1607_05675.IsMultisetDistinguishable`,
  `Papers.arxiv_1607_05675.multisetDistinguishingNumber`,
  `Papers.arxiv_1607_05675.translateMultiset`,
  `Papers.arxiv_1607_05675.multisetSubsetReconNumber`,
  `Papers.arxiv_1607_05675.multisetReconNumber`: multiset `k`-decks, translations, distinguishing
  numbers, and reconstruction numbers (plus multiplicative counterparts).
- `Papers.arxiv_1607_05675.setIndicator`,
  `Papers.arxiv_1607_05675.isSetIndistinguishable_iff_isMultisetIndistinguishable_setIndicator`,
  `Papers.arxiv_1607_05675.setDistinguishingNumber_eq_multisetDistinguishingNumber_setIndicator`:
  equivalence between subset `k`-indistinguishability and multiset `k`-indistinguishability of
  indicator functions.

## Source correspondence

- Section 1, Introduction and Definitions (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 129–206):
  definitions of `k`-deck, `k`-indistinguishability, `k`-distinguishability, distinguishing number
  `d_{G:S}(T₁, T₂)`, reconstruction numbers `r_{G:S}(T)` and `r(G:S)`, multiset `k`-decks,
  multiset translations, multiset reconstruction numbers `rm_{G:S}(φ)` and `rm(G:S)`, and the
  equivalence between set and indicator-multiset `k`-indistinguishability.
-/

public section

namespace Papers.arxiv_1607_05675

open scoped BigOperators Pointwise

/-! ### The binary hypercube -/

/-- The `n`-dimensional binary hypercube `ℤ₂ⁿ`, modeled as `Fin n → ZMod 2`. -/
abbrev Hypercube (n : ℕ) : Type := Fin n → ZMod 2

/-! ### Private cardinality and orbit helpers -/

@[to_additive]
private lemma ncard_smul_set {G S : Type*} [Group G] [MulAction G S] (g : G) (U : Set S) :
    (g • U).ncard = U.ncard := by
  change ((g • ·) '' U).ncard = U.ncard
  exact Set.ncard_image_of_injective U (MulAction.injective g)

@[to_additive]
private lemma smul_set_subset_iff {G S : Type*} [Group G] [MulAction G S]
    (g : G) (U T : Set S) : g • U ⊆ T ↔ U ⊆ g⁻¹ • T := by
  constructor
  · intro h x hx
    exact Set.mem_inv_smul_set_iff.mpr (h (Set.smul_mem_smul_set hx))
  · intro h x hx
    rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
    exact Set.mem_inv_smul_set_iff.mp (h hu)

private lemma mem_kSubsets_toFinset {S : Type*} [Finite S] {k : ℕ} {T U : Set S} :
    U ∈ ({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset ↔ U ⊆ T ∧ U.ncard = k :=
  Set.Finite.mem_toFinset _

@[to_additive]
private lemma mulOrbitRel_mk_eq_iff {G S : Type*} [Group G] [MulAction G S] (U V : Set S) :
    (Quotient.mk (MulAction.orbitRel G (Set S)) U =
      Quotient.mk (MulAction.orbitRel G (Set S)) V) ↔ ∃ g : G, g • V = U := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro ⟨g, rfl⟩
    exact Quotient.sound ⟨g, rfl⟩

/-! ### Subset `k`-decks -/

/-- The `k`-deck of a subset `T ⊆ S` under a multiplicative action of `G` on `S`, defined as the
multiset of `G`-orbits of all `k`-element subsets of `T`. -/
@[to_additive setDeck
  /-- The `k`-deck of a subset `T ⊆ S` under an additive action of `G` on `S`, defined as the
  multiset of `G`-orbits of all `k`-element subsets of `T`. -/]
noncomputable def mulSetDeck (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype S]
    (k : ℕ) (T : Set S) : Multiset (MulAction.orbitRel.Quotient G (Set S)) :=
  ({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset.val.map
    (Quotient.mk (MulAction.orbitRel G (Set S)))

section SetDeckLemmas

variable {G S : Type*} [Group G] [MulAction G S] [Fintype S]

@[to_additive setDeck_def]
theorem mulSetDeck_def (k : ℕ) (T : Set S) :
    mulSetDeck G k T =
      ({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset.val.map
        (Quotient.mk (MulAction.orbitRel G (Set S))) := by
  rfl

/-- Multiplicity of an orbit `O` in `mulSetDeck G k T`: the number of `k`-element subsets of `T`
lying in the orbit `O`. -/
@[to_additive
  /-- Multiplicity of an orbit `O` in `setDeck G k T`: the number of `k`-element subsets of `T`
  lying in the orbit `O`. -/]
private lemma count_mulSetDeck [DecidableEq (MulAction.orbitRel.Quotient G (Set S))]
    (k : ℕ) (T : Set S) (O : MulAction.orbitRel.Quotient G (Set S)) :
    Multiset.count O (mulSetDeck G k T) =
      Nat.card {U : Set S // U ⊆ T ∧ U.ncard = k ∧
        Quotient.mk (MulAction.orbitRel G (Set S)) U = O} := by
  classical
  rw [mulSetDeck_def, Multiset.count_map]
  have hcard :
      Multiset.card (Multiset.filter
          (fun U ↦ O = Quotient.mk (MulAction.orbitRel G (Set S)) U)
          ({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset.val) =
        (({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset.filter
          (fun U ↦ Quotient.mk (MulAction.orbitRel G (Set S)) U = O)).card := by
    change (Finset.filter (fun U ↦ O = Quotient.mk (MulAction.orbitRel G (Set S)) U)
        ({U : Set S | U ⊆ T ∧ U.ncard = k}).toFinite.toFinset).card = _
    congr 1
    ext U
    simp [eq_comm]
  rw [hcard, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun U ↦ ⟨U.1, by
        have hU := Finset.mem_filter.mp U.2
        have h1 := mem_kSubsets_toFinset.mp hU.1
        exact ⟨h1.1, h1.2, hU.2⟩⟩
      invFun := fun U ↦ ⟨U.1, Finset.mem_filter.mpr
        ⟨mem_kSubsets_toFinset.mpr ⟨U.2.1, U.2.2.1⟩, U.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The `0`-deck of any subset `T ⊆ S` is the singleton multiset containing the orbit of `∅`. -/
@[to_additive (attr := simp, grind =) setDeck_zero
  /-- The `0`-deck of any subset `T ⊆ S` is the singleton multiset containing the orbit of `∅`. -/]
theorem mulSetDeck_zero (T : Set S) :
    mulSetDeck G 0 T = {Quotient.mk (MulAction.orbitRel G (Set S)) ∅} := by
  rw [mulSetDeck_def]
  have hfin : ({U : Set S | U ⊆ T ∧ U.ncard = 0}).toFinite.toFinset = {∅} := by
    ext U
    rw [mem_kSubsets_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard⟩
      exact (Set.ncard_eq_zero (Set.toFinite U)).mp hcard
    · rintro rfl
      exact ⟨Set.empty_subset T, Set.ncard_empty S⟩
  rw [hfin]
  rfl

/-- Two subsets have the same `i`-deck if and only if there is a bijection between their
`i`-element subsets sending each subset to a `G`-translate of itself. -/
@[to_additive setDeck_eq_iff_exists_equiv
  /-- Two subsets have the same `i`-deck if and only if there is a bijection between their
  `i`-element subsets sending each subset to a `G`-translate of itself. -/]
theorem mulSetDeck_eq_iff_exists_equiv (i : ℕ) (T₁ T₂ : Set S) :
    mulSetDeck G i T₁ = mulSetDeck G i T₂ ↔
      ∃ ϕ : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} ≃ {U : Set S // U ⊆ T₂ ∧ U.ncard = i},
        ∀ U, ∃ g : G, g • U.1 = (ϕ U).1 := by
  classical
  constructor
  · intro hdeck
    let f₁ : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} → MulAction.orbitRel.Quotient G (Set S) :=
      fun U ↦ Quotient.mk (MulAction.orbitRel G (Set S)) U.1
    let f₂ : {U : Set S // U ⊆ T₂ ∧ U.ncard = i} → MulAction.orbitRel.Quotient G (Set S) :=
      fun U ↦ Quotient.mk (MulAction.orbitRel G (Set S)) U.1
    have hfiber : ∀ O : MulAction.orbitRel.Quotient G (Set S),
        Nonempty ({U : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} // f₁ U = O} ≃
          {U : {U : Set S // U ⊆ T₂ ∧ U.ncard = i} // f₂ U = O}) := by
      intro O
      have hcnt : Multiset.count O (mulSetDeck G i T₁) = Multiset.count O (mulSetDeck G i T₂) :=
        congrArg (Multiset.count O) hdeck
      rw [count_mulSetDeck, count_mulSetDeck, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hcnt
      let e₁ : {U : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} // f₁ U = O} ≃
          {U : Set S // U ⊆ T₁ ∧ U.ncard = i ∧
            Quotient.mk (MulAction.orbitRel G (Set S)) U = O} :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e₂ : {U : {U : Set S // U ⊆ T₂ ∧ U.ncard = i} // f₂ U = O} ≃
          {U : Set S // U ⊆ T₂ ∧ U.ncard = i ∧
            Quotient.mk (MulAction.orbitRel G (Set S)) U = O} :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ⟨Fintype.equivOfCardEq (by
        rw [Fintype.card_congr e₁, Fintype.card_congr e₂, hcnt])⟩
    let eqv : ∀ O, {U : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} // f₁ U = O} ≃
        {U : {U : Set S // U ⊆ T₂ ∧ U.ncard = i} // f₂ U = O} :=
      fun O ↦ Classical.choice (hfiber O)
    let ϕ : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} ≃ {U : Set S // U ⊆ T₂ ∧ U.ncard = i} :=
      (Equiv.sigmaFiberEquiv f₁).symm.trans
        ((Equiv.sigmaCongrRight eqv).trans (Equiv.sigmaFiberEquiv f₂))
    refine ⟨ϕ, fun U ↦ ?_⟩
    have hq : f₂ (ϕ U) = f₁ U := by
      change f₂ ((eqv (f₁ U) ⟨U, rfl⟩).1) = f₁ U
      exact (eqv (f₁ U) ⟨U, rfl⟩).2
    exact (mulOrbitRel_mk_eq_iff (ϕ U).1 U.1).mp hq
  · rintro ⟨ϕ, hϕ⟩
    ext O
    rw [count_mulSetDeck, count_mulSetDeck, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun U ↦ ⟨(ϕ ⟨U.1, U.2.1, U.2.2.1⟩).1,
          (ϕ ⟨U.1, U.2.1, U.2.2.1⟩).2.1, (ϕ ⟨U.1, U.2.1, U.2.2.1⟩).2.2, by
            rcases hϕ ⟨U.1, U.2.1, U.2.2.1⟩ with ⟨g, hg⟩
            exact ((mulOrbitRel_mk_eq_iff _ _).mpr ⟨g, hg⟩).trans U.2.2.2⟩
        invFun := fun V ↦ ⟨(ϕ.symm ⟨V.1, V.2.1, V.2.2.1⟩).1,
          (ϕ.symm ⟨V.1, V.2.1, V.2.2.1⟩).2.1, (ϕ.symm ⟨V.1, V.2.1, V.2.2.1⟩).2.2, by
            rcases hϕ (ϕ.symm ⟨V.1, V.2.1, V.2.2.1⟩) with ⟨g, hg⟩
            rw [Equiv.apply_symm_apply] at hg
            exact ((mulOrbitRel_mk_eq_iff _ _).mpr ⟨g, hg⟩).symm.trans V.2.2.2⟩
        left_inv := fun U ↦ Subtype.ext (by simp)
        right_inv := fun V ↦ Subtype.ext (by simp) }

/-- Translating a subset by any group element leaves its `k`-deck unchanged. -/
@[to_additive (attr := simp, grind =) setDeck_vadd
  /-- Translating a subset by any group element leaves its `k`-deck unchanged. -/]
theorem mulSetDeck_smul (k : ℕ) (g : G) (T : Set S) :
    mulSetDeck G k (g • T) = mulSetDeck G k T := by
  rw [mulSetDeck_eq_iff_exists_equiv]
  refine ⟨
    { toFun := fun U ↦ ⟨g⁻¹ • U.1,
        (smul_set_subset_iff g⁻¹ U.1 T).mpr (by simpa using U.2.1),
        by rw [ncard_smul_set, U.2.2]⟩
      invFun := fun V ↦ ⟨g • V.1,
        (smul_set_subset_iff g V.1 (g • T)).mpr (by simpa using V.2.1),
        by rw [ncard_smul_set, V.2.2]⟩
      left_inv := fun U ↦ by ext1; simp
      right_inv := fun V ↦ by ext1; simp },
    fun U ↦ ⟨g⁻¹, rfl⟩⟩

end SetDeckLemmas

/-! ### Subset `k`-indistinguishability, distinguishability, and distinguishing number -/

/-- Two subsets `T₁, T₂ ⊆ S` are `k`-indistinguishable under a multiplicative action of `G` if
their `i`-decks coincide for all `i ≤ k`. -/
@[to_additive IsSetIndistinguishable
  /-- Two subsets `T₁, T₂ ⊆ S` are `k`-indistinguishable under an additive action of `G` if their
  `i`-decks coincide for all `i ≤ k`. -/]
def IsMulSetIndistinguishable (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype S]
    (k : ℕ) (T₁ T₂ : Set S) : Prop :=
  ∀ i ≤ k, mulSetDeck G i T₁ = mulSetDeck G i T₂

/-- Two subsets `T₁, T₂ ⊆ S` are `k`-distinguishable under a multiplicative action of `G` if they
are not `k`-indistinguishable. -/
@[to_additive IsSetDistinguishable
  /-- Two subsets `T₁, T₂ ⊆ S` are `k`-distinguishable under an additive action of `G` if they are
  not `k`-indistinguishable. -/]
def IsMulSetDistinguishable (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype S]
    (k : ℕ) (T₁ T₂ : Set S) : Prop :=
  ¬ IsMulSetIndistinguishable G k T₁ T₂

/-- The distinguishing number `d_{G:S}(T₁, T₂) ∈ ℕ∞` of two subsets `T₁, T₂ ⊆ S` under a
multiplicative action of `G`, defined as the smallest `k : ℕ` for which `T₁` and `T₂` are
`k`-distinguishable, or `⊤` if no such `k` exists. -/
@[to_additive setDistinguishingNumber
  /-- The distinguishing number `d_{G:S}(T₁, T₂) ∈ ℕ∞` of two subsets `T₁, T₂ ⊆ S` under an
  additive action of `G`, defined as the smallest `k : ℕ` for which `T₁` and `T₂` are
  `k`-distinguishable, or `⊤` if no such `k` exists. -/]
noncomputable def mulSetDistinguishingNumber (G : Type*) {S : Type*}
    [Group G] [MulAction G S] [Fintype S] (T₁ T₂ : Set S) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧ IsMulSetDistinguishable G k₀ T₁ T₂}

section SetDistinguishabilityLemmas

variable {G S : Type*} [Group G] [MulAction G S] [Fintype S]

@[to_additive isSetIndistinguishable_def]
theorem isMulSetIndistinguishable_def (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G k T₁ T₂ ↔
      ∀ i ≤ k, mulSetDeck G i T₁ = mulSetDeck G i T₂ := by
  rfl

@[to_additive (attr := simp) isSetIndistinguishable_refl]
theorem isMulSetIndistinguishable_refl (k : ℕ) (T : Set S) :
    IsMulSetIndistinguishable G k T T :=
  fun _ _ ↦ rfl

@[to_additive isSetIndistinguishable_symm]
theorem isMulSetIndistinguishable_symm {k : ℕ} {T₁ T₂ : Set S}
    (h : IsMulSetIndistinguishable G k T₁ T₂) :
    IsMulSetIndistinguishable G k T₂ T₁ :=
  fun i hi ↦ (h i hi).symm

@[to_additive isSetIndistinguishable_trans]
theorem isMulSetIndistinguishable_trans {k : ℕ} {T₁ T₂ T₃ : Set S}
    (h₁₂ : IsMulSetIndistinguishable G k T₁ T₂)
    (h₂₃ : IsMulSetIndistinguishable G k T₂ T₃) :
    IsMulSetIndistinguishable G k T₁ T₃ :=
  fun i hi ↦ (h₁₂ i hi).trans (h₂₃ i hi)

@[to_additive isSetIndistinguishable_of_le]
theorem isMulSetIndistinguishable_of_le {j k : ℕ} {T₁ T₂ : Set S} (hjk : j ≤ k)
    (h : IsMulSetIndistinguishable G k T₁ T₂) :
    IsMulSetIndistinguishable G j T₁ T₂ :=
  fun i hi ↦ h i (hi.trans hjk)

@[to_additive (attr := simp) isSetIndistinguishable_zero]
theorem isMulSetIndistinguishable_zero (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G 0 T₁ T₂ := by
  intro i hi
  rw [Nat.le_zero.mp hi, mulSetDeck_zero, mulSetDeck_zero]

@[to_additive (attr := simp, grind =) isSetIndistinguishable_vadd_left]
theorem isMulSetIndistinguishable_smul_left (k : ℕ) (g : G) (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G k (g • T₁) T₂ ↔ IsMulSetIndistinguishable G k T₁ T₂ := by
  simp only [isMulSetIndistinguishable_def, mulSetDeck_smul]

@[to_additive (attr := simp, grind =) isSetIndistinguishable_vadd_right]
theorem isMulSetIndistinguishable_smul_right (k : ℕ) (g : G) (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G k T₁ (g • T₂) ↔ IsMulSetIndistinguishable G k T₁ T₂ := by
  simp only [isMulSetIndistinguishable_def, mulSetDeck_smul]

/-- Bijection characterization of `k`-indistinguishability: `T₁` and `T₂` are `k`-indistinguishable
if and only if for every `i ≤ k` there is a bijection `T₁^{(i)} ≃ T₂^{(i)}` sending each subset to
a `G`-translate. -/
@[to_additive isSetIndistinguishable_iff_exists_equiv
  /-- Bijection characterization of `k`-indistinguishability: `T₁` and `T₂` are
  `k`-indistinguishable if and only if for every `i ≤ k` there is a bijection `T₁^{(i)} ≃ T₂^{(i)}`
  sending each subset to a `G`-translate. -/]
theorem isMulSetIndistinguishable_iff_exists_equiv (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G k T₁ T₂ ↔
      ∀ i ≤ k, ∃ ϕ : {U : Set S // U ⊆ T₁ ∧ U.ncard = i} ≃ {U : Set S // U ⊆ T₂ ∧ U.ncard = i},
        ∀ U, ∃ g : G, g • U.1 = (ϕ U).1 := by
  simp only [isMulSetIndistinguishable_def, mulSetDeck_eq_iff_exists_equiv]

/-- If two subsets of a finite set `S` are `|S|`-indistinguishable, then they are `G`-translates.
-/
@[to_additive exists_vadd_eq_of_isSetIndistinguishable_card
  /-- If two subsets of a finite set `S` are `|S|`-indistinguishable, then they are `G`-translates.
  -/]
theorem exists_smul_eq_of_isMulSetIndistinguishable_card {T₁ T₂ : Set S}
    (h : IsMulSetIndistinguishable G (Fintype.card S) T₁ T₂) :
    ∃ g : G, g • T₁ = T₂ := by
  have hle₁ : T₁.ncard ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ T₁) (Set.toFinite _)
  have hle₂ : T₂.ncard ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ T₂) (Set.toFinite _)
  obtain ⟨ϕ₁, hϕ₁⟩ := (mulSetDeck_eq_iff_exists_equiv T₁.ncard T₁ T₂).mp (h T₁.ncard hle₁)
  obtain ⟨ϕ₂, _⟩ := (mulSetDeck_eq_iff_exists_equiv T₂.ncard T₂ T₁).mp
    ((isMulSetIndistinguishable_symm h) T₂.ncard hle₂)
  let V₁ := ϕ₁ ⟨T₁, Set.Subset.rfl, rfl⟩
  let V₂ := ϕ₂ ⟨T₂, Set.Subset.rfl, rfl⟩
  have hcard₂ : T₂.ncard ≤ T₁.ncard := by
    rw [← V₂.2.2]
    exact Set.ncard_le_ncard V₂.2.1 (Set.toFinite T₁)
  have hV₁_eq : V₁.1 = T₂ :=
    Set.eq_of_subset_of_ncard_le V₁.2.1 (by rw [V₁.2.2]; exact hcard₂) (Set.toFinite T₂)
  obtain ⟨g, hg⟩ := hϕ₁ ⟨T₁, Set.Subset.rfl, rfl⟩
  exact ⟨g, hg.trans hV₁_eq⟩

@[to_additive (attr := simp, grind =) isSetDistinguishable_iff]
theorem isMulSetDistinguishable_iff (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetDistinguishable G k T₁ T₂ ↔ ¬ IsMulSetIndistinguishable G k T₁ T₂ := by
  rfl

@[to_additive isSetDistinguishable_iff_exists]
theorem isMulSetDistinguishable_iff_exists (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetDistinguishable G k T₁ T₂ ↔ ∃ i ≤ k, mulSetDeck G i T₁ ≠ mulSetDeck G i T₂ := by
  simp only [isMulSetDistinguishable_iff, isMulSetIndistinguishable_def, not_forall, exists_prop]

@[to_additive isSetDistinguishable_of_le]
theorem isMulSetDistinguishable_of_le {j k : ℕ} {T₁ T₂ : Set S} (hjk : j ≤ k)
    (h : IsMulSetDistinguishable G j T₁ T₂) :
    IsMulSetDistinguishable G k T₁ T₂ :=
  fun hk ↦ h (isMulSetIndistinguishable_of_le hjk hk)

@[to_additive isSetDistinguishable_symm]
theorem isMulSetDistinguishable_symm {k : ℕ} {T₁ T₂ : Set S}
    (h : IsMulSetDistinguishable G k T₁ T₂) :
    IsMulSetDistinguishable G k T₂ T₁ :=
  fun h' ↦ h (isMulSetIndistinguishable_symm h')

/-- No two subsets are `0`-distinguishable. -/
@[to_additive not_isSetDistinguishable_zero
  /-- No two subsets are `0`-distinguishable. -/]
theorem not_isMulSetDistinguishable_zero (T₁ T₂ : Set S) :
    ¬ IsMulSetDistinguishable G 0 T₁ T₂ := by
  simp

@[to_additive setDistinguishingNumber_def]
theorem mulSetDistinguishingNumber_def (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ =
      sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧ IsMulSetDistinguishable G k₀ T₁ T₂} := by
  rfl

@[to_additive setDistinguishingNumber_le_coe_iff]
theorem mulSetDistinguishingNumber_le_coe_iff (k : ℕ) (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ ≤ (k : ℕ∞) ↔ IsMulSetDistinguishable G k T₁ T₂ := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ∀ x ∈ {x : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = x ∧ IsMulSetDistinguishable G k₀ T₁ T₂},
        (k : ℕ∞) + 1 ≤ x := by
      rintro x ⟨k₀, rfl, hk₀⟩
      have hgt : k < k₀ := by
        by_contra hle
        exact hnot (isMulSetDistinguishable_of_le (Nat.le_of_not_lt hle) hk₀)
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hle : (k : ℕ∞) + 1 ≤ mulSetDistinguishingNumber G T₁ T₂ := le_sInf hlt
    have hbad : (k : ℕ∞) + 1 ≤ (k : ℕ∞) := hle.trans h
    have : k + 1 ≤ k := by exact_mod_cast hbad
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

@[to_additive coe_lt_setDistinguishingNumber_iff]
theorem coe_lt_mulSetDistinguishingNumber_iff (k : ℕ) (T₁ T₂ : Set S) :
    (k : ℕ∞) < mulSetDistinguishingNumber G T₁ T₂ ↔ IsMulSetIndistinguishable G k T₁ T₂ := by
  rw [← not_le, mulSetDistinguishingNumber_le_coe_iff, isMulSetDistinguishable_iff, not_not]

/-- Two subsets of a finite set `S` have distinguishing number `⊤` if and only if they are
`G`-translates. -/
@[to_additive setDistinguishingNumber_eq_top_iff
  /-- Two subsets of a finite set `S` have distinguishing number `⊤` if and only if they are
  `G`-translates. -/]
theorem mulSetDistinguishingNumber_eq_top_iff (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ = ⊤ ↔ ∃ g : G, g • T₁ = T₂ := by
  constructor
  · intro htop
    have hind : IsMulSetIndistinguishable G (Fintype.card S) T₁ T₂ := by
      rw [← coe_lt_mulSetDistinguishingNumber_iff, htop]
      exact WithTop.coe_lt_top _
    exact exists_smul_eq_of_isMulSetIndistinguishable_card hind
  · rintro ⟨g, rfl⟩
    rw [eq_top_iff]
    refine le_sInf ?_
    rintro x ⟨k₀, rfl, hk₀⟩
    exfalso
    exact hk₀ ((isMulSetIndistinguishable_smul_right k₀ g T₁ T₁).mpr
      (isMulSetIndistinguishable_refl k₀ T₁))

/-- Characterization of `mulSetDistinguishingNumber G T₁ T₂ = k`: `T₁` and `T₂` are
`k`-distinguishable and `j`-indistinguishable for all `j < k`. -/
@[to_additive setDistinguishingNumber_eq_coe_iff
  /-- Characterization of `setDistinguishingNumber G T₁ T₂ = k`: `T₁` and `T₂` are
  `k`-distinguishable and `j`-indistinguishable for all `j < k`. -/]
theorem mulSetDistinguishingNumber_eq_coe_iff (k : ℕ) (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ = (k : ℕ∞) ↔
      IsMulSetDistinguishable G k T₁ T₂ ∧ ∀ j < k, IsMulSetIndistinguishable G j T₁ T₂ := by
  constructor
  · intro h
    refine ⟨(mulSetDistinguishingNumber_le_coe_iff k T₁ T₂).mp h.le, fun j hj ↦ ?_⟩
    rw [← coe_lt_mulSetDistinguishingNumber_iff, h]
    exact_mod_cast hj
  · rintro ⟨hk, hlt⟩
    refine le_antisymm ((mulSetDistinguishingNumber_le_coe_iff k T₁ T₂).mpr hk) ?_
    refine le_sInf ?_
    rintro x ⟨k₀, rfl, hk₀⟩
    have hle : k ≤ k₀ := by
      by_contra hlt'
      exact hk₀ (hlt k₀ (Nat.lt_of_not_ge hlt'))
    exact_mod_cast hle

/-- For `1 ≤ k`, `mulSetDistinguishingNumber G T₁ T₂ = k` if and only if `T₁` and `T₂` are
`k`-distinguishable and `(k - 1)`-indistinguishable. -/
@[to_additive setDistinguishingNumber_eq_coe_iff_of_pos
  /-- For `1 ≤ k`, `setDistinguishingNumber G T₁ T₂ = k` if and only if `T₁` and `T₂` are
  `k`-distinguishable and `(k - 1)`-indistinguishable. -/]
theorem mulSetDistinguishingNumber_eq_coe_iff_of_pos {k : ℕ} (hk : 1 ≤ k) (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ = (k : ℕ∞) ↔
      IsMulSetDistinguishable G k T₁ T₂ ∧ IsMulSetIndistinguishable G (k - 1) T₁ T₂ := by
  rw [mulSetDistinguishingNumber_eq_coe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 (k - 1) (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj ↦ isMulSetIndistinguishable_of_le (by omega) h2⟩

@[to_additive one_le_setDistinguishingNumber]
theorem one_le_mulSetDistinguishingNumber (T₁ T₂ : Set S) :
    1 ≤ mulSetDistinguishingNumber G T₁ T₂ := by
  refine le_sInf ?_
  rintro x ⟨k₀, rfl, hk₀⟩
  have hne : k₀ ≠ 0 := by
    rintro rfl
    exact not_isMulSetDistinguishable_zero T₁ T₂ hk₀
  exact_mod_cast Nat.pos_of_ne_zero hne

end SetDistinguishabilityLemmas

/-! ### Subset and action reconstruction numbers -/

/-- The reconstruction number `r_{G:S}(T)` of a subset `T ⊆ S` under a multiplicative action of
`G`, defined as the smallest `k : ℕ` such that every subset `U ⊆ S` that is `k`-indistinguishable
from `T` is a translate of `T`. -/
@[to_additive subsetReconNumber
  /-- The reconstruction number `r_{G:S}(T)` of a subset `T ⊆ S` under an additive action of `G`,
  defined as the smallest `k : ℕ` such that every subset `U ⊆ S` that is `k`-indistinguishable
  from `T` is a translate of `T`. -/]
noncomputable def mulSubsetReconNumber (G S : Type*) [Group G] [MulAction G S] [Fintype S]
    (T : Set S) : ℕ :=
  sInf {k : ℕ | ∀ U : Set S, IsMulSetIndistinguishable G k T U → ∃ g : G, g • T = U}

/-- The reconstruction number `r(G:S)` of a multiplicative action of `G` on a finite set `S`,
defined as the maximum of `mulSubsetReconNumber G S T` over all subsets `T ⊆ S`. -/
@[to_additive reconNumber
  /-- The reconstruction number `r(G:S)` of an additive action of `G` on a finite set `S`,
  defined as the maximum of `subsetReconNumber G S T` over all subsets `T ⊆ S`. -/]
noncomputable def mulReconNumber (G S : Type*) [Group G] [MulAction G S] [Fintype S] : ℕ :=
  sSup (Set.range (mulSubsetReconNumber G S))

section ReconNumberLemmas

variable {G S : Type*} [Group G] [MulAction G S] [Fintype S]

@[to_additive subsetReconNumber_def]
theorem mulSubsetReconNumber_def (T : Set S) :
    mulSubsetReconNumber G S T =
      sInf {k : ℕ | ∀ U : Set S, IsMulSetIndistinguishable G k T U → ∃ g : G, g • T = U} := by
  rfl

@[to_additive subsetReconNumber_le_card]
theorem mulSubsetReconNumber_le_card (T : Set S) :
    mulSubsetReconNumber G S T ≤ Fintype.card S :=
  Nat.sInf_le fun _ h ↦ exists_smul_eq_of_isMulSetIndistinguishable_card h

@[to_additive subsetReconNumber_spec]
theorem mulSubsetReconNumber_spec (T U : Set S)
    (h : IsMulSetIndistinguishable G (mulSubsetReconNumber G S T) T U) :
    ∃ g : G, g • T = U := by
  have hne : ({k : ℕ | ∀ U : Set S, IsMulSetIndistinguishable G k T U →
      ∃ g : G, g • T = U}).Nonempty :=
    ⟨Fintype.card S, fun _ h' ↦ exists_smul_eq_of_isMulSetIndistinguishable_card h'⟩
  exact Nat.sInf_mem hne U h

@[to_additive subsetReconNumber_le_iff]
theorem mulSubsetReconNumber_le_iff (T : Set S) (k : ℕ) :
    mulSubsetReconNumber G S T ≤ k ↔
      ∀ U : Set S, IsMulSetIndistinguishable G k T U → ∃ g : G, g • T = U := by
  constructor
  · intro hle U hU
    exact mulSubsetReconNumber_spec T U (isMulSetIndistinguishable_of_le hle hU)
  · intro h
    exact Nat.sInf_le h

@[to_additive lt_subsetReconNumber_iff]
theorem lt_mulSubsetReconNumber_iff (T : Set S) (k : ℕ) :
    k < mulSubsetReconNumber G S T ↔
      ∃ U : Set S, IsMulSetIndistinguishable G k T U ∧ ¬ ∃ g : G, g • T = U := by
  rw [← not_le, mulSubsetReconNumber_le_iff]
  push Not
  rfl

@[to_additive le_subsetReconNumber_iff]
theorem le_mulSubsetReconNumber_iff (T : Set S) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ mulSubsetReconNumber G S T ↔
      ∃ U : Set S, IsMulSetIndistinguishable G (k - 1) T U ∧ ¬ ∃ g : G, g • T = U := by
  rw [← lt_mulSubsetReconNumber_iff]
  omega

@[to_additive reconNumber_def]
theorem mulReconNumber_def :
    mulReconNumber G S = sSup (Set.range (mulSubsetReconNumber G S)) := by
  rfl

@[to_additive isGreatest_reconNumber]
theorem isGreatest_mulReconNumber :
    IsGreatest (Set.range (mulSubsetReconNumber G S)) (mulReconNumber G S) := by
  have hfin : (Set.range (mulSubsetReconNumber G S)).Finite := Set.finite_range _
  have hne : (Set.range (mulSubsetReconNumber G S)).Nonempty := ⟨mulSubsetReconNumber G S ∅, ∅, rfl⟩
  exact ⟨hne.csSup_mem hfin, fun _ hx ↦ le_csSup hfin.bddAbove hx⟩

@[to_additive subsetReconNumber_le_reconNumber]
theorem mulSubsetReconNumber_le_mulReconNumber (T : Set S) :
    mulSubsetReconNumber G S T ≤ mulReconNumber G S :=
  isGreatest_mulReconNumber.2 ⟨T, rfl⟩

@[to_additive reconNumber_le_card]
theorem mulReconNumber_le_card :
    mulReconNumber G S ≤ Fintype.card S := by
  rcases (isGreatest_mulReconNumber (G := G) (S := S)).1 with ⟨T, hT⟩
  rw [← hT]
  exact mulSubsetReconNumber_le_card T

@[to_additive reconNumber_le_iff]
theorem mulReconNumber_le_iff (k : ℕ) :
    mulReconNumber G S ≤ k ↔
      ∀ T₁ T₂ : Set S, IsMulSetIndistinguishable G k T₁ T₂ → ∃ g : G, g • T₁ = T₂ := by
  constructor
  · intro hle T₁ T₂ h
    exact (mulSubsetReconNumber_le_iff T₁ k).mp
      ((mulSubsetReconNumber_le_mulReconNumber T₁).trans hle) T₂ h
  · intro h
    rcases (isGreatest_mulReconNumber (G := G) (S := S)).1 with ⟨T, hT⟩
    rw [← hT, mulSubsetReconNumber_le_iff]
    exact h T

@[to_additive lt_reconNumber_iff]
theorem lt_mulReconNumber_iff (k : ℕ) :
    k < mulReconNumber G S ↔
      ∃ T₁ T₂ : Set S, IsMulSetIndistinguishable G k T₁ T₂ ∧ ¬ ∃ g : G, g • T₁ = T₂ := by
  rw [← not_le, mulReconNumber_le_iff]
  push Not
  rfl

@[to_additive le_reconNumber_iff]
theorem le_mulReconNumber_iff {k : ℕ} (hk : 1 ≤ k) :
    k ≤ mulReconNumber G S ↔
      ∃ T₁ T₂ : Set S, IsMulSetIndistinguishable G (k - 1) T₁ T₂ ∧ ¬ ∃ g : G, g • T₁ = T₂ := by
  rw [← lt_mulReconNumber_iff]
  omega

/-- If the reconstruction number equals `t ≥ 1`, then there exist subsets `S₁, S₂ ⊆ S` that are
`t`-distinguishable and `(t - 1)`-indistinguishable. -/
@[to_additive exists_setDistinguishingNumber_eq_of_reconNumber_eq
  /-- If the reconstruction number equals `t ≥ 1`, then there exist subsets `S₁, S₂ ⊆ S` that are
  `t`-distinguishable and `(t - 1)`-indistinguishable. -/]
theorem exists_mulSetDistinguishingNumber_eq_of_mulReconNumber_eq {t : ℕ}
    (ht : mulReconNumber G S = t) (hpos : 1 ≤ t) :
    ∃ S₁ S₂ : Set S,
      IsMulSetDistinguishable G t S₁ S₂ ∧ IsMulSetIndistinguishable G (t - 1) S₁ S₂ := by
  obtain ⟨S₁, S₂, hind, hnt⟩ := (le_mulReconNumber_iff hpos).mp ht.ge
  refine ⟨S₁, S₂, ?_, hind⟩
  intro hdist
  exact hnt ((mulReconNumber_le_iff t).mp ht.le S₁ S₂ hdist)

end ReconNumberLemmas

/-! ### Self-action specializations and group-isomorphism invariance -/

/-- The reconstruction number `r(G)` of a finite multiplicative group `G` acting on itself by left
multiplication. -/
@[to_additive addGroupReconNumber
  /-- The reconstruction number `r(G)` of a finite additive group `G` acting on itself by left
  addition. -/]
noncomputable def mulGroupReconNumber (G : Type*) [Group G] [Fintype G] : ℕ :=
  mulReconNumber G G

@[to_additive addGroupReconNumber_def]
theorem mulGroupReconNumber_def (G : Type*) [Group G] [Fintype G] :
    mulGroupReconNumber G = mulReconNumber G G := by
  rfl

/-- The reconstruction number `r(ℤ₂ⁿ)` of the `n`-dimensional binary hypercube acting on itself by
addition. -/
noncomputable def hypercubeReconNumber (n : ℕ) : ℕ :=
  addGroupReconNumber (Hypercube n)

theorem hypercubeReconNumber_def (n : ℕ) :
    hypercubeReconNumber n = addGroupReconNumber (Hypercube n) := by
  rfl

@[to_additive]
private lemma mulReconNumber_self_le_of_mulEquiv {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) :
    mulGroupReconNumber G₁ ≤ mulGroupReconNumber G₂ := by
  rw [mulGroupReconNumber_def, mulReconNumber_le_iff]
  intro T₁ T₂ h
  have himg : IsMulSetIndistinguishable G₂ (mulGroupReconNumber G₂) (e '' T₁) (e '' T₂) := by
    rw [isMulSetIndistinguishable_iff_exists_equiv] at h ⊢
    intro i hi
    obtain ⟨ϕ, hϕ⟩ := h i hi
    let mapU₁ : {V : Set G₂ // V ⊆ e '' T₁ ∧ V.ncard = i} ≃
        {U : Set G₁ // U ⊆ T₁ ∧ U.ncard = i} :=
      { toFun := fun V ↦ ⟨e.symm '' V.1,
          by
            rintro x ⟨y, hy, rfl⟩
            rcases V.2.1 hy with ⟨z, hz, rfl⟩
            simpa using hz,
          by rw [Set.ncard_image_of_injective _ e.symm.injective, V.2.2]⟩
        invFun := fun U ↦ ⟨e '' U.1,
          Set.image_mono U.2.1,
          by rw [Set.ncard_image_of_injective _ e.injective, U.2.2]⟩
        left_inv := fun V ↦ by
          ext1; ext y; simp [Set.mem_image]
        right_inv := fun U ↦ by
          ext1; ext x; simp [Set.mem_image] }
    let mapU₂ : {U : Set G₁ // U ⊆ T₂ ∧ U.ncard = i} ≃
        {V : Set G₂ // V ⊆ e '' T₂ ∧ V.ncard = i} :=
      { toFun := fun U ↦ ⟨e '' U.1,
          Set.image_mono U.2.1,
          by rw [Set.ncard_image_of_injective _ e.injective, U.2.2]⟩
        invFun := fun V ↦ ⟨e.symm '' V.1,
          by
            rintro x ⟨y, hy, rfl⟩
            rcases V.2.1 hy with ⟨z, hz, rfl⟩
            simpa using hz,
          by rw [Set.ncard_image_of_injective _ e.symm.injective, V.2.2]⟩
        left_inv := fun U ↦ by
          ext1; ext x; simp [Set.mem_image]
        right_inv := fun V ↦ by
          ext1; ext y; simp [Set.mem_image] }
    refine ⟨mapU₁.trans (ϕ.trans mapU₂), fun V ↦ ?_⟩
    obtain ⟨g, hg⟩ := hϕ (mapU₁ V)
    refine ⟨e g, ?_⟩
    change e g • V.1 = e '' (ϕ (mapU₁ V)).1
    rw [← hg]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g * e.symm x, ⟨e.symm x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      simp
    · rintro ⟨z, ⟨u, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  obtain ⟨g₂, hg₂⟩ := (mulReconNumber_le_iff (mulGroupReconNumber G₂)).mp le_rfl
    (e '' T₁) (e '' T₂) himg
  refine ⟨e.symm g₂, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hmem : g₂ * e t ∈ e '' T₂ := by
      rw [← hg₂]
      exact ⟨e t, ⟨t, ht, rfl⟩, rfl⟩
    rcases hmem with ⟨u, hu, hu_eq⟩
    have htu : e.symm g₂ * t = u := by
      apply e.injective
      simpa using hu_eq.symm
    change e.symm g₂ * t ∈ T₂
    rwa [htu]
  · intro hx
    have hmem : e x ∈ g₂ • (e '' T₁) := by
      rw [hg₂]
      exact ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, ⟨t, ht, rfl⟩, hy⟩
    refine ⟨t, ht, ?_⟩
    apply e.injective
    simpa using hy

/-- Isomorphic finite groups have the same reconstruction number. -/
@[to_additive addGroupReconNumber_congr
  /-- Isomorphic finite additive groups have the same reconstruction number. -/]
theorem mulGroupReconNumber_congr {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) :
    mulGroupReconNumber G₁ = mulGroupReconNumber G₂ :=
  le_antisymm (mulReconNumber_self_le_of_mulEquiv e)
    (mulReconNumber_self_le_of_mulEquiv e.symm)

/-! ### Multiset `k`-decks, translations, and reconstruction numbers -/

/-- The translate `g • ϕ` of a multiset `ϕ : S → ℕ` under a multiplicative action of `G`, defined
by `(g • ϕ)(s) = ϕ(g⁻¹ • s)`. -/
@[to_additive translateMultiset
  /-- The translate `g + ϕ` of a multiset `ϕ : S → ℕ` under an additive action of `G`, defined by
  `(g + ϕ)(s) = ϕ((-g) +ᵥ s)`. -/]
def mulTranslateMultiset {G S : Type*} [Group G] [MulAction G S]
    (g : G) (ϕ : S → ℕ) (s : S) : ℕ :=
  ϕ (g⁻¹ • s)

/-- The `k`-deck of a multiset `ϕ : S → ℕ` under a multiplicative action of a finite group `G`,
defined by `deck_k(ϕ)(s) = ∑_{g ∈ G} ∏_{j : Fin k} ϕ(g • s j)`. -/
@[to_additive multisetDeck
  /-- The `k`-deck of a multiset `ϕ : S → ℕ` under an additive action of a finite group `G`,
  defined by `deck_k(ϕ)(s) = ∑_{g ∈ G} ∏_{j : Fin k} ϕ(g +ᵥ s j)`. -/]
def mulMultisetDeck (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype G]
    (k : ℕ) (ϕ : S → ℕ) (s : Fin k → S) : ℕ :=
  ∑ g : G, ∏ j : Fin k, ϕ (g • s j)

/-- Two multisets `ϕ, ψ : S → ℕ` are `k`-indistinguishable under a multiplicative action of `G` if
their `i`-decks coincide for all `i ≤ k`. -/
@[to_additive IsMultisetIndistinguishable
  /-- Two multisets `ϕ, ψ : S → ℕ` are `k`-indistinguishable under an additive action of `G` if
  their `i`-decks coincide for all `i ≤ k`. -/]
def IsMulMultisetIndistinguishable (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype G]
    (k : ℕ) (ϕ ψ : S → ℕ) : Prop :=
  ∀ i ≤ k, mulMultisetDeck G i ϕ = mulMultisetDeck G i ψ

/-- Two multisets `ϕ, ψ : S → ℕ` are `k`-distinguishable under a multiplicative action of `G` if
they are not `k`-indistinguishable. -/
@[to_additive IsMultisetDistinguishable
  /-- Two multisets `ϕ, ψ : S → ℕ` are `k`-distinguishable under an additive action of `G` if they
  are not `k`-indistinguishable. -/]
def IsMulMultisetDistinguishable (G : Type*) {S : Type*} [Group G] [MulAction G S] [Fintype G]
    (k : ℕ) (ϕ ψ : S → ℕ) : Prop :=
  ¬ IsMulMultisetIndistinguishable G k ϕ ψ

/-- The distinguishing number `d_{G:S}(ϕ, ψ) ∈ ℕ∞` of two multisets `ϕ, ψ : S → ℕ` under a
multiplicative action of `G`, defined as the smallest `k : ℕ` for which `ϕ` and `ψ` are
`k`-distinguishable, or `⊤` if no such `k` exists. -/
@[to_additive multisetDistinguishingNumber
  /-- The distinguishing number `d_{G:S}(ϕ, ψ) ∈ ℕ∞` of two multisets `ϕ, ψ : S → ℕ` under an
  additive action of `G`, defined as the smallest `k : ℕ` for which `ϕ` and `ψ` are
  `k`-distinguishable, or `⊤` if no such `k` exists. -/]
noncomputable def mulMultisetDistinguishingNumber (G : Type*) {S : Type*}
    [Group G] [MulAction G S] [Fintype G] (ϕ ψ : S → ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧ IsMulMultisetDistinguishable G k₀ ϕ ψ}

/-- The multiset reconstruction number `rm_{G:S}(ϕ) ∈ ℕ∞` of a multiset `ϕ : S → ℕ` under a
multiplicative action of a finite group `G`, defined as the smallest `k : ℕ` such that every
multiset `ψ : S → ℕ` that is `k`-indistinguishable from `ϕ` is a translate of `ϕ`, or `⊤` if no
such `k` exists. -/
@[to_additive multisetSubsetReconNumber
  /-- The multiset reconstruction number `rm_{G:S}(ϕ) ∈ ℕ∞` of a multiset `ϕ : S → ℕ` under an
  additive action of a finite group `G`, defined as the smallest `k : ℕ` such that every multiset
  `ψ : S → ℕ` that is `k`-indistinguishable from `ϕ` is a translate of `ϕ`, or `⊤` if no such `k`
  exists. -/]
noncomputable def mulMultisetSubsetReconNumber (G S : Type*) [Group G] [MulAction G S] [Fintype G]
    (ϕ : S → ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧
    ∀ ψ : S → ℕ, IsMulMultisetIndistinguishable G k₀ ϕ ψ →
      ∃ g : G, mulTranslateMultiset g ϕ = ψ}

/-- The multiset reconstruction number `rm(G:S) ∈ ℕ∞` of a multiplicative action of a finite group
`G` on `S`, defined as the supremum of `mulMultisetSubsetReconNumber G S ϕ` over all multisets
`ϕ : S → ℕ`. -/
@[to_additive multisetReconNumber
  /-- The multiset reconstruction number `rm(G:S) ∈ ℕ∞` of an additive action of a finite group `G`
  on `S`, defined as the supremum of `multisetSubsetReconNumber G S ϕ` over all multisets
  `ϕ : S → ℕ`. -/]
noncomputable def mulMultisetReconNumber (G S : Type*) [Group G] [MulAction G S] [Fintype G] :
    ℕ∞ :=
  sSup (Set.range (mulMultisetSubsetReconNumber G S))

section MultisetDeckLemmas

variable {G S : Type*} [Group G] [MulAction G S]

@[to_additive translateMultiset_def]
theorem mulTranslateMultiset_def (g : G) (ϕ : S → ℕ) :
    mulTranslateMultiset g ϕ = fun s ↦ ϕ (g⁻¹ • s) := by
  rfl

@[to_additive (attr := simp, grind =) translateMultiset_apply]
theorem mulTranslateMultiset_apply (g : G) (ϕ : S → ℕ) (s : S) :
    mulTranslateMultiset g ϕ s = ϕ (g⁻¹ • s) := by
  rfl

@[to_additive (attr := simp, grind =) translateMultiset_zero]
theorem mulTranslateMultiset_one (ϕ : S → ℕ) :
    mulTranslateMultiset (1 : G) ϕ = ϕ := by
  ext s
  simp

@[to_additive (attr := simp, grind =) translateMultiset_add]
theorem mulTranslateMultiset_mul (g₁ g₂ : G) (ϕ : S → ℕ) :
    mulTranslateMultiset (g₁ * g₂) ϕ = mulTranslateMultiset g₁ (mulTranslateMultiset g₂ ϕ) := by
  ext s
  simp [mul_smul]

@[to_additive multisetDeck_def]
theorem mulMultisetDeck_def [Fintype G] (k : ℕ) (ϕ : S → ℕ) :
    mulMultisetDeck G k ϕ = fun s ↦ ∑ g : G, ∏ j : Fin k, ϕ (g • s j) := by
  rfl

@[to_additive (attr := simp, grind =) multisetDeck_apply]
theorem mulMultisetDeck_apply [Fintype G] (k : ℕ) (ϕ : S → ℕ) (s : Fin k → S) :
    mulMultisetDeck G k ϕ s = ∑ g : G, ∏ j : Fin k, ϕ (g • s j) := by
  rfl

/-- The `0`-deck of any multiset evaluates constantly to `|G|`. -/
@[to_additive (attr := grind =) multisetDeck_zero
  /-- The `0`-deck of any multiset evaluates constantly to `|G|`. -/]
theorem mulMultisetDeck_zero [Fintype G] (ϕ : S → ℕ) (s : Fin 0 → S) :
    mulMultisetDeck G 0 ϕ s = Fintype.card G := by
  simp

/-- Translating a multiset by any group element leaves its `k`-deck unchanged. -/
@[to_additive (attr := simp, grind =) multisetDeck_translateMultiset
  /-- Translating a multiset by any group element leaves its `k`-deck unchanged. -/]
theorem mulMultisetDeck_mulTranslateMultiset [Fintype G] (k : ℕ) (g₀ : G) (ϕ : S → ℕ) :
    mulMultisetDeck G k (mulTranslateMultiset g₀ ϕ) = mulMultisetDeck G k ϕ := by
  funext s
  simp only [mulMultisetDeck_apply, mulTranslateMultiset_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun g ↦ ?_
  simp [mul_smul]

@[to_additive isMultisetIndistinguishable_def]
theorem isMulMultisetIndistinguishable_def [Fintype G] (k : ℕ) (ϕ ψ : S → ℕ) :
    IsMulMultisetIndistinguishable G k ϕ ψ ↔
      ∀ i ≤ k, mulMultisetDeck G i ϕ = mulMultisetDeck G i ψ := by
  rfl

@[to_additive (attr := simp) isMultisetIndistinguishable_refl]
theorem isMulMultisetIndistinguishable_refl [Fintype G] (k : ℕ) (ϕ : S → ℕ) :
    IsMulMultisetIndistinguishable G k ϕ ϕ :=
  fun _ _ ↦ rfl

@[to_additive isMultisetIndistinguishable_symm]
theorem isMulMultisetIndistinguishable_symm [Fintype G] {k : ℕ} {ϕ ψ : S → ℕ}
    (h : IsMulMultisetIndistinguishable G k ϕ ψ) :
    IsMulMultisetIndistinguishable G k ψ ϕ :=
  fun i hi ↦ (h i hi).symm

@[to_additive isMultisetIndistinguishable_trans]
theorem isMulMultisetIndistinguishable_trans [Fintype G] {k : ℕ} {ϕ ψ χ : S → ℕ}
    (h₁₂ : IsMulMultisetIndistinguishable G k ϕ ψ)
    (h₂₃ : IsMulMultisetIndistinguishable G k ψ χ) :
    IsMulMultisetIndistinguishable G k ϕ χ :=
  fun i hi ↦ (h₁₂ i hi).trans (h₂₃ i hi)

@[to_additive isMultisetIndistinguishable_of_le]
theorem isMulMultisetIndistinguishable_of_le [Fintype G] {j k : ℕ} {ϕ ψ : S → ℕ} (hjk : j ≤ k)
    (h : IsMulMultisetIndistinguishable G k ϕ ψ) :
    IsMulMultisetIndistinguishable G j ϕ ψ :=
  fun i hi ↦ h i (hi.trans hjk)

@[to_additive (attr := simp) isMultisetIndistinguishable_zero]
theorem isMulMultisetIndistinguishable_zero [Fintype G] (ϕ ψ : S → ℕ) :
    IsMulMultisetIndistinguishable G 0 ϕ ψ := by
  intro i hi
  rw [Nat.le_zero.mp hi]
  funext s
  simp

@[to_additive (attr := simp, grind =) isMultisetIndistinguishable_translateMultiset_left]
theorem isMulMultisetIndistinguishable_mulTranslateMultiset_left [Fintype G]
    (k : ℕ) (g : G) (ϕ ψ : S → ℕ) :
    IsMulMultisetIndistinguishable G k (mulTranslateMultiset g ϕ) ψ ↔
      IsMulMultisetIndistinguishable G k ϕ ψ := by
  simp only [isMulMultisetIndistinguishable_def, mulMultisetDeck_mulTranslateMultiset]

@[to_additive (attr := simp, grind =) isMultisetIndistinguishable_translateMultiset_right]
theorem isMulMultisetIndistinguishable_mulTranslateMultiset_right [Fintype G]
    (k : ℕ) (g : G) (ϕ ψ : S → ℕ) :
    IsMulMultisetIndistinguishable G k ϕ (mulTranslateMultiset g ψ) ↔
      IsMulMultisetIndistinguishable G k ϕ ψ := by
  simp only [isMulMultisetIndistinguishable_def, mulMultisetDeck_mulTranslateMultiset]

@[to_additive (attr := simp, grind =) isMultisetDistinguishable_iff]
theorem isMulMultisetDistinguishable_iff [Fintype G] (k : ℕ) (ϕ ψ : S → ℕ) :
    IsMulMultisetDistinguishable G k ϕ ψ ↔ ¬ IsMulMultisetIndistinguishable G k ϕ ψ := by
  rfl

@[to_additive isMultisetDistinguishable_of_le]
theorem isMulMultisetDistinguishable_of_le [Fintype G] {j k : ℕ} {ϕ ψ : S → ℕ} (hjk : j ≤ k)
    (h : IsMulMultisetDistinguishable G j ϕ ψ) :
    IsMulMultisetDistinguishable G k ϕ ψ :=
  fun hk ↦ h (isMulMultisetIndistinguishable_of_le hjk hk)

/-- No two multisets are `0`-distinguishable. -/
@[to_additive not_isMultisetDistinguishable_zero
  /-- No two multisets are `0`-distinguishable. -/]
theorem not_isMulMultisetDistinguishable_zero [Fintype G] (ϕ ψ : S → ℕ) :
    ¬ IsMulMultisetDistinguishable G 0 ϕ ψ := by
  simp

@[to_additive multisetDistinguishingNumber_def]
theorem mulMultisetDistinguishingNumber_def [Fintype G] (ϕ ψ : S → ℕ) :
    mulMultisetDistinguishingNumber G ϕ ψ =
      sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧ IsMulMultisetDistinguishable G k₀ ϕ ψ} := by
  rfl

@[to_additive multisetDistinguishingNumber_le_coe_iff]
theorem mulMultisetDistinguishingNumber_le_coe_iff [Fintype G] (k : ℕ) (ϕ ψ : S → ℕ) :
    mulMultisetDistinguishingNumber G ϕ ψ ≤ (k : ℕ∞) ↔
      IsMulMultisetDistinguishable G k ϕ ψ := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ∀ x ∈ {x : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = x ∧ IsMulMultisetDistinguishable G k₀ ϕ ψ},
        (k : ℕ∞) + 1 ≤ x := by
      rintro x ⟨k₀, rfl, hk₀⟩
      have hgt : k < k₀ := by
        by_contra hle
        exact hnot (isMulMultisetDistinguishable_of_le (Nat.le_of_not_lt hle) hk₀)
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hle : (k : ℕ∞) + 1 ≤ mulMultisetDistinguishingNumber G ϕ ψ := le_sInf hlt
    have hbad : (k : ℕ∞) + 1 ≤ (k : ℕ∞) := hle.trans h
    have : k + 1 ≤ k := by exact_mod_cast hbad
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

@[to_additive coe_lt_multisetDistinguishingNumber_iff]
theorem coe_lt_mulMultisetDistinguishingNumber_iff [Fintype G] (k : ℕ) (ϕ ψ : S → ℕ) :
    (k : ℕ∞) < mulMultisetDistinguishingNumber G ϕ ψ ↔
      IsMulMultisetIndistinguishable G k ϕ ψ := by
  rw [← not_le, mulMultisetDistinguishingNumber_le_coe_iff,
    isMulMultisetDistinguishable_iff, not_not]

@[to_additive multisetDistinguishingNumber_eq_coe_iff]
theorem mulMultisetDistinguishingNumber_eq_coe_iff [Fintype G] (k : ℕ) (ϕ ψ : S → ℕ) :
    mulMultisetDistinguishingNumber G ϕ ψ = (k : ℕ∞) ↔
      IsMulMultisetDistinguishable G k ϕ ψ ∧ ∀ j < k, IsMulMultisetIndistinguishable G j ϕ ψ := by
  constructor
  · intro h
    refine ⟨(mulMultisetDistinguishingNumber_le_coe_iff k ϕ ψ).mp h.le, fun j hj ↦ ?_⟩
    rw [← coe_lt_mulMultisetDistinguishingNumber_iff, h]
    exact_mod_cast hj
  · rintro ⟨hk, hlt⟩
    refine le_antisymm ((mulMultisetDistinguishingNumber_le_coe_iff k ϕ ψ).mpr hk) ?_
    refine le_sInf ?_
    rintro x ⟨k₀, rfl, hk₀⟩
    have hle : k ≤ k₀ := by
      by_contra hlt'
      exact hk₀ (hlt k₀ (Nat.lt_of_not_ge hlt'))
    exact_mod_cast hle

@[to_additive multisetDistinguishingNumber_eq_coe_iff_of_pos]
theorem mulMultisetDistinguishingNumber_eq_coe_iff_of_pos [Fintype G] {k : ℕ} (hk : 1 ≤ k)
    (ϕ ψ : S → ℕ) :
    mulMultisetDistinguishingNumber G ϕ ψ = (k : ℕ∞) ↔
      IsMulMultisetDistinguishable G k ϕ ψ ∧ IsMulMultisetIndistinguishable G (k - 1) ϕ ψ := by
  rw [mulMultisetDistinguishingNumber_eq_coe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 (k - 1) (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj ↦ isMulMultisetIndistinguishable_of_le (by omega) h2⟩

@[to_additive multisetDistinguishingNumber_eq_top_iff]
theorem mulMultisetDistinguishingNumber_eq_top_iff [Fintype G] (ϕ ψ : S → ℕ) :
    mulMultisetDistinguishingNumber G ϕ ψ = ⊤ ↔
      ∀ k : ℕ, IsMulMultisetIndistinguishable G k ϕ ψ := by
  constructor
  · intro htop k
    rw [← coe_lt_mulMultisetDistinguishingNumber_iff, htop]
    exact WithTop.coe_lt_top _
  · intro h
    rw [eq_top_iff]
    refine le_sInf ?_
    rintro x ⟨k₀, rfl, hk₀⟩
    exact False.elim (hk₀ (h k₀))

@[to_additive multisetSubsetReconNumber_def]
theorem mulMultisetSubsetReconNumber_def [Fintype G] (ϕ : S → ℕ) :
    mulMultisetSubsetReconNumber G S ϕ =
      sInf {k : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = k ∧
        ∀ ψ : S → ℕ, IsMulMultisetIndistinguishable G k₀ ϕ ψ →
          ∃ g : G, mulTranslateMultiset g ϕ = ψ} := by
  rfl

@[to_additive multisetSubsetReconNumber_le_coe_iff]
theorem mulMultisetSubsetReconNumber_le_coe_iff [Fintype G] (ϕ : S → ℕ) (k : ℕ) :
    mulMultisetSubsetReconNumber G S ϕ ≤ (k : ℕ∞) ↔
      ∀ ψ : S → ℕ, IsMulMultisetIndistinguishable G k ϕ ψ →
        ∃ g : G, mulTranslateMultiset g ϕ = ψ := by
  constructor
  · intro h ψ hψ
    by_contra hnt
    have hlt : ∀ x ∈ {x : ℕ∞ | ∃ k₀ : ℕ, (k₀ : ℕ∞) = x ∧
        ∀ ψ' : S → ℕ, IsMulMultisetIndistinguishable G k₀ ϕ ψ' →
          ∃ g : G, mulTranslateMultiset g ϕ = ψ'}, (k : ℕ∞) + 1 ≤ x := by
      rintro x ⟨k₀, rfl, hk₀⟩
      have hgt : k < k₀ := by
        by_contra hle
        exact hnt (hk₀ ψ (isMulMultisetIndistinguishable_of_le (Nat.le_of_not_lt hle) hψ))
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hbad : (k : ℕ∞) + 1 ≤ (k : ℕ∞) := (le_sInf hlt).trans h
    have : k + 1 ≤ k := by exact_mod_cast hbad
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

@[to_additive multisetReconNumber_def]
theorem mulMultisetReconNumber_def [Fintype G] :
    mulMultisetReconNumber G S = sSup (Set.range (mulMultisetSubsetReconNumber G S)) := by
  rfl

@[to_additive multisetSubsetReconNumber_le_multisetReconNumber]
theorem mulMultisetSubsetReconNumber_le_mulMultisetReconNumber [Fintype G] (ϕ : S → ℕ) :
    mulMultisetSubsetReconNumber G S ϕ ≤ mulMultisetReconNumber G S :=
  le_sSup ⟨ϕ, rfl⟩

@[to_additive multisetReconNumber_le_coe_iff]
theorem mulMultisetReconNumber_le_coe_iff [Fintype G] (k : ℕ) :
    mulMultisetReconNumber G S ≤ (k : ℕ∞) ↔
      ∀ ϕ ψ : S → ℕ, IsMulMultisetIndistinguishable G k ϕ ψ →
        ∃ g : G, mulTranslateMultiset g ϕ = ψ := by
  constructor
  · intro h ϕ ψ hψ
    exact (mulMultisetSubsetReconNumber_le_coe_iff ϕ k).mp
      ((mulMultisetSubsetReconNumber_le_mulMultisetReconNumber ϕ).trans h) ψ hψ
  · intro h
    refine sSup_le ?_
    rintro _ ⟨ϕ, rfl⟩
    exact (mulMultisetSubsetReconNumber_le_coe_iff ϕ k).mpr (h ϕ)

end MultisetDeckLemmas

/-- Over a `ZMod 2`-vector space (such as `Hypercube n`), translating a multiset by `z` acts as
`y ↦ ϕ (z + y)` since `-z = z`. -/
theorem translateMultiset_eq_add {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (z : G) (ϕ : G → ℕ) (y : G) :
    translateMultiset z ϕ y = ϕ (z + y) := by
  have hneg : -z = z := by
    have h2 : (2 : ZMod 2) • z = 0 := by
      have hzero : (2 : ZMod 2) = 0 := rfl
      rw [hzero, zero_smul]
    rw [two_smul] at h2
    exact neg_eq_of_add_eq_zero_right h2
  change ϕ (-z + y) = ϕ (z + y)
  rw [hneg]

/-! ### Set–multiset bridge -/

/-- The indicator multiset `1_T : S → ℕ` of a subset `T ⊆ S`, taking value `1` on `T` and `0`
outside `T`. -/
noncomputable def setIndicator {S : Type*} (T : Set S) (s : S) : ℕ :=
  @ite _ (s ∈ T) (Classical.propDecidable _) 1 0

theorem setIndicator_def {S : Type*} (T : Set S) :
    setIndicator T = fun s ↦ @ite _ (s ∈ T) (Classical.propDecidable _) 1 0 := by
  rfl

@[simp, grind =]
theorem setIndicator_apply_of_mem {S : Type*} {T : Set S} {s : S} (hs : s ∈ T) :
    setIndicator T s = 1 := by
  classical
  simp [setIndicator_def, hs]

@[simp, grind =]
theorem setIndicator_apply_of_notMem {S : Type*} {T : Set S} {s : S} (hs : s ∉ T) :
    setIndicator T s = 0 := by
  classical
  simp [setIndicator_def, hs]

theorem setIndicator_eq_one_iff {S : Type*} {T : Set S} {s : S} :
    setIndicator T s = 1 ↔ s ∈ T := by
  by_cases hs : s ∈ T <;> simp [hs]

theorem setIndicator_eq_zero_iff {S : Type*} {T : Set S} {s : S} :
    setIndicator T s = 0 ↔ s ∉ T := by
  by_cases hs : s ∈ T <;> simp [hs]

theorem setIndicator_le_one {S : Type*} (T : Set S) (s : S) :
    setIndicator T s ≤ 1 := by
  by_cases hs : s ∈ T <;> simp [hs]

section SetMultisetBridge

variable {G S : Type*} [Group G] [MulAction G S]

@[to_additive (attr := simp, grind =) translateMultiset_setIndicator]
theorem mulTranslateMultiset_setIndicator (g : G) (T : Set S) :
    mulTranslateMultiset g (setIndicator T) = setIndicator (g • T) := by
  ext s
  by_cases hs : s ∈ g • T
  · have hmem : g⁻¹ • s ∈ T := by
      have : g⁻¹ • s ∈ g⁻¹ • (g • T) := Set.smul_mem_smul_set hs
      simpa using this
    rw [mulTranslateMultiset_apply, setIndicator_apply_of_mem hmem, setIndicator_apply_of_mem hs]
  · have hnot : g⁻¹ • s ∉ T := fun h ↦ hs (by simpa using Set.smul_mem_smul_set (a := g) h)
    rw [mulTranslateMultiset_apply, setIndicator_apply_of_notMem hnot,
      setIndicator_apply_of_notMem hs]

/-- The `k`-deck of `setIndicator T` evaluated at `s : Fin k → S` counts the group elements `g`
such that `g • Set.range s ⊆ T`. -/
@[to_additive multisetDeck_setIndicator_apply
  /-- The `k`-deck of `setIndicator T` evaluated at `s : Fin k → S` counts the group elements `g`
  such that `g +ᵥ Set.range s ⊆ T`. -/]
theorem mulMultisetDeck_setIndicator_apply [Fintype G] (k : ℕ) (T : Set S) (s : Fin k → S) :
    mulMultisetDeck G k (setIndicator T) s = Nat.card {g : G // g • Set.range s ⊆ T} := by
  classical
  rw [mulMultisetDeck_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hprod : ∀ g : G,
      (∏ j : Fin k, setIndicator T (g • s j)) =
        if g • Set.range s ⊆ T then 1 else 0 := by
    intro g
    by_cases hsub : g • Set.range s ⊆ T
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      exact setIndicator_apply_of_mem (hsub (Set.smul_mem_smul_set (Set.mem_range_self j)))
    · rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim]
      have hex : ∃ j : Fin k, g • s j ∉ T := by
        by_contra hall
        push Not at hall
        apply hsub
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact hall j
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (setIndicator_apply_of_notMem hj)
  simp_rw [hprod]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]

@[to_additive]
private lemma card_smul_subset_eq_count_mul_stabilizer [Finite G] [Fintype S]
    [DecidableEq (MulAction.orbitRel.Quotient G (Set S))]
    (T U₀ : Set S) :
    Nat.card {g : G // g • U₀ ⊆ T} =
      Multiset.count (Quotient.mk (MulAction.orbitRel G (Set S)) U₀)
          (mulSetDeck G U₀.ncard T) *
        Nat.card {h : G // h • U₀ = U₀} := by
  classical
  have := Fintype.ofFinite G
  rw [count_mulSetDeck, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  let π : {g : G // g • U₀ ⊆ T} →
      {V : Set S // V ⊆ T ∧ V.ncard = U₀.ncard ∧
        Quotient.mk (MulAction.orbitRel G (Set S)) V =
          Quotient.mk (MulAction.orbitRel G (Set S)) U₀} :=
    fun g ↦ ⟨g.1 • U₀, g.2, ncard_smul_set g.1 U₀,
      (mulOrbitRel_mk_eq_iff (g.1 • U₀) U₀).mpr ⟨g.1, rfl⟩⟩
  have hfiber : ∀ V : {V : Set S // V ⊆ T ∧ V.ncard = U₀.ncard ∧
      Quotient.mk (MulAction.orbitRel G (Set S)) V =
        Quotient.mk (MulAction.orbitRel G (Set S)) U₀},
      Fintype.card {g : {g : G // g • U₀ ⊆ T} // π g = V} =
        Fintype.card {h : G // h • U₀ = U₀} := by
    intro V
    obtain ⟨g₀, hg₀⟩ := (mulOrbitRel_mk_eq_iff V.1 U₀).mp V.2.2.2
    refine Fintype.card_congr ?_
    refine
      { toFun := fun g ↦ ⟨g₀⁻¹ * g.1.1, by
          have hge : g.1.1 • U₀ = V.1 := congrArg Subtype.val g.2
          rw [mul_smul, hge, ← hg₀, inv_smul_smul]⟩
        invFun := fun h ↦ ⟨⟨g₀ * h.1, by
            rw [mul_smul, h.2, hg₀]
            exact V.2.1⟩, by
          ext1
          change (g₀ * h.1) • U₀ = V.1
          rw [mul_smul, h.2, hg₀]⟩
        left_inv := fun g ↦ by ext1; ext1; simp
        right_inv := fun h ↦ by ext1; simp }
  calc
    Fintype.card {g : G // g • U₀ ⊆ T}
        = Fintype.card (Σ V, {g : {g : G // g • U₀ ⊆ T} // π g = V}) :=
          (Fintype.card_congr (Equiv.sigmaFiberEquiv π)).symm
    _ = ∑ V, Fintype.card {g : {g : G // g • U₀ ⊆ T} // π g = V} := Fintype.card_sigma
    _ = ∑ _V : {V : Set S // V ⊆ T ∧ V.ncard = U₀.ncard ∧
          Quotient.mk (MulAction.orbitRel G (Set S)) V =
            Quotient.mk (MulAction.orbitRel G (Set S)) U₀},
          Fintype.card {h : G // h • U₀ = U₀} :=
          Finset.sum_congr rfl fun V _ ↦ hfiber V
    _ = Fintype.card {V : Set S // V ⊆ T ∧ V.ncard = U₀.ncard ∧
          Quotient.mk (MulAction.orbitRel G (Set S)) V =
            Quotient.mk (MulAction.orbitRel G (Set S)) U₀} *
        Fintype.card {h : G // h • U₀ = U₀} := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Two subsets `T₁, T₂ ⊆ S` are `k`-indistinguishable as sets if and only if their indicator
multisets `setIndicator T₁` and `setIndicator T₂` are `k`-indistinguishable as multisets. -/
@[to_additive isSetIndistinguishable_iff_isMultisetIndistinguishable_setIndicator
  /-- Two subsets `T₁, T₂ ⊆ S` are `k`-indistinguishable as sets if and only if their indicator
  multisets `setIndicator T₁` and `setIndicator T₂` are `k`-indistinguishable as multisets. -/]
theorem isMulSetIndistinguishable_iff_isMulMultisetIndistinguishable_setIndicator
    [Fintype G] [Fintype S] (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetIndistinguishable G k T₁ T₂ ↔
      IsMulMultisetIndistinguishable G k (setIndicator T₁) (setIndicator T₂) := by
  classical
  constructor
  · intro hset m hm
    funext s
    rw [mulMultisetDeck_setIndicator_apply, mulMultisetDeck_setIndicator_apply,
      card_smul_subset_eq_count_mul_stabilizer, card_smul_subset_eq_count_mul_stabilizer]
    have hle : (Set.range s).ncard ≤ m := by
      rw [← Set.image_univ]
      calc
        (s '' Set.univ).ncard ≤ (Set.univ : Set (Fin m)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
        _ = m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hset (Set.range s).ncard (hle.trans hm)]
  · intro hmulti i hi
    ext O
    obtain ⟨U₀, rfl⟩ := Quotient.exists_rep O
    by_cases hcard : U₀.ncard = i
    · have heqv : Nonempty (Fin i ≃ U₀) := by
        have hnat : Nat.card U₀ = i := by
          rw [Nat.card_coe_set_eq, hcard]
        exact ⟨(Finite.equivFinOfCardEq hnat).symm⟩
      rcases heqv with ⟨e⟩
      let s : Fin i → S := fun j ↦ (e j).1
      have hrange : Set.range s = U₀ := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact (e j).2
        · intro hx
          exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
      have hdeck := congrFun (hmulti i hi) s
      rw [mulMultisetDeck_setIndicator_apply, mulMultisetDeck_setIndicator_apply,
        hrange, card_smul_subset_eq_count_mul_stabilizer,
        card_smul_subset_eq_count_mul_stabilizer, hcard] at hdeck
      have hpos : 0 < Nat.card {h : G // h • U₀ = U₀} := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨1, one_smul G U₀⟩⟩
      exact Nat.eq_of_mul_eq_mul_right hpos hdeck
    · rw [count_mulSetDeck, count_mulSetDeck]
      have hemp : ∀ T : Set S,
          IsEmpty {U : Set S // U ⊆ T ∧ U.ncard = i ∧
            Quotient.mk (MulAction.orbitRel G (Set S)) U =
              Quotient.mk (MulAction.orbitRel G (Set S)) U₀} := by
        intro T
        refine ⟨fun U ↦ ?_⟩
        obtain ⟨g, hg⟩ := (mulOrbitRel_mk_eq_iff U.1 U₀).mp U.2.2.2
        apply hcard
        rw [← ncard_smul_set g U₀, hg, U.2.2.1]
      have h₁ : Nat.card {U : Set S // U ⊆ T₁ ∧ U.ncard = i ∧
          Quotient.mk (MulAction.orbitRel G (Set S)) U =
            Quotient.mk (MulAction.orbitRel G (Set S)) U₀} = 0 :=
        Nat.card_eq_zero.mpr (Or.inl (hemp T₁))
      have h₂ : Nat.card {U : Set S // U ⊆ T₂ ∧ U.ncard = i ∧
          Quotient.mk (MulAction.orbitRel G (Set S)) U =
            Quotient.mk (MulAction.orbitRel G (Set S)) U₀} = 0 :=
        Nat.card_eq_zero.mpr (Or.inl (hemp T₂))
      rw [h₁, h₂]

@[to_additive isSetDistinguishable_iff_isMultisetDistinguishable_setIndicator]
theorem isMulSetDistinguishable_iff_isMulMultisetDistinguishable_setIndicator
    [Fintype G] [Fintype S] (k : ℕ) (T₁ T₂ : Set S) :
    IsMulSetDistinguishable G k T₁ T₂ ↔
      IsMulMultisetDistinguishable G k (setIndicator T₁) (setIndicator T₂) := by
  simp only [isMulSetDistinguishable_iff, isMulMultisetDistinguishable_iff,
    isMulSetIndistinguishable_iff_isMulMultisetIndistinguishable_setIndicator]

/-- The set distinguishing number of `T₁, T₂ ⊆ S` equals the multiset distinguishing number of
their indicator multisets. -/
@[to_additive setDistinguishingNumber_eq_multisetDistinguishingNumber_setIndicator
  /-- The set distinguishing number of `T₁, T₂ ⊆ S` equals the multiset distinguishing number of
  their indicator multisets. -/]
theorem mulSetDistinguishingNumber_eq_mulMultisetDistinguishingNumber_setIndicator
    [Fintype G] [Fintype S] (T₁ T₂ : Set S) :
    mulSetDistinguishingNumber G T₁ T₂ =
      mulMultisetDistinguishingNumber G (setIndicator T₁) (setIndicator T₂) := by
  simp only [mulSetDistinguishingNumber_def, mulMultisetDistinguishingNumber_def,
    isMulSetDistinguishable_iff_isMulMultisetDistinguishable_setIndicator]

/-- The set reconstruction number is bounded above by the multiset reconstruction number:
`r(G:S) ≤ rm(G:S)`. -/
@[to_additive reconNumber_le_multisetReconNumber
  /-- The set reconstruction number is bounded above by the multiset reconstruction number:
  `r(G:S) ≤ rm(G:S)`. -/]
theorem mulReconNumber_le_mulMultisetReconNumber [Fintype G] [Fintype S] :
    (mulReconNumber G S : ℕ∞) ≤ mulMultisetReconNumber G S := by
  cases h : mulMultisetReconNumber G S with
  | top => exact le_top
  | coe k =>
    have hle : mulReconNumber G S ≤ k := by
      rw [mulReconNumber_le_iff]
      intro T₁ T₂ hT
      have hm : IsMulMultisetIndistinguishable G k (setIndicator T₁) (setIndicator T₂) :=
        (isMulSetIndistinguishable_iff_isMulMultisetIndistinguishable_setIndicator k T₁ T₂).mp hT
      obtain ⟨g, hg⟩ := (mulMultisetReconNumber_le_coe_iff k).mp h.le
        (setIndicator T₁) (setIndicator T₂) hm
      refine ⟨g, ?_⟩
      ext x
      rw [mulTranslateMultiset_setIndicator] at hg
      have hx := congrFun hg x
      rw [← setIndicator_eq_one_iff, hx, setIndicator_eq_one_iff]
    exact_mod_cast hle

end SetMultisetBridge

end Papers.arxiv_1607_05675

end
