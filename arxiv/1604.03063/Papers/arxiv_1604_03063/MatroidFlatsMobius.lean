module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Matroid Independence Axioms, Lattice of Flats, and Poset Möbius Inversion

This module formalizes the order-theoretic and matroid-theoretic foundations on finite matroids,
their lattices of flats, and integer-valued Möbius inversion on finite posets from Darij Grinberg,
*Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.isMax_iff_forall_eq`,
  `Papers.arxiv_1604_03063.isMin_iff_forall_eq`: characterizations of maximal and minimal
  elements in a poset (`IsMax`, `IsMin`) and in subset families (`Maximal`, `Minimal`).
- `Papers.arxiv_1604_03063.matroidOfIndepAxioms`,
  `Papers.arxiv_1604_03063.indep_augment_of_ncard_lt`: construction of a finite `Matroid α`
  from finite cardinality-augmentation independence axioms and verification that every finite
  matroid satisfies these axioms (`matroidOfIndepAxioms_self`).
- `Papers.arxiv_1604_03063.rk_eq_sSup_indep_ncard`, `Papers.arxiv_1604_03063.IsKFlat`,
  `Papers.arxiv_1604_03063.isFlat_iff_exists_isKFlat`,
  `Papers.arxiv_1604_03063.isKFlat_iff_isFlat_and_rk_eq`,
  `Papers.arxiv_1604_03063.isCircuit_iff_minimal_not_indep`,
  `Papers.arxiv_1604_03063.isLoop_iff_mem_ground_and_not_indep_singleton`,
  `Papers.arxiv_1604_03063.loopless_iff_forall_mem_ground_indep_singleton`: subset rank as
  maximum independent subset size, `k`-flats, flats, circuits, loops, and loopless matroids,
  together with `rk_eq_ncard_of_indep`, `exists_isCircuit_subset_of_not_indep`, and
  `exists_indep_subset_rk_eq`.
- `Papers.arxiv_1604_03063.isFlat_iff_forall_isCircuit_sdiff_singleton`,
  `Papers.arxiv_1604_03063.isFlat_ground_inter_iInter_fin`,
  `Papers.arxiv_1604_03063.closure_eq_biInter_isFlat`: circuit-elimination flat criterion,
  finite intersections of flats, closure via flat intersections, and all seven closure
  properties (`closure_isFlat_and_subset` through `closure_subset_iff_subset_of_isFlat`),
  plus bounded-lattice characterizations on `M.Flat`.
- `Papers.arxiv_1604_03063.posetMobius`,
  `Papers.arxiv_1604_03063.eq_posetMobius_of_diag_and_lt_sum`,
  `Papers.arxiv_1604_03063.sum_Icc_posetMobius_right`,
  `Papers.arxiv_1604_03063.sum_Icc_posetMobius_left`,
  `Papers.arxiv_1604_03063.moebius_inversion_zmodule`: the poset Möbius function, its
  recursive characterization and uniqueness, left and right interval orthogonality, and
  `ℤ`-module Möbius inversion.
- `Papers.arxiv_1604_03063.flatCharPoly`,
  `Papers.arxiv_1604_03063.tildeFlatCharPoly`: the flat-lattice characteristic polynomial
  $\chi_M$ and loop-guarded characteristic polynomial $\widetilde{\chi}_M$, with bridges to
  `Matroid.charPoly`.

## Source correspondence

In `chromatic.tex` (Sections 8.1–8.2 and Proposition 8.26):

- Definition 8.1 (`def.poset.max`) and Definition 8.2 (`def.poset.P(E)`): `isMax_iff_forall_eq`,
  `isMin_iff_forall_eq`, `maximal_set_iff_forall_eq`, `minimal_set_iff_forall_eq`.
- Definition 8.3 (`def.matroid`): `matroidOfIndepAxioms`, `matroidOfIndepAxioms_def`,
  `matroidOfIndepAxioms_ground`, `matroidOfIndepAxioms_indep_iff`,
  `instFiniteMatroidOfIndepAxioms`, `empty_mem_indep`, `indep_of_subset_indep`,
  `indep_augment_of_ncard_lt`, `matroidOfIndepAxioms_self`.
- Definition 8.4 (`def.matroid.notions`):
  - Part (a): `indep_subset_ncard_finite`, `indep_subset_ncard_nonempty`,
    `isGreatest_rk_indep_subset_ncard`, `rk_eq_sSup_indep_ncard`, `rk_mono_subset`.
  - Part (b): `IsKFlat`, `isKFlat_def`, `isKFlat_iff_isFlat_and_rk_eq`,
    `isFlat_iff_exists_isKFlat`.
  - Part (c): `isCircuit_iff_minimal_not_indep`.
  - Part (d): `isLoop_iff_mem_ground_and_not_indep_singleton`,
    `loopless_iff_forall_mem_ground_indep_singleton`.
- Lemma 8.6 (`lem.matroid.rI`): `rk_eq_ncard_of_indep`.
- Lemma 8.7 (`lem.matroid.Cin`): `exists_isCircuit_subset_of_not_indep`.
- Lemma 8.8 (`lem.matroid.basext`): `exists_indep_subset_rk_eq`.
- Lemma 8.9 (`lem.matroid.flat-crit`): `isFlat_iff_forall_isCircuit_sdiff_singleton`.
- Corollary 8.10 (`cor.matroid.flat-cap`): `isFlat_ground_inter_iInter_fin`,
  `ground_inter_iInter_fin_zero`, `isFlat_iInter_of_nonempty`.
- Definition 8.11 (`def.matroid.closure`): `closure_eq_biInter_isFlat`,
  `closure_eq_biInter_flat`.
- Proposition 8.12 (`prop.matroid.closure.props`):
  - Part (a): `closure_isFlat_and_subset`.
  - Part (b): `closure_eq_self_of_isFlat`.
  - Part (c): `closure_subset_of_subset_isFlat`.
  - Part (d): `closure_mono_of_subset`.
  - Part (e): `closure_empty_eq_empty_of_loopless`.
  - Part (f): `rk_eq_rk_closure`.
  - Part (g): `closure_subset_iff_subset_of_isFlat`.
- Definition 8.13 (`def.lattice`), Proposition 8.14 (`prop.matroid.flat-lat`),
  and Definition 8.15 (`def.matroid.flat-lat`): `isLeast_univ_iff`,
  `isLeast_univ_unique`, `isGreatest_univ_iff`, `isGreatest_univ_unique`, `isLUB_pair_iff`,
  `isLUB_pair_iff_isLeast`, `isGLB_pair_iff`, `isGLB_pair_iff_isGreatest`,
  `flat_bot_coe`, `flat_isLeast_bot`,
  `flat_isLeast_ofClosure_empty`, `flat_isGreatest_top`, `flat_isGLB_inf`, `flat_isLUB_sup`,
  `flat_has_bounded_lattice_structure`, `exists_flat_join_ne_union`.
- Definition 8.16 (`def.moebius`): `posetMobius`, `posetMobius_def`,
  `posetMobius_self`, `posetMobius_of_lt`, `posetMobius_of_not_le`,
  `eq_posetMobius_of_diag_and_lt_sum`, `posetMobius_flat_eq_flatMobius`.
- Definition 8.17 (`def.matroid.charpol`): `flatCharPoly`, `flatCharPoly_def`,
  `flatCharPoly_eq_finsum_bot`, `flatCharPoly_eq_charPoly_of_loopless`, `tildeFlatCharPoly`,
  `tildeFlatCharPoly_def`, `tildeFlatCharPoly_of_loopless`, `tildeFlatCharPoly_eq_charPoly`.
- Proposition 8.26 (`prop.moebius.double0`):
  - Part (a): `sum_Icc_posetMobius_right`, `finsum_Icc_posetMobius_right`,
    `finsum_Icc_posetMobius_right_of_ne`.
  - Part (b): `sum_Icc_posetMobius_left`, `finsum_Icc_posetMobius_left`,
    `finsum_Icc_posetMobius_left_of_ne`.
  - Part (c): `moebius_inversion_zmodule`, `moebius_inversion_zmodule_finset`.
-/

public section

open Set Polynomial

namespace Papers.arxiv_1604_03063

/-! ### 1. Poset Maximal and Minimal Elements -/

/-- An element `v` of a partially ordered set `P` is maximal if and only if every `w : P`
satisfying `v ≤ w` equals `v`. -/
theorem isMax_iff_forall_eq {P : Type*} [PartialOrder P] {v : P} :
    IsMax v ↔ ∀ w : P, v ≤ w → w = v :=
  ⟨fun hv _ hvw ↦ (le_antisymm hvw (hv hvw)).symm, fun h _ hvw ↦ (h _ hvw).le⟩

/-- An element `v` of a partially ordered set `P` is minimal if and only if every `w : P`
satisfying `w ≤ v` equals `v`. -/
theorem isMin_iff_forall_eq {P : Type*} [PartialOrder P] {v : P} :
    IsMin v ↔ ∀ w : P, w ≤ v → w = v :=
  ⟨fun hv _ hwv ↦ le_antisymm hwv (hv hwv), fun h _ hwv ↦ (h _ hwv).ge⟩

/-- A subset `V` in a family `𝒮 : Set (Set α)` is maximal under inclusion if and only if `V ∈ 𝒮`
and every `W ∈ 𝒮` containing `V` equals `V`. -/
theorem maximal_set_iff_forall_eq {α : Type*} {𝒮 : Set (Set α)} {V : Set α} :
    Maximal (· ∈ 𝒮) V ↔ V ∈ 𝒮 ∧ ∀ W ∈ 𝒮, V ⊆ W → W = V :=
  ⟨fun ⟨hV, hmax⟩ ↦ ⟨hV, fun _ hW hVW ↦ (le_antisymm hVW (hmax hW hVW)).symm⟩,
    fun ⟨hV, hmax⟩ ↦ ⟨hV, fun W hW hVW ↦ (hmax W hW hVW).le⟩⟩

/-- A subset `V` in a family `𝒮 : Set (Set α)` is minimal under inclusion if and only if `V ∈ 𝒮`
and every `W ∈ 𝒮` contained in `V` equals `V`. -/
theorem minimal_set_iff_forall_eq {α : Type*} {𝒮 : Set (Set α)} {V : Set α} :
    Minimal (· ∈ 𝒮) V ↔ V ∈ 𝒮 ∧ ∀ W ∈ 𝒮, W ⊆ V → W = V :=
  ⟨fun ⟨hV, hmin⟩ ↦ ⟨hV, fun _ hW hWV ↦ le_antisymm hWV (hmin hW hWV)⟩,
    fun ⟨hV, hmin⟩ ↦ ⟨hV, fun W hW hWV ↦ (hmin W hW hWV).ge⟩⟩

/-! ### 2. Finite Matroid Independence Axioms -/

/-- Construct a finite `Matroid α` on a finite ground set `E` from a family `ℐ` of subsets of `E`
satisfying empty-set membership, hereditary closure, and finite cardinality augmentation. -/
def matroidOfIndepAxioms {α : Type*} (E : Set α) (hE : E.Finite) (ℐ : Set (Set α))
    (hℐ_sub : ∀ I ∈ ℐ, I ⊆ E) (h_empty : ∅ ∈ ℐ)
    (h_hered : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ⊆ Y → Z ∈ ℐ)
    (h_aug : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ∈ ℐ → Y.ncard < Z.ncard →
      ∃ x ∈ Z \ Y, insert x Y ∈ ℐ) : Matroid α :=
  (IndepMatroid.ofFinite hE (· ∈ ℐ) h_empty
    (fun {_ _} hJ hIJ ↦ h_hered hJ hIJ)
    (fun {_ _} hI hJ hlt ↦
      let ⟨x, hx, hxI⟩ := h_aug hI hJ hlt
      ⟨x, hx.1, hx.2, hxI⟩)
    (fun {I} hI ↦ hℐ_sub I hI)).matroid

/-- Unfolding equation for `matroidOfIndepAxioms`. -/
theorem matroidOfIndepAxioms_def {α : Type*} (E : Set α) (hE : E.Finite) (ℐ : Set (Set α))
    (hℐ_sub : ∀ I ∈ ℐ, I ⊆ E) (h_empty : ∅ ∈ ℐ)
    (h_hered : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ⊆ Y → Z ∈ ℐ)
    (h_aug : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ∈ ℐ → Y.ncard < Z.ncard →
      ∃ x ∈ Z \ Y, insert x Y ∈ ℐ) :
    matroidOfIndepAxioms E hE ℐ hℐ_sub h_empty h_hered h_aug =
      (IndepMatroid.ofFinite hE (· ∈ ℐ) h_empty
        (fun {_ _} hJ hIJ ↦ h_hered hJ hIJ)
        (fun {_ _} hI hJ hlt ↦
          let ⟨x, hx, hxI⟩ := h_aug hI hJ hlt
          ⟨x, hx.1, hx.2, hxI⟩)
        (fun {I} hI ↦ hℐ_sub I hI)).matroid := by rfl

/-- The ground set of `matroidOfIndepAxioms E ...` is `E`. -/
@[simp, grind =]
theorem matroidOfIndepAxioms_ground {α : Type*} (E : Set α) (hE : E.Finite) (ℐ : Set (Set α))
    (hℐ_sub : ∀ I ∈ ℐ, I ⊆ E) (h_empty : ∅ ∈ ℐ)
    (h_hered : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ⊆ Y → Z ∈ ℐ)
    (h_aug : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ∈ ℐ → Y.ncard < Z.ncard →
      ∃ x ∈ Z \ Y, insert x Y ∈ ℐ) :
    (matroidOfIndepAxioms E hE ℐ hℐ_sub h_empty h_hered h_aug).E = E := by rfl

/-- A set `S` is independent in `matroidOfIndepAxioms E ...` if and only if `S ∈ ℐ`. -/
@[simp, grind =]
theorem matroidOfIndepAxioms_indep_iff {α : Type*} (E : Set α) (hE : E.Finite) (ℐ : Set (Set α))
    (hℐ_sub : ∀ I ∈ ℐ, I ⊆ E) (h_empty : ∅ ∈ ℐ)
    (h_hered : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ⊆ Y → Z ∈ ℐ)
    (h_aug : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ∈ ℐ → Y.ncard < Z.ncard →
      ∃ x ∈ Z \ Y, insert x Y ∈ ℐ) {S : Set α} :
    (matroidOfIndepAxioms E hE ℐ hℐ_sub h_empty h_hered h_aug).Indep S ↔ S ∈ ℐ := by rfl

/-- `matroidOfIndepAxioms` produces a finite matroid (`Matroid.Finite`). -/
instance instFiniteMatroidOfIndepAxioms {α : Type*} (E : Set α) (hE : E.Finite) (ℐ : Set (Set α))
    (hℐ_sub : ∀ I ∈ ℐ, I ⊆ E) (h_empty : ∅ ∈ ℐ)
    (h_hered : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ⊆ Y → Z ∈ ℐ)
    (h_aug : ∀ ⦃Y Z : Set α⦄, Y ∈ ℐ → Z ∈ ℐ → Y.ncard < Z.ncard →
      ∃ x ∈ Z \ Y, insert x Y ∈ ℐ) :
    (matroidOfIndepAxioms E hE ℐ hℐ_sub h_empty h_hered h_aug).Finite :=
  ⟨by rw [matroidOfIndepAxioms_ground]; exact hE⟩

/-- First matroid independence axiom on `Matroid α`: the empty set is independent. -/
theorem empty_mem_indep {α : Type*} (M : Matroid α) : M.Indep ∅ := M.empty_indep

/-- Second matroid independence axiom on `Matroid α`: subsets of independent sets are
independent. -/
theorem indep_of_subset_indep {α : Type*} {M : Matroid α} {Y Z : Set α}
    (hY : M.Indep Y) (hZY : Z ⊆ Y) : M.Indep Z := hY.subset hZY

/-- Third matroid independence axiom on a finite matroid `M`: if `Y` and `Z` are independent and
`Y.ncard < Z.ncard`, then there exists `x ∈ Z \ Y` such that `insert x Y` is independent. -/
theorem indep_augment_of_ncard_lt {α : Type*} {M : Matroid α} [M.Finite] {Y Z : Set α}
    (hY : M.Indep Y) (hZ : M.Indep Z) (hlt : Y.ncard < Z.ncard) :
    ∃ x ∈ Z \ Y, M.Indep (insert x Y) := by
  have hU : Y ∪ Z ⊆ M.E := union_subset hY.subset_ground hZ.subset_ground
  obtain ⟨B, hB, hYB⟩ := hY.subset_isBasis_of_subset subset_union_left hU
  have hltB : Y.ncard < B.ncard := by
    have hZB : Z.ncard ≤ B.ncard := by
      rw [← hZ.rk_eq_ncard, ← hB.rk_eq_ncard]
      exact M.rk_mono subset_union_right
    omega
  have hnot : ¬ B ⊆ Y := fun hBY ↦
    hltB.not_ge (ncard_le_ncard hBY (M.set_finite Y hY.subset_ground))
  obtain ⟨x, hxB, hxY⟩ := not_subset.mp hnot
  have hxZ : x ∈ Z := (hB.subset hxB).resolve_left hxY
  exact ⟨x, ⟨hxZ, hxY⟩, hB.indep.subset (insert_subset hxB hYB)⟩

/-- Reconstructing a finite matroid `M` from its ground set `M.E` and independent sets recovers
`M`. -/
theorem matroidOfIndepAxioms_self {α : Type*} (M : Matroid α) [M.Finite] :
    matroidOfIndepAxioms M.E M.ground_finite {I | M.Indep I}
      (fun _ hI ↦ hI.subset_ground) M.empty_indep (fun _ _ hY hZY ↦ hY.subset hZY)
      (fun _ _ hY hZ hlt ↦ indep_augment_of_ncard_lt hY hZ hlt) = M :=
  Matroid.ext_indep rfl fun _ _ ↦ Iff.rfl

/-! ### 3. Subset Rank, `k`-Flats, Circuits, Loops, and Basic Lemmas -/

/-- For any subset `S ⊆ M.E` of a finite matroid `M`, the set of cardinalities of independent
subsets of `S` is finite. -/
theorem indep_subset_ncard_finite {α : Type*} (M : Matroid α) [M.Finite] {S : Set α}
    (hS : S ⊆ M.E) : {k : ℕ | ∃ Z, M.Indep Z ∧ Z ⊆ S ∧ Z.ncard = k}.Finite := by
  refine (finite_Iic S.ncard).subset ?_
  rintro k ⟨Z, -, hZS, rfl⟩
  exact ncard_le_ncard hZS (M.set_finite S hS)

/-- For any matroid `M` and set `S`, the set of cardinalities of independent subsets of `S` is
nonempty (witnessed by `∅`). -/
theorem indep_subset_ncard_nonempty {α : Type*} (M : Matroid α) (S : Set α) :
    {k : ℕ | ∃ Z, M.Indep Z ∧ Z ⊆ S ∧ Z.ncard = k}.Nonempty :=
  ⟨0, ∅, M.empty_indep, empty_subset S, ncard_empty α⟩

/-- In a finite matroid `M`, the subset rank `M.rk S` of `S ⊆ M.E` is the greatest element of
the set of cardinalities of independent subsets of `S`. -/
theorem isGreatest_rk_indep_subset_ncard {α : Type*} {M : Matroid α} [M.Finite] {S : Set α}
    (hS : S ⊆ M.E) :
    IsGreatest {k : ℕ | ∃ Z, M.Indep Z ∧ Z ⊆ S ∧ Z.ncard = k} (M.rk S) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis S hS
  refine ⟨⟨I, hI.indep, hI.subset, hI.rk_eq_ncard.symm⟩, ?_⟩
  rintro k ⟨Z, hZ, hZS, rfl⟩
  rw [← hZ.rk_eq_ncard]
  exact M.rk_mono hZS

/-- In a finite matroid `M`, `M.rk S` equals the supremum (`sSup`) of the cardinalities of
independent subsets of `S` for every `S ⊆ M.E`. -/
theorem rk_eq_sSup_indep_ncard {α : Type*} {M : Matroid α} [M.Finite] {S : Set α}
    (hS : S ⊆ M.E) :
    M.rk S = sSup {k : ℕ | ∃ Z, M.Indep Z ∧ Z ⊆ S ∧ Z.ncard = k} :=
  (isGreatest_rk_indep_subset_ncard hS).csSup_eq.symm

/-- Monotonicity of subset rank `M.rk` under set inclusion on a finite matroid `M`. -/
theorem rk_mono_subset {α : Type*} {M : Matroid α} [M.Finite] {S T : Set α} (hST : S ⊆ T) :
    M.rk S ≤ M.rk T :=
  M.rk_mono hST

/-- A `k`-flat of a matroid `M` is a subset `T ⊆ M.E` of rank `k` that is maximal under inclusion
among all subsets of `M.E` of rank `k`. -/
def IsKFlat {α : Type*} (M : Matroid α) (k : ℕ) (T : Set α) : Prop :=
  T ⊆ M.E ∧ M.rk T = k ∧ ∀ ⦃S : Set α⦄, S ⊆ M.E → M.rk S = k → T ⊆ S → S = T

/-- Unfolding equivalence for `IsKFlat`. -/
theorem isKFlat_def {α : Type*} (M : Matroid α) (k : ℕ) (T : Set α) :
    IsKFlat M k T ↔
      T ⊆ M.E ∧ M.rk T = k ∧ ∀ ⦃S : Set α⦄, S ⊆ M.E → M.rk S = k → T ⊆ S → S = T :=
  Iff.rfl

/-- In a finite matroid `M`, `T` is a `k`-flat if and only if `T` is a flat of `M` of rank `k`. -/
@[simp, grind =]
theorem isKFlat_iff_isFlat_and_rk_eq {α : Type*} {M : Matroid α} [M.Finite] {k : ℕ}
    {T : Set α} : IsKFlat M k T ↔ M.IsFlat T ∧ M.rk T = k := by
  refine ⟨fun ⟨hTE, hrk, hmax⟩ ↦ ⟨?_, hrk⟩, fun ⟨hFlat, hrk⟩ ↦ ⟨hFlat.subset_ground, hrk, ?_⟩⟩
  · rw [Matroid.isFlat_iff_closure_eq]
    exact hmax (M.closure_subset_ground T) ((M.rk_closure_eq T).trans hrk) (M.subset_closure T hTE)
  · intro S hSE hrkS hTS
    refine Subset.antisymm (fun e heS ↦ ?_) hTS
    have hrk_ins : M.rk (insert e T) = M.rk T := by
      have h1 : M.rk T ≤ M.rk (insert e T) := M.rk_mono (subset_insert e T)
      have h2 : M.rk (insert e T) ≤ M.rk S := M.rk_mono (insert_subset heS hTS)
      omega
    have hecl := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set T) (hSE heS)).mpr hrk_ins
    rwa [hFlat.closure] at hecl

/-- In a finite matroid `M`, a set `T` is a flat of `M` if and only if it is a `k`-flat for some
`k : ℕ`. -/
theorem isFlat_iff_exists_isKFlat {α : Type*} {M : Matroid α} [M.Finite] {T : Set α} :
    M.IsFlat T ↔ ∃ k : ℕ, IsKFlat M k T := by
  simp [isKFlat_iff_isFlat_and_rk_eq]

/-- A set `C` is a circuit of `M` if and only if `C` is inclusion-minimal among non-independent
subsets of the ground set `M.E`. -/
theorem isCircuit_iff_minimal_not_indep {α : Type*} {M : Matroid α} {C : Set α} :
    M.IsCircuit C ↔ Minimal (fun D : Set α ↦ D ⊆ M.E ∧ ¬ M.Indep D) C := by
  have hpred : (fun D : Set α ↦ D ⊆ M.E ∧ ¬ M.Indep D) = M.Dep :=
    funext fun D ↦ by rw [Matroid.dep_iff, and_comm]
  rw [hpred, Matroid.isCircuit_def]

/-- An element `e` is a loop of `M` if and only if `e ∈ M.E` and `{e}` is not independent in `M`. -/
theorem isLoop_iff_mem_ground_and_not_indep_singleton {α : Type*} {M : Matroid α} {e : α} :
    M.IsLoop e ↔ e ∈ M.E ∧ ¬ M.Indep {e} := by
  rw [← Matroid.singleton_dep, Matroid.dep_iff, singleton_subset_iff, and_comm]

/-- A matroid `M` is loopless if and only if every ground-set singleton `{e}` (`e ∈ M.E`) is
independent in `M`. -/
theorem loopless_iff_forall_mem_ground_indep_singleton {α : Type*} {M : Matroid α} :
    M.Loopless ↔ ∀ e ∈ M.E, M.Indep {e} := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  refine forall₂_congr fun e he ↦ ?_
  rw [isLoop_iff_mem_ground_and_not_indep_singleton, and_iff_right he, not_not]

/-- Every independent set `T` of a finite matroid `M` satisfies `M.rk T = T.ncard`. -/
theorem rk_eq_ncard_of_indep {α : Type*} {M : Matroid α} [M.Finite] {T : Set α}
    (hT : M.Indep T) : M.rk T = T.ncard := by
  have hmax := isGreatest_rk_indep_subset_ncard hT.subset_ground
  have hle : T.ncard ≤ M.rk T := hmax.2 ⟨T, hT, Subset.rfl, rfl⟩
  obtain ⟨Z, -, hZT, hZcard⟩ := hmax.1
  have hge : M.rk T ≤ T.ncard := hZcard ▸ ncard_le_ncard hZT (M.set_finite T hT.subset_ground)
  exact le_antisymm hge hle

/-- Every dependent subset `Q ⊆ M.E` of a finite matroid `M` contains a circuit `C` of `M`. -/
theorem exists_isCircuit_subset_of_not_indep {α : Type*} {M : Matroid α} [M.Finite] {Q : Set α}
    (hQE : Q ⊆ M.E) (hQ : ¬ M.Indep Q) : ∃ C, M.IsCircuit C ∧ C ⊆ Q := by
  let S : Set (Set α) := {D | (D ⊆ M.E ∧ ¬ M.Indep D) ∧ D ⊆ Q}
  have hfin : S.Finite := (M.set_finite Q hQE).powerset.subset fun _ hD ↦ hD.2
  obtain ⟨C, hCS, hCmin⟩ := Finite.exists_minimalFor id S hfin ⟨Q, ⟨hQE, hQ⟩, Subset.rfl⟩
  refine ⟨C, isCircuit_iff_minimal_not_indep.mpr ⟨hCS.1, fun D hD hDC ↦ ?_⟩, hCS.2⟩
  exact hCmin ⟨hD, hDC.trans hCS.2⟩ hDC

/-- Every independent subset `S ⊆ T` of `T ⊆ M.E` in a finite matroid `M` extends to an
independent subset `S'` with `S ⊆ S' ⊆ T` and `S'.ncard = M.rk T`. -/
theorem exists_indep_subset_rk_eq {α : Type*} {M : Matroid α} [M.Finite] {T S : Set α}
    (hTE : T ⊆ M.E) (hS : M.Indep S) (hST : S ⊆ T) :
    ∃ S', M.Indep S' ∧ S ⊆ S' ∧ S' ⊆ T ∧ S'.ncard = M.rk T := by
  obtain ⟨S', hBasis, hSS', -⟩ :=
    hS.subset_finite_isBasis_of_subset_of_isRkFinite hST (M.isRkFinite_set T) hTE
  exact ⟨S', hBasis.indep, hSS', hBasis.subset, hBasis.rk_eq_ncard.symm⟩

/-! ### 4. Circuit Criterion for Flats, Finite Intersections, and Matroid Closure -/

/-- Circuit criterion for flats in a finite matroid `M`: a subset `T ⊆ M.E` is a flat of `M` if
and only if for every circuit `C` of `M` and every `e ∈ C` with `C \ {e} ⊆ T`, we have
`C ⊆ T`. -/
theorem isFlat_iff_forall_isCircuit_sdiff_singleton {α : Type*} {M : Matroid α} [M.Finite]
    {T : Set α} (hTE : T ⊆ M.E) :
    M.IsFlat T ↔ ∀ ⦃C : Set α⦄ ⦃e : α⦄, M.IsCircuit C → e ∈ C → C \ {e} ⊆ T → C ⊆ T := by
  rw [isFlat_iff_exists_isKFlat]
  constructor
  · rintro ⟨k, -, hrkT, hmaxT⟩ C e hC heC hCT
    by_contra hnot
    have heT : e ∉ T := fun heT ↦ hnot fun x hxC ↦ by
      rcases eq_or_ne x e with rfl | hxe
      · exact heT
      · exact hCT ⟨hxC, hxe⟩
    have heE : e ∈ M.E := hC.subset_ground heC
    have hTeE : insert e T ⊆ M.E := insert_subset heE hTE
    have hrk_ne : M.rk (insert e T) ≠ k := fun hrk_eq ↦
      heT ((hmaxT hTeE hrk_eq (subset_insert e T)) ▸ mem_insert e T)
    have hrk_gt : k < M.rk (insert e T) :=
      lt_of_le_of_ne (hrkT ▸ rk_mono_subset (subset_insert e T)) hrk_ne.symm
    obtain ⟨S, hS, hCS, hST, _⟩ :=
      exists_indep_subset_rk_eq hTE (hC.sdiff_singleton_indep heC) hCT
    obtain ⟨S', hS', hSS', hS'ins, hS'card⟩ :=
      exists_indep_subset_rk_eq hTeE hS (hST.trans (subset_insert e T))
    have hS'notT : ¬ S' ⊆ T := fun hsub ↦ by
      have hle : S'.ncard ≤ M.rk T :=
        (isGreatest_rk_indep_subset_ncard hTE).2 ⟨S', hS', hsub, rfl⟩
      omega
    obtain ⟨x, hxS', hxT⟩ := not_subset.mp hS'notT
    have hxe : x = e := (hS'ins hxS').resolve_right hxT
    have heS' : e ∈ S' := hxe ▸ hxS'
    have hCS' : C ⊆ S' := fun y hyC ↦ by
      rcases eq_or_ne y e with rfl | hye
      · exact heS'
      · exact hSS' (hCS ⟨hyC, hye⟩)
    exact hC.not_indep (hS'.subset hCS')
  · intro hcrit
    refine ⟨M.rk T, hTE, rfl, fun W hWE hrkW hTW ↦ ?_⟩
    by_contra hne
    obtain ⟨e, heW, heT⟩ :=
      exists_of_ssubset (ssubset_of_subset_of_ne hTW fun hEq ↦ hne hEq.symm)
    obtain ⟨K, hK, -, hKT, hKcard⟩ :=
      exists_indep_subset_rk_eq hTE M.empty_indep (empty_subset T)
    have heK : e ∉ K := fun h ↦ heT (hKT h)
    have hnIndep : ¬ M.Indep (insert e K) := fun hInd ↦ by
      have hcard : (insert e K).ncard = K.ncard + 1 :=
        ncard_insert_of_notMem heK (M.set_finite K hK.subset_ground)
      have hle : M.rk (insert e K) ≤ M.rk W :=
        rk_mono_subset (insert_subset heW (hKT.trans hTW))
      have heq := rk_eq_ncard_of_indep hInd
      omega
    obtain ⟨C, hC, hCK⟩ := exists_isCircuit_subset_of_not_indep
      (insert_subset (hWE heW) hK.subset_ground) hnIndep
    have hCsdiff : C \ {e} ⊆ K := fun x ⟨hxC, hxe⟩ ↦ (hCK hxC).resolve_left hxe
    have heC : e ∈ C := by_contra fun henot ↦
      hC.not_indep (hK.subset fun x hxC ↦ hCsdiff ⟨hxC, fun h ↦ henot (h ▸ hxC)⟩)
    exact heT (hcrit hC heC (hCsdiff.trans hKT) heC)

/-- Finite intersection of `k` flats of a finite matroid `M` inside `M.E` is a flat of `M`
(interpreting the empty intersection at `k = 0` as `M.E`). -/
theorem isFlat_ground_inter_iInter_fin {α : Type*} {M : Matroid α} [M.Finite] {k : ℕ}
    {F : Fin k → Set α} (hF : ∀ i, M.IsFlat (F i)) :
    M.IsFlat (M.E ∩ ⋂ i : Fin k, F i) := by
  rw [isFlat_iff_forall_isCircuit_sdiff_singleton inter_subset_left]
  intro C e hC heC hsub
  refine subset_inter hC.subset_ground (subset_iInter fun i ↦ ?_)
  have hi := (isFlat_iff_forall_isCircuit_sdiff_singleton (hF i).subset_ground).mp (hF i)
  exact hi hC heC (hsub.trans (inter_subset_right.trans (iInter_subset F i)))

/-- At `k = 0`, the ground-guarded intersection `M.E ∩ ⋂ i : Fin 0, F i` equals `M.E`. -/
theorem ground_inter_iInter_fin_zero {α : Type*} (M : Matroid α) (F : Fin 0 → Set α) :
    M.E ∩ (⋂ i : Fin 0, F i) = M.E := by
  simp

/-- Nonempty finite intersection of flats of a finite matroid `M` is a flat of `M`. -/
theorem isFlat_iInter_of_nonempty {α ι : Type*} [Nonempty ι] [Finite ι] {M : Matroid α}
    [M.Finite] {F : ι → Set α} (hF : ∀ i, M.IsFlat (F i)) :
    M.IsFlat (⋂ i : ι, F i) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have i₀ : ι := Classical.arbitrary ι
  have hEq : (⋂ i : ι, F i) = M.E ∩ ⋂ j : Fin k, F (e.symm j) := by
    ext x
    simp only [mem_iInter, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨(hF i₀).subset_ground (hx i₀), fun j ↦ hx (e.symm j)⟩,
      fun ⟨_, hx⟩ i ↦ by simpa using hx (e i)⟩
  rw [hEq]
  exact isFlat_ground_inter_iInter_fin fun j ↦ hF (e.symm j)

/-- For any subset `T ⊆ M.E` of a finite matroid `M`, `M.closure T` equals the ground-guarded
intersection of all flats of `M` containing `T`. -/
theorem closure_eq_biInter_isFlat {α : Type*} {M : Matroid α} [M.Finite] {T : Set α}
    (hTE : T ⊆ M.E) :
    M.closure T = M.E ∩ ⋂ (F : Set α) (_ : M.IsFlat F ∧ T ⊆ F), F := by
  have hfin : {F : Set α | M.IsFlat F ∧ T ⊆ F}.Finite :=
    M.ground_finite.powerset.subset fun _ hF ↦ hF.1.subset_ground
  rw [M.closure_def' T hTE]
  ext x
  simp only [mem_sInter, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨hx M.E ⟨M.ground_isFlat, hTE⟩, fun F hF ↦ hx F hF⟩,
    fun ⟨_, hx⟩ F hF ↦ hx F (hfin.mem_toFinset.mp (hfin.mem_toFinset.mpr hF))⟩

/-- For any subset `T ⊆ M.E` of a finite matroid `M`, `M.closure T` equals the intersection over
all bundled flats `F : M.Flat` containing `T`. -/
theorem closure_eq_biInter_flat {α : Type*} {M : Matroid α} [M.Finite] {T : Set α}
    (hTE : T ⊆ M.E) :
    M.closure T = ⋂ (F : M.Flat) (_ : T ⊆ (F : Set α)), (F : Set α) := by
  rw [closure_eq_biInter_isFlat hTE]
  ext x
  simp only [mem_inter_iff, mem_iInter]
  refine ⟨fun ⟨_, hx⟩ F hTF ↦ hx (F : Set α) ⟨F.coe_isFlat, hTF⟩, fun hx ↦ ?_⟩
  have htop : x ∈ ((⊤ : M.Flat) : Set α) := hx ⊤ (by rwa [Matroid.Flat.coe_top])
  rw [Matroid.Flat.coe_top] at htop
  exact ⟨htop, fun F ⟨hF, hTF⟩ ↦ hx ⟨F, hF⟩ hTF⟩

/-- Closure property (a): for `T ⊆ M.E` in a finite matroid `M`, `M.closure T` is a flat of `M`
containing `T`. -/
theorem closure_isFlat_and_subset {α : Type*} {M : Matroid α} [M.Finite] {T : Set α}
    (hTE : T ⊆ M.E) : M.IsFlat (M.closure T) ∧ T ⊆ M.closure T := by
  let S : Set M.Flat := {F : M.Flat | T ⊆ (F : Set α)}
  have htop : (⊤ : M.Flat) ∈ S := by
    change T ⊆ ((⊤ : M.Flat) : Set α)
    rwa [Matroid.Flat.coe_top]
  have hne : Nonempty S := ⟨⟨⊤, htop⟩⟩
  have hEq : M.closure T = ⋂ F : S, (F.1 : Set α) := by
    rw [closure_eq_biInter_flat hTE]
    ext x
    simp [S]
  refine ⟨hEq ▸ isFlat_iInter_of_nonempty (fun F : S ↦ F.1.coe_isFlat), ?_⟩
  rw [closure_eq_biInter_flat hTE]
  exact subset_iInter₂ fun _ hTF ↦ hTF

/-- Closure property (b): every flat `G` of a finite matroid `M` satisfies `M.closure G = G`. -/
theorem closure_eq_self_of_isFlat {α : Type*} {M : Matroid α} [M.Finite] {G : Set α}
    (hG : M.IsFlat G) : M.closure G = G := by
  refine Subset.antisymm ?_ (closure_isFlat_and_subset hG.subset_ground).2
  rw [closure_eq_biInter_isFlat hG.subset_ground]
  exact inter_subset_right.trans (iInter₂_subset G ⟨hG, Subset.rfl⟩)

/-- Closure property (c): if `T ⊆ M.E` is contained in a flat `G` of a finite matroid `M`, then
`M.closure T ⊆ G`. -/
theorem closure_subset_of_subset_isFlat {α : Type*} {M : Matroid α} [M.Finite] {T G : Set α}
    (hTE : T ⊆ M.E) (hG : M.IsFlat G) (hTG : T ⊆ G) : M.closure T ⊆ G := by
  rw [closure_eq_biInter_isFlat hTE]
  exact inter_subset_right.trans (iInter₂_subset G ⟨hG, hTG⟩)

/-- Closure property (d): monotonicity of `M.closure` on subsets `S ⊆ T` of `M.E` in a finite
matroid `M`. -/
theorem closure_mono_of_subset {α : Type*} {M : Matroid α} [M.Finite] {S T : Set α}
    (hSE : S ⊆ M.E) (hTE : T ⊆ M.E) (hST : S ⊆ T) : M.closure S ⊆ M.closure T := by
  obtain ⟨hFlatT, hTsub⟩ := closure_isFlat_and_subset hTE
  exact closure_subset_of_subset_isFlat hSE hFlatT (hST.trans hTsub)

/-- Closure property (e): if a finite matroid `M` is loopless, then `M.closure ∅ = ∅`. -/
theorem closure_empty_eq_empty_of_loopless {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    M.closure ∅ = ∅ := by
  have h0 : IsKFlat M 0 ∅ := by
    refine ⟨empty_subset M.E, M.rk_empty, fun W hWE hrkW _ ↦ ?_⟩
    by_contra hne
    obtain ⟨w, hwW⟩ := nonempty_iff_ne_empty.mpr hne
    have hwInd : M.Indep {w} :=
      loopless_iff_forall_mem_ground_indep_singleton.mp ‹M.Loopless› w (hWE hwW)
    have h1 : 1 ≤ M.rk W :=
      (isGreatest_rk_indep_subset_ncard hWE).2 ⟨{w}, hwInd, singleton_subset_iff.mpr hwW,
        ncard_singleton w⟩
    omega
  exact closure_eq_self_of_isFlat (isFlat_iff_exists_isKFlat.mpr ⟨0, h0⟩)

/-- Closure property (f): every subset `T ⊆ M.E` of a finite matroid `M` satisfies
`M.rk T = M.rk (M.closure T)`. -/
theorem rk_eq_rk_closure {α : Type*} {M : Matroid α} [M.Finite] {T : Set α} (hTE : T ⊆ M.E) :
    M.rk T = M.rk (M.closure T) := by
  have hle : M.rk T ≤ M.rk (M.closure T) := rk_mono_subset (closure_isFlat_and_subset hTE).2
  let S : Set (Set α) := {Q | Q ⊆ M.E ∧ T ⊆ Q ∧ M.rk Q = M.rk T}
  have hfin : S.Finite := M.ground_finite.powerset.subset fun _ hQ ↦ hQ.1
  obtain ⟨R, hRS, hRmax⟩ := Finite.exists_maximalFor id S hfin ⟨T, hTE, Subset.rfl, rfl⟩
  have hRKFlat : IsKFlat M (M.rk T) R :=
    ⟨hRS.1, hRS.2.2, fun W hWE hrkW hRW ↦
      le_antisymm (hRmax ⟨hWE, hRS.2.1.trans hRW, hrkW⟩ hRW) hRW⟩
  have hRFlat : M.IsFlat R := isFlat_iff_exists_isKFlat.mpr ⟨M.rk T, hRKFlat⟩
  have hclR : M.closure T ⊆ R := closure_subset_of_subset_isFlat hTE hRFlat hRS.2.1
  have hge : M.rk (M.closure T) ≤ M.rk T := hRS.2.2 ▸ rk_mono_subset hclR
  exact le_antisymm hle hge

/-- Closure property (g): for `T ⊆ M.E` and a flat `G` of a finite matroid `M`,
`M.closure T ⊆ G` holds if and only if `T ⊆ G`. -/
theorem closure_subset_iff_subset_of_isFlat {α : Type*} {M : Matroid α} [M.Finite] {T G : Set α}
    (hTE : T ⊆ M.E) (hG : M.IsFlat G) : M.closure T ⊆ G ↔ T ⊆ G :=
  ⟨(closure_isFlat_and_subset hTE).2.trans, closure_subset_of_subset_isFlat hTE hG⟩

/-! ### 5. Poset Lattices and the Lattice of Flats -/

/-- An element `p` of a poset `P` is a global minimum (`IsLeast Set.univ p`) if and only if
`p ≤ q` for every `q : P`. -/
theorem isLeast_univ_iff {P : Type*} [PartialOrder P] {p : P} :
    IsLeast (Set.univ : Set P) p ↔ ∀ q : P, p ≤ q := by
  simp [IsLeast, lowerBounds]

/-- Uniqueness of a global minimum in a partially ordered set `P`. -/
theorem isLeast_univ_unique {P : Type*} [PartialOrder P] {p₁ p₂ : P}
    (h₁ : IsLeast (Set.univ : Set P) p₁) (h₂ : IsLeast (Set.univ : Set P) p₂) : p₁ = p₂ :=
  h₁.unique h₂

/-- An element `p` of a poset `P` is a global maximum (`IsGreatest Set.univ p`) if and only if
`q ≤ p` for every `q : P`. -/
theorem isGreatest_univ_iff {P : Type*} [PartialOrder P] {p : P} :
    IsGreatest (Set.univ : Set P) p ↔ ∀ q : P, q ≤ p := by
  simp [IsGreatest, upperBounds]

/-- Uniqueness of a global maximum in a partially ordered set `P`. -/
theorem isGreatest_univ_unique {P : Type*} [PartialOrder P] {p₁ p₂ : P}
    (h₁ : IsGreatest (Set.univ : Set P) p₁) (h₂ : IsGreatest (Set.univ : Set P) p₂) : p₁ = p₂ :=
  h₁.unique h₂

/-- Characterization of a binary join (least upper bound `IsLUB {x, y} z`) in a poset `P`. -/
theorem isLUB_pair_iff {P : Type*} [PartialOrder P] {x y z : P} :
    IsLUB {x, y} z ↔ (x ≤ z ∧ y ≤ z) ∧ ∀ z' : P, x ≤ z' → y ≤ z' → z ≤ z' := by
  simp [IsLUB, IsLeast, upperBounds, lowerBounds]

/-- Equivalence between `IsLUB {x, y} z` and `z` being a global minimum of the upper-bound set
`{w : P | x ≤ w ∧ y ≤ w}`. -/
theorem isLUB_pair_iff_isLeast {P : Type*} [PartialOrder P] {x y z : P} :
    IsLUB {x, y} z ↔ IsLeast {w : P | x ≤ w ∧ y ≤ w} z := by
  simp [IsLUB, IsLeast, upperBounds]

/-- Characterization of a binary meet (greatest lower bound `IsGLB {x, y} z`) in a poset `P`. -/
theorem isGLB_pair_iff {P : Type*} [PartialOrder P] {x y z : P} :
    IsGLB {x, y} z ↔ (z ≤ x ∧ z ≤ y) ∧ ∀ z' : P, z' ≤ x → z' ≤ y → z' ≤ z := by
  simp [IsGLB, IsGreatest, lowerBounds, upperBounds]

/-- Equivalence between `IsGLB {x, y} z` and `z` being a global maximum of the lower-bound set
`{w : P | w ≤ x ∧ w ≤ y}`. -/
theorem isGLB_pair_iff_isGreatest {P : Type*} [PartialOrder P] {x y z : P} :
    IsGLB {x, y} z ↔ IsGreatest {w : P | w ≤ x ∧ w ≤ y} z := by
  simp [IsGLB, IsGreatest, lowerBounds]

/-- The underlying set of the global minimum `⊥ : M.Flat` equals `M.closure ∅`. -/
theorem flat_bot_coe {α : Type*} (M : Matroid α) :
    ((⊥ : M.Flat) : Set α) = M.closure ∅ := by
  rw [← Matroid.Flat.ofClosure_empty M, Matroid.Flat.coe_ofClosure]

/-- `⊥ : M.Flat` is the global minimum of `M.Flat`. -/
theorem flat_isLeast_bot {α : Type*} (M : Matroid α) :
    IsLeast (Set.univ : Set M.Flat) (⊥ : M.Flat) :=
  isLeast_univ

/-- `Matroid.Flat.ofClosure M ∅` (`M.closure ∅`) is the global minimum of `M.Flat`. -/
theorem flat_isLeast_ofClosure_empty {α : Type*} (M : Matroid α) :
    IsLeast (Set.univ : Set M.Flat) (Matroid.Flat.ofClosure M ∅) := by
  rw [Matroid.Flat.ofClosure_empty M]
  exact isLeast_univ

/-- `⊤ : M.Flat` (with underlying set `M.E`) is the global maximum of `M.Flat`. -/
theorem flat_isGreatest_top {α : Type*} (M : Matroid α) :
    IsGreatest (Set.univ : Set M.Flat) (⊤ : M.Flat) :=
  isGreatest_univ

/-- For any two bundled flats `F, G : M.Flat`, `F ⊓ G` (with carrier `(F : Set α) ∩ G`) is their
meet (`IsGLB {F, G} (F ⊓ G)`). -/
theorem flat_isGLB_inf {α : Type*} {M : Matroid α} (F G : M.Flat) :
    IsGLB {F, G} (F ⊓ G) ∧ ((F ⊓ G : M.Flat) : Set α) = (F : Set α) ∩ G :=
  ⟨isGLB_pair, Matroid.Flat.coe_inf F G⟩

/-- For any two bundled flats `F, G : M.Flat`, `F ⊔ G` (with carrier `M.closure (F ∪ G)`) is their
join (`IsLUB {F, G} (F ⊔ G)`). -/
theorem flat_isLUB_sup {α : Type*} {M : Matroid α} (F G : M.Flat) :
    IsLUB {F, G} (F ⊔ G) ∧ ((F ⊔ G : M.Flat) : Set α) = M.closure ((F : Set α) ∪ G) :=
  ⟨isLUB_pair, Matroid.Flat.coe_sup F G⟩

/-- The poset of flats `M.Flat` of any matroid `M` is a bounded lattice: it has a global minimum,
a global maximum, binary meets, and binary joins. -/
theorem flat_has_bounded_lattice_structure {α : Type*} (M : Matroid α) :
    (∃ b : M.Flat, IsLeast (Set.univ : Set M.Flat) b) ∧
      (∃ t : M.Flat, IsGreatest (Set.univ : Set M.Flat) t) ∧
      (∀ F G : M.Flat, ∃ m : M.Flat, IsGLB {F, G} m) ∧
      (∀ F G : M.Flat, ∃ j : M.Flat, IsLUB {F, G} j) :=
  ⟨⟨⊥, isLeast_univ⟩, ⟨⊤, isGreatest_univ⟩, fun F G ↦ ⟨F ⊓ G, isGLB_pair⟩,
    fun F G ↦ ⟨F ⊔ G, isLUB_pair⟩⟩

/-- Concrete witness that `M.Flat` need not be a sublattice of `𝒫(M.E)`: in the uniform matroid
`Matroid.unif 2 3` on `Fin 3`, `{0}` and `{1}` are flats whose join in `M.Flat` has carrier
`Set.univ` rather than `{0} ∪ {1}`. -/
theorem exists_flat_join_ne_union :
    ∃ (M : Matroid (Fin 3)) (_ : M.Finite) (F G : M.Flat),
      ((F ⊔ G : M.Flat) : Set (Fin 3)) ≠ (F : Set (Fin 3)) ∪ G := by
  let M : Matroid (Fin 3) := Matroid.unif 2 3
  have hSimple : M.Simple := ⟨fun _ _ h ↦ Matroid.unif_indep_iff.mpr h⟩
  have hSing := (Matroid.simple_iff_isFlat_empty_and_singleton.mp hSimple).2
  have hF : M.IsFlat ({0} : Set (Fin 3)) := hSing 0 (by simp [M, Matroid.unif_ground])
  have hG : M.IsFlat ({1} : Set (Fin 3)) := hSing 1 (by simp [M, Matroid.unif_ground])
  have hB : M.IsBase ({0, 1} : Set (Fin 3)) :=
    (Matroid.unif_isBase_iff (by omega)).mpr (encard_pair (by decide))
  refine ⟨M, inferInstance, ⟨{0}, hF⟩, ⟨{1}, hG⟩, fun hEq ↦ ?_⟩
  have h2mem : (2 : Fin 3) ∈ ((⟨{0}, hF⟩ ⊔ ⟨{1}, hG⟩ : M.Flat) : Set (Fin 3)) := by
    rw [Matroid.Flat.coe_sup, Matroid.Flat.coe_mk, Matroid.Flat.coe_mk, singleton_union,
      hB.closure_eq]
    simp [M, Matroid.unif_ground]
  rw [hEq, Matroid.Flat.coe_mk, Matroid.Flat.coe_mk] at h2mem
  simp at h2mem

/-! ### 6. Poset Möbius Function and `ℤ`-Module Möbius Inversion -/

/-- The integer-valued Möbius function $\mu(x, y)$ on a locally finite poset `P`. -/
noncomputable def posetMobius {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] (x y : P) : ℤ :=
  let _ : DecidableEq P := Classical.decEq P
  IncidenceAlgebra.mu ℤ x y

/-- Unfolding equation for `posetMobius`. -/
theorem posetMobius_def {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] (x y : P) :
    posetMobius x y =
      (let _ : DecidableEq P := Classical.decEq P; IncidenceAlgebra.mu ℤ x y) := by rfl

private lemma posetMobius_eq_mu {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (x y : P) : posetMobius x y = IncidenceAlgebra.mu ℤ x y := by
  have hd : Classical.decEq P = ‹DecidableEq P› := Subsingleton.elim _ _
  change @IncidenceAlgebra.mu ℤ P _ _ _ _ (Classical.decEq P) x y = _
  rw [hd]

/-- On the bundled flat lattice `M.Flat` of a finite matroid `M`, `posetMobius` coincides with
`Matroid.flatMobius`. -/
theorem posetMobius_flat_eq_flatMobius {α : Type*} (M : Matroid α) [M.Finite] (G F : M.Flat) :
    posetMobius G F = M.flatMobius G F := by
  rw [posetMobius_def, Matroid.flatMobius_def]

/-- Diagonal recurrence of the poset Möbius function: $\mu(x, x) = 1$. -/
@[simp, grind =]
theorem posetMobius_self {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] (x : P) :
    posetMobius x x = 1 := by
  classical
  rw [posetMobius_eq_mu, IncidenceAlgebra.mu_self]

/-- Strict-inequality recurrence of the poset Möbius function: for `x < y`,
$\mu(x, y) = -\sum_{x \le z < y} \mu(x, z)$. -/
theorem posetMobius_of_lt {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] {x y : P}
    (hxy : x < y) : posetMobius x y = -∑ z ∈ Finset.Ico x y, posetMobius x z := by
  classical
  simp_rw [posetMobius_eq_mu]
  exact IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy.ne

/-- Outside closed intervals (`¬ x ≤ y`), `posetMobius x y` vanishes. -/
theorem posetMobius_of_not_le {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] {x y : P}
    (hxy : ¬ x ≤ y) : posetMobius x y = 0 := by
  classical
  rw [posetMobius_eq_mu]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le hxy _

/-- Uniqueness of the poset Möbius function on closed intervals: any function `μ' : P → P → ℤ`
satisfying `μ' x x = 1` and `μ' x y = -∑ z ∈ Finset.Ico x y, μ' x z` for `x < y` agrees with
`posetMobius` whenever `x ≤ y`. -/
theorem eq_posetMobius_of_diag_and_lt_sum {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    (μ' : P → P → ℤ) (h_diag : ∀ x : P, μ' x x = 1)
    (h_lt : ∀ ⦃x y : P⦄, x < y → μ' x y = -∑ z ∈ Finset.Ico x y, μ' x z)
    {x y : P} (hxy : x ≤ y) : μ' x y = posetMobius x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rw [h_diag, posetMobius_self]
    · rw [h_lt hlt, posetMobius_of_lt hlt]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun z hz ↦ ?_)
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      have hcard : (Finset.Icc x z).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right hxy le_rfl hzy)
      exact ih (Finset.Icc x z).card hcard hxz rfl

/-- Right `Finset.Icc` orthogonality for `posetMobius`:
$\sum_{x \le z \le y} \mu(x, z) = [x = y]$. -/
theorem sum_Icc_posetMobius_right {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] (x y : P) :
    (∑ z ∈ Finset.Icc x y, posetMobius x z) = if x = y then 1 else 0 := by
  simp_rw [posetMobius_eq_mu]
  exact IncidenceAlgebra.sum_Icc_mu_right x y

/-- Right `Set.Icc` (`∑ᶠ`) orthogonality for `posetMobius`, requiring no `Fintype` or
`DecidableEq` hypotheses on `P`. -/
theorem finsum_Icc_posetMobius_right {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    (x y : P) :
    (∑ᶠ z ∈ Set.Icc x y, posetMobius x z) =
      (let _ : Decidable (x = y) := Classical.propDecidable (x = y)
       if x = y then 1 else 0) := by
  classical
  have hfin : (Set.Icc x y).Finite := Set.finite_Icc x y
  have htf : hfin.toFinset = Finset.Icc x y := by ext z; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, htf, sum_Icc_posetMobius_right]

/-- Off-diagonal right `Set.Icc` (`∑ᶠ`) orthogonality for `posetMobius`: when `x ≠ y`,
$\sum_{x \le z \le y} \mu(x, z) = 0$. -/
theorem finsum_Icc_posetMobius_right_of_ne {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    {x y : P} (hxy : x ≠ y) : (∑ᶠ z ∈ Set.Icc x y, posetMobius x z) = 0 := by
  rw [finsum_Icc_posetMobius_right]
  split_ifs with h
  · exact (hxy h).elim
  · rfl

/-- Left `Finset.Icc` orthogonality for `posetMobius`:
$\sum_{x \le z \le y} \mu(z, y) = [x = y]$. -/
theorem sum_Icc_posetMobius_left {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] (x y : P) :
    (∑ z ∈ Finset.Icc x y, posetMobius z y) = if x = y then 1 else 0 := by
  simp_rw [posetMobius_eq_mu]
  exact IncidenceAlgebra.sum_Icc_mu_left x y

/-- Left `Set.Icc` (`∑ᶠ`) orthogonality for `posetMobius`, requiring no `Fintype` or
`DecidableEq` hypotheses on `P`. -/
theorem finsum_Icc_posetMobius_left {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    (x y : P) :
    (∑ᶠ z ∈ Set.Icc x y, posetMobius z y) =
      (let _ : Decidable (x = y) := Classical.propDecidable (x = y)
       if x = y then 1 else 0) := by
  classical
  have hfin : (Set.Icc x y).Finite := Set.finite_Icc x y
  have htf : hfin.toFinset = Finset.Icc x y := by ext z; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, htf, sum_Icc_posetMobius_left]

/-- Off-diagonal left `Set.Icc` (`∑ᶠ`) orthogonality for `posetMobius`: when `x ≠ y`,
$\sum_{x \le z \le y} \mu(z, y) = 0$. -/
theorem finsum_Icc_posetMobius_left_of_ne {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    {x y : P} (hxy : x ≠ y) : (∑ᶠ z ∈ Set.Icc x y, posetMobius z y) = 0 := by
  rw [finsum_Icc_posetMobius_left]
  split_ifs with h
  · exact (hxy h).elim
  · rfl

/-- `Finset` form of Möbius inversion over an arbitrary `ℤ`-module `k` (`[AddCommGroup k]`):
for every finite poset `P`, family `β : P → k`, and `z : P`,
$\beta_z = \sum_{y \le z} \mu(y, z) \cdot \sum_{x \le y} \beta_x$. -/
theorem moebius_inversion_zmodule_finset {P k : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [Fintype P] [DecidableRel ((· ≤ ·) : P → P → Prop)] [AddCommGroup k] (β : P → k) (z : P) :
    β z = ∑ y ∈ Finset.univ.filter (· ≤ z),
      posetMobius y z • ∑ x ∈ Finset.univ.filter (· ≤ y), β x := by
  classical
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_sigma' (Finset.univ.filter (· ≤ z)) (fun y ↦ Finset.univ.filter (· ≤ y))]
  have hswap :
      (∑ p ∈ (Finset.univ.filter (· ≤ z)).sigma (fun y ↦ Finset.univ.filter (· ≤ y)),
        posetMobius p.1 z • β p.2) =
      ∑ q ∈ (Finset.univ : Finset P).sigma (fun x ↦ Finset.Icc x z),
        posetMobius q.2 z • β q.1 := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hq ⊢
      exact ⟨hq.2, hq.1⟩
  rw [hswap,
    ← Finset.sum_sigma' Finset.univ (fun x ↦ Finset.Icc x z) (fun x y ↦ posetMobius y z • β x)]
  simp [← Finset.sum_smul, sum_Icc_posetMobius_left, ite_smul]

/-- `∑ᶠ` form of Möbius inversion over an arbitrary `ℤ`-module `k` (`[AddCommGroup k]`):
for every finite poset `P`, family `β : P → k`, and `z : P`,
$\beta_z = \sum_{y \le z} \mu(y, z) \cdot \sum_{x \le y} \beta_x$. -/
theorem moebius_inversion_zmodule {P k : Type*} [PartialOrder P] [LocallyFiniteOrder P] [Finite P]
    [AddCommGroup k] (β : P → k) (z : P) :
    β z = ∑ᶠ y ∈ {y : P | y ≤ z}, posetMobius y z • ∑ᶠ x ∈ {x : P | x ≤ y}, β x := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rw [moebius_inversion_zmodule_finset β z]
  have hyFin : {y : P | y ≤ z}.Finite := Set.toFinite _
  have hyEq : hyFin.toFinset = Finset.univ.filter (· ≤ z) := by ext y; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hyFin, hyEq]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg (posetMobius y z • ·) ?_
  have hxFin : {x : P | x ≤ y}.Finite := Set.toFinite _
  have hxEq : hxFin.toFinset = Finset.univ.filter (· ≤ y) := by ext x; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hxFin, hxEq]

/-! ### 7. Characteristic Polynomial on the Lattice of Flats -/

/-- Flat-lattice characteristic polynomial $\chi_M(x) = \sum_{F \in \mathrm{Flats}(M)}
\mu(\overline{\varnothing}, F) x^{r_M(E) - r_M(F)} \in \mathbb{Z}[x]$ of a finite matroid `M`. -/
noncomputable def flatCharPoly {α : Type*} (M : Matroid α) [M.Finite] : Polynomial ℤ :=
  ∑ᶠ F : M.Flat,
    C (posetMobius (Matroid.Flat.ofClosure M ∅) F) * X ^ (M.rk M.E - M.rk (F : Set α))

/-- Unfolding equation for `flatCharPoly`. -/
theorem flatCharPoly_def {α : Type*} (M : Matroid α) [M.Finite] :
    flatCharPoly M = ∑ᶠ F : M.Flat,
      C (posetMobius (Matroid.Flat.ofClosure M ∅) F) * X ^ (M.rk M.E - M.rk (F : Set α)) := by
  rfl

/-- Rewriting `flatCharPoly M` in terms of `⊥ : M.Flat`, `Matroid.flatMobius`, and `M.rank`. -/
theorem flatCharPoly_eq_finsum_bot {α : Type*} (M : Matroid α) [M.Finite] :
    flatCharPoly M = ∑ᶠ F : M.Flat, C (M.flatMobius ⊥ F) * X ^ (M.rank - M.rk (F : Set α)) := by
  rw [flatCharPoly_def, Matroid.Flat.ofClosure_empty M, M.rk_ground]
  exact finsum_congr fun F ↦ by rw [posetMobius_flat_eq_flatMobius]

/-- On any loopless finite matroid `M`, `flatCharPoly M` agrees with `Matroid.charPoly M`. -/
theorem flatCharPoly_eq_charPoly_of_loopless {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    flatCharPoly M = M.charPoly :=
  (flatCharPoly_eq_finsum_bot M).trans (Matroid.charPoly_eq_finsum_flat M).symm

/-- Loop-guarded characteristic polynomial $\widetilde{\chi}_M = [\overline{\varnothing} =
\varnothing] \chi_M \in \mathbb{Z}[x]$ of a finite matroid `M`. -/
noncomputable def tildeFlatCharPoly {α : Type*} (M : Matroid α) [M.Finite] : Polynomial ℤ :=
  let _ : Decidable (M.closure ∅ = ∅) := Classical.propDecidable _
  if M.closure ∅ = ∅ then flatCharPoly M else 0

/-- Unfolding equation for `tildeFlatCharPoly`. -/
theorem tildeFlatCharPoly_def {α : Type*} (M : Matroid α) [M.Finite] :
    tildeFlatCharPoly M =
      (let _ : Decidable (M.closure ∅ = ∅) := Classical.propDecidable _
       if M.closure ∅ = ∅ then flatCharPoly M else 0) := by rfl

/-- When `M.closure ∅ = ∅`, `tildeFlatCharPoly M` equals `flatCharPoly M`. -/
@[simp, grind =]
theorem tildeFlatCharPoly_of_closure_empty_eq_empty {α : Type*} (M : Matroid α) [M.Finite]
    (h : M.closure ∅ = ∅) : tildeFlatCharPoly M = flatCharPoly M := by
  rw [tildeFlatCharPoly_def]
  split_ifs
  rfl

/-- When `M.closure ∅ ≠ ∅`, `tildeFlatCharPoly M` vanishes. -/
@[simp, grind =]
theorem tildeFlatCharPoly_of_closure_empty_ne_empty {α : Type*} (M : Matroid α) [M.Finite]
    (h : M.closure ∅ ≠ ∅) : tildeFlatCharPoly M = 0 := by
  rw [tildeFlatCharPoly_def]
  split_ifs with hcl
  · exact (h hcl).elim
  · rfl

/-- On a loopless finite matroid `M`, `tildeFlatCharPoly M = flatCharPoly M`. -/
theorem tildeFlatCharPoly_of_loopless {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    tildeFlatCharPoly M = flatCharPoly M :=
  tildeFlatCharPoly_of_closure_empty_eq_empty M (closure_empty_eq_empty_of_loopless M)

/-- For every finite matroid `M` (with or without loops), `tildeFlatCharPoly M` agrees with
`Matroid.charPoly M`. -/
theorem tildeFlatCharPoly_eq_charPoly {α : Type*} (M : Matroid α) [M.Finite] :
    tildeFlatCharPoly M = M.charPoly := by
  by_cases h : M.closure ∅ = ∅
  · have : M.Loopless := Matroid.loopless_iff_forall_not_isLoop.mpr fun e _ he ↦ by
      rw [Matroid.isLoop_iff, ← M.closure_empty, h] at he
      exact he
    rw [tildeFlatCharPoly_of_loopless, flatCharPoly_eq_charPoly_of_loopless]
  · rw [tildeFlatCharPoly_of_closure_empty_ne_empty M h]
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr h
    exact (Matroid.isLoop_iff.mpr he).charPoly_eq_zero.symm

end Papers.arxiv_1604_03063
