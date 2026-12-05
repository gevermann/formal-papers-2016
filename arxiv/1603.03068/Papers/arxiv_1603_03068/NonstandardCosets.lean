module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.Nonstandard

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coset Intersections, Fiber-Maximum Bounds, and Commensurate Supergroups

This module establishes cardinality and avoidance bounds for cosets of nonstandard finite
subgroups, the internal maximum-fiber principle for `UltraFinset.pairCount`, and the finite
coset-covering, avoidance-transfer, sum-closure, and transversality-invariance properties of
commensurate nonstandard finite subgroups used in Sections 2 and 3 of Terence Tao and Van Vu,
*Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.card_coset_inter_coset_le_card_inf`,
  `Papers.arxiv_1603_03068.card_coset_inter_subgroup_le_card_inf`: coset intersection bounds.
* `Papers.arxiv_1603_03068.exists_mem_pairCount_le_card_mul`,
  `Papers.arxiv_1603_03068.isLittleO_pairCount_of_forall_left_fiber`: internal maximum-fiber
  bounds for `UltraFinset.pairCount`.
* `Papers.arxiv_1603_03068.exists_coset_cover_of_commensurate_le`: finite pairwise-disjoint coset
  decomposition of a commensurate supergroup `H' ≥ H`.
* `Papers.arxiv_1603_03068.avoids_coset_of_commensurate_le`,
  `Papers.arxiv_1603_03068.coset_avoids_of_commensurate_le`,
  `Papers.arxiv_1603_03068.commensurate_sup_of_commensurate_le`,
  `Papers.arxiv_1603_03068.transverse_of_commensurate`,
  `Papers.arxiv_1603_03068.transverse_subgroups_of_commensurate_transverse_coset`: avoidance,
  sum-subgroup commensurability, and transversality transfer across commensurate subgroups.

## Source correspondence

Sections 2 and 3 of `taovu2016.tex`:
* Coset intersection and fiber bounds (`lines 418–430`, `522–525`):
  `card_coset_inter_coset_le_card_inf`, `card_coset_inter_subgroup_le_card_inf`,
  `avoids_coset_of_avoids_subgroups`, `transverse_coset_of_transverse_subgroups`,
  `exists_mem_pairCount_le_card_mul`, `isLittleO_pairCount_of_forall_left_fiber`.
* Commensurate subgroup and supergroup transfer (`lines 562`, `571–574`, `614`, `627–632`):
  `commensurate_le_subgroups_iff`, `commensurate_adjoinBoundedTorsion`,
  `exists_coset_cover_of_commensurate_le`, `avoids_coset_of_commensurate_le`,
  `coset_avoids_of_commensurate_le`, `commensurate_sup_of_commensurate_le`,
  `transverse_of_commensurate`, `transverse_subgroups_of_commensurate_transverse_coset`.

-/

public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

private lemma ultraReal_const_one {α : Ultrafilter ℕ} : ((1 : ℝ) : UltraReal α) = 1 := rfl

private lemma ultraReal_const_mul {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl

private lemma inter_comm_ultraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

/-! ### Coset Intersections and Internal Fiber-Maximum Bounds -/

section CosetAndFiberBounds

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma coset_eq_vadd (z : UltraAddGroup α G) (K : UltraAddSubgroup α G) :
    UltraAddSubgroup.coset z K = z +ᵥ K.toUltraFinset := by
  ext y
  rw [UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_vadd_iff, UltraAddSubgroup.mem_toUltraFinset]

private lemma finset_card_coset_inter_coset_le {H : Type u} [AddCommGroup H] [DecidableEq H]
    (x₁ x₂ : H) (K₁ K₂ : FinAddSubgroup H) :
    ((x₁ +ᵥ K₁.carrier) ∩ (x₂ +ᵥ K₂.carrier)).card ≤ (K₁.carrier ∩ K₂.carrier).card := by
  by_cases hne : ((x₁ +ᵥ K₁.carrier) ∩ (x₂ +ᵥ K₂.carrier)).Nonempty
  · rcases hne with ⟨y₀, hy₀⟩
    rw [Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_vadd_finset] at hy₀
    rcases hy₀ with ⟨⟨a₀, ha₀, ha₀eq⟩, ⟨b₀, hb₀, hb₀eq⟩⟩
    have hsub : (x₁ +ᵥ K₁.carrier) ∩ (x₂ +ᵥ K₂.carrier) ⊆ y₀ +ᵥ (K₁.carrier ∩ K₂.carrier) := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_vadd_finset] at hy
      rcases hy with ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩
      rw [Finset.mem_vadd_finset]
      refine ⟨y - y₀, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [vadd_eq_add]⟩
      · have h1 : y - y₀ = a - a₀ := by
          rw [← haeq, ← ha₀eq, vadd_eq_add, vadd_eq_add]
          abel
        rw [h1]
        exact sub_mem (H := K₁) ha ha₀
      · have h2 : y - y₀ = b - b₀ := by
          rw [← hbeq, ← hb₀eq, vadd_eq_add, vadd_eq_add]
          abel
        rw [h2]
        exact sub_mem (H := K₂) hb hb₀
    calc ((x₁ +ᵥ K₁.carrier) ∩ (x₂ +ᵥ K₂.carrier)).card
        ≤ (y₀ +ᵥ (K₁.carrier ∩ K₂.carrier)).card := Finset.card_le_card hsub
      _ = (K₁.carrier ∩ K₂.carrier).card := by
          rw [Finset.vadd_finset_def]
          exact Finset.card_image_of_injective _ fun _ _ h ↦ by simpa [vadd_eq_add] using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- The intersection of two cosets `z₁ + K₁` and `z₂ + K₂` has cardinality at most `|K₁ ∩ K₂|`. -/
theorem card_coset_inter_coset_le_card_inf (z₁ z₂ : UltraAddGroup α G)
    (K₁ K₂ : UltraAddSubgroup α G) :
    (UltraAddSubgroup.coset z₁ K₁ ∩ UltraAddSubgroup.coset z₂ K₂).card ≤
      (K₁ ⊓ K₂).toUltraFinset.card := by
  rw [coset_eq_vadd, coset_eq_vadd]
  induction z₁ using UltraAddGroup.ind with | _ x₁ => ?_
  induction z₂ using UltraAddGroup.ind with | _ x₂ => ?_
  induction K₁ using UltraAddSubgroup.ind with | _ H₁ => ?_
  induction K₂ using UltraAddSubgroup.ind with | _ H₂ => ?_
  rw [UltraAddSubgroup.toUltraFinset_inf, UltraAddSubgroup.toUltraFinset_mk,
    UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mk_vadd, UltraFinset.mk_vadd,
    UltraFinset.mk_inter, UltraFinset.mk_inter, UltraFinset.card_mk, UltraFinset.card_mk,
    Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    classical
    exact finset_card_coset_inter_coset_le (x₁ n) (x₂ n) (H₁ n) (H₂ n)

/-- The intersection of a coset `z + K₁` with a subgroup `K₂` has cardinality at most
`|K₁ ∩ K₂|`. -/
theorem card_coset_inter_subgroup_le_card_inf (z : UltraAddGroup α G)
    (K₁ K₂ : UltraAddSubgroup α G) :
    (UltraAddSubgroup.coset z K₁ ∩ K₂.toUltraFinset).card ≤
      (K₁ ⊓ K₂).toUltraFinset.card := by
  simpa [UltraAddSubgroup.coset_zero] using card_coset_inter_coset_le_card_inf z 0 K₁ K₂

/-- If `K₁` avoids `K₂`, then every coset `z₁ + K₁` avoids every coset `z₂ + K₂`. -/
theorem avoids_coset_of_avoids_subgroups {K₁ K₂ : UltraAddSubgroup α G}
    (h : Avoids K₁.toUltraFinset K₂.toUltraFinset) (z₁ z₂ : UltraAddGroup α G) :
    Avoids (UltraAddSubgroup.coset z₁ K₁) (UltraAddSubgroup.coset z₂ K₂) := by
  have hle : (UltraAddSubgroup.coset z₁ K₁ ∩ UltraAddSubgroup.coset z₂ K₂).rcard ≤
      (K₁.toUltraFinset ∩ K₂.toUltraFinset).rcard := by
    rw [← UltraAddSubgroup.toUltraFinset_inf, UltraFinset.rcard_def, UltraFinset.rcard_def,
      UltraNat.toUltraReal_le_iff]
    exact card_coset_inter_coset_le_card_inf z₁ z₂ K₁ K₂
  rw [avoids_iff, UltraAddSubgroup.rcard_coset]
  exact ((avoids_iff _ _).mp h).mono (UltraFinset.rcard_nonneg _) hle le_rfl

/-- If two subgroups `K₁` and `K₂` are transverse, then any cosets `z₁ + K₁` and `z₂ + K₂` are
transverse. -/
theorem transverse_coset_of_transverse_subgroups {K₁ K₂ : UltraAddSubgroup α G}
    (h : Transverse K₁.toUltraFinset K₂.toUltraFinset) (z₁ z₂ : UltraAddGroup α G) :
    Transverse (UltraAddSubgroup.coset z₁ K₁) (UltraAddSubgroup.coset z₂ K₂) :=
  ⟨avoids_coset_of_avoids_subgroups h.1 z₁ z₂, avoids_coset_of_avoids_subgroups h.2 z₂ z₁⟩

/-- Internal maximum-fiber principle for `pairCount`: for any nonempty internal finite set `A₁`,
there exists an element `x₀ ∈ A₁` attaining an upper bound
`pairCount A₁ A₂ S ≤ |A₁| · |(x₀ +ᵥ A₂) ∩ S|`. -/
theorem exists_mem_pairCount_le_card_mul {A₁ : UltraFinset α G} (hA₁ : A₁ ≠ ∅)
    (A₂ S : UltraFinset α G) :
    ∃ x₀ ∈ A₁, UltraFinset.pairCount A₁ A₂ S ≤ A₁.card * ((x₀ +ᵥ A₂) ∩ S).card := by
  classical
  induction A₁ using UltraFinset.ind with | _ A₁ => ?_
  induction A₂ using UltraFinset.ind with | _ A₂ => ?_
  induction S using UltraFinset.ind with | _ S => ?_
  rw [UltraFinset.ne_empty_mk_iff] at hA₁
  let x_seq : ∀ n, G n := fun n ↦
    if hne : (A₁ n).Nonempty then
      ((A₁ n).exists_max_image (fun a₁ ↦ ((a₁ +ᵥ A₂ n) ∩ S n).card) hne).choose
    else 0
  have hx_mem : UltraAddGroup.mk x_seq ∈ (UltraFinset.mk A₁ : UltraFinset α G) := by
    rw [UltraFinset.mem_mk_iff]
    refine hA₁.mono fun n hne ↦ ?_
    dsimp only [x_seq]
    rw [dite_eq_left hne]
    exact ((A₁ n).exists_max_image _ hne).choose_spec.1
  refine ⟨UltraAddGroup.mk x_seq, hx_mem, ?_⟩
  rw [UltraFinset.pairCount_mk, UltraFinset.card_mk, UltraFinset.mk_vadd, UltraFinset.mk_inter,
    UltraFinset.card_mk, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  refine hA₁.mono fun n hne ↦ ?_
  have hmax : ∀ a₁ ∈ A₁ n, ((a₁ +ᵥ A₂ n) ∩ S n).card ≤ ((x_seq n +ᵥ A₂ n) ∩ S n).card := by
    intro a₁ ha₁
    have hspec := ((A₁ n).exists_max_image
      (fun a₁ ↦ ((a₁ +ᵥ A₂ n) ∩ S n).card) hne).choose_spec.2 a₁ ha₁
    dsimp only [x_seq]
    rw [dite_eq_left hne]
    exact hspec
  calc UltraFinset.finsetPairCount (A₁ n) (A₂ n) (S n)
      = ∑ a₁ ∈ A₁ n, ((a₁ +ᵥ A₂ n) ∩ S n).card :=
        UltraFinset.finsetPairCount_eq_sum (A₁ n) (A₂ n) (S n)
    _ ≤ ∑ _a₁ ∈ A₁ n, ((x_seq n +ᵥ A₂ n) ∩ S n).card := Finset.sum_le_sum hmax
    _ = (A₁ n).card * ((x_seq n +ᵥ A₂ n) ∩ S n).card := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Right-fiber counterpart of `exists_mem_pairCount_le_card_mul`. -/
theorem exists_mem_pairCount_le_card_mul_right (A₁ : UltraFinset α G) {A₂ : UltraFinset α G}
    (hA₂ : A₂ ≠ ∅) (S : UltraFinset α G) :
    ∃ y₀ ∈ A₂, UltraFinset.pairCount A₁ A₂ S ≤ A₂.card * ((y₀ +ᵥ A₁) ∩ S).card := by
  rw [UltraFinset.pairCount_comm]
  exact exists_mem_pairCount_le_card_mul hA₂ A₁ S

/-- If every left fiber `(x +ᵥ A₂) ∩ S` (`x ∈ A₁`) has cardinality `o(M)`, then
`pairCount A₁ A₂ S = o(|A₁| · M)`. -/
theorem isLittleO_pairCount_of_forall_left_fiber {A₁ A₂ S : UltraFinset α G} {M : UltraReal α}
    (h : ∀ x ∈ A₁, IsLittleO ((x +ᵥ A₂) ∩ S).rcard M) :
    IsLittleO (UltraNat.toUltraReal (UltraFinset.pairCount A₁ A₂ S)) (A₁.rcard * M) := by
  by_cases hA₁ : A₁ = ∅
  · subst hA₁
    have h0 : UltraFinset.pairCount ∅ A₂ S = 0 := by
      have hle := UltraFinset.pairCount_le_target_mul_left (∅ : UltraFinset α G) A₂ S
      rw [UltraFinset.card_empty, mul_zero] at hle
      have hnonneg : (0 : UltraNat α) ≤ UltraFinset.pairCount ∅ A₂ S :=
        Filter.Germ.inductionOn (UltraFinset.pairCount ∅ A₂ S) fun f ↦
          Filter.Germ.coe_le.2 <| Filter.Eventually.of_forall fun n ↦ Nat.zero_le (f n)
      exact le_antisymm hle hnonneg
    rw [h0, UltraNat.toUltraReal_zero, UltraFinset.rcard_empty, zero_mul]
    exact isLittleO_zero_left 0 le_rfl
  · obtain ⟨x₀, hx₀, hle⟩ := exists_mem_pairCount_le_card_mul hA₁ A₂ S
    have hrcard : UltraNat.toUltraReal (UltraFinset.pairCount A₁ A₂ S) ≤
        A₁.rcard * ((x₀ +ᵥ A₂) ∩ S).rcard := by
      rw [UltraFinset.rcard_def, UltraFinset.rcard_def, ← UltraNat.toUltraReal_mul,
        UltraNat.toUltraReal_le_iff]
      exact hle
    intro ε hε
    have hx₀_o := h x₀ hx₀ ε hε
    rw [UltraFinset.abs_rcard] at hx₀_o
    rw [UltraNat.toUltraReal_abs]
    calc UltraNat.toUltraReal (UltraFinset.pairCount A₁ A₂ S)
        ≤ A₁.rcard * ((x₀ +ᵥ A₂) ∩ S).rcard := hrcard
      _ ≤ A₁.rcard * ((ε : UltraReal α) * M) :=
          mul_le_mul_of_nonneg_left hx₀_o (UltraFinset.rcard_nonneg A₁)
      _ = (ε : UltraReal α) * (A₁.rcard * M) := by ring

/-- Right-fiber counterpart of `isLittleO_pairCount_of_forall_left_fiber`. -/
theorem isLittleO_pairCount_of_forall_right_fiber {A₁ A₂ S : UltraFinset α G} {M : UltraReal α}
    (h : ∀ y ∈ A₂, IsLittleO ((y +ᵥ A₁) ∩ S).rcard M) :
    IsLittleO (UltraNat.toUltraReal (UltraFinset.pairCount A₁ A₂ S)) (A₂.rcard * M) := by
  rw [UltraFinset.pairCount_comm]
  exact isLittleO_pairCount_of_forall_left_fiber h

end CosetAndFiberBounds

/-! ### Commensurate Supergroups, Finite Coset Covers, and Transversality Transfer -/

section CommensurateSubgroups

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma subgroup_toUltraFinset_ne_empty (H : UltraAddSubgroup α G) :
    H.toUltraFinset ≠ ∅ :=
  UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem H⟩

private lemma subgroup_rcard_pos (H : UltraAddSubgroup α G) :
    0 < H.toUltraFinset.rcard :=
  UltraFinset.rcard_pos_iff_ne_empty.mpr (subgroup_toUltraFinset_ne_empty H)

/-- For nested subgroups `H ≤ H'`, `H` and `H'` are commensurate if and only if
`|H'| ≤ M · |H|` for some standard natural number `M ≥ 1`. -/
theorem commensurate_le_subgroups_iff {H H' : UltraAddSubgroup α G} (hle : H ≤ H') :
    Commensurate H.toUltraFinset H'.toUltraFinset ↔
      ∃ M : ℕ, 1 ≤ M ∧ H'.toUltraFinset.card ≤ (M : UltraNat α) * H.toUltraFinset.card := by
  constructor
  · intro hcomm
    rcases hcomm.hasComparableSize.2 with ⟨C, hC, hCle⟩
    rw [UltraFinset.abs_rcard] at hCle
    obtain ⟨M, hM⟩ := exists_nat_gt C
    have hMpos : 1 ≤ M := by
      have hpos : (0 : ℝ) < (M : ℝ) := hC.trans hM
      have h0 : 0 < M := Nat.cast_pos.mp hpos
      omega
    refine ⟨M, hMpos, ?_⟩
    rw [← UltraNat.toUltraReal_le_iff, UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast,
      ← UltraFinset.rcard_def, ← UltraFinset.rcard_def]
    have hMC : (C : UltraReal α) ≤ ((M : ℝ) : UltraReal α) := Filter.Germ.const_le hM.le
    have hMcast : ((M : ℝ) : UltraReal α) = (M : UltraReal α) :=
      Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
    calc H'.toUltraFinset.rcard
        ≤ (C : UltraReal α) * H.toUltraFinset.rcard := hCle
      _ ≤ ((M : ℝ) : UltraReal α) * H.toUltraFinset.rcard :=
          mul_le_mul_of_nonneg_right hMC (UltraFinset.rcard_nonneg _)
      _ = (M : UltraReal α) * H.toUltraFinset.rcard := by rw [hMcast]
  · rintro ⟨M, hM, hcard⟩
    refine commensurate_of_le_of_isBigO (subgroup_toUltraFinset_ne_empty H) hle ⟨M, ?_, ?_⟩
    · exact_mod_cast (show 0 < M by omega)
    · rw [UltraFinset.abs_rcard]
      have hreal := UltraNat.toUltraReal_le_iff.mpr hcard
      rw [UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast, ← UltraFinset.rcard_def,
        ← UltraFinset.rcard_def] at hreal
      have hMcast : (M : UltraReal α) = ((M : ℝ) : UltraReal α) :=
        Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
      rwa [hMcast] at hreal

/-- Enlarging an internal finite subgroup `H` by finitely many elements of bounded torsion modulo
`H` yields a commensurate supergroup. -/
theorem commensurate_adjoinBoundedTorsion (H : UltraAddSubgroup α G)
    (xs : List (UltraAddGroup α G))
    (hxs : ∀ x ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup) :
    Commensurate H.toUltraFinset (UltraAddSubgroup.adjoinBoundedTorsion H xs hxs).toUltraFinset :=
  (commensurate_le_subgroups_iff (UltraAddSubgroup.le_adjoinBoundedTorsion H xs hxs)).mpr
    (UltraAddSubgroup.exists_mul_card_adjoinBoundedTorsion H xs hxs)

private noncomputable def listCosetUnion (H : UltraAddSubgroup α G) :
    List (UltraAddGroup α G) → UltraFinset α G
  | [] => ∅
  | a :: ts => UltraAddSubgroup.coset a H ∪ listCosetUnion H ts

private lemma mem_listCosetUnion {H : UltraAddSubgroup α G} {z : UltraAddGroup α G}
    {ts : List (UltraAddGroup α G)} :
    z ∈ listCosetUnion H ts ↔ ∃ t ∈ ts, z ∈ UltraAddSubgroup.coset t H := by
  induction ts with
  | nil => simp [listCosetUnion]
  | cons a ts ih =>
    simp [listCosetUnion, UltraFinset.mem_union, ih]

private lemma coset_le_of_mem_of_le {H H' : UltraAddSubgroup α G} (hle : H ≤ H')
    {t : UltraAddGroup α G} (ht : t ∈ H') :
    UltraAddSubgroup.coset t H ≤ H'.toUltraFinset := by
  rw [UltraFinset.le_iff_subset]
  intro z hz
  rw [UltraAddSubgroup.mem_coset_iff] at hz
  rw [UltraAddSubgroup.mem_toUltraFinset]
  have hz' : z - t ∈ H' := UltraAddSubgroup.le_iff_subset.mp hle _ hz
  simpa [sub_add_cancel] using add_mem hz' ht

private lemma listCosetUnion_le {H H' : UltraAddSubgroup α G} (hle : H ≤ H')
    {ts : List (UltraAddGroup α G)} (hts : ∀ t ∈ ts, t ∈ H') :
    listCosetUnion H ts ≤ H'.toUltraFinset := by
  induction ts with
  | nil => exact bot_le
  | cons a ts ih =>
    change UltraAddSubgroup.coset a H ⊔ listCosetUnion H ts ≤ H'.toUltraFinset
    exact sup_le (coset_le_of_mem_of_le hle (hts a List.mem_cons_self))
      (ih fun t ht ↦ hts t (List.mem_cons_of_mem a ht))

private lemma card_listCosetUnion_of_pairwise {H : UltraAddSubgroup α G}
    {ts : List (UltraAddGroup α G)}
    (hpw : ts.Pairwise fun a b ↦
      Disjoint (UltraAddSubgroup.coset a H) (UltraAddSubgroup.coset b H)) :
    (listCosetUnion H ts).card = (ts.length : UltraNat α) * H.toUltraFinset.card := by
  induction ts with
  | nil => simp [listCosetUnion]
  | cons a ts ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    have hdisj : Disjoint (UltraAddSubgroup.coset a H) (listCosetUnion H ts) := by
      rw [UltraFinset.disjoint_iff_forall_notMem]
      intro z hza hzu
      rcases mem_listCosetUnion.mp hzu with ⟨b, hb, hzb⟩
      exact UltraFinset.disjoint_iff_forall_notMem.mp (hhead b hb) z hza hzb
    change (UltraAddSubgroup.coset a H ∪ listCosetUnion H ts).card =
      ((ts.length + 1 : ℕ) : UltraNat α) * H.toUltraFinset.card
    rw [UltraFinset.card_union_of_disjoint hdisj, UltraAddSubgroup.card_coset, ih htail]
    push_cast
    ring

private lemma length_le_of_pairwise_disjoint_cosets {H H' : UltraAddSubgroup α G} (hle : H ≤ H')
    {M : ℕ} (hcardM : H'.toUltraFinset.card ≤ (M : UltraNat α) * H.toUltraFinset.card)
    {ts : List (UltraAddGroup α G)} (hts : ∀ t ∈ ts, t ∈ H')
    (hpw : ts.Pairwise fun a b ↦
      Disjoint (UltraAddSubgroup.coset a H) (UltraAddSubgroup.coset b H)) :
    ts.length ≤ M := by
  have hcard_le : (ts.length : UltraNat α) * H.toUltraFinset.card ≤
      (M : UltraNat α) * H.toUltraFinset.card := by
    rw [← card_listCosetUnion_of_pairwise hpw]
    exact (UltraFinset.card_mono (listCosetUnion_le hle hts)).trans hcardM
  have hreal_le := UltraNat.toUltraReal_le_iff.mpr hcard_le
  rw [UltraNat.toUltraReal_mul, UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast,
    UltraNat.toUltraReal_natCast, ← UltraFinset.rcard_def] at hreal_le
  have hlen_le := le_of_mul_le_mul_right hreal_le (subgroup_rcard_pos H)
  by_contra hgt
  have hlt_real : (M : ℝ) < (ts.length : ℝ) := by exact_mod_cast not_le.mp hgt
  have hlt_ultra : ((M : ℝ) : UltraReal α) < ((ts.length : ℝ) : UltraReal α) :=
    Filter.Germ.const_lt hlt_real
  have hcast₁ : ((M : ℝ) : UltraReal α) = (M : UltraReal α) :=
    Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
  have hcast₂ : ((ts.length : ℝ) : UltraReal α) = (ts.length : UltraReal α) :=
    Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
  rw [hcast₁, hcast₂] at hlt_ultra
  exact (not_lt_of_ge hlen_le) hlt_ultra

/-- Every commensurate supergroup `H' ≥ H` decomposes as a finite pairwise-disjoint union of `k ≥ 1`
cosets `t_i + H` with `t_i ∈ H'`, and consequently every coset `x + H'` decomposes as the union of
the `k` cosets `(x + t_i) + H`. -/
theorem exists_coset_cover_of_commensurate_le {H H' : UltraAddSubgroup α G}
    (hle : H ≤ H') (hcomm : Commensurate H.toUltraFinset H'.toUltraFinset) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ t : Fin k → UltraAddGroup α G,
      (∀ i, t i ∈ H') ∧
      Pairwise (fun i j ↦
        Disjoint (UltraAddSubgroup.coset (t i) H) (UltraAddSubgroup.coset (t j) H)) ∧
      H'.toUltraFinset = Finset.univ.sup (fun i ↦ UltraAddSubgroup.coset (t i) H) ∧
      ∀ x : UltraAddGroup α G,
        UltraAddSubgroup.coset x H' =
          Finset.univ.sup (fun i ↦ UltraAddSubgroup.coset (x + t i) H) := by
  obtain ⟨M, _, hcardM⟩ := (commensurate_le_subgroups_iff hle).mp hcomm
  have hex_list : ∃ ts : List (UltraAddGroup α G), 1 ≤ ts.length ∧
      (∀ t ∈ ts, t ∈ H') ∧
      ts.Pairwise (fun a b ↦
        Disjoint (UltraAddSubgroup.coset a H) (UltraAddSubgroup.coset b H)) ∧
      H'.toUltraFinset ≤ listCosetUnion H ts := by
    by_contra hno
    push Not at hno
    have hstep : ∀ n : ℕ, ∃ ts : List (UltraAddGroup α G), ts.length = n + 1 ∧
        (∀ t ∈ ts, t ∈ H') ∧
        ts.Pairwise (fun a b ↦
          Disjoint (UltraAddSubgroup.coset a H) (UltraAddSubgroup.coset b H)) := by
      intro n
      induction n with
      | zero => exact ⟨[0], rfl, by simp [zero_mem H'], by simp⟩
      | succ n ih =>
        rcases ih with ⟨ts, hlen, hts, hpw⟩
        have hnotcov := hno ts (by omega) hts hpw
        rw [UltraFinset.le_iff_subset] at hnotcov
        push Not at hnotcov
        rcases hnotcov with ⟨y, hyH', hynot⟩
        rw [UltraAddSubgroup.mem_toUltraFinset] at hyH'
        refine ⟨y :: ts, by simp [hlen], ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hyH'
          · exact hts b hb'
        · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hpw⟩
          refine UltraAddSubgroup.coset_disjoint_of_notMem fun hdiff ↦ hynot ?_
          exact mem_listCosetUnion.mpr ⟨b, hb, UltraAddSubgroup.mem_coset_iff.mpr hdiff⟩
    obtain ⟨ts, hlen, hts, hpw⟩ := hstep M
    have hbound := length_le_of_pairwise_disjoint_cosets hle hcardM hts hpw
    omega
  rcases hex_list with ⟨ts, hlen_pos, hts, hpw, hcov_le⟩
  let k := ts.length
  let t : Fin k → UltraAddGroup α G := fun i ↦ ts[i.1]
  have hsup_eq : Finset.univ.sup (fun i : Fin k ↦ UltraAddSubgroup.coset (t i) H) =
      listCosetUnion H ts := by
    ext z
    rw [UltraFinset.mem_finset_sup, mem_listCosetUnion]
    constructor
    · rintro ⟨i, _, hz⟩
      exact ⟨ts[i.1], List.getElem_mem _, hz⟩
    · rintro ⟨b, hb, hz⟩
      rcases List.mem_iff_getElem.mp hb with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hz⟩
  have hH'_eq : H'.toUltraFinset =
      Finset.univ.sup (fun i : Fin k ↦ UltraAddSubgroup.coset (t i) H) := by
    rw [hsup_eq]
    exact le_antisymm hcov_le (listCosetUnion_le hle hts)
  refine ⟨k, hlen_pos, t, fun i ↦ hts (ts[i.1]) (List.getElem_mem _), ?_, hH'_eq, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hgt).symm
  · intro x
    ext z
    rw [UltraAddSubgroup.mem_coset_iff, ← UltraAddSubgroup.mem_toUltraFinset, hH'_eq,
      UltraFinset.mem_finset_sup, UltraFinset.mem_finset_sup]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [UltraAddSubgroup.mem_coset_iff, UltraAddSubgroup.mem_coset_iff, sub_add_eq_sub_sub]

/-- If `H ≤ H'` are commensurate subgroups and `S` avoids every coset `z + H`, then `S` avoids
every coset `x + H'`. -/
theorem avoids_coset_of_commensurate_le {H H' : UltraAddSubgroup α G}
    (hle : H ≤ H') (hcomm : Commensurate H.toUltraFinset H'.toUltraFinset)
    {S : UltraFinset α G} (hS : ∀ z, Avoids S (UltraAddSubgroup.coset z H))
    (x : UltraAddGroup α G) :
    Avoids S (UltraAddSubgroup.coset x H') := by
  obtain ⟨k, _, t, _, _, _, hcoset_cover⟩ := exists_coset_cover_of_commensurate_le hle hcomm
  rw [avoids_iff]
  have hcov : S ∩ UltraAddSubgroup.coset x H' ≤
      Finset.univ.sup (fun i : Fin k ↦ S ∩ UltraAddSubgroup.coset (x + t i) H) := by
    rw [UltraFinset.le_iff_subset]
    intro z hz
    rw [UltraFinset.mem_inter, hcoset_cover x, UltraFinset.mem_finset_sup] at hz
    rcases hz with ⟨hzS, i, hi, hzi⟩
    rw [UltraFinset.mem_finset_sup]
    exact ⟨i, hi, (UltraFinset.mem_inter z _ _).mpr ⟨hzS, hzi⟩⟩
  have hsum_le : (S ∩ UltraAddSubgroup.coset x H').rcard ≤
      ∑ i : Fin k, (S ∩ UltraAddSubgroup.coset (x + t i) H).rcard :=
    (UltraFinset.rcard_mono hcov).trans (UltraFinset.rcard_finset_sup_le _ _)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      IsLittleO (S ∩ UltraAddSubgroup.coset (x + t i) H).rcard
        (UltraAddSubgroup.coset x H').rcard := by
    intro i _
    have hi := (avoids_iff _ _).mp (hS (x + t i))
    have hcard_le : (UltraAddSubgroup.coset (x + t i) H).rcard ≤
        (UltraAddSubgroup.coset x H').rcard := by
      rw [UltraAddSubgroup.rcard_coset, UltraAddSubgroup.rcard_coset]
      exact UltraFinset.rcard_mono hle
    exact hi.mono (UltraFinset.rcard_nonneg _) le_rfl hcard_le
  exact (IsLittleO.sum Finset.univ (UltraFinset.rcard_nonneg _) hterm).mono
    (UltraFinset.rcard_nonneg _) hsum_le le_rfl

/-- If `H ≤ H'` are commensurate subgroups and every coset `z + H` avoids `S`, then every coset
`x + H'` avoids `S`. -/
theorem coset_avoids_of_commensurate_le {H H' : UltraAddSubgroup α G}
    (hle : H ≤ H') (hcomm : Commensurate H.toUltraFinset H'.toUltraFinset)
    {S : UltraFinset α G} (hS : ∀ z, Avoids (UltraAddSubgroup.coset z H) S)
    (x : UltraAddGroup α G) :
    Avoids (UltraAddSubgroup.coset x H') S := by
  obtain ⟨_, _, t, _, _, _, hcoset_cover⟩ := exists_coset_cover_of_commensurate_le hle hcomm
  rw [hcoset_cover x]
  exact avoids_finset_sup_left Finset.univ fun i _ ↦ hS (x + t i)

/-- If `H ≤ H'` are commensurate subgroups and `S` is transverse to every coset of `H`, then `S` is
transverse to every coset of `H'`. -/
theorem transverse_coset_of_commensurate_le {H H' : UltraAddSubgroup α G}
    (hle : H ≤ H') (hcomm : Commensurate H.toUltraFinset H'.toUltraFinset)
    {S : UltraFinset α G} (hS : ∀ z, Transverse S (UltraAddSubgroup.coset z H))
    (x : UltraAddGroup α G) :
    Transverse S (UltraAddSubgroup.coset x H') :=
  ⟨avoids_coset_of_commensurate_le hle hcomm (fun z ↦ (hS z).1) x,
    coset_avoids_of_commensurate_le hle hcomm (fun z ↦ (hS z).2) x⟩

/-- If `H₁` and `H₂` both contain `H` as a commensurate subgroup, then `H₁ + H₂` contains both `H₁`
and `H₂` and contains `H` as a commensurate subgroup. -/
theorem commensurate_sup_of_commensurate_le {H H₁ H₂ : UltraAddSubgroup α G}
    (hle₁ : H ≤ H₁) (hle₂ : H ≤ H₂)
    (hcomm₁ : Commensurate H.toUltraFinset H₁.toUltraFinset)
    (hcomm₂ : Commensurate H.toUltraFinset H₂.toUltraFinset) :
    H₁ ≤ H₁ + H₂ ∧ H₂ ≤ H₁ + H₂ ∧
      Commensurate H.toUltraFinset (H₁ + H₂).toUltraFinset := by
  refine ⟨UltraAddSubgroup.le_add_left H₁ H₂, UltraAddSubgroup.le_add_right H₁ H₂, ?_⟩
  obtain ⟨M₁, hM₁, hcard₁⟩ := (commensurate_le_subgroups_iff hle₁).mp hcomm₁
  obtain ⟨M₂, hM₂, hcard₂⟩ := (commensurate_le_subgroups_iff hle₂).mp hcomm₂
  have hle_add : H ≤ H₁ + H₂ := hle₁.trans (UltraAddSubgroup.le_add_left H₁ H₂)
  rw [commensurate_le_subgroups_iff hle_add]
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  have hle_inf : H ≤ H₁ ⊓ H₂ := by
    change H.toUltraFinset ≤ (H₁ ⊓ H₂).toUltraFinset
    rw [UltraAddSubgroup.toUltraFinset_inf, ← UltraFinset.inf_eq_inter]
    exact le_inf hle₁ hle₂
  have hrcard_inf : H.toUltraFinset.rcard ≤ (H₁ ⊓ H₂).toUltraFinset.rcard :=
    UltraFinset.rcard_mono hle_inf
  have hrcard₁ : H₁.toUltraFinset.rcard ≤ (M₁ : UltraReal α) * H.toUltraFinset.rcard := by
    have := UltraNat.toUltraReal_le_iff.mpr hcard₁
    simpa only [UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast,
      UltraFinset.rcard_def] using this
  have hrcard₂ : H₂.toUltraFinset.rcard ≤ (M₂ : UltraReal α) * H.toUltraFinset.rcard := by
    have := UltraNat.toUltraReal_le_iff.mpr hcard₂
    simpa only [UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast,
      UltraFinset.rcard_def] using this
  have hM₁_nn : (0 : UltraReal α) ≤ (M₁ : UltraReal α) := by
    rw [← UltraNat.toUltraReal_natCast]
    exact UltraNat.toUltraReal_nonneg _
  have hmul : (H₁ + H₂).toUltraFinset.rcard * H.toUltraFinset.rcard ≤
      (((M₁ * M₂ : ℕ) : UltraReal α) * H.toUltraFinset.rcard) * H.toUltraFinset.rcard := by
    calc (H₁ + H₂).toUltraFinset.rcard * H.toUltraFinset.rcard
        ≤ (H₁ + H₂).toUltraFinset.rcard * (H₁ ⊓ H₂).toUltraFinset.rcard :=
          mul_le_mul_of_nonneg_left hrcard_inf (UltraFinset.rcard_nonneg _)
      _ = H₁.toUltraFinset.rcard * H₂.toUltraFinset.rcard :=
          UltraAddSubgroup.rcard_add_mul_rcard_inf H₁ H₂
      _ ≤ ((M₁ : UltraReal α) * H.toUltraFinset.rcard) *
            ((M₂ : UltraReal α) * H.toUltraFinset.rcard) :=
          mul_le_mul hrcard₁ hrcard₂ (UltraFinset.rcard_nonneg _)
            (mul_nonneg hM₁_nn (UltraFinset.rcard_nonneg _))
      _ = (((M₁ * M₂ : ℕ) : UltraReal α) * H.toUltraFinset.rcard) * H.toUltraFinset.rcard := by
          push_cast; ring
  have hcancel := le_of_mul_le_mul_right hmul (subgroup_rcard_pos H)
  rw [← UltraNat.toUltraReal_le_iff, UltraNat.toUltraReal_mul, UltraNat.toUltraReal_natCast]
  exact hcancel

private lemma commensurate_inf_left_of_commensurate {H₁ H₂ : UltraAddSubgroup α G}
    (hcomm : Commensurate H₁.toUltraFinset H₂.toUltraFinset) :
    Commensurate (H₁ ⊓ H₂).toUltraFinset H₁.toUltraFinset := by
  refine commensurate_of_le_of_isBigO (subgroup_toUltraFinset_ne_empty (H₁ ⊓ H₂))
    (UltraAddSubgroup.inf_le_left H₁ H₂) ?_
  rw [UltraAddSubgroup.toUltraFinset_inf, inter_comm_ultraFinset]
  exact ((occupies_iff_isBigO H₂.toUltraFinset H₁.toUltraFinset).mp hcomm.2).2

private lemma avoids_subgroups_of_commensurate_le {H₁ H₁' H₂ H₂' : UltraAddSubgroup α G}
    (hle₁ : H₁ ≤ H₁') (hcomm₁ : Commensurate H₁.toUltraFinset H₁'.toUltraFinset)
    (hle₂ : H₂ ≤ H₂') (hcomm₂ : Commensurate H₂.toUltraFinset H₂'.toUltraFinset)
    (hav : Avoids H₁.toUltraFinset H₂.toUltraFinset) :
    Avoids H₁'.toUltraFinset H₂'.toUltraFinset := by
  have h1 : ∀ z₂, Avoids (UltraAddSubgroup.coset 0 H₁') (UltraAddSubgroup.coset z₂ H₂) :=
    fun z₂ ↦ coset_avoids_of_commensurate_le hle₁ hcomm₁
      (fun z₁ ↦ avoids_coset_of_avoids_subgroups hav z₁ z₂) 0
  have h2 := avoids_coset_of_commensurate_le hle₂ hcomm₂ h1 0
  simpa only [UltraAddSubgroup.coset_zero] using h2

/-- Avoidance between internal finite subgroups is invariant under replacing each subgroup by a
commensurate subgroup. -/
theorem avoids_subgroups_iff_of_commensurate {H₁ H₁' H₂ H₂' : UltraAddSubgroup α G}
    (hcomm₁ : Commensurate H₁.toUltraFinset H₁'.toUltraFinset)
    (hcomm₂ : Commensurate H₂.toUltraFinset H₂'.toUltraFinset) :
    Avoids H₁.toUltraFinset H₂.toUltraFinset ↔ Avoids H₁'.toUltraFinset H₂'.toUltraFinset := by
  have hc₁L := commensurate_inf_left_of_commensurate hcomm₁
  have hc₁R : Commensurate (H₁ ⊓ H₁').toUltraFinset H₁'.toUltraFinset := by
    have hinf_eq : H₁ ⊓ H₁' = H₁' ⊓ H₁ := by
      apply UltraAddSubgroup.toUltraFinset_injective
      rw [UltraAddSubgroup.toUltraFinset_inf, UltraAddSubgroup.toUltraFinset_inf,
        inter_comm_ultraFinset]
    rw [hinf_eq]
    exact commensurate_inf_left_of_commensurate hcomm₁.symm
  have hc₂L := commensurate_inf_left_of_commensurate hcomm₂
  have hc₂R : Commensurate (H₂ ⊓ H₂').toUltraFinset H₂'.toUltraFinset := by
    have hinf_eq : H₂ ⊓ H₂' = H₂' ⊓ H₂ := by
      apply UltraAddSubgroup.toUltraFinset_injective
      rw [UltraAddSubgroup.toUltraFinset_inf, UltraAddSubgroup.toUltraFinset_inf,
        inter_comm_ultraFinset]
    rw [hinf_eq]
    exact commensurate_inf_left_of_commensurate hcomm₂.symm
  constructor
  · intro hav
    have hav_inf : Avoids (H₁ ⊓ H₁').toUltraFinset (H₂ ⊓ H₂').toUltraFinset :=
      (hav.mono_left (UltraAddSubgroup.inf_le_left H₁ H₁')).mono_right_of_isBigO
        (UltraAddSubgroup.inf_le_left H₂ H₂') hc₂L.hasComparableSize.2
    exact avoids_subgroups_of_commensurate_le (UltraAddSubgroup.inf_le_right H₁ H₁') hc₁R
      (UltraAddSubgroup.inf_le_right H₂ H₂') hc₂R hav_inf
  · intro hav'
    have hav_inf : Avoids (H₁ ⊓ H₁').toUltraFinset (H₂ ⊓ H₂').toUltraFinset :=
      (hav'.mono_left (UltraAddSubgroup.inf_le_right H₁ H₁')).mono_right_of_isBigO
        (UltraAddSubgroup.inf_le_right H₂ H₂') hc₂R.hasComparableSize.2
    exact avoids_subgroups_of_commensurate_le (UltraAddSubgroup.inf_le_left H₁ H₁') hc₁L
      (UltraAddSubgroup.inf_le_left H₂ H₂') hc₂L hav_inf

/-- Transversality between internal finite subgroups is invariant under replacing each subgroup by
a commensurate subgroup. -/
theorem transverse_of_commensurate {H₁ H₁' H₂ H₂' : UltraAddSubgroup α G}
    (hcomm₁ : Commensurate H₁.toUltraFinset H₁'.toUltraFinset)
    (hcomm₂ : Commensurate H₂.toUltraFinset H₂'.toUltraFinset) :
    Transverse H₁.toUltraFinset H₂.toUltraFinset ↔
      Transverse H₁'.toUltraFinset H₂'.toUltraFinset := by
  rw [transverse_iff, transverse_iff, avoids_subgroups_iff_of_commensurate hcomm₁ hcomm₂,
    avoids_subgroups_iff_of_commensurate hcomm₂ hcomm₁]

private lemma finset_card_mul_le_pairCount_subgroup {M : Type u} [AddCommGroup M]
    {H L : FinAddSubgroup M} {S : Finset M} (hLH : L.carrier ⊆ H.carrier) (hSH : S ⊆ H.carrier) :
    L.carrier.card * S.card ≤ UltraFinset.finsetPairCount L.carrier H.carrier S := by
  classical
  rw [UltraFinset.finsetPairCount_eq_sum]
  have heq : ∀ l ∈ L.carrier, ((l +ᵥ H.carrier) ∩ S).card = S.card := by
    intro l hl
    congr 1
    ext s
    rw [Finset.mem_inter, Finset.mem_vadd_finset]
    exact ⟨fun hs ↦ hs.2, fun hs ↦
      ⟨⟨s - l, sub_mem (H := H) (hSH hs) (hLH hl), by simp [vadd_eq_add]⟩, hs⟩⟩
  rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]

private lemma exists_coset_inter_ge_of_subgroup (A' : UltraFinset α G)
    (H K : UltraAddSubgroup α G) :
    ∃ x₀ ∈ H,
      (A' ∩ H.toUltraFinset).rcard * (H.toUltraFinset ∩ K.toUltraFinset).rcard ≤
        H.toUltraFinset.rcard * (UltraAddSubgroup.coset x₀ K ∩ A').rcard := by
  let S := A' ∩ H.toUltraFinset
  let L := H ⊓ K
  have hSH : S ≤ H.toUltraFinset := by
    dsimp only [S]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
  have hLH : L.toUltraFinset ≤ H.toUltraFinset := UltraAddSubgroup.inf_le_left H K
  have hpc_ge : S.card * L.toUltraFinset.card ≤
      UltraFinset.pairCount H.toUltraFinset L.toUltraFinset S := by
    rw [mul_comm, UltraFinset.pairCount_comm]
    have hHrep : H = UltraAddSubgroup.mk H.rep := (UltraAddSubgroup.mk_rep H).symm
    have hLrep : L = UltraAddSubgroup.mk L.rep := (UltraAddSubgroup.mk_rep L).symm
    have hSrep : S = UltraFinset.mk S.rep := (UltraFinset.mk_rep S).symm
    have hSH_ev : ∀ᶠ n in (α : Filter ℕ), S.rep n ⊆ (H.rep n).carrier := by
      have h := hSH
      rwa [hSrep, hHrep, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.le_mk_iff] at h
    have hLH_ev : ∀ᶠ n in (α : Filter ℕ), (L.rep n).carrier ⊆ (H.rep n).carrier := by
      have h := hLH
      rwa [hLrep, hHrep, UltraAddSubgroup.toUltraFinset_mk, UltraAddSubgroup.toUltraFinset_mk,
        UltraFinset.le_mk_iff] at h
    conv_lhs => rw [hLrep, hSrep, UltraAddSubgroup.toUltraFinset_mk]
    conv_rhs => rw [hLrep, hHrep, hSrep, UltraAddSubgroup.toUltraFinset_mk,
      UltraAddSubgroup.toUltraFinset_mk]
    rw [UltraFinset.card_mk, UltraFinset.card_mk, UltraFinset.pairCount_mk,
      ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact (hLH_ev.and hSH_ev).mono fun _ ⟨hLn, hSn⟩ ↦ finset_card_mul_le_pairCount_subgroup hLn hSn
  obtain ⟨x₀, hx₀, hpc_le⟩ :=
    exists_mem_pairCount_le_card_mul (subgroup_toUltraFinset_ne_empty H) L.toUltraFinset S
  rw [UltraAddSubgroup.mem_toUltraFinset] at hx₀
  have hsub_coset : (x₀ +ᵥ L.toUltraFinset) ∩ S ≤ UltraAddSubgroup.coset x₀ K ∩ A' := by
    rw [coset_eq_vadd]
    have hLK : L.toUltraFinset ≤ K.toUltraFinset := UltraAddSubgroup.inf_le_right H K
    have hSA : S ≤ A' := by dsimp only [S]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_left
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter]
    exact inf_le_inf (UltraFinset.vadd_mono x₀ hLK) hSA
  have hnat : S.card * L.toUltraFinset.card ≤
      H.toUltraFinset.card * (UltraAddSubgroup.coset x₀ K ∩ A').card :=
    hpc_ge.trans (hpc_le.trans (mul_le_mul_right (UltraFinset.card_mono hsub_coset) _))
  refine ⟨x₀, hx₀, ?_⟩
  have hreal := UltraNat.toUltraReal_le_iff.mpr hnat
  simpa only [UltraNat.toUltraReal_mul, UltraFinset.rcard_def, S, L,
    UltraAddSubgroup.toUltraFinset_inf] using hreal

/-- If `A'` is commensurate with `H` and `A'` avoids every coset of `K`, then `H` avoids `K`. -/
theorem avoids_subgroups_of_commensurate_avoids_coset {A' : UltraFinset α G}
    {H K : UltraAddSubgroup α G} (hcomm : Commensurate A' H.toUltraFinset)
    (hav : ∀ z, Avoids A' (UltraAddSubgroup.coset z K)) :
    Avoids H.toUltraFinset K.toUltraFinset := by
  obtain ⟨x₀, _, hineq⟩ := exists_coset_inter_ge_of_subgroup A' H K
  rcases (occupies_iff_exists_pos_mul_le A' H.toUltraFinset).mp hcomm.1 with ⟨_, c, hc, hcle⟩
  have hHpos := subgroup_rcard_pos H
  have hmul : ((c : UltraReal α) * (H.toUltraFinset ∩ K.toUltraFinset).rcard) *
      H.toUltraFinset.rcard ≤
      (A' ∩ UltraAddSubgroup.coset x₀ K).rcard * H.toUltraFinset.rcard := by
    calc ((c : UltraReal α) * (H.toUltraFinset ∩ K.toUltraFinset).rcard) * H.toUltraFinset.rcard
        = ((c : UltraReal α) * H.toUltraFinset.rcard) *
            (H.toUltraFinset ∩ K.toUltraFinset).rcard := by ring
      _ ≤ (A' ∩ H.toUltraFinset).rcard * (H.toUltraFinset ∩ K.toUltraFinset).rcard :=
          mul_le_mul_of_nonneg_right hcle (UltraFinset.rcard_nonneg _)
      _ ≤ H.toUltraFinset.rcard * (UltraAddSubgroup.coset x₀ K ∩ A').rcard := hineq
      _ = (A' ∩ UltraAddSubgroup.coset x₀ K).rcard * H.toUltraFinset.rcard := by
          rw [inter_comm_ultraFinset (UltraAddSubgroup.coset x₀ K) A', mul_comm]
  have hle_c := le_of_mul_le_mul_right hmul hHpos
  have hbig : IsBigO (H.toUltraFinset ∩ K.toUltraFinset).rcard
      (A' ∩ UltraAddSubgroup.coset x₀ K).rcard := by
    refine ⟨1 / c, one_div_pos.mpr hc, ?_⟩
    rw [UltraFinset.abs_rcard]
    have hcinv : (0 : UltraReal α) ≤ ((1 / c : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (one_div_pos.mpr hc).le
    calc (H.toUltraFinset ∩ K.toUltraFinset).rcard
        = ((1 / c * c : ℝ) : UltraReal α) * (H.toUltraFinset ∩ K.toUltraFinset).rcard := by
          rw [one_div_mul_cancel hc.ne', ultraReal_const_one, one_mul]
      _ = ((1 / c : ℝ) : UltraReal α) *
            ((c : UltraReal α) * (H.toUltraFinset ∩ K.toUltraFinset).rcard) := by
          rw [ultraReal_const_mul, mul_assoc]
      _ ≤ ((1 / c : ℝ) : UltraReal α) * (A' ∩ UltraAddSubgroup.coset x₀ K).rcard :=
          mul_le_mul_of_nonneg_left hle_c hcinv
  have ho : IsLittleO (A' ∩ UltraAddSubgroup.coset x₀ K).rcard K.toUltraFinset.rcard := by
    have hx := (avoids_iff _ _).mp (hav x₀)
    rwa [UltraAddSubgroup.rcard_coset] at hx
  rw [avoids_iff]
  exact hbig.trans_isLittleO ho (UltraFinset.rcard_nonneg _)

/-- If `A'` is commensurate with `H` and every coset of `K` avoids `A'`, then `K` avoids `H`. -/
theorem avoids_subgroups_of_commensurate_coset_avoids {A' : UltraFinset α G}
    {H K : UltraAddSubgroup α G} (hcomm : Commensurate A' H.toUltraFinset)
    (hav : ∀ z, Avoids (UltraAddSubgroup.coset z K) A') :
    Avoids K.toUltraFinset H.toUltraFinset := by
  obtain ⟨x₀, _, hineq⟩ := exists_coset_inter_ge_of_subgroup A' H K
  rcases (occupies_iff_exists_pos_mul_le A' H.toUltraFinset).mp hcomm.1 with ⟨_, c, hc, hcle⟩
  have hHpos := subgroup_rcard_pos H
  have hmul : ((c : UltraReal α) * (K.toUltraFinset ∩ H.toUltraFinset).rcard) *
      H.toUltraFinset.rcard ≤
      (UltraAddSubgroup.coset x₀ K ∩ A').rcard * H.toUltraFinset.rcard := by
    calc ((c : UltraReal α) * (K.toUltraFinset ∩ H.toUltraFinset).rcard) * H.toUltraFinset.rcard
        = ((c : UltraReal α) * H.toUltraFinset.rcard) *
            (H.toUltraFinset ∩ K.toUltraFinset).rcard := by
          rw [inter_comm_ultraFinset K.toUltraFinset H.toUltraFinset]; ring
      _ ≤ (A' ∩ H.toUltraFinset).rcard * (H.toUltraFinset ∩ K.toUltraFinset).rcard :=
          mul_le_mul_of_nonneg_right hcle (UltraFinset.rcard_nonneg _)
      _ ≤ H.toUltraFinset.rcard * (UltraAddSubgroup.coset x₀ K ∩ A').rcard := hineq
      _ = (UltraAddSubgroup.coset x₀ K ∩ A').rcard * H.toUltraFinset.rcard := mul_comm _ _
  have hle_c := le_of_mul_le_mul_right hmul hHpos
  have hbig : IsBigO (K.toUltraFinset ∩ H.toUltraFinset).rcard
      (UltraAddSubgroup.coset x₀ K ∩ A').rcard := by
    refine ⟨1 / c, one_div_pos.mpr hc, ?_⟩
    rw [UltraFinset.abs_rcard]
    have hcinv : (0 : UltraReal α) ≤ ((1 / c : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (one_div_pos.mpr hc).le
    calc (K.toUltraFinset ∩ H.toUltraFinset).rcard
        = ((1 / c * c : ℝ) : UltraReal α) * (K.toUltraFinset ∩ H.toUltraFinset).rcard := by
          rw [one_div_mul_cancel hc.ne', ultraReal_const_one, one_mul]
      _ = ((1 / c : ℝ) : UltraReal α) *
            ((c : UltraReal α) * (K.toUltraFinset ∩ H.toUltraFinset).rcard) := by
          rw [ultraReal_const_mul, mul_assoc]
      _ ≤ ((1 / c : ℝ) : UltraReal α) * (UltraAddSubgroup.coset x₀ K ∩ A').rcard :=
          mul_le_mul_of_nonneg_left hle_c hcinv
  have ho : IsLittleO (UltraAddSubgroup.coset x₀ K ∩ A').rcard H.toUltraFinset.rcard :=
    ((avoids_iff _ _).mp (hav x₀)).trans_isBigO hcomm.hasComparableSize.1
  rw [avoids_iff]
  exact hbig.trans_isLittleO ho (UltraFinset.rcard_nonneg _)

/-- If `A'` is commensurate with `H` and transverse to every coset of `K`, then `H` and `K` are
transverse. -/
theorem transverse_subgroups_of_commensurate_transverse_coset {A' : UltraFinset α G}
    {H K : UltraAddSubgroup α G} (hcomm : Commensurate A' H.toUltraFinset)
    (htrans : ∀ z, Transverse A' (UltraAddSubgroup.coset z K)) :
    Transverse H.toUltraFinset K.toUltraFinset :=
  ⟨avoids_subgroups_of_commensurate_avoids_coset hcomm fun z ↦ (htrans z).1,
    avoids_subgroups_of_commensurate_coset_avoids hcomm fun z ↦ (htrans z).2⟩

end CommensurateSubgroups

end Papers.arxiv_1603_03068
