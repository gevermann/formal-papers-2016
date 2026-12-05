/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, Magdalen R. C. Dobson,
   Sapna Kumari, Lawrence Wu, "Pixel Arrays: A fast and elementary method for solving nonlinear
   systems", arXiv:1609.00061v2, https://arxiv.org/abs/1609.00061. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_1609_00061.Clustering
public import PaperLib.Combinatorics.ObliviousRouting.Decomposition
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Lex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster Trees, Cost Polynomials, and Recursive Evaluation

Formalizes Section 3.5.1 ("Cluster trees") and Footnote 6 of `arXiv:1609.00061v2`: colex order
on `ℕ[r]`, cluster trees `\Clust(\Phi)`, `evalClusterTree_eq_arrayMul`, `\Cost_T`, `\PCost_T`,
`\Cost_\Phi`, `\PCost_\Phi`, and the 7-pack example.

## Source correspondence
- `PixelArrays--SpivakDobsonKumariWu.tex`:
  Sec. 3.5.1, Fn. 6, Example.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

open Finset (RootedPartitionTree)

section PolyColexOrder
/-- Embed `Polynomial ℕ` into `Colex (ℕ →₀ ℕ)` via its coefficient finsupp. -/
noncomputable def polyToColex (p : Polynomial ℕ) : Colex (ℕ →₀ ℕ) := toColex p.coeff
/-- Strict colexicographic order on `Polynomial ℕ` (Footnote 6). -/
def polyColexLt (p q : Polynomial ℕ) : Prop := polyToColex p < polyToColex q
/-- Non-strict colexicographic order on `Polynomial ℕ`. -/
def polyColexLe (p q : Polynomial ℕ) : Prop := polyToColex p ≤ polyToColex q
/-- Maximum of two polynomials under the colexicographic order. -/
noncomputable def polyColexMax (p q : Polynomial ℕ) : Polynomial ℕ := by
  classical exact if polyColexLe p q then q else p
/-- `polyToColex` is injective. -/
theorem polyToColex_injective : Function.Injective polyToColex :=
  fun _ _ h ↦ AddMonoidAlgebra.coeff_injective (toColex.injective h)
/-- Coefficient characterization of `polyColexLt`. -/
theorem polyColexLt_iff {p q : Polynomial ℕ} :
    polyColexLt p q ↔ ∃ i, (∀ j, i < j → p.coeff j = q.coeff j) ∧ p.coeff i < q.coeff i := by
  rw [polyColexLt, polyToColex, polyToColex, Finsupp.Colex.lt_iff]; rfl
/-- Characterization of `polyColexLe` as equality or `polyColexLt`. -/
theorem polyColexLe_iff {p q : Polynomial ℕ} : polyColexLe p q ↔ p = q ∨ polyColexLt p q := by
  rw [polyColexLe, polyColexLt, le_iff_eq_or_lt, polyToColex_injective.eq_iff]
/-- Irreflexivity of `polyColexLt`. -/
theorem polyColexLt_irrefl (p : Polynomial ℕ) : ¬ polyColexLt p p := lt_irrefl _
/-- Transitivity of `polyColexLt`. -/
theorem polyColexLt_trans {p q r : Polynomial ℕ} :
    polyColexLt p q → polyColexLt q r → polyColexLt p r := lt_trans
/-- Reflexivity of `polyColexLe`. -/
theorem polyColexLe_refl (p : Polynomial ℕ) : polyColexLe p p := le_refl _
/-- Transitivity of `polyColexLe`. -/
theorem polyColexLe_trans {p q r : Polynomial ℕ} :
    polyColexLe p q → polyColexLe q r → polyColexLe p r := le_trans
/-- Antisymmetry of `polyColexLe`. -/
theorem polyColexLe_antisymm {p q : Polynomial ℕ} (h₁ : polyColexLe p q)
    (h₂ : polyColexLe q p) : p = q := polyToColex_injective (le_antisymm h₁ h₂)
/-- Totality of `polyColexLe`. -/
theorem polyColexLe_total (p q : Polynomial ℕ) : polyColexLe p q ∨ polyColexLe q p := le_total _ _
/-- Mixed transitivity `polyColexLt` then `polyColexLe`. -/
theorem polyColexLt_of_lt_le {p q r : Polynomial ℕ} :
    polyColexLt p q → polyColexLe q r → polyColexLt p r := lt_of_lt_of_le
/-- Mixed transitivity `polyColexLe` then `polyColexLt`. -/
theorem polyColexLt_of_le_lt {p q r : Polynomial ℕ} :
    polyColexLe p q → polyColexLt q r → polyColexLt p r := lt_of_le_of_lt
/-- Left addition preserves `polyColexLt`. -/
theorem polyColexLt_add_left {p q : Polynomial ℕ} (r : Polynomial ℕ) (h : polyColexLt p q) :
    polyColexLt (r + p) (r + q) := let ⟨i, hi, hlt⟩ := polyColexLt_iff.mp h; polyColexLt_iff.mpr
  ⟨i, fun j hj ↦ by simp [hi j hj],
    by simpa [Polynomial.coeff_add] using Nat.add_lt_add_left hlt (r.coeff i)⟩
/-- Right addition preserves `polyColexLt`. -/
theorem polyColexLt_add_right {p q : Polynomial ℕ} (r : Polynomial ℕ) (h : polyColexLt p q) :
    polyColexLt (p + r) (q + r) := add_comm p r ▸ add_comm q r ▸ polyColexLt_add_left r h
/-- Left addition preserves `polyColexLe`. -/
theorem polyColexLe_add_left {p q : Polynomial ℕ} (r : Polynomial ℕ) (h : polyColexLe p q) :
    polyColexLe (r + p) (r + q) := (polyColexLe_iff.mp h).elim (· ▸ polyColexLe_refl _)
  fun hlt ↦ polyColexLe_iff.mpr (Or.inr (polyColexLt_add_left r hlt))
/-- Right addition preserves `polyColexLe`. -/
theorem polyColexLe_add_right {p q : Polynomial ℕ} (r : Polynomial ℕ) (h : polyColexLe p q) :
    polyColexLe (p + r) (q + r) := add_comm p r ▸ add_comm q r ▸ polyColexLe_add_left r h
/-- Left operand is colexicographically at most `polyColexMax`. -/
theorem polyColexLe_max_left (p q : Polynomial ℕ) : polyColexLe p (polyColexMax p q) := by
  classical unfold polyColexMax; split_ifs with h <;> [exact h; exact polyColexLe_refl p]
/-- Right operand is colexicographically at most `polyColexMax`. -/
theorem polyColexLe_max_right (p q : Polynomial ℕ) : polyColexLe q (polyColexMax p q) := by
  classical unfold polyColexMax
  split_ifs with h <;> [exact polyColexLe_refl q; exact (polyColexLe_total p q).resolve_left h]
/-- `polyColexMax` is the least upper bound under `polyColexLe`. -/
theorem polyColexMax_le {p q r : Polynomial ℕ} (hp : polyColexLe p r) (hq : polyColexLe q r) :
    polyColexLe (polyColexMax p q) r := by
  classical unfold polyColexMax; split_ifs <;> assumption
private theorem polyColexMax_left_comm (p q r : Polynomial ℕ) :
    polyColexMax p (polyColexMax q r) = polyColexMax q (polyColexMax p r) :=
  have h a b := polyColexMax_le (polyColexLe_trans (polyColexLe_max_left a _)
    (polyColexLe_max_right b _)) (polyColexMax_le (polyColexLe_max_left b _)
    (polyColexLe_trans (polyColexLe_max_right a _) (polyColexLe_max_right b _)))
  polyColexLe_antisymm (h p q) (h q p)
private theorem polyColexMax_eq_left {p q : Polynomial ℕ} (h : polyColexLe q p) :
    polyColexMax p q = p :=
  polyColexLe_antisymm (polyColexMax_le (polyColexLe_refl p) h) (polyColexLe_max_left p q)
private theorem polyColexLe_zero (p : Polynomial ℕ) : polyColexLe 0 p := not_lt.mp fun h ↦
  let ⟨_, _, hi⟩ := polyColexLt_iff.mp h; by simp at hi
/-- Well-foundedness of `polyColexLt` on `Polynomial ℕ`. -/
theorem polyColexLt_wellFounded : WellFounded polyColexLt :=
  InvImage.wf polyToColex wellFounded_lt
/-- Every nonempty set in `Polynomial ℕ` has a colexicographic minimum. -/
theorem exists_min_polyColex (S : Set (Polynomial ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ p ∈ S, polyColexLe m p := by
  obtain ⟨m, hmS, hm⟩ := polyColexLt_wellFounded.has_min S hS
  exact ⟨m, hmS, fun p hp ↦ (polyColexLe_total m p).elim id fun hle ↦
    (polyColexLe_iff.mp hle).elim (· ▸ polyColexLe_refl _) fun hlt ↦ (hm p hp hlt).elim⟩
/-- The unique colexicographic minimum of a nonempty set `S : Set (Polynomial ℕ)`. -/
noncomputable def polyMin (S : Set (Polynomial ℕ)) (hS : S.Nonempty) : Polynomial ℕ :=
  Classical.choose (exists_min_polyColex S hS)
/-- `polyMin S hS` belongs to `S`. -/
theorem polyMin_mem (S : Set (Polynomial ℕ)) (hS : S.Nonempty) : polyMin S hS ∈ S :=
  (Classical.choose_spec (exists_min_polyColex S hS)).1
/-- `polyMin S hS` is colexicographically at most every element of `S`. -/
theorem polyMin_le {S : Set (Polynomial ℕ)} (hS : S.Nonempty) {p : Polynomial ℕ} (hp : p ∈ S) :
    polyColexLe (polyMin S hS) p := (Classical.choose_spec (exists_min_polyColex S hS)).2 p hp
/-- Any colexicographically minimal member of `S` equals `polyMin S hS`. -/
theorem polyMin_eq_of_isMin {S : Set (Polynomial ℕ)} {hS : S.Nonempty} {m : Polynomial ℕ}
    (hm : m ∈ S) (hmin : ∀ p ∈ S, polyColexLe m p) : polyMin S hS = m :=
  polyColexLe_antisymm (polyMin_le hS hm) (hmin (polyMin S hS) (polyMin_mem S hS))
/-- Footnote 6 chain: `X^2 < X^2 + X < 2 * X^2 < X^3` colexicographically. -/
theorem footnote6_colex_chain :
    polyColexLt (Polynomial.X ^ 2) (Polynomial.X ^ 2 + Polynomial.X) ∧
      polyColexLt (Polynomial.X ^ 2 + Polynomial.X) (2 * Polynomial.X ^ 2) ∧
      polyColexLt (2 * Polynomial.X ^ 2) (Polynomial.X ^ 3) := by
  have mk {p q : Polynomial ℕ} (i : ℕ) (h1 : ∀ j, i < j → p.coeff j = q.coeff j)
      (h2 : p.coeff i < q.coeff i) : polyColexLt p q := polyColexLt_iff.mpr ⟨i, h1, h2⟩
  refine ⟨mk 1 (fun j hj ↦ ?_) ?_, mk 2 (fun j hj ↦ ?_) ?_, mk 3 (fun j hj ↦ ?_) ?_⟩ <;>
    (simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]; try split_ifs) <;>
      omega
end PolyColexOrder
namespace WiringDiagram
section ClusterTreeNodes
private theorem filter_entr_sum_congr {E₁ E₂ β : Type} {instF₁ : Fintype E₁}
    {instF₂ : Fintype E₂} [AddCommMonoid β] (eqv : E₁ ≃ E₂) (p₁ : E₁ → Prop)
    {instD₁ : DecidablePred p₁} (p₂ : E₂ → Prop) {instD₂ : DecidablePred p₂}
    (hp : ∀ e, p₁ e ↔ p₂ (eqv e)) (f₁ f₂ : _ → β) (hf : ∀ e, f₁ e = f₂ (eqv e)) :
    ∑ e ∈ Finset.univ.filter p₁, f₁ e = ∑ e ∈ Finset.univ.filter p₂, f₂ e := by
  classical
  exact Finset.sum_bij (fun e _ ↦ eqv e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp e).mp (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ eqv.injective h) (fun e he ↦ ⟨eqv.symm e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hp _).mpr (by simpa using (Finset.mem_filter.mp he).2)⟩,
      eqv.apply_symm_apply e⟩) fun e _ ↦ hf e
private theorem branch_pairwise_disjoint_supports {ι : Type} [DecidableEq ι]
    {cs : List (RootedPartitionTree ι)} (hpart : (RootedPartitionTree.branch cs).IsPartition)
    {k₁ k₂ : Fin cs.length} (hne : k₁ ≠ k₂) : Disjoint cs[k₁].support cs[k₂].support :=
  have h := List.pairwise_iff_getElem.mp (RootedPartitionTree.isPartition_branch_iff.mp hpart).2.1
  (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (h k₁.1 k₂.1 k₁.2 k₂.2) fun hlt ↦
    (h k₂.1 k₁.1 k₂.2 k₁.2 hlt).symm
variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)
/-- Links exposed at the root of a cluster subtree. -/
noncomputable def nodeExposedLinks [DecidableEq ι] :
    RootedPartitionTree ι → Finset Φ.Link
  | .leaf i => Φ.interiorLinks {i}
  | .branch cs => Φ.intermediateLinks (RootedPartitionTree.branch cs).support
@[simp] theorem nodeExposedLinks_leaf [DecidableEq ι] (i : ι) :
    Φ.nodeExposedLinks (.leaf i) = Φ.interiorLinks {i} := by unfold nodeExposedLinks; rfl
@[simp] theorem nodeExposedLinks_branch [DecidableEq ι]
    (cs : List (RootedPartitionTree ι)) : Φ.nodeExposedLinks (.branch cs) =
      Φ.intermediateLinks (RootedPartitionTree.branch cs).support := by
  unfold nodeExposedLinks; rfl
/-- Union of exposed link sets across the children `cs` of a branch node. -/
noncomputable def nodeActiveLinks [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) : Finset Φ.Link :=
  cs.foldr (fun c acc ↦ Φ.nodeExposedLinks c ∪ acc) ∅
/-- Membership characterization for `nodeActiveLinks`. -/
theorem mem_nodeActiveLinks_iff [DecidableEq ι] [DecidableEq Φ.Link]
    {cs : List (RootedPartitionTree ι)} {ℓ : Φ.Link} :
    ℓ ∈ Φ.nodeActiveLinks cs ↔ ∃ c ∈ cs, ℓ ∈ Φ.nodeExposedLinks c := by
  rw [nodeActiveLinks]; induction cs with | nil => simp | cons _ _ ih => simp [ih]
/-- Permutation invariance of `nodeActiveLinks`. -/
theorem nodeActiveLinks_perm [DecidableEq ι] [DecidableEq Φ.Link]
    {cs₁ cs₂ : List (RootedPartitionTree ι)} (hperm : cs₁.Perm cs₂) :
    Φ.nodeActiveLinks cs₁ = Φ.nodeActiveLinks cs₂ := by
  ext ℓ; simp only [mem_nodeActiveLinks_iff, hperm.mem_iff]
/-- Pack associated to a cluster subtree: `inner i` at leaf `i`, and
`Φ.intermediatePack C` at a branch with support `C`. -/
@[expose] noncomputable def nodePack [DecidableEq ι] :
    RootedPartitionTree ι → Pack
  | .leaf i => inner i
  | .branch cs => Φ.intermediatePack (RootedPartitionTree.branch cs).support
/-- Every intermediate link of `(branch cs).support` is active at `cs`. -/
theorem intermediateLinks_subset_nodeActiveLinks [DecidableEq ι] [DecidableEq Φ.Link]
    {cs : List (RootedPartitionTree ι)} :
    Φ.intermediateLinks (RootedPartitionTree.branch cs).support ⊆ Φ.nodeActiveLinks cs := by
  intro ℓ hℓ; obtain ⟨hInt, hExt⟩ := Φ.mem_intermediateLinks_iff.mp hℓ
  obtain ⟨i, hi, p, hp⟩ := Φ.mem_interiorLinks_iff.mp hInt
  obtain ⟨c, hc, hic⟩ := RootedPartitionTree.mem_support_branch_iff.mp hi
  refine Φ.mem_nodeActiveLinks_iff.mpr ⟨c, hc, ?_⟩
  cases c with
  | leaf j =>
    rw [RootedPartitionTree.support_leaf, Finset.mem_singleton] at hic; subst hic
    exact (nodeExposedLinks_leaf Φ i).symm ▸ Φ.mem_interiorLinks_iff.mpr ⟨i, by simp, p, hp⟩
  | branch cs' =>
    exact (nodeExposedLinks_branch Φ cs').symm ▸ Φ.mem_intermediateLinks_iff.mpr
      ⟨Φ.mem_interiorLinks_iff.mpr ⟨i, hic, p, hp⟩, Φ.exteriorLinks_subset_of_subset
        (fun _ hv ↦ RootedPartitionTree.mem_support_branch_iff.mpr ⟨_, hc, hv⟩) hExt⟩
/-- Exposed link corresponding to a port of `Φ.nodePack c`. -/
@[expose] noncomputable def nodeExposedLinkOfPort [DecidableEq ι] :
    (c : RootedPartitionTree ι) → (Φ.nodePack c).Port →
      {ℓ : Φ.Link // ℓ ∈ Φ.nodeExposedLinks c}
  | .leaf i, p => ⟨Φ.mapInner i p,
      (nodeExposedLinks_leaf Φ i).symm ▸ Φ.mem_interiorLinks_iff.mpr ⟨i, by simp, p, rfl⟩⟩
  | .branch cs, q => ⟨q.1, (nodeExposedLinks_branch Φ cs).symm ▸ q.2⟩
/-- Surjectivity of `nodeExposedLinkOfPort`. -/
theorem nodeExposedLinkOfPort_surjective [DecidableEq ι]
    (c : RootedPartitionTree ι) {ℓ : Φ.Link} (hℓ : ℓ ∈ Φ.nodeExposedLinks c) :
    ∃ p : (Φ.nodePack c).Port, (Φ.nodeExposedLinkOfPort c p).1 = ℓ := by
  cases c with
  | leaf i =>
    obtain ⟨j, hj, p, hp⟩ := Φ.mem_interiorLinks_iff.mp (nodeExposedLinks_leaf Φ i ▸ hℓ)
    obtain rfl : j = i := Finset.mem_singleton.mp hj; exact ⟨p, hp⟩
  | branch cs => exact ⟨⟨ℓ, nodeExposedLinks_branch Φ cs ▸ hℓ⟩, rfl⟩
/-- Link lower bound compatibility for `nodeExposedLinkOfPort`. -/
theorem nodeExposedLinkOfPort_lo [DecidableEq ι]
    (c : RootedPartitionTree ι) (p : (Φ.nodePack c).Port) :
    Φ.linkLo (Φ.nodeExposedLinkOfPort c p).1 = (Φ.nodePack c).lo p := by
  cases c with | leaf i => exact Φ.linkLo_inner i p | branch _ => rfl
/-- Link upper bound compatibility for `nodeExposedLinkOfPort`. -/
theorem nodeExposedLinkOfPort_hi [DecidableEq ι]
    (c : RootedPartitionTree ι) (p : (Φ.nodePack c).Port) :
    Φ.linkHi (Φ.nodeExposedLinkOfPort c p).1 = (Φ.nodePack c).hi p := by
  cases c with | leaf i => exact Φ.linkHi_inner i p | branch _ => rfl
/-- Link resolution compatibility for `nodeExposedLinkOfPort`. -/
theorem nodeExposedLinkOfPort_res [DecidableEq ι]
    (c : RootedPartitionTree ι) (p : (Φ.nodePack c).Port) :
    Φ.linkRes (Φ.nodeExposedLinkOfPort c p).1 = (Φ.nodePack c).res p := by
  cases c with | leaf i => exact Φ.linkRes_inner i p | branch _ => rfl
/-- Local wiring diagram at an internal branch node `cs` of a partition tree, wiring the child
packs `Φ.nodePack cs[k]` into `Φ.intermediatePack (branch cs).support`. -/
@[expose] noncomputable def nodeDiagram [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) (_hpart : (RootedPartitionTree.branch cs).IsPartition) :
    WiringDiagram (fun k : Fin cs.length ↦ Φ.nodePack cs[k])
      (Φ.intermediatePack (RootedPartitionTree.branch cs).support) where
  Link := {ℓ : Φ.Link // ℓ ∈ Φ.nodeActiveLinks cs}
  mapInner k p := let q := Φ.nodeExposedLinkOfPort cs[k] p
    ⟨q.1, Φ.mem_nodeActiveLinks_iff.mpr ⟨cs[k], List.getElem_mem k.isLt, q.2⟩⟩
  mapOuter q := ⟨q.1, Φ.intermediateLinks_subset_nodeActiveLinks q.2⟩
  surj_inner ℓ := by
    obtain ⟨c, hc, hℓc⟩ := Φ.mem_nodeActiveLinks_iff.mp ℓ.2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨p, hp⟩ := Φ.nodeExposedLinkOfPort_surjective cs[k] hℓc
    exact ⟨⟨⟨k, hk⟩, p⟩, Subtype.ext hp⟩
  linkLo ℓ := Φ.linkLo ℓ.1; linkHi ℓ := Φ.linkHi ℓ.1; linkRes ℓ := Φ.linkRes ℓ.1
  linkLo_inner k p := Φ.nodeExposedLinkOfPort_lo cs[k] p; linkLo_outer _ := rfl
  linkHi_inner k p := Φ.nodeExposedLinkOfPort_hi cs[k] p; linkHi_outer _ := rfl
  linkRes_inner k p := Φ.nodeExposedLinkOfPort_res cs[k] p; linkRes_outer _ := rfl
/-- Naive cost of `Φ.nodeDiagram cs hpart` equals `Φ.linkCost (Φ.nodeActiveLinks cs)`. -/
theorem naiveCost_nodeDiagram [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) (hpart : (RootedPartitionTree.branch cs).IsPartition) :
    (Φ.nodeDiagram cs hpart).naiveCost = Φ.linkCost (Φ.nodeActiveLinks cs) := by
  rw [naiveCost_def, linkCost_def, linkCost_def]
  exact Finset.prod_bij (fun ℓ _ ↦ ℓ.1) (fun ℓ _ ↦ ℓ.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ℓ hℓ ↦ ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Recursive evaluation of a cluster subtree `T` returning an array on `Φ.nodePack T`. -/
noncomputable def evalClusterSubtree [DecidableEq ι] [DecidableEq Φ.Link] {β : Type}
    [CommSemiring β] : (T : RootedPartitionTree ι) → T.IsPartition →
    (∀ i : ι, (inner i).Arr β) → (Φ.nodePack T).Arr β
  | .leaf i, _, A => A i
  | .branch cs, hT, A => (Φ.nodeDiagram cs hT).arrayMul fun k ↦ evalClusterSubtree cs[k]
      ((RootedPartitionTree.isPartition_branch_iff.mp hT).2.2 cs[k] (List.getElem_mem k.2)) A
termination_by T _ _ => sizeOf T
decreasing_by have hlt := List.sizeOf_lt_of_mem (List.getElem_mem k.2); simp_wf; omega
private theorem not_mem_properlyInternal_of_disjoint_interior {A B : Finset ι} (hd : Disjoint A B)
    {ℓ : Φ.Link} (hA : ℓ ∈ Φ.properlyInternalLinks A) (hB : ℓ ∈ Φ.interiorLinks B) : False :=
  let ⟨j, hj, p, hp⟩ := Φ.mem_interiorLinks_iff.mp hB
  (Φ.mem_properlyInternalLinks_iff.mp hA).2
    (Φ.mem_exteriorLinks_iff.mpr (Or.inl ⟨j, Finset.disjoint_right.mp hd hj, p, hp⟩))
private abbrev LinkEntr (L : Finset Φ.Link) : Type :=
  ∀ ℓ : {ℓ : Φ.Link // ℓ ∈ L}, Fin (Φ.linkRes ℓ.1)
private noncomputable def clusterProd {β : Type} [CommSemiring β] (A : ∀ i : ι, (inner i).Arr β)
    (C : Finset ι) (e : Φ.LinkEntr (Φ.interiorLinks C)) : β :=
  ∏ i ∈ C.attach, A i.1 fun p ↦ Fin.cast (Φ.linkRes_inner i.1 p)
    (e ⟨Φ.mapInner i.1 p, Φ.mem_interiorLinks_iff.mpr ⟨i.1, i.2, p, rfl⟩⟩)
private theorem clusterProd_eq_prod_univ {β : Type} [CommSemiring β]
    (A : ∀ i : ι, (inner i).Arr β) (C : Finset ι) (e : Φ.LinkEntr (Φ.interiorLinks C))
    [Fintype {i : ι // i ∈ C}] : Φ.clusterProd A C e =
      ∏ i : {i : ι // i ∈ C}, A i.1 fun p ↦ Fin.cast (Φ.linkRes_inner i.1 p)
        (e ⟨Φ.mapInner i.1 p, Φ.mem_interiorLinks_iff.mpr ⟨i.1, i.2, p, rfl⟩⟩) :=
  Finset.prod_bij (fun i _ ↦ i) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ h)
    (fun i _ ↦ ⟨i, Finset.mem_attach _ _, rfl⟩) fun _ _ ↦ rfl
section NodeEvalHelpers
variable [DecidableEq ι]
private noncomputable def childInternalLinks : RootedPartitionTree ι → Finset Φ.Link
  | .leaf _ => ∅ | .branch cs => Φ.properlyInternalLinks (RootedPartitionTree.branch cs).support
private theorem childInternalLinks_subset_interiorLinks {cs : List (RootedPartitionTree ι)}
    {c : RootedPartitionTree ι} (hc : c ∈ cs) :
    Φ.childInternalLinks c ⊆ Φ.interiorLinks (RootedPartitionTree.branch cs).support := by
  cases c with
  | leaf _ => simp [childInternalLinks]
  | branch _ =>
    exact fun _ hℓ ↦ Φ.interiorLinks_subset_of_subset
      (fun _ hv ↦ RootedPartitionTree.mem_support_branch_iff.mpr ⟨_, hc, hv⟩)
      (Φ.mem_properlyInternalLinks_iff.mp hℓ).1
variable [DecidableEq Φ.Link]
private theorem nodeActiveLinks_subset_interiorLinks (cs : List (RootedPartitionTree ι)) :
    Φ.nodeActiveLinks cs ⊆ Φ.interiorLinks (RootedPartitionTree.branch cs).support := by
  intro ℓ hℓ; obtain ⟨c, hc, hℓc⟩ := Φ.mem_nodeActiveLinks_iff.mp hℓ
  refine Φ.interiorLinks_subset_of_subset
    (fun _ hv ↦ RootedPartitionTree.mem_support_branch_iff.mpr ⟨c, hc, hv⟩) ?_
  cases c with
  | leaf j => simpa using hℓc
  | branch cs' => exact (Φ.mem_intermediateLinks_iff.mp (by simpa using hℓc)).1
private theorem interiorLinks_child_subset {cs : List (RootedPartitionTree ι)}
    {c : RootedPartitionTree ι} (hc : c ∈ cs) {ℓ : Φ.Link}
    (hℓ : ℓ ∈ Φ.interiorLinks c.support) :
    ℓ ∈ Φ.nodeActiveLinks cs ∨ ℓ ∈ Φ.childInternalLinks c := by
  cases c with
  | leaf i => exact Or.inl (Φ.mem_nodeActiveLinks_iff.mpr ⟨.leaf i, hc, by simpa using hℓ⟩)
  | branch cs' =>
    rw [← Φ.properlyInternal_union_intermediate, Finset.mem_union] at hℓ
    exact hℓ.elim Or.inr fun h ↦ Or.inl (Φ.mem_nodeActiveLinks_iff.mpr
      ⟨.branch cs', hc, (nodeExposedLinks_branch Φ cs').symm ▸ h⟩)
private theorem exists_childInternalLinks_of_not_active {cs : List (RootedPartitionTree ι)}
    {ℓ : Φ.Link} (hℓ : ℓ ∈ Φ.interiorLinks (RootedPartitionTree.branch cs).support)
    (hnot : ℓ ∉ Φ.nodeActiveLinks cs) : ∃ k : Fin cs.length, ℓ ∈ Φ.childInternalLinks cs[k] := by
  obtain ⟨i, hi, p, hp⟩ := Φ.mem_interiorLinks_iff.mp hℓ
  obtain ⟨c, hc, hic⟩ := RootedPartitionTree.mem_support_branch_iff.mp hi
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨k, hk⟩, (Φ.interiorLinks_child_subset (List.getElem_mem hk)
    (Φ.mem_interiorLinks_iff.mpr ⟨i, hic, p, hp⟩)).resolve_left hnot⟩
private theorem disjoint_nodeActiveLinks_childInternalLinks {cs : List (RootedPartitionTree ι)}
    (hpart : (RootedPartitionTree.branch cs).IsPartition) (k : Fin cs.length) :
    Disjoint (Φ.nodeActiveLinks cs) (Φ.childInternalLinks cs[k]) := by
  cases hck : cs[k] with
  | leaf _ => exact Finset.disjoint_empty_right _
  | branch cs' =>
    rw [Finset.disjoint_left]; intro ℓ hact hch
    have hch' : ℓ ∈ Φ.properlyInternalLinks cs[k].support := hck ▸ hch
    obtain ⟨c, hc, hℓc⟩ := Φ.mem_nodeActiveLinks_iff.mp hact
    obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hc
    let k'' : Fin cs.length := ⟨k', hk'⟩; change ℓ ∈ Φ.nodeExposedLinks cs[k''] at hℓc
    by_cases hkk' : k = k''
    · subst hkk'; rw [hck, nodeExposedLinks_branch] at hℓc
      exact (Φ.mem_properlyInternalLinks_iff.mp hch').2
        (Φ.mem_intermediateLinks_iff.mp (hck ▸ hℓc)).2
    · refine Φ.not_mem_properlyInternal_of_disjoint_interior
        (branch_pairwise_disjoint_supports hpart hkk') hch' ?_
      cases hck' : cs[k''] with
      | leaf j => rw [hck', nodeExposedLinks_leaf] at hℓc; simpa [hck'] using hℓc
      | branch cs'' => exact (Φ.mem_intermediateLinks_iff.mp (by simpa [hck'] using hℓc)).1
private noncomputable def childEntr (cs : List (RootedPartitionTree ι))
    (e₀ : Φ.LinkEntr (Φ.nodeActiveLinks cs)) {c : RootedPartitionTree ι} (hc : c ∈ cs)
    (f : Φ.LinkEntr (Φ.childInternalLinks c)) : Φ.LinkEntr (Φ.interiorLinks c.support) :=
  fun ℓ ↦ if h : ℓ.1 ∈ Φ.nodeActiveLinks cs then e₀ ⟨ℓ.1, h⟩
    else f ⟨ℓ.1, (Φ.interiorLinks_child_subset hc ℓ.2).resolve_left h⟩
private noncomputable def joinEntr (cs : List (RootedPartitionTree ι))
    (e₀ : Φ.LinkEntr (Φ.nodeActiveLinks cs))
    (F : ∀ k : Fin cs.length, Φ.LinkEntr (Φ.childInternalLinks cs[k])) :
    Φ.LinkEntr (Φ.interiorLinks (RootedPartitionTree.branch cs).support) :=
  fun ℓ ↦ if h : ℓ.1 ∈ Φ.nodeActiveLinks cs then e₀ ⟨ℓ.1, h⟩
    else F (Classical.choose (Φ.exists_childInternalLinks_of_not_active ℓ.2 h))
      ⟨ℓ.1, Classical.choose_spec (Φ.exists_childInternalLinks_of_not_active ℓ.2 h)⟩
private theorem choose_child_eq {cs : List (RootedPartitionTree ι)}
    (hpart : (RootedPartitionTree.branch cs).IsPartition)
    (F : ∀ k : Fin cs.length, Φ.LinkEntr (Φ.childInternalLinks cs[k])) {k : Fin cs.length}
    {ℓ : Φ.Link} (hℓC : ℓ ∈ Φ.interiorLinks (RootedPartitionTree.branch cs).support)
    (hnot : ℓ ∉ Φ.nodeActiveLinks cs) (hch : ℓ ∈ Φ.childInternalLinks cs[k]) :
    F (Classical.choose (Φ.exists_childInternalLinks_of_not_active hℓC hnot))
      ⟨ℓ, Classical.choose_spec (Φ.exists_childInternalLinks_of_not_active hℓC hnot)⟩ =
      F k ⟨ℓ, hch⟩ := by
  have hk : Classical.choose (Φ.exists_childInternalLinks_of_not_active hℓC hnot) = k := by
    by_contra hne
    have hp {c} (hc : ℓ ∈ Φ.childInternalLinks c) : ℓ ∈ Φ.properlyInternalLinks c.support :=
      by cases c with | leaf _ => exact absurd hc (Finset.notMem_empty _) | branch _ => exact hc
    exact Φ.not_mem_properlyInternal_of_disjoint_interior
      (branch_pairwise_disjoint_supports hpart hne)
      (hp (Classical.choose_spec (Φ.exists_childInternalLinks_of_not_active hℓC hnot)))
      (Φ.mem_properlyInternalLinks_iff.mp (hp hch)).1
  subst hk; rfl
private abbrev BranchEvalIH {β : Type} [CommSemiring β]
    (A : ∀ i : ι, (inner i).Arr β) (cs : List (RootedPartitionTree ι)) : Prop :=
  ∀ (cs' : List (RootedPartitionTree ι)) (hcs' : (RootedPartitionTree.branch cs').IsPartition),
    sizeOf (RootedPartitionTree.branch cs') < sizeOf (RootedPartitionTree.branch cs) →
    Φ.evalClusterSubtree (.branch cs') hcs' A =
      (Φ.interiorDiagram (RootedPartitionTree.branch cs').support).arrayMul (fun i ↦ A i.1)
private theorem evalClusterSubtree_child {β : Type} [CommSemiring β]
    {cs : List (RootedPartitionTree ι)} (hpart : (RootedPartitionTree.branch cs).IsPartition)
    (A : ∀ i : ι, (inner i).Arr β) (e₀ : Φ.LinkEntr (Φ.nodeActiveLinks cs))
    (hc_eq : Φ.BranchEvalIH A cs) {c : RootedPartitionTree ι} (hc_mem : c ∈ cs)
    (hc : c.IsPartition) (hsz' : sizeOf c < sizeOf (RootedPartitionTree.branch cs))
    (x : (Φ.nodePack c).Entr) (hx : ∀ p, (x p).val = (e₀ ⟨(Φ.nodeExposedLinkOfPort c p).1,
      Φ.mem_nodeActiveLinks_iff.mpr ⟨c, hc_mem, (Φ.nodeExposedLinkOfPort c p).2⟩⟩).val) :
    Φ.evalClusterSubtree c hc A x = ∑ f : Φ.LinkEntr (Φ.childInternalLinks c),
      Φ.clusterProd A c.support (Φ.childEntr cs e₀ hc_mem f) := by
  classical
  cases c with
  | leaf j =>
    dsimp [nodePack, nodeExposedLinkOfPort] at x hx
    let _ : Unique (Φ.LinkEntr (Φ.childInternalLinks (.leaf j))) := ⟨⟨fun ℓ ↦ absurd ℓ.2
      (Finset.notMem_empty _)⟩, fun _ ↦ funext fun ℓ ↦ absurd ℓ.2 (Finset.notMem_empty _)⟩
    rw [evalClusterSubtree, Fintype.sum_unique, clusterProd, Finset.prod_eq_single ⟨j, by simp⟩
      (fun ⟨i, hi⟩ _ hne ↦ absurd (Subtype.ext (by simpa using hi)) hne)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    congr 1; funext p; refine Fin.ext ?_
    simpa [childEntr, Φ.mem_nodeActiveLinks_iff.mpr ⟨.leaf j, hc_mem,
      (nodeExposedLinks_leaf Φ j).symm ▸ Φ.mem_interiorLinks_iff.mpr ⟨j, by simp, p, rfl⟩⟩]
      using hx p
  | branch cs' =>
    let _ : Fintype {i : ι // i ∈ (RootedPartitionTree.branch cs').support} := Fintype.ofFinite _
    dsimp [nodePack, nodeExposedLinkOfPort] at x hx
    rw [congrFun (hc_eq cs' hc hsz') x, WiringDiagram.arrayMul_apply]; symm
    obtain ⟨k₀, hk₀, hkeq⟩ := List.mem_iff_getElem.mp hc_mem
    have hdisj := hkeq ▸ Φ.disjoint_nodeActiveLinks_childInternalLinks hpart ⟨k₀, hk₀⟩
    refine Finset.sum_bij (fun f _ ↦ Φ.childEntr cs e₀ hc_mem f) ?_ ?_ ?_ fun _ _ ↦
      Φ.clusterProd_eq_prod_univ A _ _
    · intro f _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun q ↦ Fin.ext ?_⟩
      have hact : q.1 ∈ Φ.nodeActiveLinks cs := Φ.mem_nodeActiveLinks_iff.mpr
        ⟨.branch cs', hc_mem, (nodeExposedLinks_branch Φ cs').symm ▸ q.2⟩
      change (Φ.childEntr cs e₀ hc_mem f ⟨q.1, _⟩).val = (x q).val
      dsimp [childEntr]; simp only [hact, ↓reduceDIte]; exact (hx q).symm
    · intro f₁ _ f₂ _ hfeq; funext ℓ
      have h := congrFun hfeq ⟨ℓ.1, (Φ.mem_properlyInternalLinks_iff.mp ℓ.2).1⟩
      dsimp [childEntr] at h; simpa [Finset.disjoint_right.mp hdisj ℓ.2] using h
    · intro e_c he_c; rw [Finset.mem_filter] at he_c
      refine ⟨fun ℓ ↦ e_c ⟨ℓ.1, (Φ.mem_properlyInternalLinks_iff.mp ℓ.2).1⟩, Finset.mem_univ _,
        funext fun ⟨ℓ, hℓ⟩ ↦ Fin.ext ?_⟩
      dsimp [childEntr]
      by_cases hact : ℓ ∈ Φ.nodeActiveLinks cs <;> simp only [hact, ↓reduceDIte]
      have hinter : ℓ ∈ Φ.intermediateLinks (RootedPartitionTree.branch cs').support :=
        (Finset.mem_union.mp (Φ.properlyInternal_union_intermediate _ ▸ hℓ)).resolve_left
          (Finset.disjoint_left.mp hdisj hact)
      exact (hx ⟨ℓ, hinter⟩).symm.trans (congrArg (fun f ↦ (f ⟨ℓ, hinter⟩).val) he_c.2.symm)
private abbrev BranchOutPred (cs : List (RootedPartitionTree ι)) {out : Pack}
    (mapOut : out.Port → Φ.Link) (hact : ∀ q : out.Port, mapOut q ∈ Φ.nodeActiveLinks cs)
    (hres : ∀ q : out.Port, Φ.linkRes (mapOut q) = out.res q) (e' : out.Entr)
    (e : Φ.LinkEntr (Φ.interiorLinks (RootedPartitionTree.branch cs).support)) : Prop :=
  (fun q ↦ Fin.cast (hres q)
    (e ⟨mapOut q, Φ.nodeActiveLinks_subset_interiorLinks cs (hact q)⟩)) = e'
private theorem branch_arrayMul_join {β : Type} [CommSemiring β]
    (cs : List (RootedPartitionTree ι)) (hpart : (RootedPartitionTree.branch cs).IsPartition)
    (A : ∀ i : ι, (inner i).Arr β) {out : Pack}
    (Δ : WiringDiagram (fun k : Fin cs.length ↦ Φ.nodePack cs[k]) out)
    (eqv : Δ.linkPack.Entr ≃ Φ.LinkEntr (Φ.nodeActiveLinks cs)) (mapOut : out.Port → Φ.Link)
    (hact : ∀ q, mapOut q ∈ Φ.nodeActiveLinks cs) (hres : ∀ q, Φ.linkRes (mapOut q) = out.res q)
    (houter : ∀ e₀ q, (Δ.entrOuter (eqv.symm e₀) q).val = (e₀ ⟨mapOut q, hact q⟩).val)
    (hinner : ∀ e₀ k p, (Δ.entrInner k (eqv.symm e₀) p).val =
      (e₀ ⟨(Φ.nodeExposedLinkOfPort cs[k] p).1, Φ.mem_nodeActiveLinks_iff.mpr
        ⟨cs[k], List.getElem_mem k.isLt, (Φ.nodeExposedLinkOfPort cs[k] p).2⟩⟩).val)
    (hc_eq : Φ.BranchEvalIH A cs) (e' : out.Entr)
    {instF : Fintype (Φ.LinkEntr (Φ.interiorLinks (RootedPartitionTree.branch cs).support))}
    {instD : DecidablePred (Φ.BranchOutPred cs mapOut hact hres e')} :
    Δ.arrayMul (fun k ↦ Φ.evalClusterSubtree cs[k] ((RootedPartitionTree.isPartition_branch_iff.mp
      hpart).2.2 cs[k] (List.getElem_mem k.2)) A) e' = ∑ e ∈ Finset.univ.filter
        (Φ.BranchOutPred cs mapOut hact hres e'),
      Φ.clusterProd A (RootedPartitionTree.branch cs).support e := by
  classical
  let hc (k : Fin cs.length) :=
    (RootedPartitionTree.isPartition_branch_iff.mp hpart).2.2 cs[k] (List.getElem_mem k.2)
  rw [Δ.arrayMul_apply]
  refine (filter_entr_sum_congr eqv _
    (fun e₀ ↦ (fun q ↦ Fin.cast (hres q) (e₀ ⟨mapOut q, hact q⟩)) = e') (fun e ↦ by
      simp only [funext_iff, Fin.ext_iff, Fin.val_cast]
      exact forall_congr' fun q ↦ by rw [← houter (eqv e) q, eqv.symm_apply_apply])
    _ (fun e₀ ↦ ∏ k : Fin cs.length, Φ.evalClusterSubtree cs[k] (hc k) A
      (Δ.entrInner k (eqv.symm e₀))) (fun e ↦ by rw [eqv.symm_apply_apply])
    (instF₂ := inferInstance) (instD₂ := inferInstance)).trans ?_
  have hprod (e₀ : Φ.LinkEntr (Φ.nodeActiveLinks cs)) :
      (∏ k : Fin cs.length, Φ.evalClusterSubtree cs[k] (hc k) A (Δ.entrInner k (eqv.symm e₀))) =
      ∑ F ∈ Fintype.piFinset (fun k : Fin cs.length ↦
          (Finset.univ : Finset (Φ.LinkEntr (Φ.childInternalLinks cs[k])))),
        Φ.clusterProd A (RootedPartitionTree.branch cs).support (Φ.joinEntr cs e₀ F) := by
    have hstep (k : Fin cs.length) : Φ.evalClusterSubtree cs[k] (hc k) A
        (Δ.entrInner k (eqv.symm e₀)) = ∑ f : Φ.LinkEntr (Φ.childInternalLinks cs[k]),
          Φ.clusterProd A cs[k].support (Φ.childEntr cs e₀ (List.getElem_mem k.isLt) f) :=
      Φ.evalClusterSubtree_child hpart A e₀ hc_eq (List.getElem_mem k.isLt) (hc k)
        (by have h := List.sizeOf_lt_of_mem (List.getElem_mem k.isLt); simp_wf; omega) _
        (hinner e₀ k)
    simp_rw [hstep, Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    let g (i : ι) : β := if hi : i ∈ (RootedPartitionTree.branch cs).support then
      A i fun p ↦ Fin.cast (Φ.linkRes_inner i p) (Φ.joinEntr cs e₀ F ⟨Φ.mapInner i p,
        Φ.mem_interiorLinks_iff.mpr ⟨i, hi, p, rfl⟩⟩) else 1
    have hsub (k : Fin cs.length) : cs[k].support ⊆ (RootedPartitionTree.branch cs).support :=
      fun _ hv ↦ RootedPartitionTree.mem_support_branch_iff.mpr ⟨cs[k], List.getElem_mem k.2, hv⟩
    have hL (k : Fin cs.length) : Φ.clusterProd A cs[k].support
        (Φ.childEntr cs e₀ (List.getElem_mem k.isLt) (F k)) = ∏ i ∈ cs[k].support, g i := by
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (Finset.prod_attach _ g)
      simp only [g, hsub k i.2, ↓reduceDIte]; congr 1; funext p; refine Fin.ext ?_
      simp only [Fin.val_cast]; let hℓc := Φ.mem_interiorLinks_iff.mpr ⟨i.1, i.2, p, rfl⟩
      dsimp [joinEntr, childEntr]; split_ifs with hact <;> [rfl; exact congrArg Fin.val
        (Φ.choose_child_eq hpart F (Φ.interiorLinks_subset_of_subset (hsub k) hℓc) hact
          ((Φ.interiorLinks_child_subset (List.getElem_mem k.2) hℓc).resolve_left hact)).symm]
    have hsup : (RootedPartitionTree.branch cs).support =
        Finset.univ.biUnion (fun k : Fin cs.length ↦ cs[k].support) := Finset.ext fun i ↦ by
      simp [RootedPartitionTree.mem_support_branch_iff, List.mem_iff_getElem, Fin.exists_iff]
    have hR : (∏ i ∈ (RootedPartitionTree.branch cs).support, g i) =
        Φ.clusterProd A (RootedPartitionTree.branch cs).support (Φ.joinEntr cs e₀ F) :=
      (Finset.prod_attach _ g).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by simp only [g, i.2, ↓reduceDIte])
    simp_rw [hL]; rw [← hR, hsup, Finset.prod_biUnion]
    exact fun k₁ _ k₂ _ hne ↦ branch_pairwise_disjoint_supports hpart hne
  refine ((Finset.sum_congr rfl fun e₀ _ ↦ hprod e₀).trans (Finset.sum_sigma' _ _ _)).trans ?_
  refine Finset.sum_bij (fun p _ ↦ Φ.joinEntr cs p.1 p.2) ?_ ?_ ?_ fun ⟨_, _⟩ _ ↦ rfl
  · rintro ⟨e₀, F⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun q ↦ Fin.ext ?_⟩
    simpa [joinEntr, hact q] using congrArg (fun f ↦ (f q).val) hp.1.2
  · rintro ⟨e₁, F₁⟩ _ ⟨e₂, F₂⟩ _ hjeq
    have he₀ : e₁ = e₂ := funext fun ℓ ↦ by
      simpa [joinEntr, ℓ.2] using
        congrFun hjeq ⟨ℓ.1, Φ.nodeActiveLinks_subset_interiorLinks cs ℓ.2⟩
    subst he₀; congr 1; funext k ℓ
    have hnot :=
      Finset.disjoint_right.mp (Φ.disjoint_nodeActiveLinks_childInternalLinks hpart k) ℓ.2
    have hℓC := Φ.childInternalLinks_subset_interiorLinks (List.getElem_mem k.2) ℓ.2
    simpa [joinEntr, hnot, Φ.choose_child_eq hpart _ hℓC hnot ℓ.2] using congrFun hjeq ⟨ℓ.1, hℓC⟩
  · intro e he; refine ⟨⟨fun ℓ ↦ e ⟨ℓ.1, Φ.nodeActiveLinks_subset_interiorLinks cs ℓ.2⟩,
      fun k ℓ ↦ e ⟨ℓ.1, Φ.childInternalLinks_subset_interiorLinks (List.getElem_mem k.2) ℓ.2⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext fun q ↦ Fin.ext (congrArg (fun f ↦ (f q).val) (Finset.mem_filter.mp he).2)⟩,
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _⟩,
      by funext ⟨ℓ, hℓ⟩; dsimp [joinEntr]; split_ifs <;> rfl⟩
private theorem evalClusterSubtree_branch_eq_interiorDiagram {β : Type} [CommSemiring β]
    (T : RootedPartitionTree ι) : ∀ (cs : List (RootedPartitionTree ι))
      (hcs : (RootedPartitionTree.branch cs).IsPartition) (A : ∀ i : ι, (inner i).Arr β),
      T = .branch cs → Φ.evalClusterSubtree (.branch cs) hcs A =
        (Φ.interiorDiagram (RootedPartitionTree.branch cs).support).arrayMul (fun i ↦ A i.1) := by
  classical induction hsz : sizeOf T using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    intro cs hcs A hEq
    let _ : Fintype {i : ι // i ∈ (RootedPartitionTree.branch cs).support} := Fintype.ofFinite _
    rw [evalClusterSubtree]; funext e'
    rw [(Φ.interiorDiagram (RootedPartitionTree.branch cs).support).arrayMul_apply]
    exact (Φ.branch_arrayMul_join cs hcs A (Φ.nodeDiagram cs hcs)
      ⟨fun e ↦ e, fun e ↦ e, fun _ ↦ rfl, fun _ ↦ rfl⟩ (fun q ↦ q.1)
      (fun q ↦ Φ.intermediateLinks_subset_nodeActiveLinks q.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun cs' hcs' hlt ↦ ih (sizeOf (RootedPartitionTree.branch cs'))
        (hsz ▸ hEq ▸ hlt) (.branch cs') rfl cs' hcs' A rfl) e'
      (instF := inferInstance) (instD := inferInstance)).trans
      (filter_entr_sum_congr ⟨fun e ↦ e, fun e ↦ e, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
        (fun _ ↦ by rfl) _ _ fun e ↦ Φ.clusterProd_eq_prod_univ A _ e)
end NodeEvalHelpers
end ClusterTreeNodes
section ClusterTrees
/-- Flat star cluster tree `.branch [.leaf i₁, ..., .leaf iₖ]` witnessing nonemptiness of
`\Clust(\Phi)` for any nonempty finite index type `ι`. -/
noncomputable def starClusterTree {ι : Type} [Fintype ι] :
    RootedPartitionTree ι := .branch (Finset.univ.toList.map .leaf)
variable {ι : Type} [Fintype ι] {inner : ι → Pack} {outer : Pack}
/-- Predicate defining `\Clust(\Phi)`: non-leaf rooted partition trees with leaf support
`Finset.univ`, so every valid tree has a root multiplication node matching `starClusterTree`. -/
def IsClusterTree [DecidableEq ι] (_ : WiringDiagram inner outer)
    (T : RootedPartitionTree ι) : Prop :=
  (∃ cs, T = .branch cs) ∧ T.IsPartition ∧ T.support = Finset.univ
/-- Characterization of `Φ.IsClusterTree T`. -/
theorem isClusterTree_iff [DecidableEq ι] (Φ : WiringDiagram inner outer)
    (T : RootedPartitionTree ι) :
    Φ.IsClusterTree T ↔ (∃ cs, T = .branch cs) ∧ T.IsPartition ∧ T.support = Finset.univ := by
  unfold IsClusterTree; rfl
/-- The flat star tree `starClusterTree` belongs to `\Clust(\Phi)` when `[Nonempty ι]`. -/
theorem starClusterTree_isClusterTree [DecidableEq ι] [Nonempty ι]
    (Φ : WiringDiagram inner outer) : Φ.IsClusterTree (starClusterTree (ι := ι)) := by
  rw [isClusterTree_iff, starClusterTree, RootedPartitionTree.isPartition_branch_iff]
  refine ⟨⟨_, rfl⟩, ⟨fun h ↦ Finset.univ_nonempty.ne_empty (Finset.toList_eq_nil.mp
      (List.map_eq_nil_iff.mp h)),
    by rw [List.pairwise_map]; exact (Finset.nodup_toList _).imp fun hne ↦ by simp [hne],
    fun c hc ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hc; hi ▸ RootedPartitionTree.isPartition_leaf i⟩,
    by ext i; simp [RootedPartitionTree.mem_support_branch_iff]⟩
/-- Root wiring diagram at the top branch node `cs` of a cluster tree. -/
@[expose] noncomputable def rootNodeDiagram (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] (cs : List (RootedPartitionTree ι))
    (_hpart : (RootedPartitionTree.branch cs).IsPartition)
    (hsup : (RootedPartitionTree.branch cs).support = Finset.univ) :
    WiringDiagram (fun k : Fin cs.length ↦ Φ.nodePack cs[k]) outer where
  Link := {ℓ : Φ.Link // ℓ ∈ Φ.nodeActiveLinks cs}
  mapInner k p := let q := Φ.nodeExposedLinkOfPort cs[k] p
    ⟨q.1, Φ.mem_nodeActiveLinks_iff.mpr ⟨cs[k], List.getElem_mem k.isLt, q.2⟩⟩
  mapOuter p := ⟨Φ.mapOuter p, Φ.intermediateLinks_subset_nodeActiveLinks
    (Φ.mem_intermediateLinks_iff.mpr ⟨let ⟨⟨i, q⟩, hq⟩ := Φ.surj_inner (Φ.mapOuter p)
      Φ.mem_interiorLinks_iff.mpr ⟨i, hsup ▸ Finset.mem_univ i, q, hq⟩,
      Φ.mem_exteriorLinks_iff.mpr (Or.inr ⟨p, rfl⟩)⟩)⟩
  surj_inner ℓ := by
    obtain ⟨c, hc, hℓc⟩ := Φ.mem_nodeActiveLinks_iff.mp ℓ.2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨p, hp⟩ := Φ.nodeExposedLinkOfPort_surjective cs[k] hℓc
    exact ⟨⟨⟨k, hk⟩, p⟩, Subtype.ext hp⟩
  linkLo ℓ := Φ.linkLo ℓ.1; linkHi ℓ := Φ.linkHi ℓ.1; linkRes ℓ := Φ.linkRes ℓ.1
  linkLo_inner k p := Φ.nodeExposedLinkOfPort_lo cs[k] p; linkLo_outer p := Φ.linkLo_outer p
  linkHi_inner k p := Φ.nodeExposedLinkOfPort_hi cs[k] p; linkHi_outer p := Φ.linkHi_outer p
  linkRes_inner k p := Φ.nodeExposedLinkOfPort_res cs[k] p; linkRes_outer p := Φ.linkRes_outer p
/-- Naive cost of `rootNodeDiagram` equals `Φ.linkCost (Φ.nodeActiveLinks cs)`. -/
theorem naiveCost_rootNodeDiagram (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] (cs : List (RootedPartitionTree ι))
    (hpart : (RootedPartitionTree.branch cs).IsPartition)
    (hsup : (RootedPartitionTree.branch cs).support = Finset.univ) :
    (Φ.rootNodeDiagram cs hpart hsup).naiveCost = Φ.linkCost (Φ.nodeActiveLinks cs) := by
  rw [naiveCost_def, linkCost_def, linkCost_def]
  exact Finset.prod_bij (fun ℓ _ ↦ ℓ.1) (fun ℓ _ ↦ ℓ.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ℓ hℓ ↦ ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Evaluate array multiplication recursively along a cluster tree `T ∈ \Clust(\Phi)`. -/
noncomputable def evalClusterTree (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] {β : Type} [CommSemiring β]
    (T : RootedPartitionTree ι) (hT : Φ.IsClusterTree T) (A : ∀ i : ι, (inner i).Arr β) :
    outer.Arr β :=
  match T, hT with
  | .leaf _, h => False.elim (let ⟨⟨_, hc⟩, _⟩ := (Φ.isClusterTree_iff _).mp h; by cases hc)
  | .branch cs, h =>
    have hc := (Φ.isClusterTree_iff (.branch cs)).mp h
    (Φ.rootNodeDiagram cs hc.2.1 hc.2.2).arrayMul fun k ↦ Φ.evalClusterSubtree cs[k]
      ((RootedPartitionTree.isPartition_branch_iff.mp hc.2.1).2.2 cs[k] (List.getElem_mem k.2)) A
/-- Recursive evaluation along any cluster tree `T ∈ \Clust(\Phi)` equals `Φ.arrayMul A`. -/
theorem evalClusterTree_eq_arrayMul (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] {β : Type} [CommSemiring β]
    (T : RootedPartitionTree ι) (hT : Φ.IsClusterTree T) (A : ∀ i : ι, (inner i).Arr β) :
    Φ.evalClusterTree T hT A = Φ.arrayMul A := by
  classical obtain ⟨⟨cs, rfl⟩, hpart, hsup⟩ := (Φ.isClusterTree_iff T).mp hT
  funext e'; dsimp [evalClusterTree]; rw [Φ.arrayMul_apply]
  have hinj ℓ : ℓ ∈ Φ.interiorLinks (RootedPartitionTree.branch cs).support :=
    let ⟨⟨i, p⟩, hp⟩ := Φ.surj_inner ℓ
    Φ.mem_interiorLinks_iff.mpr ⟨i, hsup ▸ Finset.mem_univ i, p, hp⟩
  refine (Φ.branch_arrayMul_join cs hpart A (Φ.rootNodeDiagram cs hpart hsup)
    ⟨fun e ↦ e, fun e ↦ e, fun _ ↦ rfl, fun _ ↦ rfl⟩ Φ.mapOuter
    (fun p ↦ Φ.intermediateLinks_subset_nodeActiveLinks (Φ.mem_intermediateLinks_iff.mpr
      ⟨hinj _, Φ.mem_exteriorLinks_iff.mpr (Or.inr ⟨p, rfl⟩)⟩))
    Φ.linkRes_outer (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun cs' hcs' _ ↦
      Φ.evalClusterSubtree_branch_eq_interiorDiagram (.branch cs') cs' hcs' A rfl)
    e' (instF := inferInstance) (instD := inferInstance)).trans ?_
  let eqv : Φ.LinkEntr (Φ.interiorLinks (RootedPartitionTree.branch cs).support) ≃
      Φ.linkPack.Entr := ⟨fun e ℓ ↦ e ⟨ℓ, hinj ℓ⟩, fun e ℓ ↦ e ℓ.1,
    fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  refine filter_entr_sum_congr eqv _ _ (fun _ ↦ by rfl) _ _ fun e ↦ ?_
  exact Finset.prod_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i _ ↦ ⟨⟨i, hsup ▸ Finset.mem_univ i⟩, Finset.mem_attach _ _, rfl⟩) fun _ _ ↦ rfl
end ClusterTrees
section CostPolynomials
variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)
/-- Serial cost polynomial `\Cost_T ∈ ℕ[r]` summing `r^{|nodeActiveLinks cs|}`. -/
noncomputable def serialCostPoly [DecidableEq ι] [DecidableEq Φ.Link] :
    RootedPartitionTree ι → Polynomial ℕ
  | .leaf _ => 0
  | .branch cs =>
      Polynomial.X ^ (Φ.nodeActiveLinks cs).card + (cs.attach.map fun c ↦ serialCostPoly c.1).sum
termination_by T => sizeOf T decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega
@[simp] theorem serialCostPoly_leaf [DecidableEq ι] [DecidableEq Φ.Link] (i : ι) :
    Φ.serialCostPoly (.leaf i) = 0 := by rw [serialCostPoly]
theorem serialCostPoly_branch [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) : Φ.serialCostPoly (.branch cs) =
      Polynomial.X ^ (Φ.nodeActiveLinks cs).card + (cs.map Φ.serialCostPoly).sum := by
  rw [serialCostPoly, List.attach_map_val]
/-- Parallel cost polynomial `\PCost_T ∈ ℕ[r]` using colexicographic maximum over children. -/
noncomputable def parallelCostPoly [DecidableEq ι] [DecidableEq Φ.Link] :
    RootedPartitionTree ι → Polynomial ℕ
  | .leaf _ => 0
  | .branch cs => Polynomial.X ^ (Φ.nodeActiveLinks cs).card +
      cs.attach.foldr (fun c acc ↦ polyColexMax (parallelCostPoly c.1) acc) 0
termination_by T => sizeOf T decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega
@[simp] theorem parallelCostPoly_leaf [DecidableEq ι] [DecidableEq Φ.Link] (i : ι) :
    Φ.parallelCostPoly (.leaf i) = 0 := by rw [parallelCostPoly]
theorem parallelCostPoly_branch [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) : Φ.parallelCostPoly (.branch cs) =
      Polynomial.X ^ (Φ.nodeActiveLinks cs).card +
        cs.foldr (fun c acc ↦ polyColexMax (Φ.parallelCostPoly c) acc) 0 := by
  rw [parallelCostPoly, List.foldr_attach
    (f := fun c acc ↦ polyColexMax (Φ.parallelCostPoly c) acc) (b := 0)]
/-- Permutation invariance of `serialCostPoly` at a branch node. -/
theorem serialCostPoly_perm [DecidableEq ι] [DecidableEq Φ.Link]
    {cs₁ cs₂ : List (RootedPartitionTree ι)} (hperm : cs₁.Perm cs₂) :
    Φ.serialCostPoly (.branch cs₁) = Φ.serialCostPoly (.branch cs₂) := by
  rw [serialCostPoly_branch, serialCostPoly_branch, Φ.nodeActiveLinks_perm hperm,
    (hperm.map Φ.serialCostPoly).sum_eq]
/-- Permutation invariance of `parallelCostPoly` at a branch node. -/
theorem parallelCostPoly_perm [DecidableEq ι] [DecidableEq Φ.Link]
    {cs₁ cs₂ : List (RootedPartitionTree ι)} (hperm : cs₁.Perm cs₂) :
    Φ.parallelCostPoly (.branch cs₁) = Φ.parallelCostPoly (.branch cs₂) := by
  rw [parallelCostPoly_branch, parallelCostPoly_branch, Φ.nodeActiveLinks_perm hperm]; congr 1
  induction hperm with
  | nil => rfl | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.foldr_cons]; exact polyColexMax_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Actual serial runtime of executing array multiplication along a cluster tree `T`. -/
noncomputable def serialRuntime [DecidableEq ι] [DecidableEq Φ.Link] :
    RootedPartitionTree ι → ℕ
  | .leaf _ => 0
  | .branch cs =>
      Φ.linkCost (Φ.nodeActiveLinks cs) + (cs.attach.map fun c ↦ serialRuntime c.1).sum
termination_by T => sizeOf T decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega
@[simp] theorem serialRuntime_leaf [DecidableEq ι] [DecidableEq Φ.Link] (i : ι) :
    Φ.serialRuntime (.leaf i) = 0 := by rw [serialRuntime]
theorem serialRuntime_branch [DecidableEq ι] [DecidableEq Φ.Link]
    (cs : List (RootedPartitionTree ι)) : Φ.serialRuntime (.branch cs) =
      Φ.linkCost (Φ.nodeActiveLinks cs) + (cs.map Φ.serialRuntime).sum := by
  rw [serialRuntime, List.attach_map_val]
/-- Under constant link resolution `r₀`, `Φ.serialRuntime T = (Φ.serialCostPoly T).eval r₀`. -/
theorem serialRuntime_eq_eval_serialCostPoly [DecidableEq ι] [DecidableEq Φ.Link]
    {r₀ : ℕ} (hr : ∀ ℓ, Φ.linkRes ℓ = r₀) (T : RootedPartitionTree ι) :
    Φ.serialRuntime T = (Φ.serialCostPoly T).eval r₀ := by match T with
  | .leaf _ => simp
  | .branch cs =>
    rw [serialRuntime_branch, serialCostPoly_branch, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Φ.linkCost_const (fun ℓ _ ↦ hr ℓ), Polynomial.eval_listSum, List.map_map]
    exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun c hc ↦
      have hlt := List.sizeOf_lt_of_mem hc; serialRuntime_eq_eval_serialCostPoly hr c))
termination_by sizeOf T
private theorem nodeActiveLinks_leaf_unique [Unique ι] [DecidableEq ι] [DecidableEq Φ.Link]
    (i : ι) : Φ.nodeActiveLinks [.leaf i] = Finset.univ := by
  ext ℓ; simp only [Finset.mem_univ, iff_true]; rw [mem_nodeActiveLinks_iff]
  refine ⟨.leaf i, List.mem_singleton.mpr rfl, ?_⟩
  obtain ⟨⟨j, p⟩, hp⟩ := Φ.surj_inner ℓ; obtain rfl := Subsingleton.elim j i
  exact (nodeExposedLinks_leaf Φ j).symm ▸ Φ.mem_interiorLinks_iff.mpr ⟨j, by simp, p, hp⟩
private theorem unique_branch_cost_ge [Unique ι] [DecidableEq ι] [DecidableEq Φ.Link]
    (T : RootedPartitionTree ι) (hb : ∃ cs, T = .branch cs) (hpart : T.IsPartition) :
    polyColexLe (Polynomial.X ^ Fintype.card Φ.Link) (Φ.serialCostPoly T) ∧
      polyColexLe (Polynomial.X ^ Fintype.card Φ.Link) (Φ.parallelCostPoly T) := by
  induction hsz : sizeOf T using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨cs, rfl⟩ := hb
    obtain ⟨hne, hpw, hch⟩ := RootedPartitionTree.isPartition_branch_iff.mp hpart
    rcases cs with _ | ⟨c, cs'⟩
    · exact absurd rfl hne
    · have hnil : cs' = [] := by
        rcases cs' with _ | ⟨c₂, _⟩
        · rfl
        · exfalso
          obtain ⟨x₁, hx₁⟩ := (hch c (by simp)).support_nonempty
          obtain ⟨x₂, hx₂⟩ := (hch c₂ (by simp)).support_nonempty
          have hdisj := (List.pairwise_cons.mp hpw).1 c₂ (by simp)
          exact Finset.disjoint_left.mp hdisj hx₁ (Subsingleton.elim x₁ x₂ ▸ hx₂)
      subst hnil
      have hcpart := hch c (by simp)
      cases c with
      | leaf i =>
        rw [serialCostPoly_branch, parallelCostPoly_branch, nodeActiveLinks_leaf_unique]
        simp only [Finset.card_univ, List.map_cons, List.map_nil, serialCostPoly_leaf,
          List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil,
          parallelCostPoly_leaf, polyColexMax_eq_left (polyColexLe_zero _)]
        exact ⟨polyColexLe_refl _, polyColexLe_refl _⟩
      | branch cs'' =>
        have hlt : sizeOf (RootedPartitionTree.branch cs'') < n := by
          have hmem := List.sizeOf_lt_of_mem (List.mem_singleton.mpr rfl :
            RootedPartitionTree.branch cs'' ∈ [RootedPartitionTree.branch cs''])
          rw [← hsz]
          change sizeOf (RootedPartitionTree.branch cs'') <
            1 + sizeOf [RootedPartitionTree.branch cs'']
          omega
        obtain ⟨ihs, ihp⟩ := ih _ hlt (.branch cs'') ⟨cs'', rfl⟩ hcpart rfl
        have hle_s : polyColexLe (Φ.serialCostPoly (.branch cs''))
            (Φ.serialCostPoly (.branch [.branch cs''])) := by
          rw [Φ.serialCostPoly_branch [.branch cs'']]
          simpa using polyColexLe_add_right (Φ.serialCostPoly (.branch cs''))
            (polyColexLe_zero _)
        have hle_p : polyColexLe (Φ.parallelCostPoly (.branch cs''))
            (Φ.parallelCostPoly (.branch [.branch cs''])) := by
          rw [Φ.parallelCostPoly_branch [.branch cs'']]
          have hmax := polyColexLe_max_left (Φ.parallelCostPoly (.branch cs'')) 0
          have hadd := polyColexLe_add_right
            (polyColexMax (Φ.parallelCostPoly (.branch cs'')) 0)
            (polyColexLe_zero (Polynomial.X ^ (Φ.nodeActiveLinks [.branch cs'']).card))
          rw [zero_add] at hadd
          exact polyColexLe_trans hmax (by simpa using hadd)
        exact ⟨polyColexLe_trans ihs hle_s, polyColexLe_trans ihp hle_p⟩
end CostPolynomials
section OptimalClusterPolynomials
variable {ι : Type} [Fintype ι] {inner : ι → Pack} {outer : Pack}
/-- The cluster polynomial `\Cost_\Phi = \min_{T ∈ \Clust(\Phi)} \Cost_T` under colex order. -/
noncomputable def clusterCostPoly (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] [Nonempty ι] : Polynomial ℕ :=
  polyMin {p | ∃ T : RootedPartitionTree ι, Φ.IsClusterTree T ∧ Φ.serialCostPoly T = p}
    ⟨Φ.serialCostPoly (starClusterTree (ι := ι)), _, Φ.starClusterTree_isClusterTree, rfl⟩
/-- The parallel cluster polynomial `\PCost_\Phi = \min_{T ∈ \Clust(\Phi)} \PCost_T`. -/
noncomputable def parallelClusterCostPoly (Φ : WiringDiagram inner outer)
    [DecidableEq ι] [DecidableEq Φ.Link] [Nonempty ι] : Polynomial ℕ :=
  polyMin {p | ∃ T : RootedPartitionTree ι, Φ.IsClusterTree T ∧ Φ.parallelCostPoly T = p}
    ⟨Φ.parallelCostPoly (starClusterTree (ι := ι)), _, Φ.starClusterTree_isClusterTree, rfl⟩
/-- `Φ.clusterCostPoly` is colexicographically at most `Φ.serialCostPoly T`. -/
theorem clusterCostPoly_le (Φ : WiringDiagram inner outer) [DecidableEq ι] [DecidableEq Φ.Link]
    [Nonempty ι] {T : RootedPartitionTree ι} (hT : Φ.IsClusterTree T) :
    polyColexLe Φ.clusterCostPoly (Φ.serialCostPoly T) := polyMin_le _ ⟨T, hT, rfl⟩
/-- There exists a cluster tree `T ∈ \Clust(\Phi)` achieving `Φ.clusterCostPoly`. -/
theorem exists_tree_serialCostPoly_eq (Φ : WiringDiagram inner outer) [DecidableEq ι]
    [DecidableEq Φ.Link] [Nonempty ι] :
    ∃ T : RootedPartitionTree ι, Φ.IsClusterTree T ∧ Φ.serialCostPoly T = Φ.clusterCostPoly :=
  polyMin_mem {p | ∃ T : RootedPartitionTree ι, Φ.IsClusterTree T ∧ Φ.serialCostPoly T = p} _
/-- `Φ.parallelClusterCostPoly` is colexicographically at most `Φ.parallelCostPoly T`. -/
theorem parallelClusterCostPoly_le (Φ : WiringDiagram inner outer) [DecidableEq ι]
    [DecidableEq Φ.Link] [Nonempty ι] {T : RootedPartitionTree ι} (hT : Φ.IsClusterTree T) :
    polyColexLe Φ.parallelClusterCostPoly (Φ.parallelCostPoly T) := polyMin_le _ ⟨T, hT, rfl⟩
/-- There exists a cluster tree `T ∈ \Clust(\Phi)` achieving `Φ.parallelClusterCostPoly`. -/
theorem exists_tree_parallelCostPoly_eq (Φ : WiringDiagram inner outer) [DecidableEq ι]
    [DecidableEq Φ.Link] [Nonempty ι] : ∃ T : RootedPartitionTree ι,
      Φ.IsClusterTree T ∧ Φ.parallelCostPoly T = Φ.parallelClusterCostPoly :=
  polyMin_mem {p | ∃ T : RootedPartitionTree ι, Φ.IsClusterTree T ∧ Φ.parallelCostPoly T = p} _
/-- Every valid cluster tree `T ∈ \Clust(\Phi)` has nonzero serial cost polynomial. -/
theorem serialCostPoly_ne_zero_of_isClusterTree (Φ : WiringDiagram inner outer) [DecidableEq ι]
    [DecidableEq Φ.Link] {T : RootedPartitionTree ι} (hT : Φ.IsClusterTree T) :
    Φ.serialCostPoly T ≠ 0 := by
  obtain ⟨⟨cs, rfl⟩, _, _⟩ := (Φ.isClusterTree_iff T).mp hT
  rw [serialCostPoly_branch]; intro h0
  have hc := congrArg (fun p : Polynomial ℕ ↦ p.coeff (Φ.nodeActiveLinks cs).card) h0
  simp [Polynomial.coeff_X_pow] at hc
/-- Every valid cluster tree `T ∈ \Clust(\Phi)` has nonzero parallel cost polynomial. -/
theorem parallelCostPoly_ne_zero_of_isClusterTree (Φ : WiringDiagram inner outer) [DecidableEq ι]
    [DecidableEq Φ.Link] {T : RootedPartitionTree ι} (hT : Φ.IsClusterTree T) :
    Φ.parallelCostPoly T ≠ 0 := by
  obtain ⟨⟨cs, rfl⟩, _, _⟩ := (Φ.isClusterTree_iff T).mp hT
  rw [parallelCostPoly_branch]; intro h0
  have hc := congrArg (fun p : Polynomial ℕ ↦ p.coeff (Φ.nodeActiveLinks cs).card) h0
  simp [Polynomial.coeff_X_pow] at hc
private theorem starClusterTree_cost_unique [Unique ι] [DecidableEq ι]
    (Φ : WiringDiagram inner outer) [DecidableEq Φ.Link] :
    Φ.serialCostPoly (starClusterTree (ι := ι)) = Polynomial.X ^ Fintype.card Φ.Link ∧
      Φ.parallelCostPoly (starClusterTree (ι := ι)) = Polynomial.X ^ Fintype.card Φ.Link := by
  have hstar : (starClusterTree (ι := ι)) = .branch [.leaf default] := by
    simp [starClusterTree, Finset.univ_unique]
  rw [hstar, serialCostPoly_branch, parallelCostPoly_branch, Φ.nodeActiveLinks_leaf_unique]
  simp [polyColexMax_eq_left (polyColexLe_zero _)]
/-- For any 1-pack wiring diagram (`[Unique ι]`), `Φ.clusterCostPoly = X ^ |Φ.Link|`. -/
theorem clusterCostPoly_eq_X_pow_of_unique [Unique ι] [DecidableEq ι]
    (Φ : WiringDiagram inner outer) [DecidableEq Φ.Link] :
    Φ.clusterCostPoly = Polynomial.X ^ Fintype.card Φ.Link := by
  refine polyMin_eq_of_isMin ⟨starClusterTree, Φ.starClusterTree_isClusterTree,
    (starClusterTree_cost_unique Φ).1⟩ ?_
  rintro p ⟨T, hT, rfl⟩
  obtain ⟨hb, hp, _⟩ := (Φ.isClusterTree_iff T).mp hT
  exact (Φ.unique_branch_cost_ge T hb hp).1
/-- For any 1-pack wiring diagram (`[Unique ι]`), `Φ.parallelClusterCostPoly = X ^ |Φ.Link|`. -/
theorem parallelClusterCostPoly_eq_X_pow_of_unique [Unique ι] [DecidableEq ι]
    (Φ : WiringDiagram inner outer) [DecidableEq Φ.Link] :
    Φ.parallelClusterCostPoly = Polynomial.X ^ Fintype.card Φ.Link := by
  refine polyMin_eq_of_isMin ⟨starClusterTree, Φ.starClusterTree_isClusterTree,
    (starClusterTree_cost_unique Φ).2⟩ ?_
  rintro p ⟨T, hT, rfl⟩
  obtain ⟨hb, hp, _⟩ := (Φ.isClusterTree_iff T).mp hT
  exact (Φ.unique_branch_cost_ge T hb hp).2
/-- Non-degeneracy check at `n = 1`: `traceDiagram` has `clusterCostPoly = parallelClusterCostPoly =
X`, matching `naiveCost = n` at resolution `n`. -/
theorem clusterCostPoly_traceDiagram (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    let Φ := traceDiagram lo hi hle n hn
    ∀ [DecidableEq Φ.Link],
      Φ.clusterCostPoly = Polynomial.X ∧ Φ.parallelClusterCostPoly = Polynomial.X := by
  intro Φ _; rw [clusterCostPoly_eq_X_pow_of_unique, parallelClusterCostPoly_eq_X_pow_of_unique]
  have hc : Fintype.card Φ.Link = 1 := by
    rw [@Fintype.card_eq_nat_card _ Φ.instFintypeLink]; exact Nat.card_fin 1
  rw [hc, pow_one]; exact ⟨rfl, rfl⟩
end OptimalClusterPolynomials
end WiringDiagram
section SevenPackExample
/-- Family of seven inner packs `A..G` (`Fin 7`) for the Section 3.5.1 cluster tree example. -/
@[expose] def sevenPackInner (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) : Fin 7 → Pack :=
  fun i ↦
  { Port := Fin (match i.1 with | 0 | 1 | 6 => 2 | _ => 3)
    lo _ := lo, hi _ := hi, lo_le_hi _ := hle, res _ := r, two_le_res _ := hr }
/-- 3-port outer pack for the Section 3.5.1 7-pack wiring diagram. -/
@[expose] def sevenPackOuter (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) : Pack where
  Port := Fin 3; lo _ := lo; hi _ := hi; lo_le_hi _ := hle; res _ := r; two_le_res _ := hr
/-- Wiring diagram on 7 inner packs and 10 links from Section 3.5.1 (`Example`). -/
@[expose] def sevenPackDiagram (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    WiringDiagram (sevenPackInner lo hi hle r hr) (sevenPackOuter lo hi hle r hr) where
  Link := Fin 10
  mapInner i p := match i.1 with
    | 0 => if p.1 = 0 then 0 else 2 | 1 => if p.1 = 0 then 1 else 2
    | 2 => match p.1 with | 0 => 2 | 1 => 3 | _ => 4
    | 3 => match p.1 with | 0 => 3 | 1 => 4 | _ => 5
    | 4 => match p.1 with | 0 => 7 | 1 => 8 | _ => 9
    | 5 => match p.1 with | 0 => 6 | 1 => 7 | _ => 8
    | _ => if p.1 = 0 then 5 else 6
  mapOuter p := match p.1 with | 0 => 0 | 1 => 1 | _ => 9
  surj_inner ℓ := by fin_cases ℓ <;> first
    | exact ⟨⟨0, 0, by decide⟩, rfl⟩ | exact ⟨⟨1, 0, by decide⟩, rfl⟩
    | exact ⟨⟨0, 1, by decide⟩, rfl⟩ | exact ⟨⟨2, 1, by decide⟩, rfl⟩
    | exact ⟨⟨2, 2, by decide⟩, rfl⟩ | exact ⟨⟨3, 2, by decide⟩, rfl⟩
    | exact ⟨⟨5, 0, by decide⟩, rfl⟩ | exact ⟨⟨4, 0, by decide⟩, rfl⟩
    | exact ⟨⟨4, 1, by decide⟩, rfl⟩ | exact ⟨⟨4, 2, by decide⟩, rfl⟩
  linkLo _ := lo; linkHi _ := hi; linkRes _ := r
  linkLo_inner _ _ := rfl; linkLo_outer _ := rfl; linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl; linkRes_inner _ _ := rfl; linkRes_outer _ := rfl
/-- Canonical `DecidableEq` instance on `(sevenPackDiagram lo hi hle r hr).Link`. -/
scoped instance instDecidableEqSevenPackLink (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    DecidableEq (sevenPackDiagram lo hi hle r hr).Link := inferInstanceAs (DecidableEq (Fin 10))
/-- The explicit cluster tree `T = {{A, B, C}, {{{E, F}, G}, D}}` from Section 3.5.1. -/
def sevenPackPaperTree : RootedPartitionTree (Fin 7) :=
  .branch [.branch [.leaf 0, .leaf 1, .leaf 2],
    .branch [.branch [.branch [.leaf 4, .leaf 5], .leaf 6], .leaf 3]]
private def sevenPackInnerLinks : Fin 7 → Finset (Fin 10)
  | 0 => {0, 2} | 1 => {1, 2} | 2 => {2, 3, 4} | 3 => {3, 4, 5}
  | 4 => {7, 8, 9} | 5 => {6, 7, 8} | 6 => {5, 6}
private def sevenPackExposed : RootedPartitionTree (Fin 7) → Finset (Fin 10)
  | .leaf i => sevenPackInnerLinks i
  | .branch cs => let C := (RootedPartitionTree.branch cs).support; C.biUnion sevenPackInnerLinks
      ∩ ((Finset.univ.filter (· ∉ C)).biUnion sevenPackInnerLinks ∪ {0, 1, 9})
private theorem sevenPack_active_card (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r)
    (cs : List (RootedPartitionTree (Fin 7))) {n : ℕ}
    (hcard : (cs.foldr (fun c acc ↦ sevenPackExposed c ∪ acc) ∅).card = n) :
    ((sevenPackDiagram lo hi hle r hr).nodeActiveLinks cs).card = n := by
  let ofF : Fin 10 → (sevenPackDiagram lo hi hle r hr).Link := id
  let toF : (sevenPackDiagram lo hi hle r hr).Link → Fin 10 := id
  have hexp (c : RootedPartitionTree (Fin 7)) (ℓ : Fin 10) :
      ofF ℓ ∈ (sevenPackDiagram lo hi hle r hr).nodeExposedLinks c ↔ ℓ ∈ sevenPackExposed c := by
    have hi (i : Fin 7) : (∃ p, (sevenPackDiagram 0 0 le_rfl 2 le_rfl).mapInner i p = ℓ) ↔
        ℓ ∈ sevenPackInnerLinks i := by
      dsimp [sevenPackDiagram, sevenPackInner]; fin_cases i <;> fin_cases ℓ <;> decide
    have ho : (∃ p, (sevenPackDiagram 0 0 le_rfl 2 le_rfl).mapOuter p = ℓ) ↔
        ℓ ∈ ({0, 1, 9} : Finset (Fin 10)) := by
      dsimp [sevenPackDiagram, sevenPackOuter]; fin_cases ℓ <;> decide
    dsimp [sevenPackDiagram, sevenPackInner, sevenPackOuter] at hi ho
    cases c with
    | leaf j =>
      rw [WiringDiagram.nodeExposedLinks_leaf, WiringDiagram.mem_interiorLinks_iff]
      dsimp [sevenPackDiagram, sevenPackInner, ofF]
      simpa [Finset.mem_singleton, exists_eq_left, sevenPackExposed] using hi j
    | branch cs' =>
      rw [WiringDiagram.nodeExposedLinks_branch, WiringDiagram.mem_intermediateLinks_iff,
        WiringDiagram.mem_interiorLinks_iff, WiringDiagram.mem_exteriorLinks_iff]
      dsimp [sevenPackDiagram, sevenPackInner, sevenPackOuter, ofF]
      simp only [sevenPackExposed, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ hi i)
        (or_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ hi i) ho)
  have hmem (ℓ : Fin 10) : ofF ℓ ∈ (sevenPackDiagram lo hi hle r hr).nodeActiveLinks cs ↔
      ℓ ∈ cs.foldr (fun c acc ↦ sevenPackExposed c ∪ acc) ∅ := by
    clear hcard; rw [WiringDiagram.mem_nodeActiveLinks_iff]
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.mem_cons, exists_eq_or_imp, List.foldr_cons, Finset.mem_union]
      exact or_congr (hexp c ℓ) ih
  exact (Finset.card_bij (fun ℓ _ ↦ toF ℓ) (fun ℓ hℓ ↦ (hmem (toF ℓ)).mp hℓ)
    (fun _ _ _ _ h ↦ h) (fun ℓ hℓ ↦ ⟨ofF ℓ, (hmem ℓ).mpr hℓ, rfl⟩)).trans hcard
/-- `sevenPackPaperTree` is a valid cluster tree for `sevenPackDiagram`. -/
theorem sevenPackPaperTree_isClusterTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).IsClusterTree sevenPackPaperTree := by
  refine (WiringDiagram.isClusterTree_iff _ _).mpr ⟨⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp only [sevenPackPaperTree, RootedPartitionTree.isPartition_branch_iff,
      RootedPartitionTree.isPartition_leaf, RootedPartitionTree.support_branch,
      RootedPartitionTree.support_leaf, Finset.disjoint_iff_inter_eq_empty, List.pairwise_cons,
      List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, List.forall_mem_cons,
      List.foldr_cons, List.foldr_nil, ne_eq, not_false_eq_true, reduceCtorEq, and_true,
      true_and] <;> decide
private theorem sevenPack_node_cards (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    let Φ := sevenPackDiagram lo hi hle r hr
    (Φ.nodeActiveLinks [.branch [.leaf 0, .leaf 1, .leaf 2],
      .branch [.branch [.branch [.leaf 4, .leaf 5], .leaf 6], .leaf 3]]).card = 5 ∧
    (Φ.nodeActiveLinks [.leaf 0, .leaf 1, .leaf 2]).card = 5 ∧
    (Φ.nodeActiveLinks [.branch [.branch [.leaf 4, .leaf 5], .leaf 6], .leaf 3]).card = 4 ∧
    (Φ.nodeActiveLinks [.branch [.leaf 4, .leaf 5], .leaf 6]).card = 3 ∧
    (Φ.nodeActiveLinks [.leaf 4, .leaf 5]).card = 4 := by
  refine ⟨sevenPack_active_card _ _ _ _ _ _ ?_, sevenPack_active_card _ _ _ _ _ _ ?_,
    sevenPack_active_card _ _ _ _ _ _ ?_, sevenPack_active_card _ _ _ _ _ _ ?_,
    sevenPack_active_card _ _ _ _ _ _ ?_⟩ <;> simp only [List.foldr_cons, List.foldr_nil,
      sevenPackExposed, RootedPartitionTree.support_branch,
      RootedPartitionTree.support_leaf] <;> decide
/-- Serial cost polynomial of `sevenPackPaperTree` is `2 * X ^ 5 + 2 * X ^ 4 + X ^ 3`. -/
theorem serialCostPoly_sevenPackPaperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackPaperTree =
      2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sevenPack_node_cards lo hi hle r hr
  simp only [sevenPackPaperTree, WiringDiagram.serialCostPoly_branch,
    WiringDiagram.serialCostPoly_leaf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h1, h2, h3, h4, h5]; ring
/-- Parallel cost polynomial of `sevenPackPaperTree` is `2 * X ^ 5`. -/
theorem parallelCostPoly_sevenPackPaperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackPaperTree =
      2 * Polynomial.X ^ 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sevenPack_node_cards lo hi hle r hr
  simp only [sevenPackPaperTree, WiringDiagram.parallelCostPoly_branch,
    WiringDiagram.parallelCostPoly_leaf, List.foldr_cons, List.foldr_nil, h1, h2, h3, h4, h5,
    polyColexMax_eq_left (polyColexLe_zero _)]
  rw [polyColexMax_eq_left (polyColexLe_iff.mpr (Or.inr (polyColexLt_iff.mpr ⟨5, fun j hj ↦ by
    simp [Polynomial.coeff_X_pow]; split_ifs <;> omega,
    by simp [Polynomial.coeff_X_pow]⟩)))]; ring
end SevenPackExample

end Papers.arxiv_1609_00061
