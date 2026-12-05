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

public import «Papers».arxiv_1609_00061.ClusterTrees

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Cluster Trees for the Section 3.5.1 Seven-Pack Example

Formalizes the exact global optima and optimality counterexample for the 7-pack wiring diagram
`\label{sec:clustering}` (`Example` at lines 808--887) of Spivak, Dobson, Kumari, and Wu
(`arXiv:1609.00061v2`), refuting the minimality claim at line 886 for
`T = {{A, B, C}, {{{E, F}, G}, D}}`.

## Main declarations

- `Papers.arxiv_1609_00061.sevenPackBetterTree`: improved cluster tree
  `{A, B, {{C, D}, {{E, F}, G}}}` (`3 * X^4 + 2 * X^3` serial, `2 * X^4 + 2 * X^3` parallel).
- `Papers.arxiv_1609_00061.sevenPackBinaryTree`: binary alternative
  `{{A, B}, {{C, D}, {{E, F}, G}}}` (`3 * X^4 + 3 * X^3` serial, `2 * X^4 + 2 * X^3` parallel).
- `Papers.arxiv_1609_00061.serialCostPoly_sevenPackBetterTree_lt_paperTree`,
  `Papers.arxiv_1609_00061.parallelCostPoly_sevenPackBetterTree_lt_paperTree`,
  `Papers.arxiv_1609_00061.sevenPack_clusterCostPoly_ne_paperTree`,
  `Papers.arxiv_1609_00061.sevenPack_parallelClusterCostPoly_ne_paperTree`: counterexamples to
  line 886 minimality of `sevenPackPaperTree`.
- `Papers.arxiv_1609_00061.sevenPack_clusterCostPoly_eq`,
  `Papers.arxiv_1609_00061.sevenPack_parallelClusterCostPoly_eq`: exact global serial and
  parallel cluster cost polynomials of `sevenPackDiagram`.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - Section 3.5.1 Example (L808--887): `sevenPackBetterTree`, `sevenPackBinaryTree`,
    `sevenPack_clusterCostPoly_eq`, `sevenPack_parallelClusterCostPoly_eq`.

## Formalization notes

Refutes the line 886 claim that `\Cost_\Phi = 2r^5 + 2r^4 + r^3` and `\PCost_\Phi = 2r^5` for
the 7-pack diagram `sevenPackDiagram`. See `Papers/arxiv-1609.00061/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram Papers.arxiv_1609_00061

section SevenPackOptima

open Finset (RootedPartitionTree)

/-- Strictly improved 7-pack cluster tree `{A, B, {{C, D}, {{E, F}, G}}}` (`\Cost = 3r^4 + 2r^3`,
`\PCost = 2r^4 + 2r^3`), refuting the Section 3.5.1 (`L886`) optimality claim for
`sevenPackPaperTree`. -/
def sevenPackBetterTree : RootedPartitionTree (Fin 7) :=
  .branch [.leaf 0, .leaf 1,
    .branch [.branch [.leaf 2, .leaf 3], .branch [.branch [.leaf 4, .leaf 5], .leaf 6]]]

/-- Alternative binary 7-pack cluster tree `{{A, B}, {{C, D}, {{E, F}, G}}}`
(`\Cost = 3r^4 + 3r^3`, `\PCost = 2r^4 + 2r^3`), matching the parallel optimum of
`sevenPackBetterTree`. -/
def sevenPackBinaryTree : RootedPartitionTree (Fin 7) :=
  .branch [.branch [.leaf 0, .leaf 1],
    .branch [.branch [.leaf 2, .leaf 3], .branch [.branch [.leaf 4, .leaf 5], .leaf 6]]]

/-- `sevenPackBetterTree` is a valid cluster tree for `sevenPackDiagram`. -/
theorem sevenPackBetterTree_isClusterTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).IsClusterTree sevenPackBetterTree := by
  refine (WiringDiagram.isClusterTree_iff _ _).mpr ⟨⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp only [sevenPackBetterTree, RootedPartitionTree.isPartition_branch_iff,
      RootedPartitionTree.isPartition_leaf, RootedPartitionTree.support_branch,
      RootedPartitionTree.support_leaf, Finset.disjoint_iff_inter_eq_empty, List.pairwise_cons,
      List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, List.forall_mem_cons,
      List.foldr_cons, List.foldr_nil, ne_eq, not_false_eq_true, reduceCtorEq, and_true,
      true_and] <;> decide

/-- `sevenPackBinaryTree` is a valid cluster tree for `sevenPackDiagram`. -/
theorem sevenPackBinaryTree_isClusterTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).IsClusterTree sevenPackBinaryTree := by
  refine (WiringDiagram.isClusterTree_iff _ _).mpr ⟨⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp only [sevenPackBinaryTree, RootedPartitionTree.isPartition_branch_iff,
      RootedPartitionTree.isPartition_leaf, RootedPartitionTree.support_branch,
      RootedPartitionTree.support_leaf, Finset.disjoint_iff_inter_eq_empty, List.pairwise_cons,
      List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, List.forall_mem_cons,
      List.foldr_cons, List.foldr_nil, ne_eq, not_false_eq_true, reduceCtorEq, and_true,
      true_and] <;> decide

private def spInner : Fin 7 → Finset (Fin 10)
  | 0 => {0, 2} | 1 => {1, 2} | 2 => {2, 3, 4} | 3 => {3, 4, 5}
  | 4 => {7, 8, 9} | 5 => {6, 7, 8} | 6 => {5, 6}

private def spCut (S : Finset (Fin 7)) : Finset (Fin 10) :=
  (S.biUnion spInner) ∩ ((Finset.univ \ S).biUnion spInner ∪ {0, 1, 9})

private def spActive (cs : List (RootedPartitionTree (Fin 7))) : Finset (Fin 10) :=
  cs.foldr (fun c acc ↦ spCut c.support ∪ acc) ∅

private theorem spInner_eq_spCut (i : Fin 7) : spInner i = spCut {i} := by
  fin_cases i <;> decide

private theorem mem_spActive_iff {cs : List (RootedPartitionTree (Fin 7))} {ℓ : Fin 10} :
    ℓ ∈ spActive cs ↔ ∃ c ∈ cs, ℓ ∈ spCut c.support := by
  rw [spActive]; induction cs with | nil => simp | cons _ _ ih => simp [ih]

private theorem sp_active_card (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r)
    (cs : List (RootedPartitionTree (Fin 7))) :
    ((sevenPackDiagram lo hi hle r hr).nodeActiveLinks cs).card = (spActive cs).card := by
  let ofF : Fin 10 → (sevenPackDiagram lo hi hle r hr).Link := id
  let toF : (sevenPackDiagram lo hi hle r hr).Link → Fin 10 := id
  have hexp (c : RootedPartitionTree (Fin 7)) (ℓ : Fin 10) :
      ofF ℓ ∈ (sevenPackDiagram lo hi hle r hr).nodeExposedLinks c ↔ ℓ ∈ spCut c.support := by
    have hi (i : Fin 7) : (∃ p, (sevenPackDiagram 0 0 le_rfl 2 le_rfl).mapInner i p = ℓ) ↔
        ℓ ∈ spInner i := by
      dsimp [sevenPackDiagram, sevenPackInner]; fin_cases i <;> fin_cases ℓ <;> decide
    have ho : (∃ p, (sevenPackDiagram 0 0 le_rfl 2 le_rfl).mapOuter p = ℓ) ↔
        ℓ ∈ ({0, 1, 9} : Finset (Fin 10)) := by
      dsimp [sevenPackDiagram, sevenPackOuter]; fin_cases ℓ <;> decide
    dsimp [sevenPackDiagram, sevenPackInner, sevenPackOuter] at hi ho
    cases c with
    | leaf j =>
      rw [WiringDiagram.nodeExposedLinks_leaf, WiringDiagram.mem_interiorLinks_iff,
        RootedPartitionTree.support_leaf, ← spInner_eq_spCut j]
      dsimp [sevenPackDiagram, sevenPackInner, ofF]
      simpa [Finset.mem_singleton, exists_eq_left] using hi j
    | branch cs' =>
      rw [WiringDiagram.nodeExposedLinks_branch, WiringDiagram.mem_intermediateLinks_iff,
        WiringDiagram.mem_interiorLinks_iff, WiringDiagram.mem_exteriorLinks_iff]
      dsimp [sevenPackDiagram, sevenPackInner, sevenPackOuter, ofF]
      simp only [spCut, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact and_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ hi i)
        (or_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ hi i) ho)
  have hmem (ℓ : Fin 10) :
      ofF ℓ ∈ (sevenPackDiagram lo hi hle r hr).nodeActiveLinks cs ↔ ℓ ∈ spActive cs := by
    rw [WiringDiagram.mem_nodeActiveLinks_iff, mem_spActive_iff]
    exact exists_congr fun c ↦ and_congr_right fun _ ↦ hexp c ℓ
  exact Finset.card_bij (fun ℓ _ ↦ toF ℓ) (fun ℓ hℓ ↦ (hmem (toF ℓ)).mp hℓ)
    (fun _ _ _ _ h ↦ h) (fun ℓ hℓ ↦ ⟨ofF ℓ, (hmem ℓ).mpr hℓ, rfl⟩)

private noncomputable def spSerial : RootedPartitionTree (Fin 7) → Polynomial ℕ
  | .leaf _ => 0
  | .branch cs => Polynomial.X ^ (spActive cs).card + (cs.attach.map fun c ↦ spSerial c.1).sum
termination_by T => sizeOf T
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega

private noncomputable def spParallel : RootedPartitionTree (Fin 7) → Polynomial ℕ
  | .leaf _ => 0
  | .branch cs => Polynomial.X ^ (spActive cs).card +
      cs.attach.foldr (fun c acc ↦ polyColexMax (spParallel c.1) acc) 0
termination_by T => sizeOf T
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega

private theorem spSerial_branch (cs : List (RootedPartitionTree (Fin 7))) :
    spSerial (.branch cs) = Polynomial.X ^ (spActive cs).card + (cs.map spSerial).sum := by
  rw [spSerial, List.attach_map_val]

private theorem spParallel_branch (cs : List (RootedPartitionTree (Fin 7))) :
    spParallel (.branch cs) = Polynomial.X ^ (spActive cs).card +
      cs.foldr (fun c acc ↦ polyColexMax (spParallel c) acc) 0 := by
  rw [spParallel, List.foldr_attach
    (f := fun c acc ↦ polyColexMax (spParallel c) acc) (b := 0)]

private theorem serialCostPoly_sevenPack_eq (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r)
    (T : RootedPartitionTree (Fin 7)) :
    (sevenPackDiagram lo hi hle r hr).serialCostPoly T = spSerial T := by
  match T with
  | .leaf _ => simp [spSerial]
  | .branch cs =>
    rw [WiringDiagram.serialCostPoly_branch, spSerial_branch, sp_active_card]
    congr 1; exact congrArg List.sum (List.map_congr_left fun c hc ↦
      have := List.sizeOf_lt_of_mem hc; serialCostPoly_sevenPack_eq lo hi hle r hr c)
termination_by sizeOf T

private theorem parallelCostPoly_sevenPack_eq (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r)
    (T : RootedPartitionTree (Fin 7)) :
    (sevenPackDiagram lo hi hle r hr).parallelCostPoly T = spParallel T := by
  match T with
  | .leaf _ => simp [spParallel]
  | .branch cs =>
    rw [WiringDiagram.parallelCostPoly_branch, spParallel_branch, sp_active_card]
    have ih : ∀ c ∈ cs, (sevenPackDiagram lo hi hle r hr).parallelCostPoly c = spParallel c :=
      fun c hc ↦ have := List.sizeOf_lt_of_mem hc; parallelCostPoly_sevenPack_eq lo hi hle r hr c
    congr 1; clear * - ih
    induction cs with
    | nil => rfl
    | cons c cs h => simp only [List.foldr_cons, ih c (by simp), h fun x hx ↦ ih x (by simp [hx])]
termination_by sizeOf T

private theorem polyColexLe_zero' (p : Polynomial ℕ) : polyColexLe 0 p :=
  (polyColexLe_total 0 p).elim id fun h ↦ (polyColexLe_iff.mp h).elim
    (· ▸ polyColexLe_refl _) fun hlt ↦ by obtain ⟨_, _, hi⟩ := polyColexLt_iff.mp hlt; simp at hi

private theorem polyColexLe_add_left_self (p q : Polynomial ℕ) : polyColexLe p (p + q) := by
  simpa using polyColexLe_add_left p (polyColexLe_zero' q)

private theorem polyColexLe_add_right_self (p q : Polynomial ℕ) : polyColexLe p (q + p) := by
  simpa using polyColexLe_add_right p (polyColexLe_zero' q)

private theorem polyColexLe_add_mono {a b c d : Polynomial ℕ}
    (h1 : polyColexLe a b) (h2 : polyColexLe c d) : polyColexLe (a + c) (b + d) :=
  polyColexLe_trans (polyColexLe_add_right c h1) (polyColexLe_add_left b h2)

private theorem polyColexMax_eq_left' {p q : Polynomial ℕ} (h : polyColexLe q p) :
    polyColexMax p q = p :=
  polyColexLe_antisymm (polyColexMax_le (polyColexLe_refl p) h) (polyColexLe_max_left p q)

private theorem polyColexMax_eq_right' {p q : Polynomial ℕ} (h : polyColexLe p q) :
    polyColexMax p q = q :=
  polyColexLe_antisymm (polyColexMax_le h (polyColexLe_refl q)) (polyColexLe_max_right p q)

private theorem polyColexLt_of_coeff {p q : Polynomial ℕ} (i : ℕ)
    (h1 : ∀ j, i < j → p.coeff j = q.coeff j) (h2 : p.coeff i < q.coeff i) :
    polyColexLt p q := polyColexLt_iff.mpr ⟨i, h1, h2⟩

private theorem polyColexLe_pow_mono {m n : ℕ} (h : m ≤ n) :
    polyColexLe (Polynomial.X ^ m) (Polynomial.X ^ n) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact polyColexLe_refl _
  · exact polyColexLe_iff.mpr (Or.inr (polyColexLt_of_coeff n
      (fun j hj ↦ by simp [Polynomial.coeff_X_pow]; split_ifs <;> omega)
      (by simp [Polynomial.coeff_X_pow]; omega)))

private theorem polyColexLt_four_three (a b c d : ℕ) (h : a < c) :
    polyColexLt ((a : Polynomial ℕ) * Polynomial.X ^ 4 + (b : Polynomial ℕ) * Polynomial.X ^ 3)
      ((c : Polynomial ℕ) * Polynomial.X ^ 4 + (d : Polynomial ℕ) * Polynomial.X ^ 3) :=
  polyColexLt_of_coeff 4 (fun j hj ↦ by
      simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      split_ifs <;> omega)
    (by simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]; omega)

private theorem polyColexLe_four_three {a b c d : ℕ} (h : a < c ∨ (a = c ∧ b ≤ d)) :
    polyColexLe ((a : Polynomial ℕ) * Polynomial.X ^ 4 + (b : Polynomial ℕ) * Polynomial.X ^ 3)
      ((c : Polynomial ℕ) * Polynomial.X ^ 4 + (d : Polynomial ℕ) * Polynomial.X ^ 3) := by
  rcases h with hlt | ⟨rfl, hle⟩
  · exact polyColexLe_iff.mpr (Or.inr (polyColexLt_four_three a b c d hlt))
  · rcases hle.eq_or_lt with rfl | hlt
    · exact polyColexLe_refl _
    · exact polyColexLe_iff.mpr (Or.inr (polyColexLt_of_coeff 3 (fun j hj ↦ by
          simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
          split_ifs <;> omega)
        (by simp [Polynomial.coeff_natCast_mul,
          Polynomial.coeff_X_pow]; omega)))

private theorem polyColexLt_five (a b c : ℕ) (hc : 0 < c) :
    polyColexLt ((a : Polynomial ℕ) * Polynomial.X ^ 4 + (b : Polynomial ℕ) * Polynomial.X ^ 3)
      ((c : Polynomial ℕ) * Polynomial.X ^ 5) :=
  polyColexLt_of_coeff 5 (fun j hj ↦ by
      simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      split_ifs <;> omega)
    (by simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]; omega)

private theorem spBetter_cards :
    (spActive [.branch [.leaf 0, .leaf 1], .branch [.branch [.leaf 2, .leaf 3],
      .branch [.branch [.leaf 4, .leaf 5], .leaf 6]]]).card = 4 ∧
    (spActive [.leaf 0, .leaf 1]).card = 3 ∧
    (spActive [.leaf 0, .leaf 1, .branch [.branch [.leaf 2, .leaf 3],
      .branch [.branch [.leaf 4, .leaf 5], .leaf 6]]]).card = 4 ∧
    (spActive [.branch [.leaf 2, .leaf 3],
      .branch [.branch [.leaf 4, .leaf 5], .leaf 6]]).card = 3 ∧
    (spActive [.leaf 2, .leaf 3]).card = 4 ∧
    (spActive [.branch [.leaf 4, .leaf 5], .leaf 6]).card = 3 ∧
    (spActive [.leaf 4, .leaf 5]).card = 4 := by
  simp only [spActive, List.foldr_cons, List.foldr_nil, RootedPartitionTree.support_branch,
    RootedPartitionTree.support_leaf]
  decide

/-- Serial cost polynomial of `sevenPackBetterTree` is `3 * X ^ 4 + 2 * X ^ 3`. -/
theorem serialCostPoly_sevenPackBetterTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackBetterTree =
      3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := spBetter_cards; rw [serialCostPoly_sevenPack_eq]
  simp only [sevenPackBetterTree, spSerial_branch, spSerial, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h1, h2, h3, h4, h5]; ring

/-- Parallel cost polynomial of `sevenPackBetterTree` is `2 * X ^ 4 + 2 * X ^ 3`. -/
theorem parallelCostPoly_sevenPackBetterTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackBetterTree =
      2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := spBetter_cards; rw [parallelCostPoly_sevenPack_eq]
  simp only [sevenPackBetterTree, spParallel_branch, spParallel, List.foldr_cons, List.foldr_nil,
    h1, h2, h3, h4, h5, polyColexMax_eq_left' (polyColexLe_zero' _)]
  rw [polyColexMax_eq_right' (polyColexLe_add_right_self _ _),
    polyColexMax_eq_right' (polyColexLe_zero' _), polyColexMax_eq_right' (polyColexLe_zero' _)]
  ring

/-- Serial cost polynomial of `sevenPackBinaryTree` is `3 * X ^ 4 + 3 * X ^ 3`. -/
theorem serialCostPoly_sevenPackBinaryTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackBinaryTree =
      3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 := by
  obtain ⟨h0, ha, _, h2, h3, h4, h5⟩ := spBetter_cards; rw [serialCostPoly_sevenPack_eq]
  simp only [sevenPackBinaryTree, spSerial_branch, spSerial, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h0, ha, h2, h3, h4, h5]; ring

/-- Parallel cost polynomial of `sevenPackBinaryTree` is `2 * X ^ 4 + 2 * X ^ 3`. -/
theorem parallelCostPoly_sevenPackBinaryTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackBinaryTree =
      2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  obtain ⟨h0, ha, _, h2, h3, h4, h5⟩ := spBetter_cards; rw [parallelCostPoly_sevenPack_eq]
  simp only [sevenPackBinaryTree, spParallel_branch, spParallel, List.foldr_cons, List.foldr_nil,
    h0, ha, h2, h3, h4, h5, polyColexMax_eq_left' (polyColexLe_zero' _)]
  rw [polyColexMax_eq_right' (polyColexLe_add_right_self _ _),
    polyColexMax_eq_right' (polyColexLe_iff.mpr (Or.inr (by
      convert polyColexLt_four_three 0 1 1 2 (by decide) using 1 <;> ring)))]
  ring

private theorem polyColexLe_listSum_of_mem {a : Polynomial ℕ}
    {f : RootedPartitionTree (Fin 7) → Polynomial ℕ} {cs : List (RootedPartitionTree (Fin 7))}
    {c : RootedPartitionTree (Fin 7)} (hc : c ∈ cs) (h : polyColexLe a (f c)) :
    polyColexLe a (cs.map f).sum := by
  induction cs with
  | nil => simp at hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact polyColexLe_trans h (polyColexLe_add_left_self _ _)
    · exact polyColexLe_trans (ih hxs) (polyColexLe_add_right_self _ _)

private theorem polyColexLe_foldr_of_mem {a : Polynomial ℕ}
    {f : RootedPartitionTree (Fin 7) → Polynomial ℕ} {cs : List (RootedPartitionTree (Fin 7))}
    {c : RootedPartitionTree (Fin 7)} (hc : c ∈ cs) (h : polyColexLe a (f c)) :
    polyColexLe a (cs.foldr (fun x acc ↦ polyColexMax (f x) acc) 0) := by
  induction cs with
  | nil => simp at hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact polyColexLe_trans h (polyColexLe_max_left _ _)
    · exact polyColexLe_trans (ih hxs) (polyColexLe_max_right _ _)

private def spAllLe4 : RootedPartitionTree (Fin 7) → Prop
  | .leaf _ => True
  | .branch cs => (spActive cs).card ≤ 4 ∧ ∀ c ∈ cs, spAllLe4 c

private theorem spAllLe4_branch_iff {cs : List (RootedPartitionTree (Fin 7))} :
    spAllLe4 (.branch cs) ↔ (spActive cs).card ≤ 4 ∧ ∀ c ∈ cs, spAllLe4 c := by rw [spAllLe4]

private theorem sp_cost_of_not_allLe4 (T : RootedPartitionTree (Fin 7)) (h : ¬ spAllLe4 T) :
    polyColexLe (Polynomial.X ^ 5) (spSerial T) ∧
      polyColexLe (Polynomial.X ^ 5) (spParallel T) := by
  match T with
  | .leaf _ => simp [spAllLe4] at h
  | .branch cs =>
    simp only [spAllLe4, not_and, not_forall] at h
    by_cases h5 : 5 ≤ (spActive cs).card
    · exact ⟨polyColexLe_trans (polyColexLe_pow_mono h5)
          (by rw [spSerial_branch]; exact polyColexLe_add_left_self _ _),
        polyColexLe_trans (polyColexLe_pow_mono h5)
          (by rw [spParallel_branch]; exact polyColexLe_add_left_self _ _)⟩
    · obtain ⟨c, hc, hnc⟩ := h (by omega)
      have hsz := List.sizeOf_lt_of_mem hc
      obtain ⟨hs, hp⟩ := sp_cost_of_not_allLe4 c hnc
      exact ⟨polyColexLe_trans (polyColexLe_listSum_of_mem hc hs)
          (by rw [spSerial_branch]; exact polyColexLe_add_right_self _ _),
        polyColexLe_trans (polyColexLe_foldr_of_mem hc hp)
          (by rw [spParallel_branch]; exact polyColexLe_add_right_self _ _)⟩
termination_by sizeOf T

private def spInnerMask : Fin 7 → ℕ
  | 0 => 5 | 1 => 6 | 2 => 28 | 3 => 56 | 4 => 896 | 5 => 448 | 6 => 96
private def spUnionMask (m : ℕ) : ℕ :=
  (if m.testBit 0 then spInnerMask 0 else 0) ||| (if m.testBit 1 then spInnerMask 1 else 0) |||
  (if m.testBit 2 then spInnerMask 2 else 0) ||| (if m.testBit 3 then spInnerMask 3 else 0) |||
  (if m.testBit 4 then spInnerMask 4 else 0) ||| (if m.testBit 5 then spInnerMask 5 else 0) |||
  (if m.testBit 6 then spInnerMask 6 else 0)
private def spCutMask (m : ℕ) : ℕ := spUnionMask m &&& (spUnionMask (m ^^^ 127) ||| 515)
private def pop10 (k : ℕ) : ℕ :=
  (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 1 else 0) +
  (if k.testBit 2 then 1 else 0) + (if k.testBit 3 then 1 else 0) +
  (if k.testBit 4 then 1 else 0) + (if k.testBit 5 then 1 else 0) +
  (if k.testBit 6 then 1 else 0) + (if k.testBit 7 then 1 else 0) +
  (if k.testBit 8 then 1 else 0) + (if k.testBit 9 then 1 else 0)
private def maskToFin10 (k : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter (fun ℓ : Fin 10 ↦ k.testBit ℓ.1 = true)
private def fin7ToMask (S : Finset (Fin 7)) : ℕ := by
  classical exact (if (0 : Fin 7) ∈ S then 2 ^ 0 else 0) |||
    (if (1 : Fin 7) ∈ S then 2 ^ 1 else 0) ||| (if (2 : Fin 7) ∈ S then 2 ^ 2 else 0) |||
    (if (3 : Fin 7) ∈ S then 2 ^ 3 else 0) ||| (if (4 : Fin 7) ∈ S then 2 ^ 4 else 0) |||
    (if (5 : Fin 7) ∈ S then 2 ^ 5 else 0) ||| (if (6 : Fin 7) ∈ S then 2 ^ 6 else 0)

private theorem testBit_ite_const (p : Prop) [Decidable p] (c k : ℕ) :
    (if p then c else 0).testBit k = (decide p && c.testBit k) := by by_cases hp : p <;> simp [hp]

private theorem fin7ToMask_lt (S : Finset (Fin 7)) : fin7ToMask S < 128 := by
  classical
  have hb (p : Prop) [Decidable p] {c : ℕ} (hc : c < 128) :
      (if p then c else 0) < 128 := by by_cases hp : p <;> simp [hp, hc]
  dsimp [fin7ToMask]
  exact Nat.or_lt_two_pow (n := 7) (Nat.or_lt_two_pow (n := 7) (Nat.or_lt_two_pow (n := 7)
    (Nat.or_lt_two_pow (n := 7) (Nat.or_lt_two_pow (n := 7) (Nat.or_lt_two_pow (n := 7)
      (hb _ (by decide)) (hb _ (by decide))) (hb _ (by decide))) (hb _ (by decide)))
    (hb _ (by decide))) (hb _ (by decide))) (hb _ (by decide))

private theorem fin7ToMask_testBit (S : Finset (Fin 7)) (i : Fin 7) :
    (fin7ToMask S).testBit i.1 = decide (i ∈ S) := by
  classical simp only [fin7ToMask, Nat.testBit_or, testBit_ite_const, Nat.testBit_two_pow]
  fin_cases i <;> simp

private theorem fin7ToMask_injective : Function.Injective fin7ToMask := by
  intro A B h; ext i; simpa [fin7ToMask_testBit] using congrArg (fun m ↦ m.testBit i.1) h

private theorem fin7ToMask_eq_zero_iff (S : Finset (Fin 7)) : fin7ToMask S = 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_, fun h ↦ by
    subst h; simp [fin7ToMask]⟩
  have hb := congrArg (fun m ↦ m.testBit i.1) h
  rw [fin7ToMask_testBit, Nat.zero_testBit] at hb; simp [hi] at hb

private theorem testBit_ge_seven {x k : ℕ} (hx : x < 128) (hk : ¬ k < 7) :
    x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
    ((by decide : (128 : ℕ) ≤ 2 ^ 7).trans (Nat.pow_le_pow_right (by decide) (by omega))))

private theorem fin7ToMask_eq_127_iff (S : Finset (Fin 7)) :
    fin7ToMask S = 127 ↔ S = Finset.univ := by
  refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · have hb := congrArg (fun m ↦ m.testBit i.1) h
    have h127 : (127 : ℕ).testBit i.1 = true := by fin_cases i <;> decide
    rw [fin7ToMask_testBit, h127] at hb; exact of_decide_eq_true hb
  · subst h; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · have hk7 : (⟨k, hk⟩ : Fin 7) ∈ (Finset.univ : Finset (Fin 7)) := Finset.mem_univ _
      rw [fin7ToMask_testBit _ ⟨k, hk⟩, decide_eq_true hk7]
      exact ((by decide : ∀ x : Fin 7, (127 : ℕ).testBit x.1 = true) ⟨k, hk⟩).symm
    · rw [testBit_ge_seven (fin7ToMask_lt _) hk, testBit_ge_seven (by decide) hk]

private theorem spInnerMask_testBit (i : Fin 7) (ℓ : Fin 10) :
    (spInnerMask i).testBit ℓ.1 = decide (ℓ ∈ spInner i) := by
  fin_cases i <;> fin_cases ℓ <;> decide

private theorem spCut_eq_maskToFin10 (S : Finset (Fin 7)) :
    spCut S = maskToFin10 (spCutMask (fin7ToMask S)) := by
  classical
  have hunion (m : ℕ) (ℓ : Fin 10) : ((spUnionMask m).testBit ℓ.1 = true ↔
      ∃ i : Fin 7, m.testBit i.1 = true ∧ ℓ ∈ spInner i) := by
    simp only [spUnionMask, Nat.testBit_or, testBit_ite_const, spInnerMask_testBit,
      Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd,
      IsEmpty.exists_iff, or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have hcomp (i : Fin 7) : (fin7ToMask S ^^^ 127).testBit i.1 = true ↔ i ∉ S := by
    rw [Nat.testBit_xor, fin7ToMask_testBit]
    have h127 : (127 : ℕ).testBit i.1 = true := by fin_cases i <;> decide
    rw [h127]; by_cases h : i ∈ S <;> simp [h]
  ext ℓ
  simp only [maskToFin10, Finset.mem_filter, Finset.mem_univ, true_and, spCut, Finset.mem_inter,
    Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, spCutMask, Nat.testBit_and,
    Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
  rw [hunion _ ℓ, hunion _ ℓ]
  have h515 : (515 : ℕ).testBit ℓ.1 = true ↔ ℓ ∈ ({0, 1, 9} : Finset (Fin 10)) := by
    fin_cases ℓ <;> decide
  rw [h515]; simp only [fin7ToMask_testBit, decide_eq_true_eq, hcomp]

private theorem maskToFin10_union (a b : ℕ) :
    maskToFin10 a ∪ maskToFin10 b = maskToFin10 (a ||| b) := by
  ext ℓ; simp [maskToFin10, Nat.testBit_or]

private theorem maskToFin10_subset_iff_and {a b : ℕ} (ha : a < 1024) :
    maskToFin10 a ⊆ maskToFin10 b ↔ (a &&& b == a) = true := by
  rw [beq_iff_eq]; constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
    by_cases hk : k < 10
    · by_cases hak : a.testBit k = true
      · have hbk : b.testBit k = true := (Finset.mem_filter.mp
          (h (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨k, hk⟩ : Fin 10), hak⟩))).2
        simp [hak, hbk]
      · simp [hak]
    · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
        calc (1024 : ℕ) = 2 ^ 10 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h0]
  · intro h ℓ hℓ; have haℓ : a.testBit ℓ.1 = true := (Finset.mem_filter.mp hℓ).2
    have hb := congrArg (fun x ↦ x.testBit ℓ.1) h
    rw [Nat.testBit_and, haℓ, Bool.true_and] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

private theorem spCutMask_lt (m : ℕ) : spCutMask m < 1024 := by
  have h1 : ∀ i : Fin 7, spInnerMask i < 1024 := by intro i; fin_cases i <;> decide
  have h0 : ∀ (p : Bool) (c : ℕ), c < 1024 → (if p then c else 0) < 1024 := by
    intro p c hc; cases p <;> simp [hc]
  have hu : ∀ k, spUnionMask k < 1024 := fun k ↦
    Nat.or_lt_two_pow (n := 10) (Nat.or_lt_two_pow (n := 10) (Nat.or_lt_two_pow (n := 10)
      (Nat.or_lt_two_pow (n := 10) (Nat.or_lt_two_pow (n := 10) (Nat.or_lt_two_pow (n := 10)
        (h0 _ _ (h1 0)) (h0 _ _ (h1 1))) (h0 _ _ (h1 2))) (h0 _ _ (h1 3)))
      (h0 _ _ (h1 4))) (h0 _ _ (h1 5))) (h0 _ _ (h1 6))
  exact Nat.lt_of_le_of_lt Nat.and_le_left (hu m)

private theorem maskToFin10_card (k : ℕ) : (maskToFin10 k).card = pop10 k := by
  rw [maskToFin10, pop10, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]; ring

private theorem spActive_eq_maskToFin10 (cs : List (RootedPartitionTree (Fin 7))) :
    spActive cs =
      maskToFin10 (cs.foldr (fun c acc ↦ spCutMask (fin7ToMask c.support) ||| acc) 0) := by
  induction cs with
  | nil => simp [spActive, maskToFin10]
  | cons c cs ih =>
    simp only [spActive, List.foldr_cons] at ih ⊢
    rw [ih, spCut_eq_maskToFin10, maskToFin10_union]

private theorem spActive_lt (cs : List (RootedPartitionTree (Fin 7))) :
    cs.foldr (fun c acc ↦ spCutMask (fin7ToMask c.support) ||| acc) 0 < 1024 := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [List.foldr_cons]; exact Nat.or_lt_two_pow (n := 10) (spCutMask_lt _) ih

private theorem fin7_mask_and_self {A B : Finset (Fin 7)} (h : A ⊆ B) :
    (fin7ToMask A &&& fin7ToMask B == fin7ToMask A) = true := by
  rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  by_cases hk : k < 7
  · rw [fin7ToMask_testBit A ⟨k, hk⟩, fin7ToMask_testBit B ⟨k, hk⟩]
    by_cases hA : (⟨k, hk⟩ : Fin 7) ∈ A <;> simp [hA, fun h1 ↦ h h1]
  · simp [testBit_ge_seven (fin7ToMask_lt A) hk]

private theorem fin7_mask_disj (A B : Finset (Fin 7)) (hd : Disjoint A B) :
    fin7ToMask (A ∪ B) = fin7ToMask A ^^^ fin7ToMask B := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
  by_cases hk : k < 7
  · rw [fin7ToMask_testBit _ ⟨k, hk⟩, fin7ToMask_testBit _ ⟨k, hk⟩,
      fin7ToMask_testBit _ ⟨k, hk⟩]; simp only [Finset.mem_union]
    by_cases hA : (⟨k, hk⟩ : Fin 7) ∈ A
    · simp [hA, Finset.disjoint_left.mp hd hA]
    · by_cases hB : (⟨k, hk⟩ : Fin 7) ∈ B <;> simp [hA, hB]
  · rw [testBit_ge_seven (fin7ToMask_lt _) hk, testBit_ge_seven (fin7ToMask_lt A) hk,
      testBit_ge_seven (fin7ToMask_lt B) hk]; rfl

private def spLb (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if k == 127 then (3, 2, 2, 2)
  else if k == 124 || k == 125 || k == 126 then (2, 2, 1, 2)
  else if k == 120 || k == 108 || k == 15 || k == 79 || k == 60 then (2, 0, 2, 0)
  else if k == 112 || k == 76 then (1, 1, 1, 1)
  else if (k &&& 12 == 12) || (k &&& 48 == 48) || k == 96 || k == 72 then (1, 0, 1, 0)
  else (0, 0, 0, 0)
private def spLe2 (a4 a3 b4 b3 : ℕ) : Bool := a4 < b4 || (a4 == b4 && a3 ≤ b3)
private def spMax2 (a4 a3 b4 b3 : ℕ) : ℕ × ℕ := if spLe2 a4 a3 b4 b3 then (b4, b3) else (a4, a3)
private def spLsb7 (r : ℕ) : ℕ :=
  if r.testBit 0 then 0 else if r.testBit 1 then 1 else if r.testBit 2 then 2
  else if r.testBit 3 then 3 else if r.testBit 4 then 4 else if r.testBit 5 then 5 else 6
private def spAllN (n : ℕ) (g : ℕ → Bool) (k : ℕ) : Bool :=
  Nat.rec (fun h j ↦ h j) (fun d ih (h : ℕ → Bool) j ↦ ih h j && ih h (j + 2 ^ d)) n g k

private theorem spAllN_eq_true_iff {n : ℕ} {g : ℕ → Bool} {k : ℕ} :
    spAllN n g k = true ↔ ∀ i < 2 ^ n, g (k + i) = true := by
  induction n generalizing k with
  | zero => simp [spAllN]
  | succ d ih =>
    simp only [spAllN, Bool.and_eq_true] at ih ⊢
    rw [ih, ih]; constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hilt : i < 2 ^ d
      · exact h1 i hilt
      · have h2d : i - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
        simpa [add_assoc, Nat.add_sub_cancel' (le_of_not_gt hilt)] using h2 (i - 2 ^ d) h2d
    · intro h
      refine ⟨fun i hi ↦ h i (lt_of_lt_of_le hi (by rw [pow_succ']; omega)), fun i hi ↦ ?_⟩
      simpa [add_assoc] using h (2 ^ d + i) (by rw [pow_succ']; omega)

private def spDp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ _ _ _ _ ↦ false) fun _ ih m A rem cnt s4 s3 p4 p3 ↦
    if rem == 0 then
      if cnt < 2 then true
      else
        let (n4, n3, m4, m3) := spLb m
        let k := pop10 A
        let ks4 := if k == 4 then 1 else 0
        let ks3 := if k == 3 then 1 else 0
        (3 ≤ k) && spLe2 n4 n3 (ks4 + s4) (ks3 + s3) && spLe2 m4 m3 (ks4 + p4) (ks3 + p3)
    else
      let j := spLsb7 rem
      spAllN 7 (fun c ↦
        if c.testBit j && (c &&& rem == c) && (c != m) &&
            ((spCutMask c &&& A) == spCutMask c) then
          let (cs4, cs3, cp4, cp3) := spLb c
          let (np4, np3) := spMax2 p4 p3 cp4 cp3
          ih m A (rem ^^^ c) (cnt + 1) (s4 + cs4) (s3 + cs3) np4 np3
        else true) 0

private def spDpRow (m : ℕ) : Bool :=
  m == 0 || spAllN 10 (fun A ↦ 4 < pop10 A ||
    (spCutMask m &&& A != spCutMask m) || spDp 8 m A m 0 0 0 0 0) 0

private theorem spAllN_succ (n : ℕ) (g : ℕ → Bool) (k : ℕ) :
    spAllN (n + 1) g k = (spAllN n g k && spAllN n g (k + 2 ^ n)) := rfl

private theorem spDp_ok_0 : spAllN 4 spDpRow 0 = true := by decide
private theorem spDp_ok_1 : spAllN 4 spDpRow 16 = true := by decide
private theorem spDp_ok_2 : spAllN 4 spDpRow 32 = true := by decide
private theorem spDp_ok_3 : spAllN 4 spDpRow 48 = true := by decide
private theorem spDp_ok_4 : spAllN 4 spDpRow 64 = true := by decide
private theorem spDp_ok_5 : spAllN 4 spDpRow 80 = true := by decide
private theorem spDp_ok_6 : spAllN 4 spDpRow 96 = true := by decide
private theorem spDp_ok_7 : spAllN 4 spDpRow 112 = true := by decide

private theorem spDp_ok :
    spAllN 7 (fun m ↦ m == 0 || spAllN 10 (fun A ↦ 4 < pop10 A ||
      (spCutMask m &&& A != spCutMask m) || spDp 8 m A m 0 0 0 0 0) 0) 0 = true := by
  change spAllN 7 spDpRow 0 = true
  rw [spAllN_succ 6, spAllN_succ 5, spAllN_succ 5,
    spAllN_succ 4, spAllN_succ 4, spAllN_succ 4, spAllN_succ 4]
  simp only [Nat.reducePow, Nat.reduceAdd, Bool.and_eq_true]
  exact ⟨⟨⟨spDp_ok_0, spDp_ok_1⟩, ⟨spDp_ok_2, spDp_ok_3⟩⟩,
    ⟨⟨spDp_ok_4, spDp_ok_5⟩, ⟨spDp_ok_6, spDp_ok_7⟩⟩⟩

private theorem spLsb7_testBit_of_ne_zero {r : ℕ} (hr : r < 128) (h0 : r ≠ 0) :
    r.testBit (spLsb7 r) = true :=
  (by decide : ∀ x : Fin 128, x.1 ≠ 0 → x.1.testBit (spLsb7 x.1) = true) ⟨r, hr⟩ h0

private theorem spLsb7_lt {r : ℕ} : spLsb7 r < 7 := by dsimp [spLsb7]; split_ifs <;> decide

private theorem sp_disjoint_foldr {c : RootedPartitionTree (Fin 7)}
    {cs : List (RootedPartitionTree (Fin 7))}
    (hd : ∀ x ∈ cs, Disjoint c.support x.support) :
    Disjoint c.support (cs.foldr (fun x acc ↦ x.support ∪ acc) ∅) := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Finset.disjoint_union_right]
    exact ⟨hd x (by simp), ih fun y hy ↦ hd y (by simp [hy])⟩

private theorem sp_le2_of_spLe2 {a4 a3 b4 b3 : ℕ} (h : spLe2 a4 a3 b4 b3 = true) :
    a4 < b4 ∨ (a4 = b4 ∧ a3 ≤ b3) := by
  simpa [spLe2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h

private theorem sp_polyColexLe_spMax2 {p4 p3 c4 c3 : ℕ} {P C : Polynomial ℕ}
    (hp : polyColexLe ((p4 : Polynomial ℕ) * Polynomial.X ^ 4 +
      (p3 : Polynomial ℕ) * Polynomial.X ^ 3) P)
    (hc : polyColexLe ((c4 : Polynomial ℕ) * Polynomial.X ^ 4 +
      (c3 : Polynomial ℕ) * Polynomial.X ^ 3) C) :
    polyColexLe (((spMax2 p4 p3 c4 c3).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
        ((spMax2 p4 p3 c4 c3).2 : Polynomial ℕ) * Polynomial.X ^ 3) (polyColexMax P C) := by
  dsimp [spMax2]
  split_ifs with h
  · exact polyColexLe_trans hc (polyColexLe_max_right P C)
  · exact polyColexLe_trans hp (polyColexLe_max_left P C)

private theorem sp_polyColexMax_comm (p q : Polynomial ℕ) :
    polyColexMax p q = polyColexMax q p :=
  polyColexLe_antisymm
    (polyColexMax_le (polyColexLe_max_right q p) (polyColexLe_max_left q p))
    (polyColexMax_le (polyColexLe_max_right p q) (polyColexLe_max_left p q))

private theorem sp_polyColexMax_left_comm (p q r : Polynomial ℕ) :
    polyColexMax p (polyColexMax q r) = polyColexMax q (polyColexMax p r) :=
  have h a b := polyColexMax_le
    (polyColexLe_trans (polyColexLe_max_left a _) (polyColexLe_max_right b _))
    (polyColexMax_le (polyColexLe_max_left b _)
      (polyColexLe_trans (polyColexLe_max_right a _) (polyColexLe_max_right b _)))
  polyColexLe_antisymm (h p q) (h q p)

private theorem sp_foldMax_comm (l : List (RootedPartitionTree (Fin 7))) (X Y : Polynomial ℕ) :
    polyColexMax X (l.foldr (fun r acc ↦ polyColexMax (spParallel r) acc) Y) =
      l.foldr (fun r acc ↦ polyColexMax (spParallel r) acc) (polyColexMax Y X) := by
  induction l with
  | nil => exact sp_polyColexMax_comm X Y
  | cons a xs ih => simp only [List.foldr_cons]; rw [sp_polyColexMax_left_comm, ih]

private theorem sp_split_mem {rs : List (RootedPartitionTree (Fin 7))} {i : Fin 7}
    (hp : rs.Pairwise (fun a b ↦ Disjoint a.support b.support))
    (hi : i ∈ rs.foldr (fun x acc ↦ x.support ∪ acc) ∅) :
    ∃ (c : RootedPartitionTree (Fin 7)) (rs' : List (RootedPartitionTree (Fin 7))),
      c ∈ rs ∧ i ∈ c.support ∧ (∀ r ∈ rs', r ∈ rs) ∧
      rs'.Pairwise (fun a b ↦ Disjoint a.support b.support) ∧ rs'.length + 1 = rs.length ∧
      Disjoint c.support (rs'.foldr (fun x acc ↦ x.support ∪ acc) ∅) ∧
      rs.foldr (fun x acc ↦ x.support ∪ acc) ∅ =
        c.support ∪ rs'.foldr (fun x acc ↦ x.support ∪ acc) ∅ ∧
      (rs.map spSerial).sum = spSerial c + (rs'.map spSerial).sum ∧
      ∀ P, rs.foldr (fun r acc ↦ polyColexMax (spParallel r) acc) P =
        rs'.foldr (fun r acc ↦ polyColexMax (spParallel r) acc)
          (polyColexMax P (spParallel c)) := by
  induction rs with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hi
    rw [List.pairwise_cons] at hp
    rcases hi with hia | hixs
    · exact ⟨a, xs, by simp, hia, fun _ hr ↦ by simp [hr], hp.2, rfl,
        sp_disjoint_foldr hp.1, rfl, by simp, fun P ↦ sp_foldMax_comm xs (spParallel a) P⟩
    · obtain ⟨c, rs', hc, hic, hmem, hpw, hlen, hdisj, hsupp, hsum, hmax⟩ := ih hp.2 hixs
      refine ⟨c, a :: rs', by simp [hc], hic, fun r hr ↦ ?_,
        List.pairwise_cons.mpr ⟨fun b hb ↦ hp.1 b (hmem b hb), hpw⟩,
        by simp [hlen], ?_, ?_, ?_, fun P ↦ by simp only [List.foldr_cons, hmax]⟩
      · rcases List.mem_cons.mp hr with rfl | hrs
        · simp
        · simp [hmem r hrs]
      · simp only [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨(hp.1 c hc).symm, hdisj⟩
      · simp only [List.foldr_cons]; rw [hsupp, Finset.union_left_comm]
      · simp only [List.map_cons, List.sum_cons]; rw [hsum]; ring

private theorem sp_dp_base {m A cnt s4 s3 p4 p3 : ℕ} {S P : Polynomial ℕ}
    (hdp : (if cnt < 2 then true else decide (3 ≤ pop10 A) &&
      spLe2 (spLb m).1 (spLb m).2.1 ((if pop10 A == 4 then 1 else 0) + s4)
        ((if pop10 A == 3 then 1 else 0) + s3) &&
      spLe2 (spLb m).2.2.1 (spLb m).2.2.2 ((if pop10 A == 4 then 1 else 0) + p4)
        ((if pop10 A == 3 then 1 else 0) + p3)) = true)
    (hcnt : 2 ≤ cnt)
    (hS : polyColexLe ((s4 : Polynomial ℕ) * Polynomial.X ^ 4 +
      (s3 : Polynomial ℕ) * Polynomial.X ^ 3) S)
    (hP : polyColexLe ((p4 : Polynomial ℕ) * Polynomial.X ^ 4 +
      (p3 : Polynomial ℕ) * Polynomial.X ^ 3) P) :
    let k := pop10 A
    let ks4 : ℕ := if k == 4 then 1 else 0
    let ks3 : ℕ := if k == 3 then 1 else 0
    3 ≤ k ∧
      polyColexLe (((spLb m).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
        ((spLb m).2.1 : Polynomial ℕ) * Polynomial.X ^ 3)
        (((ks4 : Polynomial ℕ) * Polynomial.X ^ 4 +
          (ks3 : Polynomial ℕ) * Polynomial.X ^ 3) + S) ∧
      polyColexLe (((spLb m).2.2.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
        ((spLb m).2.2.2 : Polynomial ℕ) * Polynomial.X ^ 3)
        (((ks4 : Polynomial ℕ) * Polynomial.X ^ 4 +
          (ks3 : Polynomial ℕ) * Polynomial.X ^ 3) + P) := by
  have hlt2 : ¬ (cnt < 2) := by omega
  simp only [hlt2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdp
  obtain ⟨⟨hk3, hsle⟩, hple⟩ := hdp
  have hsplit (a b : ℕ) :
      ((((if pop10 A == 4 then 1 else 0) + a : ℕ) : Polynomial ℕ) * Polynomial.X ^ 4 +
        (((if pop10 A == 3 then 1 else 0) + b : ℕ) : Polynomial ℕ) * Polynomial.X ^ 3) =
      (((if pop10 A == 4 then 1 else 0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 4 +
        ((if pop10 A == 3 then 1 else 0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 3) +
        ((a : Polynomial ℕ) * Polynomial.X ^ 4 + (b : Polynomial ℕ) * Polynomial.X ^ 3) := by
    push_cast; ring
  exact ⟨hk3,
    polyColexLe_trans (polyColexLe_four_three (sp_le2_of_spLe2 hsle))
      (by rw [hsplit s4 s3]; exact polyColexLe_add_left _ hS),
    polyColexLe_trans (polyColexLe_four_three (sp_le2_of_spLe2 hple))
      (by rw [hsplit p4 p3]; exact polyColexLe_add_left _ hP)⟩

private theorem sp_dp_sound {fuel : ℕ} {m A : ℕ} :
    ∀ {rs : List (RootedPartitionTree (Fin 7))} {cnt s4 s3 p4 p3 : ℕ}
      {S P : Polynomial ℕ} (_hle : rs.length ≤ fuel),
      rs.Pairwise (fun a b ↦ Disjoint a.support b.support) →
      (∀ r ∈ rs, r.IsPartition) →
      (∀ r ∈ rs, spAllLe4 r) →
      (∀ r ∈ rs,
        polyColexLe (((spLb (fin7ToMask r.support)).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
          ((spLb (fin7ToMask r.support)).2.1 : Polynomial ℕ) * Polynomial.X ^ 3) (spSerial r) ∧
        polyColexLe (((spLb (fin7ToMask r.support)).2.2.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
          ((spLb (fin7ToMask r.support)).2.2.2 : Polynomial ℕ) * Polynomial.X ^ 3)
          (spParallel r)) →
      (∀ r ∈ rs, (spCutMask (fin7ToMask r.support) &&& A ==
        spCutMask (fin7ToMask r.support)) = true) →
      (∀ r ∈ rs, fin7ToMask r.support ≠ m) →
      polyColexLe ((s4 : Polynomial ℕ) * Polynomial.X ^ 4 +
        (s3 : Polynomial ℕ) * Polynomial.X ^ 3) S →
      polyColexLe ((p4 : Polynomial ℕ) * Polynomial.X ^ 4 +
        (p3 : Polynomial ℕ) * Polynomial.X ^ 3) P →
      let rem := fin7ToMask (rs.foldr (fun c acc ↦ c.support ∪ acc) ∅)
      spDp fuel m A rem cnt s4 s3 p4 p3 = true →
      2 ≤ cnt + rs.length →
      let k := pop10 A
      let ks4 : ℕ := if k == 4 then 1 else 0
      let ks3 : ℕ := if k == 3 then 1 else 0
      3 ≤ k ∧
        polyColexLe (((spLb m).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
          ((spLb m).2.1 : Polynomial ℕ) * Polynomial.X ^ 3)
          (((ks4 : Polynomial ℕ) * Polynomial.X ^ 4 + (ks3 : Polynomial ℕ) * Polynomial.X ^ 3) +
            (S + (rs.map spSerial).sum)) ∧
        polyColexLe (((spLb m).2.2.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
          ((spLb m).2.2.2 : Polynomial ℕ) * Polynomial.X ^ 3)
          (((ks4 : Polynomial ℕ) * Polynomial.X ^ 4 + (ks3 : Polynomial ℕ) * Polynomial.X ^ 3) +
            rs.foldr (fun r acc ↦ polyColexMax (spParallel r) acc) P) := by
  induction fuel with
  | zero =>
    intro rs cnt s4 s3 p4 p3 S P hle hp hpart hle4 _ hsub hne hS hP rem hdp hcnt
    have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrs0; simp [spDp] at hdp
  | succ fuel ih =>
    intro rs cnt s4 s3 p4 p3 S P hle hp hpart hle4 hsub_tree hsub hne hS hP rem hdp hcnt
    by_cases hrem0 : rem = 0
    · have hrs0 : rs = [] := by
        cases rs with
        | nil => rfl
        | cons r xs =>
          exfalso; obtain ⟨i, hi⟩ := (hpart r (by simp)).support_nonempty
          have h0 := congrArg (fun x ↦ x.testBit i.1) hrem0
          rw [fin7ToMask_testBit, Nat.zero_testBit] at h0
          simp only [List.foldr_cons, Finset.mem_union, decide_eq_false_iff_not, not_or] at h0
          exact h0.1 hi
      subst hrs0
      simp only [spDp, hrem0, beq_self_eq_true, ↓reduceIte] at hdp
      simpa using sp_dp_base hdp (by rw [List.length_nil, add_zero] at hcnt; exact hcnt) hS hP
    · have hrem_beq : (rem == 0) = false := beq_false_of_ne hrem0
      simp only [spDp, hrem_beq, Bool.false_eq_true, ↓reduceIte, spAllN_eq_true_iff] at hdp
      let j := spLsb7 rem
      have hj_lt : j < 7 := spLsb7_lt
      have hj_bit : rem.testBit j = true := spLsb7_testBit_of_ne_zero (fin7ToMask_lt _) hrem0
      have hj_mem : (⟨j, hj_lt⟩ : Fin 7) ∈ rs.foldr (fun c acc ↦ c.support ∪ acc) ∅ := by
        have h := hj_bit
        change (fin7ToMask (rs.foldr (fun c acc ↦ c.support ∪ acc) ∅)).testBit j = true at h
        rw [fin7ToMask_testBit _ ⟨j, hj_lt⟩] at h; exact of_decide_eq_true h
      obtain ⟨c, rs', hc, hjc, hmem, hpw, hlen, hdisj, hsupp, hsum, hmax⟩ :=
        sp_split_mem hp hj_mem
      have hc_lt := fin7ToMask_lt c.support
      have hdp_c := hdp (fin7ToMask c.support) (by omega)
      have hc_bit : (fin7ToMask c.support).testBit (spLsb7 rem) = true := by
        change (fin7ToMask c.support).testBit j = true
        rw [fin7ToMask_testBit _ ⟨j, hj_lt⟩, decide_eq_true hjc]
      have hsub_rem : (fin7ToMask c.support &&& rem == fin7ToMask c.support) = true :=
        fin7_mask_and_self (by rw [hsupp]; exact Finset.subset_union_left)
      have hrem_xor : rem ^^^ fin7ToMask c.support =
          fin7ToMask (rs'.foldr (fun x acc ↦ x.support ∪ acc) ∅) := by
        dsimp [rem]; rw [hsupp, fin7_mask_disj _ _ hdisj, Nat.xor_comm (fin7ToMask c.support)]
        have hx : ∀ a b : ℕ, (b ^^^ a) ^^^ a = b := fun a b ↦ by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        exact hx _ _
      have hne_c : (fin7ToMask c.support != m) = true := bne_iff_ne.mpr (hne c hc)
      simp only [Nat.zero_add, hc_bit, hsub_rem, hne_c, hsub c hc, Bool.true_and, ↓reduceIte,
        hrem_xor] at hdp_c
      have hih_c := hsub_tree c hc
      have hS' : polyColexLe (((s4 + (spLb (fin7ToMask c.support)).1 : ℕ) : Polynomial ℕ) *
          Polynomial.X ^ 4 + ((s3 + (spLb (fin7ToMask c.support)).2.1 : ℕ) : Polynomial ℕ) *
          Polynomial.X ^ 3) (S + spSerial c) := by
        push_cast
        have heq : ((s4 : Polynomial ℕ) + ((spLb (fin7ToMask c.support)).1 : Polynomial ℕ)) *
              Polynomial.X ^ 4 +
            ((s3 : Polynomial ℕ) + ((spLb (fin7ToMask c.support)).2.1 : Polynomial ℕ)) *
              Polynomial.X ^ 3 =
            ((s4 : Polynomial ℕ) * Polynomial.X ^ 4 + (s3 : Polynomial ℕ) * Polynomial.X ^ 3) +
              (((spLb (fin7ToMask c.support)).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
                ((spLb (fin7ToMask c.support)).2.1 : Polynomial ℕ) * Polynomial.X ^ 3) := by ring
        rw [heq]; exact polyColexLe_add_mono hS hih_c.1
      have hP' : polyColexLe
          (((spMax2 p4 p3 (spLb (fin7ToMask c.support)).2.2.1
              (spLb (fin7ToMask c.support)).2.2.2).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
            ((spMax2 p4 p3 (spLb (fin7ToMask c.support)).2.2.1
              (spLb (fin7ToMask c.support)).2.2.2).2 : Polynomial ℕ) * Polynomial.X ^ 3)
          (polyColexMax P (spParallel c)) := sp_polyColexLe_spMax2 hP hih_c.2
      obtain ⟨hk3, hs_res, hp_res⟩ := ih (by omega) hpw (fun r hr ↦ hpart r (hmem r hr))
        (fun r hr ↦ hle4 r (hmem r hr)) (fun r hr ↦ hsub_tree r (hmem r hr))
        (fun r hr ↦ hsub r (hmem r hr)) (fun r hr ↦ hne r (hmem r hr)) hS' hP' hdp_c (by omega)
      refine ⟨hk3, ?_, ?_⟩
      · rwa [hsum, show S + (spSerial c + (rs'.map spSerial).sum) =
          (S + spSerial c) + (rs'.map spSerial).sum from by ring]
      · rwa [hmax]

private theorem spLb_spec (T : RootedPartitionTree (Fin 7)) (hp : T.IsPartition)
    (hle4 : spAllLe4 T) :
    let lb := spLb (fin7ToMask T.support)
    polyColexLe ((lb.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
        (lb.2.1 : Polynomial ℕ) * Polynomial.X ^ 3) (spSerial T) ∧
      polyColexLe ((lb.2.2.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
        (lb.2.2.2 : Polynomial ℕ) * Polynomial.X ^ 3) (spParallel T) := by
  match T with
  | .leaf i =>
    have hlb0 : spLb (fin7ToMask (RootedPartitionTree.leaf i).support) = (0, 0, 0, 0) := by
      rw [RootedPartitionTree.support_leaf]; fin_cases i <;> decide
    rw [hlb0]; simpa using ⟨polyColexLe_zero' _, polyColexLe_zero' _⟩
  | .branch [] => exact absurd rfl (RootedPartitionTree.isPartition_branch_iff.mp hp).1
  | .branch [c] =>
    obtain ⟨_, hle4_c⟩ := spAllLe4_branch_iff.mp hle4
    have hc_part := (RootedPartitionTree.isPartition_branch_iff.mp hp).2.2 c (by simp)
    have hsup : c.support = (RootedPartitionTree.branch [c]).support := by
      simp [RootedPartitionTree.support_branch]
    have res := spLb_spec c hc_part (hle4_c c (by simp))
    rw [← hsup]
    exact ⟨polyColexLe_trans res.1
        (by rw [spSerial_branch]; simpa using polyColexLe_add_right_self _ _),
      polyColexLe_trans res.2 (by
        rw [spParallel_branch, List.foldr_cons, List.foldr_nil,
          polyColexMax_eq_left' (polyColexLe_zero' _)]
        exact polyColexLe_add_right_self _ _)⟩
  | .branch (c :: b :: bs) =>
    obtain ⟨hle4_root, hle4_c⟩ := spAllLe4_branch_iff.mp hle4
    have hpart_b := RootedPartitionTree.isPartition_branch_iff.mp hp
    have hih : ∀ x ∈ c :: b :: bs,
        polyColexLe (((spLb (fin7ToMask x.support)).1 : Polynomial ℕ) * Polynomial.X ^ 4 +
            ((spLb (fin7ToMask x.support)).2.1 : Polynomial ℕ) * Polynomial.X ^ 3) (spSerial x) ∧
          polyColexLe (((spLb (fin7ToMask x.support)).2.2.1 : Polynomial ℕ) * Polynomial.X ^ 4 +
            ((spLb (fin7ToMask x.support)).2.2.2 : Polynomial ℕ) * Polynomial.X ^ 3)
            (spParallel x) :=
      fun x hx ↦ have := List.sizeOf_lt_of_mem hx; spLb_spec x (hpart_b.2.2 x hx) (hle4_c x hx)
    have hlen : (c :: b :: bs).length ≤ 8 := by
      have hcard : ∀ l : List (RootedPartitionTree (Fin 7)),
          l.Pairwise (fun a b ↦ Disjoint a.support b.support) →
          (∀ x ∈ l, x.support.Nonempty) →
          l.length ≤ (l.foldr (fun x acc ↦ x.support ∪ acc) (∅ : Finset (Fin 7))).card := by
        intro l hpw hne; induction l with
        | nil => simp
        | cons x xs ihxs =>
          rw [List.pairwise_cons] at hpw; obtain ⟨i, hi⟩ := hne x (by simp)
          have hdisj := sp_disjoint_foldr hpw.1
          change xs.length + 1 ≤
            (x.support ∪ xs.foldr (fun (y : RootedPartitionTree (Fin 7)) acc ↦
              y.support ∪ acc) ∅).card
          rw [Finset.card_union_of_disjoint hdisj]
          have hpos : 1 ≤ x.support.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hrest := ihxs hpw.2 (fun y hy ↦ hne y (by simp [hy]))
          omega
      have hle7 : (c :: b :: bs).length ≤
          (RootedPartitionTree.branch (c :: b :: bs)).support.card := by
        rw [RootedPartitionTree.support_branch]
        exact hcard _ hpart_b.2.1 fun x hx ↦ (hpart_b.2.2 x hx).support_nonempty
      have hcard7 : (RootedPartitionTree.branch (c :: b :: bs)).support.card ≤ 7 :=
        (Finset.card_le_univ _).trans_eq (by decide)
      omega
    let m := fin7ToMask (RootedPartitionTree.branch (c :: b :: bs)).support
    let A := (c :: b :: bs).foldr (fun x acc ↦ spCutMask (fin7ToMask x.support) ||| acc) 0
    have hm_lt : m < 128 := fin7ToMask_lt _
    have hm_ne0 : m ≠ 0 := fun h0 ↦
      hp.support_nonempty.ne_empty ((fin7ToMask_eq_zero_iff _).mp h0)
    have hA_lt : A < 1024 := spActive_lt _
    have hpopA : pop10 A ≤ 4 := by rwa [← maskToFin10_card, ← spActive_eq_maskToFin10]
    have hcut_sub : (spCutMask m &&& A == spCutMask m) = true := by
      refine (maskToFin10_subset_iff_and (b := A) (spCutMask_lt m)).mp ?_
      rw [← spCut_eq_maskToFin10, ← spActive_eq_maskToFin10]
      intro ℓ hℓ
      simp only [spCut, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_univ, true_and] at hℓ
      obtain ⟨⟨i, hi, hℓi⟩, hExt⟩ := hℓ
      obtain ⟨x, hx, hix⟩ := RootedPartitionTree.mem_support_branch_iff.mp hi
      refine mem_spActive_iff.mpr ⟨x, hx, Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hix, hℓi⟩, ?_⟩⟩
      rcases hExt with ⟨j, hj, hℓj⟩ | ho
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,
            fun hjx ↦ hj (RootedPartitionTree.mem_support_branch_iff.mpr ⟨x, hx, hjx⟩)⟩, hℓj⟩)
      · exact Finset.mem_union_right _ ho
    have hok := (spAllN_eq_true_iff.mp spDp_ok) m hm_lt
    simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq, hm_ne0, false_or,
      spAllN_eq_true_iff] at hok
    have hdp_raw := hok A hA_lt
    have hcut_eq : spCutMask m &&& A = spCutMask m := beq_iff_eq.mp hcut_sub
    simp only [decide_eq_true_eq, Nat.not_lt_of_ge hpopA, false_or, bne_iff_ne, ne_eq,
      hcut_eq, not_true_eq_false] at hdp_raw
    have hsub_r : ∀ r ∈ c :: b :: bs, (spCutMask (fin7ToMask r.support) &&& A ==
        spCutMask (fin7ToMask r.support)) = true := fun r hr ↦
      (maskToFin10_subset_iff_and (b := A) (spCutMask_lt _)).mp (by
        rw [← spCut_eq_maskToFin10, ← spActive_eq_maskToFin10]
        exact fun ℓ hℓ ↦ mem_spActive_iff.mpr ⟨r, hr, hℓ⟩)
    have hne_r : ∀ r ∈ c :: b :: bs, fin7ToMask r.support ≠ m := by
      intro r hr heq
      have hsup : r.support = (RootedPartitionTree.branch (c :: b :: bs)).support :=
        fin7ToMask_injective heq
      have hpw_c := (List.pairwise_cons.mp hpart_b.2.1).1
      rcases List.mem_cons.mp hr with rfl | hrbs
      · obtain ⟨i, hi⟩ := (hpart_b.2.2 b (by simp)).support_nonempty
        exact Finset.disjoint_right.mp (hpw_c b (by simp)) hi
          (hsup ▸ RootedPartitionTree.mem_support_branch_iff.mpr ⟨b, by simp, hi⟩)
      · obtain ⟨i, hi⟩ := (hpart_b.2.2 c (by simp)).support_nonempty
        exact Finset.disjoint_left.mp (hpw_c r hrbs) hi
          (hsup ▸ RootedPartitionTree.mem_support_branch_iff.mpr ⟨c, by simp, hi⟩)
    have h0le : polyColexLe (((0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 4 +
        ((0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 3) 0 := by simpa using polyColexLe_zero' 0
    have hdp' : spDp 8 m A (fin7ToMask ((c :: b :: bs).foldr (fun c acc ↦ c.support ∪ acc) ∅))
        0 0 0 0 0 = true := by
      simpa [m, RootedPartitionTree.support_branch] using hdp_raw
    obtain ⟨hk3, hs_res, hp_res⟩ := sp_dp_sound (S := 0) (P := 0) hlen hpart_b.2.1 hpart_b.2.2
      hle4_c hih hsub_r hne_r h0le h0le hdp' (by simp)
    have hcard_eq : (spActive (c :: b :: bs)).card = pop10 A := by
      rw [spActive_eq_maskToFin10, maskToFin10_card]
    have hpow_le : polyColexLe
        ((((if pop10 A == 4 then 1 else 0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 4 +
          ((if pop10 A == 3 then 1 else 0 : ℕ) : Polynomial ℕ) * Polynomial.X ^ 3))
        (Polynomial.X ^ (spActive (c :: b :: bs)).card) := by
      rw [hcard_eq]
      rcases Nat.lt_or_eq_of_le hpopA with h3 | h4
      · rw [show pop10 A = 3 by omega, show (3 == 4) = false from rfl,
          show (3 == 3) = true from rfl]
        simpa using polyColexLe_refl _
      · rw [h4, show (4 == 4) = true from rfl, show (4 == 3) = false from rfl]
        simpa using polyColexLe_refl _
    rw [zero_add] at hs_res
    rw [spSerial_branch, spParallel_branch]
    exact ⟨polyColexLe_trans hs_res (polyColexLe_add_right _ hpow_le),
      polyColexLe_trans hp_res (polyColexLe_add_right _ hpow_le)⟩
termination_by sizeOf T

/-- `sevenPackBetterTree` strictly beats `sevenPackPaperTree` in serial cost polynomial (`L886`).
-/
theorem serialCostPoly_sevenPackBetterTree_lt_paperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ)
    (hr : 2 ≤ r) : polyColexLt
      ((sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackBetterTree)
      ((sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackPaperTree) := by
  rw [serialCostPoly_sevenPackBetterTree, serialCostPoly_sevenPackPaperTree]
  refine polyColexLt_of_lt_le (by simpa using polyColexLt_five 3 2 2 (by decide)) ?_
  rw [show (2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 : Polynomial ℕ) =
      2 * Polynomial.X ^ 5 + (2 * Polynomial.X ^ 4 + Polynomial.X ^ 3) from by ring]
  exact polyColexLe_add_left_self _ _

/-- `sevenPackBetterTree` strictly beats `sevenPackPaperTree` in parallel cost polynomial
(`L886`). -/
theorem parallelCostPoly_sevenPackBetterTree_lt_paperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ)
    (hr : 2 ≤ r) : polyColexLt
      ((sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackBetterTree)
      ((sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackPaperTree) := by
  rw [parallelCostPoly_sevenPackBetterTree, parallelCostPoly_sevenPackPaperTree]
  simpa using polyColexLt_five 2 2 2 (by decide)

/-- `sevenPackPaperTree` does not realize `clusterCostPoly` for `sevenPackDiagram` (`L886`). -/
theorem sevenPack_clusterCostPoly_ne_paperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).clusterCostPoly ≠
      (sevenPackDiagram lo hi hle r hr).serialCostPoly sevenPackPaperTree := by
  intro h
  have hle' := (sevenPackDiagram lo hi hle r hr).clusterCostPoly_le
    (sevenPackBetterTree_isClusterTree lo hi hle r hr)
  rw [h] at hle'
  exact (polyColexLt_irrefl _)
    (polyColexLt_of_lt_le (serialCostPoly_sevenPackBetterTree_lt_paperTree lo hi hle r hr) hle')

/-- `sevenPackPaperTree` does not realize `parallelClusterCostPoly` for `sevenPackDiagram`
(`L886`). -/
theorem sevenPack_parallelClusterCostPoly_ne_paperTree (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ)
    (hr : 2 ≤ r) : (sevenPackDiagram lo hi hle r hr).parallelClusterCostPoly ≠
      (sevenPackDiagram lo hi hle r hr).parallelCostPoly sevenPackPaperTree := by
  intro h
  have hle' := (sevenPackDiagram lo hi hle r hr).parallelClusterCostPoly_le
    (sevenPackBetterTree_isClusterTree lo hi hle r hr)
  rw [h] at hle'
  exact (polyColexLt_irrefl _)
    (polyColexLt_of_lt_le (parallelCostPoly_sevenPackBetterTree_lt_paperTree lo hi hle r hr) hle')

/-- Exact serial optimal cost polynomial of `sevenPackDiagram` is `3 * X ^ 4 + 2 * X ^ 3`. -/
theorem sevenPack_clusterCostPoly_eq (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).clusterCostPoly =
      3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  let D := sevenPackDiagram lo hi hle r hr
  have hub : polyColexLe D.clusterCostPoly (3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3) := by
    rw [← serialCostPoly_sevenPackBetterTree lo hi hle r hr]
    exact D.clusterCostPoly_le (sevenPackBetterTree_isClusterTree lo hi hle r hr)
  obtain ⟨T, hT, hTeq⟩ := D.exists_tree_serialCostPoly_eq
  obtain ⟨_, hp, hs⟩ := (WiringDiagram.isClusterTree_iff _ _).mp hT
  have hlb : polyColexLe (3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3) (spSerial T) := by
    by_cases hle4 : spAllLe4 T
    · have hspec := (spLb_spec T hp hle4).1
      have h127 : fin7ToMask T.support = 127 := (fin7ToMask_eq_127_iff _).mpr hs
      simpa [h127, spLb] using hspec
    · exact polyColexLe_trans (polyColexLe_iff.mpr (Or.inr (by
        simpa using polyColexLt_five 3 2 1 (by decide)))) (sp_cost_of_not_allLe4 T hle4).1
  rw [← serialCostPoly_sevenPack_eq lo hi hle r hr T, hTeq] at hlb
  exact polyColexLe_antisymm hub hlb

/-- Exact parallel optimal cost polynomial of `sevenPackDiagram` is `2 * X ^ 4 + 2 * X ^ 3`. -/
theorem sevenPack_parallelClusterCostPoly_eq (lo hi : ℝ) (hle : lo ≤ hi) (r : ℕ) (hr : 2 ≤ r) :
    (sevenPackDiagram lo hi hle r hr).parallelClusterCostPoly =
      2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
  let D := sevenPackDiagram lo hi hle r hr
  have hub :
      polyColexLe D.parallelClusterCostPoly (2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3) := by
    rw [← parallelCostPoly_sevenPackBetterTree lo hi hle r hr]
    exact D.parallelClusterCostPoly_le (sevenPackBetterTree_isClusterTree lo hi hle r hr)
  obtain ⟨T, hT, hTeq⟩ := D.exists_tree_parallelCostPoly_eq
  obtain ⟨_, hp, hs⟩ := (WiringDiagram.isClusterTree_iff _ _).mp hT
  have hlb : polyColexLe (2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3) (spParallel T) := by
    by_cases hle4 : spAllLe4 T
    · have hspec := (spLb_spec T hp hle4).2
      have h127 : fin7ToMask T.support = 127 := (fin7ToMask_eq_127_iff _).mpr hs
      simpa [h127, spLb] using hspec
    · exact polyColexLe_trans (polyColexLe_iff.mpr (Or.inr (by
        simpa using polyColexLt_five 2 2 1 (by decide)))) (sp_cost_of_not_allLe4 T hle4).2
  rw [← parallelCostPoly_sevenPack_eq lo hi hle r hr T, hTeq] at hlb
  exact polyColexLe_antisymm hub hlb

end SevenPackOptima

end Papers.arxiv_1609_00061
