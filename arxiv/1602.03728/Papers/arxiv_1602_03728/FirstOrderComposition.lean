module

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_1602_03728.DiffOpMultiplications

import Mathlib.Data.Finset.Sort

/-!
# Set-Partition Formula for Compositions of First-Order Differential Operators

This module formalizes Section 3 of A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion
formula"* (`arXiv:1602.03728v1`), expressing any composition $L_m \diamond \cdots \diamond L_1$
of formal first-order differential operators (vector fields) as a sum over set partitions
$\pi \in \Pi(m)$ of black products of white-nested block operators $L_A$:

- For a nonempty finite subset $A = \{i_1 < i_2 < \cdots < i_s\} \subseteq \mathbb{N}$,
  $h(A) = i_1 = \min(A)$ is the head element, $b(A) = A \setminus \{h(A)\} = \{i_2, \ldots, i_s\}$
  is the body, $L_A^\diamond = L_{i_s} \diamond \cdots \diamond L_{i_1}$ is the descending
  composition product (`MvDiffOp.compDesc`), and $L_A = L_{b(A)}^\diamond \circ L_{h(A)}$ is the
  white-acted block operator (`MvDiffOp.blockOp`).
- For a finite partition $\pi = \{A_1, \ldots, A_k\} \in \Pi(m)$ of $[m] = \{1, \ldots, m\}$,
  $L_\pi^\bullet = L_{A_1} \bullet \cdots \bullet L_{A_k}$ is the product in the commutative black
  algebra `BlackMvDiffOp n R` (`MvDiffOp.partBlackProd`).
- `MvDiffOp.toBlack_compDesc_Icc_eq_sum_finpartition` proves Theorem 4
  ($L_m \diamond \cdots \diamond L_1 = \sum_{\pi \in \Pi(m)} L_\pi^\bullet$) via the inductive
  identities Eq. (1), Eq. (2), and Eq. (3), and
  `MvDiffOp.comp_three_mem_vect_eq` / `MvDiffOp.toBlack_comp_three_mem_vect_eq` formalize the
  explicit $5$-partition expansion for $m = 3$.

## Main declarations

- `MvDiffOp.headElem`, `MvDiffOp.bodySet`, `MvDiffOp.compDesc`, `MvDiffOp.blockOp`,
  `MvDiffOp.partBlackProd`: combinatorial block decomposition of subsets and set partitions into
  differential operators.
- `MvDiffOp.white_blockOp_eq_insert`: Eq. (1),
  $L_{m+1} \circ L_A = L_{A \cup \{m+1\}}$ when $m + 1$ exceeds all elements of $A \ne \emptyset$.
- `MvDiffOp.sum_white_partBlackProd_eq_sum_card_gt_one`,
  `MvDiffOp.sum_card_eq_one_partBlackProd_eq_sum_mul`: Eqs. (2) and (3)
  partitioning $\Pi(m + 1)$ into $\Pi(m + 1)^{(>1)}$ and $\Pi(m + 1)^{(1)}$.
- `MvDiffOp.toBlack_compDesc_Icc_eq_sum_finpartition`,
  `MvDiffOp.compDesc_Icc_eq_ofBlack_sum_finpartition`: Theorem 4.
- `MvDiffOp.toBlack_comp_three_mem_vect_eq`, `MvDiffOp.comp_three_mem_vect_eq`,
  `MvDiffOp.toBlack_compDesc_three_eq`: Section 3 Example ($5$ partitions of $[3] = \{1, 2, 3\}$).

## Source correspondence

All declarations live under `namespace Papers.arxiv_1602_03728`.

- Section 3 (`arXiv:1602.03728v1`, lines 126–201):
  - Definitions of $h(A)$, $b(A)$, $L_A^\diamond$, $L_A$, $\Pi(m)$, $L_\pi^\bullet$
    (lines 128–139): `MvDiffOp.headElem`, `MvDiffOp.bodySet`, `MvDiffOp.compDesc`,
    `MvDiffOp.blockOp`, `MvDiffOp.partBlackProd`.
  - Theorem 4 and proof identities Eq. (1), Eq. (2), Eq. (3) (lines 140–191):
    `MvDiffOp.white_blockOp_eq_insert`,
    `MvDiffOp.sum_white_partBlackProd_eq_sum_card_gt_one`,
    `MvDiffOp.sum_card_eq_one_partBlackProd_eq_sum_mul`,
    `MvDiffOp.toBlack_compDesc_Icc_eq_sum_finpartition`,
    `MvDiffOp.compDesc_Icc_eq_ofBlack_sum_finpartition`.
  - Section 3 Example for $[3] = \{1, 2, 3\}$ (lines 193–200):
    `MvDiffOp.toBlack_comp_three_mem_vect_eq`, `MvDiffOp.comp_three_mem_vect_eq`,
    `MvDiffOp.toBlack_compDesc_three_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1602_03728

namespace MvDiffOp

section SubsetOperators

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Head element `h(A) = min(A)` of a nonempty finite subset `A ⊆ ℕ`. -/
def headElem (A : Finset ℕ) (hA : A.Nonempty) : ℕ :=
  A.min' hA

/-- Definitional unfolding of `MvDiffOp.headElem`. -/
theorem headElem_def (A : Finset ℕ) (hA : A.Nonempty) :
    headElem A hA = A.min' hA := rfl

@[simp]
theorem headElem_singleton (a : ℕ) :
    headElem ({a} : Finset ℕ) (Finset.singleton_nonempty a) = a := by
  simp [headElem_def]

/-- Body subset `b(A) = A \ {min(A)}` of a finite subset `A ⊆ ℕ` (`∅` if `A = ∅`). -/
def bodySet (A : Finset ℕ) : Finset ℕ :=
  if h : A.Nonempty then A.erase (A.min' h) else ∅

/-- Definitional unfolding of `MvDiffOp.bodySet`. -/
theorem bodySet_def (A : Finset ℕ) :
    bodySet A = if h : A.Nonempty then A.erase (A.min' h) else ∅ := rfl

@[simp]
theorem bodySet_empty : bodySet (∅ : Finset ℕ) = ∅ := by
  simp [bodySet_def]

/-- Evaluation of `MvDiffOp.bodySet` on a nonempty finite set `A`. -/
theorem bodySet_of_nonempty {A : Finset ℕ} (hA : A.Nonempty) :
    bodySet A = A.erase (A.min' hA) :=
  dite_eq_left hA

@[simp]
theorem bodySet_singleton (a : ℕ) : bodySet ({a} : Finset ℕ) = ∅ := by
  simp [bodySet_def]

/-- Adjoining an element `m` strictly greater than every element of a nonempty set `A` preserves
`headElem`: `h(A ∪ {m}) = h(A)`. -/
theorem headElem_insert_gt {A : Finset ℕ} (hA : A.Nonempty) {m : ℕ}
    (hm : ∀ a ∈ A, a < m) :
    headElem (insert m A) (Finset.insert_nonempty m A) = headElem A hA := by
  rw [headElem_def, headElem_def]
  apply le_antisymm
  · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem A hA))
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact le_of_lt (hm _ (Finset.min'_mem A hA))
    · exact Finset.min'_le A x hxA

/-- Adjoining an element `m` strictly greater than every element of a nonempty set `A` inserts `m`
into the body: `b(A ∪ {m}) = b(A) ∪ {m}`. -/
theorem bodySet_insert_gt {A : Finset ℕ} (hA : A.Nonempty) {m : ℕ}
    (hm : ∀ a ∈ A, a < m) :
    bodySet (insert m A) = insert m (bodySet A) := by
  have hhead : (insert m A).min' (Finset.insert_nonempty m A) = A.min' hA :=
    headElem_insert_gt hA hm
  have hne : m ≠ A.min' hA := (hm _ (Finset.min'_mem A hA)).ne'
  rw [bodySet_of_nonempty (Finset.insert_nonempty m A), bodySet_of_nonempty hA, hhead,
    Finset.erase_insert_of_ne hne]

/-- Descending composition product `L_A^⋄ = L_{i_s} ⋄ ⋯ ⋄ L_{i_1}` for a finite subset
`A = {i_1 < ⋯ < i_s} ⊆ ℕ` (`1` when `A = ∅`). -/
def compDesc (L : ℕ → MvDiffOp n R) (A : Finset ℕ) : MvDiffOp n R :=
  (((A.sort (· ≤ ·)).reverse).map L).prod

/-- Definitional unfolding of `MvDiffOp.compDesc`. -/
theorem compDesc_def (L : ℕ → MvDiffOp n R) (A : Finset ℕ) :
    compDesc L A = (((A.sort (· ≤ ·)).reverse).map L).prod := rfl

@[simp]
theorem compDesc_empty (L : ℕ → MvDiffOp n R) :
    compDesc L ∅ = 1 := by
  simp [compDesc_def]

@[simp]
theorem compDesc_singleton (L : ℕ → MvDiffOp n R) (a : ℕ) :
    compDesc L {a} = L a := by
  simp [compDesc_def]

private lemma sort_insert_max {A : Finset ℕ} {m : ℕ} (hm : ∀ a ∈ A, a < m) :
    (insert m A).sort (· ≤ ·) = A.sort (· ≤ ·) ++ [m] := by
  have hm_not : m ∉ A := fun h ↦ (hm m h).false
  have hnodup : (A.sort (· ≤ ·) ++ [m]).Nodup := by
    rw [List.nodup_append]
    refine ⟨A.sort_nodup (· ≤ ·), List.nodup_singleton m, fun x hx y hy hxy ↦ ?_⟩
    have hxA : x ∈ A := (A.mem_sort (· ≤ ·)).mp hx
    have hym : y = m := List.mem_singleton.mp hy
    exact hm_not (hym ▸ hxy ▸ hxA)
  have hto : (A.sort (· ≤ ·) ++ [m]).toFinset = insert m A := by
    ext x
    simp only [List.toFinset_append, Finset.sort_toFinset, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [← hto]
  exact (List.toFinset_sort (fun a b : ℕ ↦ a ≤ b) hnodup).mpr <|
    List.pairwise_append.mpr
      ⟨A.pairwise_sort (· ≤ ·), List.pairwise_singleton (· ≤ ·) m,
        fun x hx y hy ↦ le_of_lt (List.mem_singleton.mp hy ▸ hm x ((A.mem_sort (· ≤ ·)).mp hx))⟩

/-- Appending a strictly larger index `m` multiplies `compDesc` on the left:
`L_{A ∪ {m}}^⋄ = L_m ⋄ L_A^⋄`. -/
theorem compDesc_insert_gt (L : ℕ → MvDiffOp n R) {A : Finset ℕ} {m : ℕ}
    (hm : ∀ a ∈ A, a < m) :
    compDesc L (insert m A) = L m * compDesc L A := by
  rw [compDesc_def, compDesc_def, sort_insert_max hm, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons]

/-- Recurrence `L_{[m+1]}^⋄ = L_{m+1} ⋄ L_{[m]}^⋄` on discrete intervals `Finset.Icc 1 m`. -/
theorem compDesc_Icc_succ (L : ℕ → MvDiffOp n R) (m : ℕ) :
    compDesc L (Finset.Icc 1 (m + 1)) = L (m + 1) * compDesc L (Finset.Icc 1 m) := by
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins]
  exact compDesc_insert_gt L fun a ha ↦ by have := Finset.mem_Icc.mp ha; omega

/-- For a constant operator `L_k = L`, `compDesc (fun _ ↦ L) A = L ^ A.card`. -/
theorem compDesc_const (L : MvDiffOp n R) (A : Finset ℕ) :
    compDesc (fun _ ↦ L) A = L ^ A.card := by
  have hlen : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp
  rw [compDesc_def, List.map_const', hlen, List.prod_replicate]

/-- White-nested block operator `L_A = L_{b(A)}^⋄ ∘ L_{h(A)}` for a nonempty subset `A ⊆ ℕ`
(`0` if `A = ∅`). -/
def blockOp (L : ℕ → MvDiffOp n R) (A : Finset ℕ) : MvDiffOp n R :=
  if h : A.Nonempty then white (compDesc L (bodySet A)) (L (headElem A h)) else 0

/-- Definitional unfolding of `MvDiffOp.blockOp`. -/
theorem blockOp_def (L : ℕ → MvDiffOp n R) (A : Finset ℕ) :
    blockOp L A =
      if h : A.Nonempty then white (compDesc L (bodySet A)) (L (headElem A h)) else 0 := rfl

@[simp]
theorem blockOp_empty (L : ℕ → MvDiffOp n R) : blockOp L ∅ = 0 := by
  simp [blockOp_def]

/-- Evaluation of `MvDiffOp.blockOp` on a nonempty subset `A`. -/
theorem blockOp_of_nonempty (L : ℕ → MvDiffOp n R) {A : Finset ℕ} (hA : A.Nonempty) :
    blockOp L A = white (compDesc L (bodySet A)) (L (headElem A hA)) :=
  dite_eq_left hA

@[simp]
theorem blockOp_singleton (L : ℕ → MvDiffOp n R) (a : ℕ) :
    blockOp L {a} = L a := by
  rw [blockOp_of_nonempty L (Finset.singleton_nonempty a), bodySet_singleton, compDesc_empty,
    headElem_singleton, one_white]

/-- Explicit two-element evaluation `L_{{a, b}} = L_b ∘ L_a` for `a < b`. -/
theorem blockOp_pair (L : ℕ → MvDiffOp n R) {a b : ℕ} (hab : a < b) :
    blockOp L {a, b} = white (L b) (L a) := by
  have hpair : ({a, b} : Finset ℕ) = insert b {a} := by ext x; simp [or_comm]
  have hb_sing : (insert b ∅ : Finset ℕ) = {b} := rfl
  rw [hpair, blockOp_of_nonempty L (Finset.insert_nonempty b {a}),
    headElem_insert_gt (Finset.singleton_nonempty a) (by simp [hab]),
    bodySet_insert_gt (Finset.singleton_nonempty a) (by simp [hab]),
    headElem_singleton, bodySet_singleton, hb_sing, compDesc_singleton]

/-- Explicit three-element evaluation `L_{{a, b, c}} = (L_c ⋄ L_b) ∘ L_a` for `a < b < c`. -/
theorem blockOp_triple (L : ℕ → MvDiffOp n R) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    blockOp L {a, b, c} = white (L c * L b) (L a) := by
  have htri : ({a, b, c} : Finset ℕ) = insert c (insert b {a}) := by
    ext x; simp [or_comm, or_left_comm]
  have h1 : ∀ x ∈ ({a} : Finset ℕ), x < b := by simp [hab]
  have h2 : ∀ x ∈ (insert b ({a} : Finset ℕ)), x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxa
    · exact hbc
    · rw [Finset.mem_singleton.mp hxa]; exact lt_trans hab hbc
  have hb_sing : (insert b ∅ : Finset ℕ) = {b} := rfl
  rw [htri, blockOp_of_nonempty L (Finset.insert_nonempty c _),
    headElem_insert_gt (Finset.insert_nonempty b {a}) h2,
    headElem_insert_gt (Finset.singleton_nonempty a) h1,
    bodySet_insert_gt (Finset.insert_nonempty b {a}) h2,
    bodySet_insert_gt (Finset.singleton_nonempty a) h1,
    headElem_singleton, bodySet_singleton, hb_sing,
    compDesc_insert_gt L (by simp [hbc]), compDesc_singleton]

/-- For a constant operator `L_k = L` and nonempty `A`,
`blockOp (fun _ ↦ L) A = L^{|A| - 1} ∘ L`. -/
theorem blockOp_const (L : MvDiffOp n R) {A : Finset ℕ} (hA : A.Nonempty) :
    blockOp (fun _ ↦ L) A = white (L ^ (A.card - 1)) L := by
  have hcard : (bodySet A).card = A.card - 1 := by
    rw [bodySet_of_nonempty hA, Finset.card_erase_of_mem (Finset.min'_mem A hA)]
  rw [blockOp_of_nonempty _ hA, compDesc_const, hcard]

/-- Adjoining an index `m` strictly greater than every element of a nonempty subset `A` satisfies
`L_m ∘ L_A = L_{A ∪ {m}}` whenever `L_m ∈ vectSubmodule n R`. -/
theorem white_blockOp_eq_insert {L : ℕ → MvDiffOp n R} {A : Finset ℕ} (hA : A.Nonempty)
    {m : ℕ} (hm : ∀ a ∈ A, a < m) (hLm : L m ∈ vectSubmodule n R) :
    white (L m) (blockOp L A) = blockOp L (insert m A) := by
  have hm_body : ∀ a ∈ bodySet A, a < m := fun a ha ↦ by
    rw [bodySet_of_nonempty hA] at ha
    exact hm a (Finset.mem_of_mem_erase ha)
  rw [blockOp_of_nonempty L hA, blockOp_of_nonempty L (Finset.insert_nonempty m A),
    white_white_eq_comp_white hLm, headElem_insert_gt hA hm, bodySet_insert_gt hA hm,
    compDesc_insert_gt L hm_body]

end SubsetOperators

section PartitionFormula

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Black-algebra product `L_π^• = ∏_{A ∈ π.parts} toBlack (blockOp L A)` associated to a finite
set partition `π : Finpartition s`. -/
def partBlackProd (L : ℕ → MvDiffOp n R) {s : Finset ℕ} (π : Finpartition s) :
    BlackMvDiffOp n R :=
  ∏ A ∈ π.parts, toBlack (blockOp L A)

/-- Definitional unfolding of `MvDiffOp.partBlackProd`. -/
theorem partBlackProd_def (L : ℕ → MvDiffOp n R) {s : Finset ℕ} (π : Finpartition s) :
    partBlackProd L π = ∏ A ∈ π.parts, toBlack (blockOp L A) := rfl

private lemma Icc_succ_eq_insert (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private def insertSingletonIcc (m : ℕ)
    (π : Finpartition (Finset.Icc 1 m)) : Finpartition (Finset.Icc 1 (m + 1)) :=
  π.extend (Finset.singleton_ne_empty (m + 1))
    (Finset.disjoint_singleton_right.mpr (by simp))
    (by
      change Finset.Icc 1 m ∪ {m + 1} = Finset.Icc 1 (m + 1)
      rw [Finset.union_comm, Finset.singleton_union, ← Icc_succ_eq_insert m])

private lemma parts_insertSingletonIcc (m : ℕ) (π : Finpartition (Finset.Icc 1 m)) :
    (insertSingletonIcc m π).parts = insert {m + 1} π.parts := rfl

private lemma singleton_notMem_parts_Icc (m : ℕ) (π : Finpartition (Finset.Icc 1 m)) :
    ({m + 1} : Finset ℕ) ∉ π.parts := fun hmem ↦ by
  have hm := π.subset hmem (Finset.mem_singleton_self (m + 1))
  simp at hm

private lemma part_insertSingletonIcc_self (m : ℕ) (π : Finpartition (Finset.Icc 1 m)) :
    (insertSingletonIcc m π).part (m + 1) = {m + 1} :=
  (insertSingletonIcc m π).part_eq_of_mem
    (by rw [parts_insertSingletonIcc]; exact Finset.mem_insert_self _ _)
    (Finset.mem_singleton_self (m + 1))

private def insertIntoBlockIcc (m : ℕ) (π : Finpartition (Finset.Icc 1 m))
    (A : Finset ℕ) (hA : A ∈ π.parts) : Finpartition (Finset.Icc 1 (m + 1)) :=
  Finpartition.ofExistsUnique (insert (insert (m + 1) A) (π.parts.erase A))
    (fun p hp x hx ↦ by
      rw [Icc_succ_eq_insert]
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (π.subset hA hxA)
      · exact Finset.mem_insert_of_mem (π.subset (Finset.mem_of_mem_erase hp') hx))
    (fun x hx ↦ by
      rw [Icc_succ_eq_insert] at hx
      have hm_not : m + 1 ∉ Finset.Icc 1 m := by simp
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · refine ⟨insert (m + 1) A,
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro B ⟨hB, hmB⟩
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · rfl
        · exact absurd (π.subset (Finset.mem_of_mem_erase hB') hmB) hm_not
      · obtain ⟨B, ⟨hB, hxB⟩, huniq⟩ := π.existsUnique_mem hxs
        by_cases hBA : B = A
        · subst hBA
          refine ⟨insert (m + 1) B,
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxB⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · rfl
          · have hCB : C = B := huniq C ⟨Finset.mem_of_mem_erase hC', hxC⟩
            exact absurd hCB (Finset.mem_erase.mp hC').1
        · refine ⟨B, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBA, hB⟩), hxB⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · rcases Finset.mem_insert.mp hxC with rfl | hxA
            · exact absurd hxs hm_not
            · exact absurd (huniq A ⟨hA, hxA⟩).symm hBA
          · exact huniq C ⟨Finset.mem_of_mem_erase hC', hxC⟩)
    (fun hemp ↦ by
      rcases Finset.mem_insert.mp hemp with h1 | h2
      · exact Finset.insert_ne_empty (m + 1) A h1.symm
      · exact π.empty_notMem_parts (Finset.mem_of_mem_erase h2))

private lemma parts_insertIntoBlockIcc (m : ℕ) (π : Finpartition (Finset.Icc 1 m))
    (A : Finset ℕ) (hA : A ∈ π.parts) :
    (insertIntoBlockIcc m π A hA).parts = insert (insert (m + 1) A) (π.parts.erase A) := rfl

private lemma insert_notMem_erase_parts_Icc (m : ℕ) (π : Finpartition (Finset.Icc 1 m))
    (A : Finset ℕ) :
    insert (m + 1) A ∉ π.parts.erase A := fun hmem ↦ by
  have hm := π.subset (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self (m + 1) A)
  simp at hm

private lemma part_insertIntoBlockIcc_self (m : ℕ) (π : Finpartition (Finset.Icc 1 m))
    (A : Finset ℕ) (hA : A ∈ π.parts) :
    (insertIntoBlockIcc m π A hA).part (m + 1) = insert (m + 1) A :=
  (insertIntoBlockIcc m π A hA).part_eq_of_mem
    (by rw [parts_insertIntoBlockIcc]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self (m + 1) A)

private lemma avoid_singleton_succ_Icc (m : ℕ) :
    Finset.Icc 1 (m + 1) \ {m + 1} = Finset.Icc 1 m := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  omega

private def dropSuccIcc (m : ℕ) (B : Finpartition (Finset.Icc 1 (m + 1))) :
    Finpartition (Finset.Icc 1 m) :=
  (B.avoid {m + 1}).copy (avoid_singleton_succ_Icc m)

private lemma parts_dropSuccIcc_of_singleton (m : ℕ) {B : Finpartition (Finset.Icc 1 (m + 1))}
    (h1 : B.part (m + 1) = {m + 1}) :
    (dropSuccIcc m B).parts = B.parts.erase {m + 1} := by
  ext C
  simp only [dropSuccIcc, Finpartition.copy_parts, Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨D, hD, hnotle, rfl⟩
    have hD_ne : D ≠ {m + 1} := fun h ↦ hnotle h.le
    have hm_not_D : m + 1 ∉ D := fun hmD ↦ hD_ne (h1 ▸ (B.part_eq_of_mem hD hmD).symm)
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm_not_D]
    exact ⟨hD_ne, hD⟩
  · rintro ⟨hC_ne, hC⟩
    have hm_not_C : m + 1 ∉ C := fun hmC ↦ hC_ne (h1 ▸ (B.part_eq_of_mem hC hmC).symm)
    obtain ⟨x, hxC⟩ := B.nonempty_of_mem_parts hC
    have hnotle : ¬ C ≤ {m + 1} := fun hle ↦
      hm_not_C (Finset.mem_singleton.mp (hle hxC) ▸ hxC)
    refine ⟨C, hC, hnotle, ?_⟩
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm_not_C]

private lemma parts_dropSuccIcc_of_card_gt_one (m : ℕ) {B : Finpartition (Finset.Icc 1 (m + 1))}
    (hgt : 1 < (B.part (m + 1)).card) :
    (dropSuccIcc m B).parts =
      insert ((B.part (m + 1)).erase (m + 1)) (B.parts.erase (B.part (m + 1))) := by
  set P := B.part (m + 1)
  have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hP_mem : P ∈ B.parts := B.part_mem.mpr hm_mem
  have hP_not_le : ¬ P ≤ {m + 1} := fun hle ↦ by
    have hcard := Finset.card_le_card hle
    simp only [Finset.card_singleton] at hcard
    omega
  ext C
  simp only [dropSuccIcc, Finpartition.copy_parts, Finpartition.mem_avoid, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨D, hD, _, rfl⟩
    by_cases hDP : D = P
    · subst hDP
      left
      exact Finset.sdiff_singleton_eq_erase (m + 1) P
    · right
      have hm_not_D : m + 1 ∉ D := fun hmD ↦ hDP (B.part_eq_of_mem hD hmD).symm
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm_not_D]
      exact ⟨hDP, hD⟩
  · rintro (rfl | ⟨hCP, hC⟩)
    · exact ⟨P, hP_mem, hP_not_le, Finset.sdiff_singleton_eq_erase (m + 1) P⟩
    · have hm_not_C : m + 1 ∉ C := fun hmC ↦ hCP (B.part_eq_of_mem hC hmC).symm
      obtain ⟨x, hxC⟩ := B.nonempty_of_mem_parts hC
      have hnotle : ¬ C ≤ {m + 1} := fun hle ↦
        hm_not_C (Finset.mem_singleton.mp (hle hxC) ▸ hxC)
      refine ⟨C, hC, hnotle, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm_not_C]

/-- Sum of `L_{m+1} ∘ L_π^•` over `π ∈ Π(m)` equals the sum of `L_B^•` over partitions
`B ∈ Π(m + 1)` whose block containing `m + 1` has cardinality strictly greater than `1`. -/
theorem sum_white_partBlackProd_eq_sum_card_gt_one (L : ℕ → MvDiffOp n R) (m : ℕ)
    (hLm : L (m + 1) ∈ vectSubmodule n R) :
    (∑ π : Finpartition (Finset.Icc 1 m),
        toBlack (white (L (m + 1)) (BlackMvDiffOp.ofBlack (partBlackProd L π)))) =
      ∑ B ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 (m + 1)))).filter
          (fun B ↦ 1 < (B.part (m + 1)).card),
        partBlackProd L B := by
  have hstep :
      ∀ π : Finpartition (Finset.Icc 1 m),
        toBlack (white (L (m + 1)) (BlackMvDiffOp.ofBlack (partBlackProd L π))) =
          ∑ A ∈ π.parts.attach, partBlackProd L (insertIntoBlockIcc m π A.1 A.2) := by
    intro π
    rw [partBlackProd_def, white_finset_prod_black hLm, ← Finset.sum_attach π.parts]
    refine Finset.sum_congr rfl fun ⟨A, hA⟩ _ ↦ ?_
    have hA_ne : A.Nonempty := π.nonempty_of_mem_parts hA
    have hm_gt : ∀ a ∈ A, a < m + 1 := fun a ha ↦ by
      have := Finset.mem_Icc.mp (π.subset hA ha); omega
    rw [white_blockOp_eq_insert hA_ne hm_gt hLm, partBlackProd_def, parts_insertIntoBlockIcc,
      Finset.prod_insert (insert_notMem_erase_parts_Icc m π A)]
  simp_rw [hstep]
  rw [← Finset.sum_sigma (Finset.univ : Finset (Finpartition (Finset.Icc 1 m)))
    (fun π ↦ π.parts.attach) (fun p ↦ partBlackProd L (insertIntoBlockIcc m p.1 p.2.1 p.2.2))]
  refine Finset.sum_bij
    (fun p _ ↦ insertIntoBlockIcc m p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, part_insertIntoBlockIcc_self]
    have hm_not : m + 1 ∉ p.2.1 := fun hmA ↦ by
      have := Finset.mem_Icc.mp (p.1.subset p.2.2 hmA); omega
    have hpos : 0 < p.2.1.card := Finset.card_pos.mpr (p.1.nonempty_of_mem_parts p.2.2)
    rw [Finset.card_insert_of_notMem hm_not]
    omega
  · intro p₁ _ p₂ _ heq
    have hpart_eq :
        insert (m + 1) p₁.2.1 = insert (m + 1) p₂.2.1 := by
      have h := congrArg (fun B ↦ B.part (m + 1)) heq
      simpa only [part_insertIntoBlockIcc_self] using h
    have hm_not₁ : m + 1 ∉ p₁.2.1 := fun hmA ↦ by
      have := Finset.mem_Icc.mp (p₁.1.subset p₁.2.2 hmA); omega
    have hm_not₂ : m + 1 ∉ p₂.2.1 := fun hmA ↦ by
      have := Finset.mem_Icc.mp (p₂.1.subset p₂.2.2 hmA); omega
    have hA_eq : p₁.2.1 = p₂.2.1 := by
      have h := congrArg (fun S : Finset ℕ ↦ S.erase (m + 1)) hpart_eq
      simpa only [Finset.erase_insert hm_not₁, Finset.erase_insert hm_not₂] using h
    have hπ_eq : p₁.1 = p₂.1 := by
      ext C
      have hparts_eq :
          insert (insert (m + 1) p₁.2.1) (p₁.1.parts.erase p₁.2.1) =
            insert (insert (m + 1) p₂.2.1) (p₂.1.parts.erase p₂.2.1) := by
        simpa only [parts_insertIntoBlockIcc] using congrArg Finpartition.parts heq
      by_cases hCA : C = p₁.2.1
      · subst hCA
        exact iff_of_true p₁.2.2 (hA_eq ▸ p₂.2.2)
      · have hCA₂ : C ≠ p₂.2.1 := hA_eq ▸ hCA
        have hmem_iff := Finset.ext_iff.mp hparts_eq C
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase,
          ← hpart_eq] at hmem_iff
        constructor
        · intro hC₁
          have hright := hmem_iff.mp (Or.inr ⟨hCA, hC₁⟩)
          rcases hright with rfl | ⟨_, hC₂⟩
          · have hm := p₁.1.subset hC₁ (Finset.mem_insert_self (m + 1) _)
            simp at hm
          · exact hC₂
        · intro hC₂
          have hleft := hmem_iff.mpr (Or.inr ⟨hCA₂, hC₂⟩)
          rcases hleft with rfl | ⟨_, hC₁⟩
          · have hm := p₂.1.subset hC₂ (Finset.mem_insert_self (m + 1) _)
            simp at hm
          · exact hC₁
    rcases p₁ with ⟨π₁, ⟨A₁, hA₁⟩⟩
    rcases p₂ with ⟨π₂, ⟨A₂, hA₂⟩⟩
    dsimp only at hA_eq hπ_eq
    subst hπ_eq
    subst hA_eq
    rfl
  · intro B hB
    have hgt : 1 < (B.part (m + 1)).card := (Finset.mem_filter.mp hB).2
    let π := dropSuccIcc m B
    let A := (B.part (m + 1)).erase (m + 1)
    have hA_mem : A ∈ π.parts := by
      rw [parts_dropSuccIcc_of_card_gt_one m hgt]
      exact Finset.mem_insert_self _ _
    refine ⟨⟨π, ⟨A, hA_mem⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, ?_⟩
    ext C
    rw [parts_insertIntoBlockIcc]
    have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hm_P : m + 1 ∈ B.part (m + 1) := B.mem_part hm_mem
    have hins_A : insert (m + 1) A = B.part (m + 1) := Finset.insert_erase hm_P
    have hA_not : A ∉ B.parts.erase (B.part (m + 1)) := fun hmem ↦ by
      obtain ⟨x, hxA⟩ : A.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hm_P]
        omega
      have hxP : x ∈ B.part (m + 1) := Finset.mem_of_mem_erase hxA
      have hAP : A = B.part (m + 1) :=
        B.eq_of_mem_parts (Finset.mem_of_mem_erase hmem) (B.part_mem.mpr hm_mem) hxA hxP
      exact (Finset.mem_erase.mp hmem).1 hAP
    have herase_π : π.parts.erase A = B.parts.erase (B.part (m + 1)) := by
      rw [show π = dropSuccIcc m B from rfl, parts_dropSuccIcc_of_card_gt_one m hgt,
        Finset.erase_insert hA_not]
    rw [hins_A, herase_π, Finset.insert_erase (B.part_mem.mpr hm_mem)]
  · intro _ _; rfl

/-- Sum of `L_B^•` over partitions `B ∈ Π(m + 1)` in which `{m + 1}` is a singleton block equals
`∑_{π ∈ Π(m)} toBlack (L_{m+1}) * L_π^•`. -/
theorem sum_card_eq_one_partBlackProd_eq_sum_mul (L : ℕ → MvDiffOp n R) (m : ℕ) :
    (∑ B ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 (m + 1)))).filter
          (fun B ↦ (B.part (m + 1)).card = 1),
        partBlackProd L B) =
      ∑ π : Finpartition (Finset.Icc 1 m), toBlack (L (m + 1)) * partBlackProd L π := by
  symm
  refine Finset.sum_bij (fun π _ ↦ insertSingletonIcc m π) ?_ ?_ ?_ ?_
  · intro π _
    simp [part_insertSingletonIcc_self]
  · intro π₁ _ π₂ _ heq
    ext C
    have hparts_eq : insert {m + 1} π₁.parts = insert {m + 1} π₂.parts :=
      congrArg Finpartition.parts heq
    have herase := congrArg (fun S : Finset (Finset ℕ) ↦ S.erase {m + 1}) hparts_eq
    rw [Finset.erase_insert (singleton_notMem_parts_Icc m π₁),
      Finset.erase_insert (singleton_notMem_parts_Icc m π₂)] at herase
    rw [herase]
  · intro B hB
    have hcard1 : (B.part (m + 1)).card = 1 := (Finset.mem_filter.mp hB).2
    have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hm_P : m + 1 ∈ B.part (m + 1) := B.mem_part hm_mem
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hxm : m + 1 = x := Finset.mem_singleton.mp (hx ▸ hm_P)
    have hP_eq : B.part (m + 1) = {m + 1} := by rw [hx, hxm]
    refine ⟨dropSuccIcc m B, Finset.mem_univ _, ?_⟩
    ext C
    rw [parts_insertSingletonIcc, parts_dropSuccIcc_of_singleton m hP_eq,
      Finset.insert_erase (hP_eq ▸ B.part_mem.mpr hm_mem)]
  · intro π _
    rw [partBlackProd_def, partBlackProd_def, parts_insertSingletonIcc,
      Finset.prod_insert (singleton_notMem_parts_Icc m π), blockOp_singleton]

/-- Set-partition formula for compositions of first-order differential operators: for any sequence
`L` with `L k ∈ vectSubmodule n R` for `1 ≤ k ≤ m`,
`toBlack (L_m ⋄ ⋯ ⋄ L_1) = ∑_{π ∈ Π(m)} L_π^•` in `BlackMvDiffOp n R`. -/
theorem toBlack_compDesc_Icc_eq_sum_finpartition (L : ℕ → MvDiffOp n R) (m : ℕ)
    (hL : ∀ k ∈ Finset.Icc 1 m, L k ∈ vectSubmodule n R) :
    toBlack (compDesc L (Finset.Icc 1 m)) =
      ∑ π : Finpartition (Finset.Icc 1 m), partBlackProd L π := by
  induction m with
  | zero =>
    have hIcc0 : Finset.Icc 1 0 = ∅ := by simp
    rw [hIcc0, compDesc_empty, BlackMvDiffOp.toBlack_one]
    have huniq : (Finset.univ : Finset (Finpartition (∅ : Finset ℕ))) = {Finpartition.empty _} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext C
      simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      intro hC
      exact π.ne_empty hC (Finset.subset_empty.mp (π.subset hC))
    rw [huniq, Finset.sum_singleton, partBlackProd_def, Finpartition.empty_parts, Finset.prod_empty]
  | succ m ih =>
    have hLm : L (m + 1) ∈ vectSubmodule n R :=
      hL (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hL_prev : ∀ k ∈ Finset.Icc 1 m, L k ∈ vectSubmodule n R := fun k hk ↦
      hL k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hcomp_prev :
        compDesc L (Finset.Icc 1 m) =
          BlackMvDiffOp.ofBlack (∑ π : Finpartition (Finset.Icc 1 m), partBlackProd L π) := by
      rw [← ih hL_prev, BlackMvDiffOp.ofBlack_toBlack]
    have hwhite :
        toBlack (white (L (m + 1)) (compDesc L (Finset.Icc 1 m))) =
          ∑ π : Finpartition (Finset.Icc 1 m),
            toBlack (white (L (m + 1)) (BlackMvDiffOp.ofBlack (partBlackProd L π))) := by
      rw [hcomp_prev, map_sum, map_sum, map_sum]
    have hblack :
        toBlack (black (L (m + 1)) (compDesc L (Finset.Icc 1 m))) =
          ∑ π : Finpartition (Finset.Icc 1 m), toBlack (L (m + 1)) * partBlackProd L π := by
      rw [hcomp_prev, BlackMvDiffOp.toBlack_black, BlackMvDiffOp.toBlack_ofBlack, Finset.mul_sum]
    rw [compDesc_Icc_succ, comp_eq_white_add_black hLm, map_add, hwhite, hblack,
      sum_white_partBlackProd_eq_sum_card_gt_one L m hLm,
      ← sum_card_eq_one_partBlackProd_eq_sum_mul L m]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finpartition (Finset.Icc 1 (m + 1))))
      (fun B ↦ 1 < (B.part (m + 1)).card) (partBlackProd L)
    have hnot_filter :
        (Finset.univ : Finset (Finpartition (Finset.Icc 1 (m + 1)))).filter
            (fun B ↦ ¬ 1 < (B.part (m + 1)).card) =
          (Finset.univ : Finset (Finpartition (Finset.Icc 1 (m + 1)))).filter
            (fun B ↦ (B.part (m + 1)).card = 1) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hpos : 0 < (B.part (m + 1)).card :=
        Finset.card_pos.mpr (B.part_nonempty.mpr hm_mem)
      omega
    rw [hnot_filter] at hsplit
    exact hsplit

/-- Operator-valued set-partition formula for compositions of first-order differential operators
directly in `MvDiffOp n R`. -/
theorem compDesc_Icc_eq_ofBlack_sum_finpartition (L : ℕ → MvDiffOp n R) (m : ℕ)
    (hL : ∀ k ∈ Finset.Icc 1 m, L k ∈ vectSubmodule n R) :
    compDesc L (Finset.Icc 1 m) =
      BlackMvDiffOp.ofBlack (∑ π : Finpartition (Finset.Icc 1 m), partBlackProd L π) := by
  rw [← toBlack_compDesc_Icc_eq_sum_finpartition L m hL, BlackMvDiffOp.ofBlack_toBlack]

/-! ### Explicit `5`-partition expansion for `m = 3` -/

/-- Explicit `5`-partition expansion of `toBlack (L₃ ⋄ L₂ ⋄ L₁)` in `BlackMvDiffOp n R` when
`L₂, L₃ ∈ vectSubmodule n R`. -/
theorem toBlack_comp_three_mem_vect_eq (L₁ : MvDiffOp n R) {L₂ L₃ : MvDiffOp n R}
    (h₂ : L₂ ∈ vectSubmodule n R) (h₃ : L₃ ∈ vectSubmodule n R) :
    toBlack (L₃ * L₂ * L₁) =
      toBlack L₃ * toBlack L₂ * toBlack L₁ +
        toBlack L₃ * toBlack (white L₂ L₁) +
        toBlack L₂ * toBlack (white L₃ L₁) +
        toBlack (white L₃ L₂) * toBlack L₁ +
        toBlack (white (L₃ * L₂) L₁) := by
  rw [mul_assoc, comp_eq_white_add_black h₂ L₁, mul_add,
    comp_eq_white_add_black h₃ (white L₂ L₁), comp_eq_white_add_black h₃ (black L₂ L₁),
    white_white_eq_comp_white h₃ L₂ L₁, white_black_leibniz h₃ L₂ L₁]
  simp only [map_add, BlackMvDiffOp.toBlack_black]
  ring

/-- Explicit `5`-partition expansion of `L₃ ⋄ L₂ ⋄ L₁` in `MvDiffOp n R` when
`L₂, L₃ ∈ vectSubmodule n R`:
`L₃ • L₂ • L₁ + L₃ • (L₂ ∘ L₁) + L₂ • (L₃ ∘ L₁) + (L₃ ∘ L₂) • L₁ + (L₃ ⋄ L₂) ∘ L₁`. -/
theorem comp_three_mem_vect_eq (L₁ : MvDiffOp n R) {L₂ L₃ : MvDiffOp n R}
    (h₂ : L₂ ∈ vectSubmodule n R) (h₃ : L₃ ∈ vectSubmodule n R) :
    L₃ * L₂ * L₁ =
      black (black L₃ L₂) L₁ +
        black L₃ (white L₂ L₁) +
        black L₂ (white L₃ L₁) +
        black (white L₃ L₂) L₁ +
        white (L₃ * L₂) L₁ := by
  apply toBlack.injective
  rw [toBlack_comp_three_mem_vect_eq L₁ h₂ h₃]
  simp only [map_add, BlackMvDiffOp.toBlack_black]

/-- Specialization of the `[m]` partition sum at `m = 3` matching the five block products
`L_{{1}} • L_{{2}} • L_{{3}}`, `L_{{3}} • L_{{1,2}}`, `L_{{2}} • L_{{1,3}}`,
`L_{{2,3}} • L_{{1}}`, and `L_{{1,2,3}}`. -/
theorem toBlack_compDesc_three_eq (L : ℕ → MvDiffOp n R)
    (hL : ∀ k ∈ Finset.Icc 1 3, L k ∈ vectSubmodule n R) :
    (∑ π : Finpartition (Finset.Icc 1 3), partBlackProd L π) =
      toBlack (blockOp L {3}) * toBlack (blockOp L {2}) * toBlack (blockOp L {1}) +
        toBlack (blockOp L {3}) * toBlack (blockOp L {1, 2}) +
        toBlack (blockOp L {2}) * toBlack (blockOp L {1, 3}) +
        toBlack (blockOp L {2, 3}) * toBlack (blockOp L {1}) +
        toBlack (blockOp L {1, 2, 3}) := by
  rw [← toBlack_compDesc_Icc_eq_sum_finpartition L 3 hL]
  have hcomp3 : compDesc L (Finset.Icc 1 3) = L 3 * L 2 * L 1 := by
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [compDesc_Icc_succ L 2, compDesc_Icc_succ L 1, hIcc1, compDesc_singleton, mul_assoc]
  rw [hcomp3, toBlack_comp_three_mem_vect_eq (L 1) (hL 2 (by decide)) (hL 3 (by decide)),
    blockOp_singleton, blockOp_singleton, blockOp_singleton,
    blockOp_pair L (by decide : 1 < 2), blockOp_pair L (by decide : 1 < 3),
    blockOp_pair L (by decide : 2 < 3),
    blockOp_triple L (by decide : 1 < 2) (by decide : 2 < 3)]

end PartitionFormula

end MvDiffOp

end Papers.arxiv_1602_03728

end
