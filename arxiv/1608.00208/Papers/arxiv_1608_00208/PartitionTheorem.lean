module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.MatrixFactorization

/-!
# The Partition Theorem for Integral Matrices of Determinant `±2`

This module formalizes Section 4 of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`, https://arxiv.org/abs/1608.00208).

It establishes the Partition Theorem
(`Papers.arxiv_1608_00208.exists_integrallySimilar_partitionTriple`):
every `d × d` integral matrix `B` (`d ≥ 1`) with `|det B| = 2` is integrally similar to an integral
matrix `A` admitting vectors `lA, qA : Fin d → ℤ` satisfying the five lattice-coset partition and
parity equations `(1)`–`(5)`. It also formalizes Remark 4.1 (the doubling matrix `D_d` has
determinant `2` yet is not expansive for `d ≥ 2`), the invariance of `Matrix.IsExpansive` under
transpose and integral similarity, the implication `(2ℤ)^d ⊆ A ℤ^d` when `|det A| = 2`, and the
evenness of `(Aᵀ)^m qA` for `m ≥ 1`.

## Main declarations

* `Papers.arxiv_1608_00208.IsPartitionTriple`:
  structure bundling the five properties `(1)`–`(5)` for
  `(A, lA, qA)`.
* `Papers.arxiv_1608_00208.two_smul_mem_intLatticeSubgroup`:
  `(2 : ℤ) • v ∈ Matrix.intLatticeSubgroup A` whenever `|det A| = 2`.
* `Papers.arxiv_1608_00208.IsPartitionTriple.of_core`: constructs an `IsPartitionTriple` from
  `(1)`–`(3)` and `|det A| = 2`.
* `Papers.arxiv_1608_00208.even_transpose_pow_mulVec_qA`: for `m ≥ 1`, every coordinate of
  `(Aᵀ ^ m) *ᵥ qA` is even.
* `Papers.arxiv_1608_00208.exists_integrallySimilar_partitionTriple`: the Partition Theorem.
* `Papers.arxiv_1608_00208.isExpansive_transpose_iff`,
  `Papers.arxiv_1608_00208.isExpansive_of_integrallySimilarBy`:
  invariance of `Matrix.IsExpansive`.
* `Papers.arxiv_1608_00208.doubleMat_lastFin_not_isExpansive`:
  `(doubleMat (lastFin d)).det = 2` yet
  `¬ ((doubleMat (lastFin d)).map (Int.castRingHom ℝ)).IsExpansive` for `2 ≤ d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`), Section 4
(`\label{ss:pt}`):
* Remark 4.1 (line 547): `Papers.arxiv_1608_00208.doubleMat_lastFin_not_isExpansive`.
* `\label{theom:that}`, `\label{eq:(1)}`, `\label{eq:(2)}`, `\label{eq:(3)}`,
  `\label{eq:partition}`, `\label{eq:eq}`: `Papers.arxiv_1608_00208.IsPartitionTriple`,
  `Papers.arxiv_1608_00208.IsPartitionTriple.of_core`,
  `Papers.arxiv_1608_00208.exists_integrallySimilar_partitionTriple`.
* Lines 180–181 & 833: `Papers.arxiv_1608_00208.two_smul_mem_intLatticeSubgroup`.
* Lines 1220–1222 (used in Section 7): `Papers.arxiv_1608_00208.even_transpose_pow_mulVec_qA`.

## Formalization notes

None on the Section 4 statements formalized here. (In the source proof of Property (1) on lines
644–645 of `main.tex`, the expansion omits `Δ_{q q}` and writes `2 I_{q d}` in place of
`I_{q d} + Δ_{q d}`; and in the proof of Property (3) on lines 725 and 812,
`M_{r_0}^{(p_0)} D_d e_i` is printed as `(1 + ϱ_i) e_i` instead of `e_i + ϱ_i e_d`. The formal
proof uses the exact matrix identities directly.)
-/

@[expose] public section

namespace Papers.arxiv_1608_00208

open Matrix

/-! ### Partition triple structure and consequence lemmas -/

section PartitionTriple

/-- The five partition properties satisfied by an integral matrix `A` and vectors
`lA, qA : Fin d → ℤ` in the Partition Theorem for matrices of determinant `±2`. -/
structure IsPartitionTriple {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (lA qA : Fin d → ℤ) : Prop where
  /-- Property (1): `A ℤ^d = Aᵀ ℤ^d`. -/
  lattice_transpose_eq : Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup Aᵀ
  /-- Property (2): `lA + A ℤ^d` and `A ℤ^d` partition `ℤ^d`. -/
  coset_partition :
    Disjoint ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) ∧
      ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) = Set.univ
  /-- Property (3): `qA ⬝ᵥ v` is even on `A ℤ^d` and odd on `lA + A ℤ^d`. -/
  dotProduct_parity :
    (∀ v ∈ Matrix.intLatticeSubgroup A, Even (qA ⬝ᵥ v)) ∧
      (∀ v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)),
        Odd (qA ⬝ᵥ v))
  /-- Property (4): for `m ∈ A ℤ^d` and `n ∈ ℤ^d`, `(n - A ℤ^d)` and `(lA - m - n + A ℤ^d)`
  partition `ℤ^d`. -/
  sub_coset_partition :
    ∀ m ∈ Matrix.intLatticeSubgroup A, ∀ n : Fin d → ℤ,
      Disjoint ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
          ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∧
        ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
          ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) =
          Set.univ
  /-- Property (5): for `m ∈ lA + A ℤ^d` and `n ∈ ℤ^d`, `(n - A ℤ^d) = (lA - m - n + A ℤ^d)`. -/
  sub_coset_eq :
    ∀ m ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)), ∀ n : Fin d → ℤ,
      ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) =
        ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))

/-- Definitional characterization of `IsPartitionTriple`. -/
theorem isPartitionTriple_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} :
    IsPartitionTriple A lA qA ↔
      Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup Aᵀ ∧
      (Disjoint ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
          (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) ∧
        ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
          (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) = Set.univ) ∧
      ((∀ v ∈ Matrix.intLatticeSubgroup A, Even (qA ⬝ᵥ v)) ∧
        (∀ v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)),
          Odd (qA ⬝ᵥ v))) ∧
      (∀ m ∈ Matrix.intLatticeSubgroup A, ∀ n : Fin d → ℤ,
        Disjoint ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
            ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∧
          ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
            ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) =
            Set.univ) ∧
      (∀ m ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)), ∀ n : Fin d → ℤ,
        ((fun v ↦ n - v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) =
          ((fun v ↦ lA - m - n + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Disjointness of `lA + A ℤ^d` and `A ℤ^d` from `IsPartitionTriple`. -/
theorem IsPartitionTriple.disjoint_coset {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) :
    Disjoint ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
      (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) :=
  h.coset_partition.1

/-- Exhaustiveness of `(lA + A ℤ^d) ∪ A ℤ^d = ℤ^d` from `IsPartitionTriple`. -/
theorem IsPartitionTriple.union_coset_eq_univ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) :
    ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
      (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) = Set.univ :=
  h.coset_partition.2

/-- Every integer vector lies in `A ℤ^d` or in `lA + A ℤ^d`. -/
theorem IsPartitionTriple.mem_or_mem_coset {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) (v : Fin d → ℤ) :
    v ∈ Matrix.intLatticeSubgroup A ∨
      v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) := by
  have hv : v ∈ ((fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
      (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) := by
    rw [h.union_coset_eq_univ]; exact Set.mem_univ v
  exact hv.symm

/-- `lA` belongs to the shifted lattice `lA + A ℤ^d`. -/
theorem IsPartitionTriple.lA_mem_coset {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (_h : IsPartitionTriple A lA qA) :
    lA ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) :=
  ⟨0, (Matrix.intLatticeSubgroup A).zero_mem, add_zero lA⟩

/-- `lA` does not belong to `A ℤ^d`. -/
theorem IsPartitionTriple.lA_not_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) :
    lA ∉ Matrix.intLatticeSubgroup A :=
  Set.disjoint_left.mp h.disjoint_coset h.lA_mem_coset

/-- `qA ⬝ᵥ v` is even for every `v ∈ A ℤ^d`. -/
theorem IsPartitionTriple.even_dotProduct_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) {v : Fin d → ℤ}
    (hv : v ∈ Matrix.intLatticeSubgroup A) : Even (qA ⬝ᵥ v) :=
  h.dotProduct_parity.1 v hv

/-- `qA ⬝ᵥ v` is odd for every `v ∈ lA + A ℤ^d`. -/
theorem IsPartitionTriple.odd_dotProduct_of_mem_coset {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) {v : Fin d → ℤ}
    (hv : v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) :
    Odd (qA ⬝ᵥ v) :=
  h.dotProduct_parity.2 v hv

/-- `qA ⬝ᵥ lA` is odd. -/
theorem IsPartitionTriple.odd_dotProduct_lA {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) : Odd (qA ⬝ᵥ lA) :=
  h.odd_dotProduct_of_mem_coset h.lA_mem_coset

/-- Membership in `A ℤ^d` is characterized by `Even (qA ⬝ᵥ k)`. -/
theorem IsPartitionTriple.mem_intLatticeSubgroup_iff_even_dotProduct {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA)
    (k : Fin d → ℤ) : k ∈ Matrix.intLatticeSubgroup A ↔ Even (qA ⬝ᵥ k) := by
  refine ⟨fun hk ↦ h.even_dotProduct_of_mem hk, fun heven ↦ ?_⟩
  rcases h.mem_or_mem_coset k with hk | hk
  · exact hk
  · exact False.elim (Int.not_odd_iff_even.mpr heven (h.odd_dotProduct_of_mem_coset hk))

/-- Membership in `lA + A ℤ^d` is characterized by `Odd (qA ⬝ᵥ k)`. -/
theorem IsPartitionTriple.mem_coset_iff_odd_dotProduct {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA)
    (k : Fin d → ℤ) : (∃ u ∈ Matrix.intLatticeSubgroup A, k = lA + u) ↔ Odd (qA ⬝ᵥ k) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact h.odd_dotProduct_of_mem_coset ⟨u, hu, rfl⟩
  · intro hodd
    rcases h.mem_or_mem_coset k with hk | ⟨u, hu, rfl⟩
    · exact False.elim (Int.not_even_iff_odd.mpr hodd (h.even_dotProduct_of_mem hk))
    · exact ⟨u, hu, rfl⟩

/-- If `|det A| = 2`, then `(2ℤ)^d ⊆ A ℤ^d`: every `2 • v` belongs to
`Matrix.intLatticeSubgroup A`. -/
theorem two_smul_mem_intLatticeSubgroup {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det.natAbs = 2) (v : Fin d → ℤ) :
    (2 : ℤ) • v ∈ Matrix.intLatticeSubgroup A := by
  rw [Matrix.mem_intLatticeSubgroup_iff]
  have hdet : A.det = 2 ∨ A.det = -2 := by simpa using Int.natAbs_eq_iff.mp hA
  rcases hdet with h2 | hm2
  · refine ⟨A.adjugate *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, h2, Matrix.smul_mulVec, Matrix.one_mulVec]
  · refine ⟨-(A.adjugate *ᵥ v), ?_⟩
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hm2, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_smul, neg_neg]

/-- Constructor `IsPartitionTriple.of_core`: if `|det A| = 2` and `(1)`, `(2)`, `(3)` hold for
`(A, lA, qA)`, then `(4)` and `(5)` automatically follow. -/
theorem IsPartitionTriple.of_core {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    (hdet : A.det.natAbs = 2)
    (h1 : Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup Aᵀ)
    (h2 : Disjoint ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) ∧
      ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) = Set.univ)
    (h3 : (∀ v ∈ Matrix.intLatticeSubgroup A, Even (qA ⬝ᵥ v)) ∧
      (∀ v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)),
        Odd (qA ⬝ᵥ v))) :
    IsPartitionTriple A lA qA := by
  let H := Matrix.intLatticeSubgroup A
  let S : Set (Fin d → ℤ) := (H : Set (Fin d → ℤ))
  have hsub : ∀ c : Fin d → ℤ, (fun v ↦ c - v) '' S = (fun v ↦ c + v) '' S := by
    intro c; ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨-v, H.neg_mem hv, (sub_eq_add_neg c v).symm⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨-v, H.neg_mem hv, sub_neg_eq_add c v⟩
  have hshift : ∀ c₁ c₂ : Fin d → ℤ, c₁ - c₂ ∈ H →
      (fun v ↦ c₁ + v) '' S = (fun v ↦ c₂ + v) '' S := by
    intro c₁ c₂ hc; ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(c₁ - c₂) + v, H.add_mem hc hv, ?_⟩
      simp only [sub_eq_add_neg]; abel
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v - (c₁ - c₂), H.sub_mem hv hc, ?_⟩
      simp only [sub_eq_add_neg]; abel
  have hcoset_id : ∀ c ∈ H, (fun v ↦ c + v) '' S = S := by
    intro c hc
    have h0 := hshift c 0 (by simpa using hc)
    simpa using h0
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro m hm n
    have hn : n ∈ (fun v ↦ lA + v) '' S ∨ n ∈ S := by
      have : n ∈ ((fun v ↦ lA + v) '' S) ∪ S := by rw [h2.2]; exact Set.mem_univ n
      exact this
    rcases hn with ⟨u₀, hu₀, rfl⟩ | hn
    · change u₀ ∈ H at hu₀
      have hleft : (fun v ↦ (lA + u₀) - v) '' S = (fun v ↦ lA + v) '' S := by
        rw [hsub, hshift (lA + u₀) lA (by simpa using hu₀)]
      have hright : (fun v ↦ lA - m - (lA + u₀) + v) '' S = S := by
        refine hcoset_id (lA - m - (lA + u₀)) ?_
        have heq : lA - m - (lA + u₀) = -(m + u₀) := by abel
        rw [heq]
        exact H.neg_mem (H.add_mem hm hu₀)
      rw [hleft, hright]
      exact h2
    · have hleft : (fun v ↦ n - v) '' S = S := by
        rw [hsub]; exact hcoset_id n hn
      have hright : (fun v ↦ lA - m - n + v) '' S = (fun v ↦ lA + v) '' S := by
        refine hshift (lA - m - n) lA ?_
        have heq : lA - m - n - lA = -(m + n) := by abel
        rw [heq]
        exact H.neg_mem (H.add_mem hm hn)
      rw [hleft, hright]
      exact ⟨h2.1.symm, by rw [Set.union_comm]; exact h2.2⟩
  · rintro m ⟨u₀, hu₀, rfl⟩ n
    rw [hsub]
    refine hshift n (lA - (lA + u₀) - n) ?_
    have heq : n - (lA - (lA + u₀) - n) = (2 : ℤ) • n + u₀ := by
      rw [two_smul]; abel
    rw [heq]
    exact H.add_mem (two_smul_mem_intLatticeSubgroup hdet n) hu₀

/-- If `(A, lA, qA)` satisfies `IsPartitionTriple` and `1 ≤ m`, then every coordinate of
`(Aᵀ ^ m) *ᵥ qA` is even. -/
theorem even_transpose_pow_mulVec_qA {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} (h : IsPartitionTriple A lA qA) {m : ℕ} (hm : 1 ≤ m) :
    ∀ i : Fin d, Even (((Aᵀ ^ m) *ᵥ qA) i) := by
  have hbase : ∀ i : Fin d, Even ((Aᵀ *ᵥ qA) i) := by
    intro i
    have hdot : (Aᵀ *ᵥ qA) i = qA ⬝ᵥ (A *ᵥ Pi.single i (1 : ℤ)) := by
      calc (Aᵀ *ᵥ qA) i = (Aᵀ *ᵥ qA) ⬝ᵥ Pi.single i (1 : ℤ) := by simp
        _ = (qA ᵥ* A) ⬝ᵥ Pi.single i (1 : ℤ) := by rw [Matrix.mulVec_transpose]
        _ = qA ⬝ᵥ (A *ᵥ Pi.single i (1 : ℤ)) := (Matrix.dotProduct_mulVec qA A (Pi.single i 1)).symm
    rw [hdot]
    exact h.even_dotProduct_of_mem
      (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨Pi.single i 1, rfl⟩)
  have hmul_even : ∀ (M : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℤ),
      (∀ j : Fin d, Even (w j)) → ∀ i : Fin d, Even ((M *ᵥ w) i) := by
    intro M w hw i
    choose z hz using hw
    have hsum : (M *ᵥ w) i = 2 * ∑ j : Fin d, M i j * z j := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz j]; ring
    rw [hsum]
    exact even_two_mul _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ, ← Matrix.mulVec_mulVec]
  exact hmul_even (Aᵀ ^ k) (Aᵀ *ᵥ qA) hbase

end PartitionTriple

/-! ### Proof of the Partition Theorem -/

section PartitionTheoremProof

private lemma deltaMat_mul_swapMat {d : ℕ} (i j p q : Fin d) :
    deltaMat i j * swapMat p q = deltaMat i (Equiv.swap p q j) := by
  ext a b
  rw [mul_swapMat_apply, deltaMat_apply, deltaMat_apply]
  have hy' : Equiv.swap p q j = b ↔ j = Equiv.swap p q b :=
    ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
  simp only [hy']

private lemma doubleMat_mul_deltaMat {d : ℕ} (p i j : Fin d) :
    doubleMat p * deltaMat i j = if i = p then 2 • deltaMat i j else deltaMat i j := by
  rw [doubleMat_def, Matrix.add_mul, Matrix.one_mul, deltaMat_mul_deltaMat]
  by_cases h : i = p
  · subst h; simp [two_smul]
  · simp [h, Ne.symm h]

private lemma swapMat_mul_doubleMat {d : ℕ} (q : Fin d) [NeZero d] :
    swapMat q (lastFin d) * doubleMat (lastFin d) =
      swapMat q (lastFin d) + deltaMat q (lastFin d) := by
  ext a b
  rw [Matrix.add_apply, deltaMat_apply, Matrix.mul_apply, Fintype.sum_eq_single b]
  · by_cases hbd : b = lastFin d
    · subst hbd
      rw [doubleMat_apply, swapMat_apply, Equiv.swap_apply_right]
      by_cases haq : a = q
      · subst haq; simp
      · simp [haq, Ne.symm haq]
    · simp [doubleMat_apply, hbd, Ne.symm hbd]
  · intro k hk; simp [doubleMat_apply, hk]

private lemma partition_middle_identity_eq {d : ℕ} [NeZero d] (s : Fin d → ℤ) :
    let d' := lastFin d
    let Q := swapMat d' d' * bottomRowMat d' s
    let M := 1 + ∑ j ∈ Finset.univ.filter (· < d'), (2 * s j) • deltaMat j d'
    doubleMat d' * M = Qᵀ * doubleMat d' := by
  intro d' Q M
  have hQ : Qᵀ = 1 + ∑ j ∈ Finset.univ.filter (· < d'), s j • deltaMat j d' := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, swapMat_self, Matrix.transpose_one, Matrix.mul_one, bottomRowMat_def,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, deltaMat_transpose]
  have hM : doubleMat d' * M =
      1 + deltaMat d' d' + ∑ j ∈ Finset.univ.filter (· < d'), (2 * s j) • deltaMat j d' := by
    dsimp only [M]
    rw [doubleMat_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_sum]
    have hzero : ∑ x ∈ Finset.univ.filter (· < d'),
        deltaMat d' d' * (2 * s x) • deltaMat x d' = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxlt : x < d' := (Finset.mem_filter.mp hx).2
      rw [Matrix.mul_smul, deltaMat_mul_deltaMat]; simp [hxlt.ne']
    rw [hzero, add_zero]; abel
  have hR : Qᵀ * doubleMat d' =
      1 + deltaMat d' d' + ∑ j ∈ Finset.univ.filter (· < d'), (2 * s j) • deltaMat j d' := by
    rw [hQ, Matrix.add_mul, Matrix.one_mul, Finset.sum_mul, doubleMat_def]
    have hsum : ∑ x ∈ Finset.univ.filter (· < d'), (s x • deltaMat x d') * (1 + deltaMat d' d') =
        ∑ j ∈ Finset.univ.filter (· < d'), (2 * s j) • deltaMat j d' := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, deltaMat_mul_deltaMat]
      simp only [↓reduceIte]
      rw [← two_smul ℤ, smul_smul, mul_comm (s x) 2]
    rw [hsum, add_assoc]
  exact hM.trans hR.symm

private lemma partition_middle_identity_ne {d : ℕ} [NeZero d] {q : Fin d} (hqd : q ≠ lastFin d)
    (s : Fin d → ℤ) :
    let d' := lastFin d
    let Xinv := 1 + deltaMat d' q
    let Q := swapMat q d' * bottomRowMat q s
    let M := swapMat q d' + deltaMat q d' + deltaMat q q + deltaMat d' d' +
      ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q
    doubleMat d' * M = Xinv * Xinvᵀ * Qᵀ * doubleMat d' := by
  intro d' Xinv Q M
  have hqd_lt : q < d' := lt_of_le_of_ne (le_lastFin q) hqd
  have hQ : Qᵀ = swapMat q d' + ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, swapMat_transpose, bottomRowMat_def, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_sum, Matrix.add_mul, Matrix.one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, deltaMat_transpose, Matrix.smul_mul, deltaMat_mul_swapMat]
    change s j • deltaMat j (Equiv.swap q d' d') = s j • deltaMat j q
    rw [Equiv.swap_apply_right]
  have hXprod : Xinv * Xinvᵀ = 1 + deltaMat d' q + deltaMat q d' + deltaMat d' d' := by
    dsimp only [Xinv]
    rw [Matrix.transpose_add, Matrix.transpose_one, deltaMat_transpose]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      deltaMat_mul_deltaMat]
    simp; abel
  have hLHS : doubleMat d' * M = swapMat q d' + deltaMat q d' + deltaMat q q +
      (2 : ℤ) • deltaMat d' d' + deltaMat d' q +
      ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
    dsimp only [M]
    rw [doubleMat_def, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul]
    have h1 : deltaMat d' d' * swapMat q d' = deltaMat d' q := by
      rw [deltaMat_mul_swapMat]; exact congrArg (deltaMat d') (Equiv.swap_apply_right q d')
    have h2 : deltaMat d' d' * deltaMat q d' = 0 := by
      rw [deltaMat_mul_deltaMat]; simp [d', Ne.symm hqd]
    have h3 : deltaMat d' d' * deltaMat q q = 0 := by
      rw [deltaMat_mul_deltaMat]; simp [d', Ne.symm hqd]
    have h4 : deltaMat d' d' * deltaMat d' d' = deltaMat d' d' := by
      rw [deltaMat_mul_deltaMat]; simp
    have h5 : ∑ x ∈ Finset.univ.filter (· < q), s x • (deltaMat d' d' * deltaMat x q) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxlt : x < q := (Finset.mem_filter.mp hx).2
        have hxd' : d' ≠ x := (lt_trans hxlt hqd_lt).ne'
        rw [deltaMat_mul_deltaMat]; simp [hxd']
    rw [h1, h2, h3, h4, h5, add_zero, add_zero, add_zero, two_smul]; abel
  have hXQ : Xinv * Xinvᵀ * Qᵀ = swapMat q d' + deltaMat d' d' + deltaMat q q + deltaMat d' q +
      ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
    rw [hXprod, hQ, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
    have ha1 : deltaMat d' q * swapMat q d' = deltaMat d' d' := by
      rw [deltaMat_mul_swapMat]; exact congrArg (deltaMat d') (Equiv.swap_apply_left q d')
    have ha2 : deltaMat q d' * swapMat q d' = deltaMat q q := by
      rw [deltaMat_mul_swapMat]; exact congrArg (deltaMat q) (Equiv.swap_apply_right q d')
    have ha3 : deltaMat d' d' * swapMat q d' = deltaMat d' q := by
      rw [deltaMat_mul_swapMat]; exact congrArg (deltaMat d') (Equiv.swap_apply_right q d')
    have hb : (1 + deltaMat d' q + deltaMat q d' + deltaMat d' d') *
        ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q =
        ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxlt : x < q := (Finset.mem_filter.mp hx).2
      have hxd' : d' ≠ x := (lt_trans hxlt hqd_lt).ne'
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, deltaMat_mul_deltaMat,
        hxlt.ne', hxd', ↓reduceIte, add_zero]
    rw [ha1, ha2, ha3, hb]
  have hRHS : Xinv * Xinvᵀ * Qᵀ * doubleMat d' = swapMat q d' + deltaMat q d' + deltaMat q q +
      (2 : ℤ) • deltaMat d' d' + deltaMat d' q +
      ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
    rw [hXQ, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      swapMat_mul_doubleMat, deltaMat_mul_doubleMat, deltaMat_mul_doubleMat,
      deltaMat_mul_doubleMat, Finset.sum_mul]
    have hsum : ∑ x ∈ Finset.univ.filter (· < q), (s x • deltaMat x q) * doubleMat d' =
        ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.smul_mul, deltaMat_mul_doubleMat]; simp [d', hqd]
    rw [hsum]; simp [d', hqd, two_smul]; abel
  exact hLHS.trans hRHS.symm

/-- **The Partition Theorem**: every `d × d` integer matrix `B` (`d ≥ 1`) with `|det B| = 2` is
integrally similar to a `d × d` integer matrix `A` via a unimodular matrix `S` (so
`A = S * B * S⁻¹` and `B = S⁻¹ * A * S`) such that `|det A| = 2` and `(A, lA, qA)` satisfies
`IsPartitionTriple A lA qA` for suitable `lA, qA : Fin d → ℤ`. -/
theorem exists_integrallySimilar_partitionTriple {d : ℕ} [NeZero d]
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det.natAbs = 2) :
    ∃ A S : Matrix (Fin d) (Fin d) ℤ, ∃ lA qA : Fin d → ℤ,
      IntegrallySimilarBy B A S ∧ B = S⁻¹ * A * S ∧ A.det.natAbs = 2 ∧
        IsPartitionTriple A lA qA := by
  let d' := lastFin d
  obtain ⟨p, r, _, U₁, _, _, _, _, hU₁, _, _, _, hB_eq, _⟩ := exists_det_two_factorizations B hB
  let P₁ := swapMat p d' * bottomRowMat p r
  have hP₁ : IsUnimodularInt P₁ :=
    (isUnimodularInt_swapMat p d').mul (isUnimodularInt_bottomRowMat p r)
  let C₁ := U₁ * B * U₁⁻¹
  have hsim₁ : IntegrallySimilarBy B C₁ U₁ := ⟨hU₁, rfl⟩
  have hC₁_det : C₁.det.natAbs = 2 := hsim₁.natAbs_det_eq.trans hB
  have hC₁_form : C₁ = U₁ * P₁ * doubleMat d' := by
    calc C₁ = U₁ * (P₁ * doubleMat d' * U₁) * U₁⁻¹ := by dsimp only [C₁, P₁]; rw [hB_eq]
      _ = U₁ * P₁ * doubleMat d' * (U₁ * U₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U₁ * P₁ * doubleMat d' := by rw [hU₁.mul_inv_cancel, Matrix.mul_one]
  obtain ⟨q, s, _, U₂, _, _, _, _, hU₂, _, _, _, hC₁_eq, _⟩ :=
    exists_det_two_factorizations C₁ hC₁_det
  let Q := swapMat q d' * bottomRowMat q s
  have hQ : IsUnimodularInt Q :=
    (isUnimodularInt_swapMat q d').mul (isUnimodularInt_bottomRowMat q s)
  let C₂ := Q⁻¹ * C₁ * Q
  let W₁ := U₂ * Q
  have hW₁ : IsUnimodularInt W₁ := hU₂.mul hQ
  let W₂ := Q⁻¹ * U₁ * P₁
  have hW₂ : IsUnimodularInt W₂ := (hQ.inv.mul hU₁).mul hP₁
  have hC₂_eq₁ : C₂ = doubleMat d' * W₁ := by
    calc C₂ = Q⁻¹ * (Q * doubleMat d' * U₂) * Q := by dsimp only [C₂, Q]; rw [hC₁_eq]
      _ = (Q⁻¹ * Q) * doubleMat d' * (U₂ * Q) := by simp only [Matrix.mul_assoc]
      _ = doubleMat d' * W₁ := by rw [hQ.inv_mul_cancel, Matrix.one_mul]
  have hC₂_eq₂ : C₂ = W₂ * doubleMat d' * Q := by
    calc C₂ = Q⁻¹ * (U₁ * P₁ * doubleMat d') * Q := by dsimp only [C₂]; rw [hC₁_form]
      _ = W₂ * doubleMat d' * Q := by simp only [W₂, Matrix.mul_assoc]
  let X : Matrix (Fin d) (Fin d) ℤ := if q = d' then 1 else 1 - deltaMat d' q
  have hX : IsUnimodularInt X := by
    by_cases hqd : q = d'
    · simp only [X, hqd, ↓reduceIte]; exact isUnimodularInt_one
    · simp only [X, hqd, ↓reduceIte]; exact isUnimodularInt_one_sub_deltaMat (Ne.symm hqd)
  have hXinv : X⁻¹ = if q = d' then 1 else 1 + deltaMat d' q := by
    by_cases hqd : q = d'
    · simp only [X, hqd, ↓reduceIte, inv_one]
    · simp only [X, hqd, ↓reduceIte]; exact inv_one_sub_deltaMat (Ne.symm hqd)
  let A := X * C₂ * X⁻¹
  let S := X * Q⁻¹ * U₁
  have hS : IsUnimodularInt S := (hX.mul hQ.inv).mul hU₁
  have hsim₂ : IntegrallySimilarBy C₁ C₂ Q⁻¹ := ⟨hQ.inv, by rw [hQ.inv_inv]⟩
  have hsim₃ : IntegrallySimilarBy C₂ A X := ⟨hX, rfl⟩
  have hsim : IntegrallySimilarBy B A S := by
    have hS_eq : S = X * (Q⁻¹ * U₁) := Matrix.mul_assoc X Q⁻¹ U₁
    rw [hS_eq]
    exact (hsim₁.trans hsim₂).trans hsim₃
  have hAdet : A.det.natAbs = 2 := hsim.natAbs_det_eq.trans hB
  -- Property (1): `A ℤ^d = Aᵀ ℤ^d`
  have h1 : Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup Aᵀ := by
    let Mmid : Matrix (Fin d) (Fin d) ℤ :=
      if q = d' then 1 + ∑ j ∈ Finset.univ.filter (· < d'), (2 * s j) • deltaMat j d'
      else swapMat q d' + deltaMat q d' + deltaMat q q + deltaMat d' d' +
        ∑ j ∈ Finset.univ.filter (· < q), s j • deltaMat j q
    have hmid : doubleMat d' * Mmid = X⁻¹ * X⁻¹ᵀ * Qᵀ * doubleMat d' := by
      rw [hXinv]
      by_cases hqd : q = d'
      · subst hqd
        simp only [Mmid, ↓reduceIte, Matrix.transpose_one, Matrix.one_mul]
        simpa [d', Q] using partition_middle_identity_eq s
      · simp only [Mmid, hqd, ↓reduceIte]
        simpa [d', Q] using partition_middle_identity_ne hqd s
    let K := X * W₁⁻¹ * Mmid * W₂ᵀ * Xᵀ
    have hAK : A * K = Aᵀ := by
      have hA_left : A = X * doubleMat d' * W₁ * X⁻¹ := by
        dsimp only [A]; rw [hC₂_eq₁]; simp only [Matrix.mul_assoc]
      have hAT_right : Aᵀ = X⁻¹ᵀ * Qᵀ * doubleMat d' * W₂ᵀ * Xᵀ := by
        dsimp only [A]
        rw [hC₂_eq₂]
        simp only [Matrix.transpose_mul, doubleMat_transpose, Matrix.mul_assoc]
      calc A * K
          = X * doubleMat d' * W₁ * X⁻¹ * (X * W₁⁻¹ * Mmid * W₂ᵀ * Xᵀ) := by rw [hA_left]
        _ = X * doubleMat d' * W₁ * (X⁻¹ * X) * W₁⁻¹ * Mmid * W₂ᵀ * Xᵀ := by
          simp only [Matrix.mul_assoc]
        _ = X * doubleMat d' * (W₁ * W₁⁻¹) * Mmid * W₂ᵀ * Xᵀ := by
          rw [hX.inv_mul_cancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = X * (doubleMat d' * Mmid) * W₂ᵀ * Xᵀ := by
          rw [hW₁.mul_inv_cancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = X * (X⁻¹ * X⁻¹ᵀ * Qᵀ * doubleMat d') * W₂ᵀ * Xᵀ := by rw [hmid]
        _ = (X * X⁻¹) * X⁻¹ᵀ * Qᵀ * doubleMat d' * W₂ᵀ * Xᵀ := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ᵀ * Qᵀ * doubleMat d' * W₂ᵀ * Xᵀ := by rw [hX.mul_inv_cancel, Matrix.one_mul]
        _ = Aᵀ := hAT_right.symm
    have hK : IsUnimodularInt K := by
      have hdetAK : A.det * K.det = A.det := by
        rw [← Matrix.det_mul, hAK, Matrix.det_transpose]
      have hAne : A.det ≠ 0 := by omega
      have hK1 : K.det = 1 := mul_left_cancel₀ hAne (hdetAK.trans (mul_one A.det).symm)
      rw [isUnimodularInt_iff, hK1]; rfl
    rw [← hAK, intLatticeSubgroup_mul_of_isUnimodularInt A hK]
  -- Properties (2) & (3): apply determinant-2 factorization to `A`
  obtain ⟨p₀, r₀, _, U₀, _, _, _, _, hU₀, _, _, _, hA_eq, _⟩ :=
    exists_det_two_factorizations A hAdet
  let Q₀ := swapMat p₀ d' * bottomRowMat p₀ r₀
  have hQ₀ : IsUnimodularInt Q₀ :=
    (isUnimodularInt_swapMat p₀ d').mul (isUnimodularInt_bottomRowMat p₀ r₀)
  have hA_lat : Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup (Q₀ * doubleMat d') := by
    rw [hA_eq]
    exact intLatticeSubgroup_mul_of_isUnimodularInt (Q₀ * doubleMat d') hU₀
  let lA : Fin d → ℤ := Pi.single p₀ 1
  let qA : Fin d → ℤ :=
    Pi.single p₀ 1 + ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j • Pi.single j (1 : ℤ)
  have hQ₀_e : Q₀ *ᵥ Pi.single d' (1 : ℤ) = lA := by
    have hbot_e : bottomRowMat p₀ r₀ *ᵥ Pi.single d' (1 : ℤ) = Pi.single d' (1 : ℤ) := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single d']
      · by_cases hid' : i = d'
        · subst hid'; simp [bottomRowMat_apply]
        · simp [bottomRowMat_apply, d', hid']
      · intro j hj; simp [hj]
    dsimp only [Q₀]
    rw [← Matrix.mulVec_mulVec, hbot_e]
    ext i
    rw [swapMat_mulVec]
    simp only [lA, Pi.single_apply]
    have hiff : Equiv.swap p₀ d' i = d' ↔ i = p₀ :=
      ⟨fun h ↦ by simpa [Equiv.swap_apply_right] using congrArg (Equiv.swap p₀ d') h,
        fun h ↦ by rw [h, Equiv.swap_apply_left]⟩
    simp [hiff]
  have h2 : Disjoint ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)))
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) ∧
      ((fun v ↦ lA + v) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))) ∪
        (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)) = Set.univ := by
    constructor
    · rw [Set.disjoint_left]
      rintro v ⟨u₁, hu₁, rfl⟩ hu₂
      have hlA_mem : lA ∈ Matrix.intLatticeSubgroup A := by
        have : lA = (lA + u₁) - u₁ := by abel
        rw [this]
        exact (Matrix.intLatticeSubgroup A).sub_mem hu₂ hu₁
      rw [hA_lat, Matrix.mem_intLatticeSubgroup_iff] at hlA_mem
      rcases hlA_mem with ⟨x, hx⟩
      have hmul : Q₀⁻¹ *ᵥ ((Q₀ * doubleMat d') *ᵥ x) = Q₀⁻¹ *ᵥ lA := congrArg (Q₀⁻¹ *ᵥ ·) hx
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ₀.inv_mul_cancel, Matrix.one_mul,
        ← hQ₀_e, Matrix.mulVec_mulVec, hQ₀.inv_mul_cancel, Matrix.one_mulVec] at hmul
      have hd' := congrFun hmul d'
      simp [doubleMat_mulVec] at hd'
      omega
    · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      let y := Q₀⁻¹ *ᵥ v
      rcases Int.even_or_odd (y d') with ⟨k, hk⟩ | ⟨k, hk⟩
      · right
        rw [SetLike.mem_coe, hA_lat, Matrix.mem_intLatticeSubgroup_iff]
        let z : Fin d → ℤ := fun i ↦ if i = d' then k else y i
        refine ⟨z, ?_⟩
        have hdz : doubleMat d' *ᵥ z = y := by
          ext i
          rw [doubleMat_mulVec]
          by_cases hid' : i = d'
          · subst hid'; simp [z, hk]; omega
          · simp [z, hid']
        rw [← Matrix.mulVec_mulVec (M := Q₀), hdz]
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, hQ₀.mul_inv_cancel, Matrix.one_mulVec]
      · left
        let z : Fin d → ℤ := fun i ↦ if i = d' then k else y i
        have hu : (Q₀ * doubleMat d') *ᵥ z ∈ Matrix.intLatticeSubgroup A := by
          rw [hA_lat, Matrix.mem_intLatticeSubgroup_iff]
          exact ⟨z, rfl⟩
        refine ⟨(Q₀ * doubleMat d') *ᵥ z, hu, ?_⟩
        have hdz : Pi.single d' (1 : ℤ) + doubleMat d' *ᵥ z = y := by
          ext i
          rw [Pi.add_apply, doubleMat_mulVec, Pi.single_apply]
          by_cases hid' : i = d'
          · subst hid'; simp [z, hk]; omega
          · simp [z, hid']
        calc lA + (Q₀ * doubleMat d') *ᵥ z
            = Q₀ *ᵥ Pi.single d' 1 + Q₀ *ᵥ (doubleMat d' *ᵥ z) := by
              rw [hQ₀_e, ← Matrix.mulVec_mulVec (M := Q₀)]
          _ = Q₀ *ᵥ (Pi.single d' 1 + doubleMat d' *ᵥ z) := (Matrix.mulVec_add Q₀ _ _).symm
          _ = Q₀ *ᵥ y := by rw [hdz]
          _ = v := by
            dsimp only [y]; rw [Matrix.mulVec_mulVec, hQ₀.mul_inv_cancel, Matrix.one_mulVec]
  have hdot_lA : qA ⬝ᵥ lA = 1 := by
    have hdot_single : qA ⬝ᵥ lA = qA p₀ := by simp [lA]
    rw [hdot_single]
    dsimp only [qA]
    rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_apply]
    have hzero : ∑ x ∈ Finset.univ.filter (· < p₀),
        (r₀ x • Pi.single (M := fun _ : Fin d ↦ ℤ) x (1 : ℤ)) p₀ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxp : x < p₀ := (Finset.mem_filter.mp hx).2
      rw [Pi.smul_apply, Pi.single_eq_of_ne hxp.ne', smul_zero]
    rw [hzero, add_zero]
  have hdot_even : ∀ v ∈ Matrix.intLatticeSubgroup A, Even (qA ⬝ᵥ v) := by
    intro v hv
    rw [hA_lat, Matrix.mem_intLatticeSubgroup_iff] at hv
    rcases hv with ⟨x, rfl⟩
    let w := doubleMat d' *ᵥ x
    let u := bottomRowMat p₀ r₀ *ᵥ w
    let z := swapMat p₀ d' *ᵥ u
    have hv_eq : (Q₀ * doubleMat d') *ᵥ x = z := by
      dsimp only [z, u, w, Q₀]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hud' : u d' = w d' + ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j * w j := by
      dsimp only [u]
      rw [Matrix.mulVec, dotProduct]
      have hrow : ∀ j : Fin d, bottomRowMat p₀ r₀ d' j * w j =
          (if j = d' then w d' else 0) + if j < p₀ then r₀ j * w j else 0 := by
        intro j
        rw [bottomRowMat_apply]
        by_cases hjd' : j = d'
        · subst hjd'
          have hnot : ¬ d' < p₀ := not_lt_of_ge (le_lastFin p₀)
          simp [d', hnot]
        · change j ≠ lastFin d at hjd'
          by_cases hjp : j < p₀ <;> simp [d', hjd', Ne.symm hjd', hjp]
      simp_rw [hrow]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_filter]
    have hult : ∀ j : Fin d, j < p₀ → u j = w j := by
      intro j hj
      have hjd' : j ≠ lastFin d := (lt_of_lt_of_le hj (le_lastFin p₀)).ne
      dsimp only [u]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
      · simp [bottomRowMat_apply]
      · intro k hk; simp [bottomRowMat_apply, hjd', hk.symm]
    have hzp₀ : z p₀ = w d' + ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j * w j := by
      dsimp only [z]
      rw [swapMat_mulVec, Equiv.swap_apply_left, hud']
    have hzlt : ∀ j : Fin d, j < p₀ → z j = w j := by
      intro j hj
      have hjp₀ : j ≠ p₀ := hj.ne
      have hjd' : j ≠ d' := (lt_of_lt_of_le hj (le_lastFin p₀)).ne
      dsimp only [z]
      rw [swapMat_mulVec, Equiv.swap_apply_of_ne_of_ne hjp₀ hjd']
      exact hult j hj
    have hqdot : qA ⬝ᵥ z = w d' + 2 * ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j * w j := by
      dsimp only [qA]
      rw [add_dotProduct, single_dotProduct, one_mul, sum_dotProduct, hzp₀]
      have hsum : ∑ j ∈ Finset.univ.filter (· < p₀), (r₀ j • Pi.single j (1 : ℤ)) ⬝ᵥ z =
          ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j * w j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjp₀ : j < p₀ := (Finset.mem_filter.mp hj).2
        rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, hzlt j hjp₀]
      rw [hsum]; ring
    have hwd' : w d' = 2 * x d' := by dsimp only [w]; simp [doubleMat_mulVec]
    rw [hv_eq, hqdot, hwd']
    refine ⟨x d' + ∑ j ∈ Finset.univ.filter (· < p₀), r₀ j * w j, ?_⟩
    ring
  have h3 : (∀ v ∈ Matrix.intLatticeSubgroup A, Even (qA ⬝ᵥ v)) ∧
      (∀ v ∈ (fun u ↦ lA + u) '' (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ)),
        Odd (qA ⬝ᵥ v)) := by
    refine ⟨hdot_even, ?_⟩
    rintro v ⟨u, hu, rfl⟩
    rw [dotProduct_add, hdot_lA]
    rcases hdot_even u hu with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
  exact ⟨A, S, lA, qA, hsim, hsim.eq_inv_mul_mul, hAdet,
    IsPartitionTriple.of_core hAdet h1 h2 h3⟩

end PartitionTheoremProof

/-! ### Expansiveness invariance and Remark 4.1 -/

section Expansiveness

/-- `Matrix.IsExpansive` is invariant under matrix transpose. -/
theorem isExpansive_transpose_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Aᵀ.IsExpansive ↔ A.IsExpansive := by
  simp only [Matrix.isExpansive_iff]
  have hcp : (Aᵀ.map (algebraMap ℝ ℂ)).charpoly = (A.map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.transpose_map, Matrix.charpoly_transpose]
  simp only [hcp]

/-- `Matrix.IsExpansive` is invariant under integral similarity. -/
theorem isExpansive_of_integrallySimilarBy {d : ℕ} {B A S : Matrix (Fin d) (Fin d) ℤ}
    (hsim : IntegrallySimilarBy B A S)
    (hB : (B.map (Int.castRingHom ℝ)).IsExpansive) :
    (A.map (Int.castRingHom ℝ)).IsExpansive := by
  rw [Matrix.isExpansive_iff] at hB ⊢
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let SC := S.map f
  let SinvC := S⁻¹.map f
  have hSS : SC * SinvC = 1 := by
    rw [← Matrix.map_mul, hsim.1.mul_inv_cancel, Matrix.map_one _ (map_zero f) (map_one f)]
  have hSS' : SinvC * SC = 1 := by
    rw [← Matrix.map_mul, hsim.1.inv_mul_cancel, Matrix.map_one _ (map_zero f) (map_one f)]
  have hmap : ∀ M : Matrix (Fin d) (Fin d) ℤ,
      (M.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = M.map f := fun M ↦ by
    ext i j; simp [f]
  have hcp : (A.map f).charpoly = (B.map f).charpoly := by
    have hA : A.map f = SC * B.map f * SinvC := by
      conv_lhs => rw [hsim.2]
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSS', Matrix.one_mul]
  intro μ hμ
  rw [hmap A, hcp, ← hmap B] at hμ
  exact hB μ hμ

/-- `Matrix.IsExpansive` is preserved both ways under `IntegrallySimilarBy`. -/
theorem isExpansive_iff_of_integrallySimilarBy {d : ℕ} {B A S : Matrix (Fin d) (Fin d) ℤ}
    (hsim : IntegrallySimilarBy B A S) :
    (A.map (Int.castRingHom ℝ)).IsExpansive ↔ (B.map (Int.castRingHom ℝ)).IsExpansive :=
  ⟨fun hA ↦ isExpansive_of_integrallySimilarBy hsim.symm hA,
    fun hB ↦ isExpansive_of_integrallySimilarBy hsim hB⟩

/-- For `d ≥ 2`, `doubleMat (lastFin d)` has determinant `2` yet is not expansive over `ℝ`
(since `1` is an eigenvalue). -/
theorem doubleMat_lastFin_not_isExpansive {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (doubleMat (lastFin d)).det = 2 ∧
      ¬ ((doubleMat (lastFin d)).map (Int.castRingHom ℝ)).IsExpansive := by
  refine ⟨det_doubleMat (lastFin d), ?_⟩
  intro hexp
  rw [Matrix.isExpansive_iff] at hexp
  let DC : Matrix (Fin d) (Fin d) ℂ :=
    ((doubleMat (lastFin d)).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)
  have hDC : DC = Matrix.diagonal fun i : Fin d ↦ if i = lastFin d then (2 : ℂ) else 1 := by
    ext a b
    dsimp only [DC]
    simp only [Matrix.map_apply, doubleMat_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases hap : a = lastFin d <;> simp [hap]
    · simp [hab]
  have hroot : DC.charpoly.IsRoot (1 : ℂ) := by
    rw [Polynomial.IsRoot.def, hDC, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d)) ?_
    have h0 : (0 : Fin d) ≠ lastFin d := (zero_lt_lastFin hd).ne
    simp [h0]
  have hnorm := hexp 1 hroot
  norm_num at hnorm

end Expansiveness

end Papers.arxiv_1608_00208
