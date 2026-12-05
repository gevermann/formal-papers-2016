module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Papers.arxiv_1602_03728.FirstOrderComposition
public import TauCeti.RingTheory.PowerSeries.Log

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Powers of First-Order Differential Operators via Bell Polynomials

This module formalizes Section 4 of A. S. Dzhumadil'daev, *"Logarithmic form of Lagrange inversion
formula"* (`arXiv:1602.03728v1`), expressing powers $L^m = L \diamond \cdots \diamond L$ and the
formal composition exponential $\exp(L z) = \sum_{m \ge 0} L^m \frac{z^m}{m!}$ of any first-order
differential operator $L \in \mathrm{Vect}(n)$ in terms of complete exponential Bell polynomials
and formal exponential/logarithmic series over the commutative black-multiplication algebra
`BlackMvDiffOp n R`:

1. **Set-partition counting by block-size multiplicities**
   (`MvDiffOp.prod_factorial_mul_card_finpartition_profile_eq`): for any finite subset
   $s \subseteq \mathbb{N}$ of cardinality $m$ and multiplicity profile $c : \mathrm{Fin}\, m \to
   \mathbb{N}$ satisfying $\sum_{j=0}^{m-1} (j + 1) c_j = m$,
   $$\left(\prod_{j=0}^{m-1} c_j!\, ((j + 1)!)^{c_j}\right) \cdot
     \#\bigl\{\pi \in \Pi(s) \bigm| \forall j,\, \#\{B \in \pi \mid |B| = j + 1\} = c_j\bigr\}
     = m!.$$
2. **Powers of vector fields via Bell polynomials** (`MvDiffOp.toBlack_pow_eq_completeBellPoly`,
   Theorem 5, plus concrete $m = 3, 4$ evaluations on lines 223 and 234):
   $$L^m = Y_m^\bullet(L, L \circ L, \ldots, L^{m-1} \circ L).$$
3. **Exponential and logarithmic generating identities** (Theorem 6, lines 244–251):
   - $\sum_{m \ge 0} L^m \frac{z^m}{m!} = \exp^\bullet\!\left(\sum_{m \ge 1} (L^{m-1} \circ L)
     \frac{z^m}{m!}\right)$ (`MvDiffOp.compExpSeries_eq_subst_exp_expGenSeries`);
   - Coefficientwise expansion in black powers of $\sum_{m \ge 1} (L^{m-1} \circ L) \frac{z^m}{m!}$
     (`MvDiffOp.coeff_compExpSeries_eq_sum_expGenSeries_pow`, line 249);
   - Logarithmic form $\sum_{m \ge 1} (L^{m-1} \circ L) \frac{z^m}{m!} =
     \ln^\bullet\!\left(1 + \sum_{m \ge 1} L^m \frac{z^m}{m!}\right)$
     (`MvDiffOp.expGenSeries_bellArgSeq_eq_logOf_compExpSeries`, line 251).
4. **Euler operator benchmark** $L = x \partial$ (`MvDiffOp.eulerOp`, lines 254–266):
   $(x \partial)^{i-1} \circ (x \partial) = x \partial$,
   $(x \partial)^{\bullet k} = x^k \partial^k$,
   $(x \partial)^m = \sum_{k=0}^m S(m, k) x^k \partial^k$ via Touchard polynomials, and
   $\exp(x \partial \, z) = \exp^\bullet(x \partial (e^z - 1)) = \sum_{i \ge 0} \frac{x^i
   \partial^i (e^z - 1)^i}{i!}$.

## Main declarations

- `MvDiffOp.partBlockProfile`, `MvDiffOp.prod_factorial_mul_card_finpartition_profile_eq`,
  `MvDiffOp.card_finpartition_profile_eq_rat`, `MvDiffOp.card_finpartition_Icc_three`: exact
  enumeration of set partitions with prescribed block-size multiplicities (and the `5` partitions
  of `{1, 2, 3}`).
- `MvDiffOp.iterate_white_eq_white_pow`, `MvDiffOp.bellArgSeq`,
  `MvDiffOp.toBlack_pow_eq_completeBellPoly`, `MvDiffOp.pow_eq_ofBlack_completeBellPoly`,
  `MvDiffOp.toBlack_pow_three_eq`, `MvDiffOp.pow_three_eq`, `MvDiffOp.toBlack_pow_four_eq`,
  `MvDiffOp.pow_four_eq`: Theorem 5 and its $m = 3, 4$ specializations.
- `MvDiffOp.compExpSeries`, `MvDiffOp.compExpSeries_eq_subst_exp_expGenSeries`,
  `MvDiffOp.coeff_compExpSeries_eq_sum_expGenSeries_pow`,
  `MvDiffOp.expGenSeries_bellArgSeq_eq_logOf_compExpSeries`: Theorem 6 and lines 249, 251.
- `MvDiffOp.eulerOp`, `MvDiffOp.white_pow_eulerOp`, `MvDiffOp.ofBlack_toBlack_eulerOp_pow`,
  `MvDiffOp.eulerOp_pow_eq_sum_stirlingSecond`, `MvDiffOp.expGenSeries_bellArgSeq_eulerOp`,
  `MvDiffOp.compExpSeries_eulerOp_eq_subst_exp`,
  `MvDiffOp.coeff_compExpSeries_eulerOp_eq_sum_stirlingSecond`: Section 4 Euler operator example
  (lines 254–266).

## Source correspondence

All declarations live under `namespace Papers.arxiv_1602_03728`.

- Section 4 (`arXiv:1602.03728v1`, lines 203–267):
  - Powers $L^m$, $L^{\circ m}$, and $L^{m-1} \circ L$ (lines 204–206, 223, 234):
    `MvDiffOp.iterate_white_eq_white_pow`, `MvDiffOp.whitePow_two`.
  - Set-partition multiplicity formula $k_{l_1, \ldots, l_m}$ (lines 193, 214–217, 229):
    `MvDiffOp.prod_factorial_mul_card_finpartition_profile_eq`,
    `MvDiffOp.card_finpartition_profile_eq_rat`, `MvDiffOp.card_finpartition_Icc_three`.
  - Theorem 5 and $m = 3, 4$ examples (lines 221–235):
    `MvDiffOp.toBlack_pow_eq_completeBellPoly`, `MvDiffOp.pow_eq_ofBlack_completeBellPoly`,
    `MvDiffOp.toBlack_pow_three_eq`, `MvDiffOp.pow_three_eq`,
    `MvDiffOp.toBlack_pow_four_eq`, `MvDiffOp.pow_four_eq`.
  - Theorem 6 and reformulations (lines 239–252):
    `MvDiffOp.compExpSeries_eq_subst_exp_expGenSeries`,
    `MvDiffOp.coeff_compExpSeries_eq_sum_expGenSeries_pow`,
    `MvDiffOp.expGenSeries_bellArgSeq_eq_logOf_compExpSeries`.
  - Euler operator example $L = x \partial$ (lines 254–266):
    `MvDiffOp.eulerOp`, `MvDiffOp.white_pow_eulerOp`, `MvDiffOp.ofBlack_toBlack_eulerOp_pow`,
    `MvDiffOp.eulerOp_pow_eq_sum_stirlingSecond`, `MvDiffOp.expGenSeries_bellArgSeq_eulerOp`,
    `MvDiffOp.compExpSeries_eulerOp_eq_subst_exp`,
    `MvDiffOp.coeff_compExpSeries_eulerOp_eq_sum_stirlingSecond`.
-/

@[expose] public section

noncomputable section

open PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_1602_03728

namespace MvDiffOp

/-! ### Set-partition enumeration by block-size multiplicities -/

section SetPartitionMultiplicity

/-- Block-size multiplicity profile of a finite partition `π : Finpartition s`, sending
`j : Fin m` to the number of blocks of `π` of cardinality `j + 1`. -/
def partBlockProfile {s : Finset ℕ} (m : ℕ) (π : Finpartition s) (j : Fin m) : ℕ :=
  (π.parts.filter (fun B ↦ B.card = j.1 + 1)).card

/-- Definitional unfolding of `MvDiffOp.partBlockProfile`. -/
theorem partBlockProfile_def {s : Finset ℕ} (m : ℕ) (π : Finpartition s) (j : Fin m) :
    partBlockProfile m π j = (π.parts.filter (fun B ↦ B.card = j.1 + 1)).card := rfl

private lemma partBlockProfile_le_card {s : Finset ℕ} {m : ℕ} (hs : s.card = m)
    (π : Finpartition s) (j : Fin m) :
    partBlockProfile m π j ≤ m := by
  calc
    partBlockProfile m π j ≤ π.parts.card := Finset.card_filter_le _ _
    _ ≤ s.card := π.card_parts_le_card
    _ = m := hs

private lemma partBlockProfile_sum_eq_card {s : Finset ℕ} {m : ℕ} (hs : s.card = m)
    (π : Finpartition s) :
    ∑ j : Fin m, (j.1 + 1) * partBlockProfile m π j = m := by
  have hbound : ∀ B ∈ π.parts, 1 ≤ B.card ∧ B.card ≤ m := fun B hB ↦
    ⟨Finset.card_pos.mpr (π.nonempty_of_mem_parts hB),
      hs ▸ Finset.card_le_card (π.subset hB)⟩
  have hpart :
      ∑ B ∈ π.parts, B.card =
        ∑ j : Fin m, ∑ B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1), B.card := by
    let toFin : ∀ B ∈ π.parts, Fin m := fun B hB ↦
      ⟨B.card - 1, by have := hbound B hB; omega⟩
    rw [← Finset.sum_attach π.parts]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := π.parts.attach) (t := Finset.univ)
      (g := fun x : {B // B ∈ π.parts} ↦ toFin x.1 x.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ x.1.card)
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    refine Finset.sum_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).1⟩) ?_ ?_ ?_ ?_
    · intro B hB
      have hcard : B.card = j.1 + 1 := (Finset.mem_filter.mp hB).2
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, toFin]
      ext; dsimp; omega
    · intro B₁ _ B₂ _ h; exact Subtype.mk.inj h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, toFin] at hx
      have hxb := hbound x.1 x.2
      have hcard : x.1.card = j.1 + 1 := by
        have hv := congrArg Fin.val hx; dsimp at hv; omega
      exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hcard⟩, rfl⟩
    · intro _ _; rfl
  rw [π.sum_card_parts, hs] at hpart
  refine Eq.trans ?_ hpart.symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1), B.card =
        ∑ _B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1), (j.1 + 1) :=
    Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, partBlockProfile_def]

private def glueBlock {s B : Finset ℕ} (hBs : B ⊆ s) (hB : B.Nonempty)
    (π₀ : Finpartition (s \ B)) : Finpartition s :=
  π₀.extend (Finset.nonempty_iff_ne_empty.mp hB)
    disjoint_sdiff_self_left
    (Finset.sdiff_union_of_subset hBs)

private lemma parts_glueBlock {s B : Finset ℕ} (hBs : B ⊆ s) (hB : B.Nonempty)
    (π₀ : Finpartition (s \ B)) :
    (glueBlock hBs hB π₀).parts = insert B π₀.parts := rfl

private lemma notMem_parts_sdiff {s B : Finset ℕ} (hB : B.Nonempty)
    (π₀ : Finpartition (s \ B)) : B ∉ π₀.parts := fun hmem ↦ by
  obtain ⟨x, hxB⟩ := hB
  exact (Finset.mem_sdiff.mp (π₀.subset hmem hxB)).2 hxB

private def erasePart {s : Finset ℕ} (π : Finpartition s) {B : Finset ℕ}
    (hB : B ∈ π.parts) : Finpartition (s \ B) :=
  Finpartition.ofExistsUnique (π.parts.erase B)
    (fun C hC x hxC ↦ Finset.mem_sdiff.mpr
      ⟨π.subset (Finset.mem_of_mem_erase hC) hxC, fun hxB ↦
        (Finset.mem_erase.mp hC).1 (π.eq_of_mem_parts (Finset.mem_of_mem_erase hC) hB hxC hxB)⟩)
    (fun x hx ↦ by
      obtain ⟨hx_s, hx_notB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨C, ⟨hC, hxC⟩, huniq⟩ := π.existsUnique_mem hx_s
      have hCB : C ≠ B := fun h ↦ hx_notB (h ▸ hxC)
      refine ⟨C, ⟨Finset.mem_erase.mpr ⟨hCB, hC⟩, hxC⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      exact huniq D ⟨Finset.mem_of_mem_erase hD, hxD⟩)
    (fun hemp ↦ π.empty_notMem_parts (Finset.mem_of_mem_erase hemp))

private lemma parts_erasePart {s : Finset ℕ} (π : Finpartition s) {B : Finset ℕ}
    (hB : B ∈ π.parts) : (erasePart π hB).parts = π.parts.erase B := rfl

private lemma reducedProfile_sum {m : ℕ} {c : Fin m → ℕ}
    (hc : ∑ j : Fin m, (j.1 + 1) * c j = m) (j₀ : Fin m) (hj₀ : 1 ≤ c j₀) :
    (∀ k : Fin m, m - (j₀.1 + 1) ≤ k.1 →
      (if k = j₀ then c j₀ - 1 else c k) = 0) ∧
    ∑ j : Fin (m - (j₀.1 + 1)),
        (j.1 + 1) *
          (if (j.1 + 1) = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩) =
      m - (j₀.1 + 1) := by
  let c₁ : Fin m → ℕ := fun k ↦ if k = j₀ then c j₀ - 1 else c k
  have hc₁_sum : ∑ k : Fin m, (k.1 + 1) * c₁ k = m - (j₀.1 + 1) := by
    have hsplit : ∑ k : Fin m, (k.1 + 1) * c k =
        (j₀.1 + 1) * c j₀ + ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j₀, (k.1 + 1) * c k :=
      (Finset.add_sum_erase Finset.univ (fun k : Fin m ↦ (k.1 + 1) * c k)
        (Finset.mem_univ j₀)).symm
    have hsplit₁ : ∑ k : Fin m, (k.1 + 1) * c₁ k =
        (j₀.1 + 1) * c₁ j₀ + ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j₀, (k.1 + 1) * c₁ k :=
      (Finset.add_sum_erase Finset.univ (fun k : Fin m ↦ (k.1 + 1) * c₁ k)
        (Finset.mem_univ j₀)).symm
    have herase_eq :
        ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j₀, (k.1 + 1) * c₁ k =
          ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j₀, (k.1 + 1) * c k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [c₁, (Finset.mem_erase.mp hk).1]
    have hj₀_val : (j₀.1 + 1) * c₁ j₀ + (j₀.1 + 1) = (j₀.1 + 1) * c j₀ := by
      simp only [c₁, ↓reduceIte]
      have h1 : c j₀ - 1 + 1 = c j₀ := by omega
      calc
        (j₀.1 + 1) * (c j₀ - 1) + (j₀.1 + 1) = (j₀.1 + 1) * (c j₀ - 1 + 1) := by ring
        _ = (j₀.1 + 1) * c j₀ := by rw [h1]
    rw [hsplit₁, herase_eq]
    omega
  have htail : ∀ k : Fin m, m - (j₀.1 + 1) ≤ k.1 → c₁ k = 0 := by
    intro k hk
    by_contra hne
    have hk_pos : 1 ≤ c₁ k := Nat.pos_of_ne_zero hne
    have hle1 : (m - (j₀.1 + 1) + 1) ≤ (k.1 + 1) * c₁ k := by
      calc
        m - (j₀.1 + 1) + 1 ≤ k.1 + 1 := by omega
        _ = (k.1 + 1) * 1 := by ring
        _ ≤ (k.1 + 1) * c₁ k := Nat.mul_le_mul_left _ hk_pos
    have hle2 : (k.1 + 1) * c₁ k ≤ ∑ j : Fin m, (j.1 + 1) * c₁ j :=
      Finset.single_le_sum (f := fun j : Fin m ↦ (j.1 + 1) * c₁ j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    omega
  refine ⟨htail, ?_⟩
  have htrunc :
      ∑ j : Fin (m - (j₀.1 + 1)), (j.1 + 1) * c₁ ⟨j.1, by omega⟩ =
        ∑ k : Fin m, (k.1 + 1) * c₁ k := by
    have h1 :
        ∑ j : Fin (m - (j₀.1 + 1)), (j.1 + 1) * c₁ ⟨j.1, by omega⟩ =
          ∑ r ∈ Finset.range (m - (j₀.1 + 1)),
            (r + 1) * (if hr : r < m then c₁ ⟨r, hr⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjm : j.1 < m := by omega
      simp [hjm]
    have h2 :
        ∑ k : Fin m, (k.1 + 1) * c₁ k =
          ∑ r ∈ Finset.range m,
            (r + 1) * (if hr : r < m then c₁ ⟨r, hr⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    rw [h1, h2]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hge : m - (j₀.1 + 1) ≤ r := by rw [Finset.mem_range] at hnot; omega
    rw [dite_eq_left hrm, htail ⟨r, hrm⟩ hge, mul_zero]
  have hcongr_sum :
      ∑ j : Fin (m - (j₀.1 + 1)),
          (j.1 + 1) * (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩) =
        ∑ j : Fin (m - (j₀.1 + 1)), (j.1 + 1) * c₁ ⟨j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [c₁]
    by_cases hj : j.1 + 1 = j₀.1 + 1
    · have hjeq : (⟨j.1, by omega⟩ : Fin m) = j₀ := by ext; dsimp; omega
      rw [ite_eq_left hj, ite_eq_left hjeq]
    · have hjne : (⟨j.1, by omega⟩ : Fin m) ≠ j₀ := fun h ↦
        hj (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [ite_eq_right hj, ite_eq_right hjne]
  exact hcongr_sum.trans (htrunc.trans hc₁_sum)

private lemma card_finpartition_part_eq_profile {s B : Finset ℕ} {m : ℕ}
    (hs : s.card = m) (hBs : B ⊆ s) (j₀ : Fin m) (hBcard : B.card = j₀.1 + 1)
    {c : Fin m → ℕ} (hc : ∑ j : Fin m, (j.1 + 1) * c j = m) (hj₀ : 1 ≤ c j₀) :
    ((Finset.univ : Finset (Finpartition s)).filter
        (fun π ↦ B ∈ π.parts ∧ partBlockProfile m π = c)).card =
      ((Finset.univ : Finset (Finpartition (s \ B))).filter
        (fun π₀ ↦ partBlockProfile (m - (j₀.1 + 1)) π₀ =
          fun j : Fin (m - (j₀.1 + 1)) ↦
            if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩)).card := by
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let c' : Fin (m - (j₀.1 + 1)) → ℕ := fun j ↦
    if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩
  have hsdiff_card : (s \ B).card = m - (j₀.1 + 1) := by
    rw [Finset.card_sdiff_of_subset hBs, hs, hBcard]
  have htail := (reducedProfile_sum hc j₀ hj₀).1
  have hprof_glue : ∀ π₀ : Finpartition (s \ B),
      partBlockProfile m (glueBlock hBs hB_ne π₀) = c ↔
        partBlockProfile (m - (j₀.1 + 1)) π₀ = c' := by
    intro π₀
    have hnot : B ∉ π₀.parts := notMem_parts_sdiff hB_ne π₀
    have hfilter_glue : ∀ k : Fin m,
        partBlockProfile m (glueBlock hBs hB_ne π₀) k =
          (if k = j₀ then 1 else 0) +
            (π₀.parts.filter (fun D ↦ D.card = k.1 + 1)).card := by
      intro k
      rw [partBlockProfile_def, parts_glueBlock, Finset.filter_insert]
      by_cases hk : k = j₀
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left hBcard,
          Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1), add_comm]
      · have hkne : ¬ B.card = k.1 + 1 := fun h ↦ hk (by ext; omega)
        rw [ite_eq_right hk, ite_eq_right hkne, zero_add]
    constructor
    · intro hgc
      ext ⟨k, hk⟩
      have hgk := congrFun hgc ⟨k, by omega⟩
      rw [hfilter_glue] at hgk
      dsimp only [c']
      rw [partBlockProfile_def]
      by_cases hkj : k + 1 = j₀.1 + 1
      · have hkeq : (⟨k, by omega⟩ : Fin m) = j₀ := by ext; dsimp; omega
        rw [ite_eq_left hkj]
        rw [ite_eq_left hkeq, hkeq, ← hkj] at hgk
        dsimp only
        omega
      · have hkne : (⟨k, by omega⟩ : Fin m) ≠ j₀ := fun h ↦
          hkj (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [ite_eq_right hkj]
        rw [ite_eq_right hkne, zero_add] at hgk
        exact hgk
    · intro hc'
      ext ⟨k, hk⟩
      rw [hfilter_glue]
      by_cases hkmr : k < m - (j₀.1 + 1)
      · have hck := congrFun hc' ⟨k, hkmr⟩
        rw [partBlockProfile_def] at hck
        dsimp only [c'] at hck
        by_cases hkj : k + 1 = j₀.1 + 1
        · have hkeq : (⟨k, hk⟩ : Fin m) = j₀ := by ext; dsimp; omega
          rw [ite_eq_left hkeq]
          rw [ite_eq_left hkj] at hck
          have hcj_eq : c ⟨k, hk⟩ = c j₀ := congrArg c hkeq
          rw [hcj_eq]
          dsimp only at hck ⊢
          omega
        · have hkne : (⟨k, hk⟩ : Fin m) ≠ j₀ := fun h ↦
            hkj (by have := congrArg Fin.val h; dsimp at this; omega)
          rw [ite_eq_right hkne, zero_add]
          rw [ite_eq_right hkj] at hck
          exact hck
      · have hfilter_empty : π₀.parts.filter (fun D ↦ D.card = k + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro D hD hDcard
          have hle : D.card ≤ m - (j₀.1 + 1) := hsdiff_card ▸ Finset.card_le_card (π₀.subset hD)
          omega
        rw [hfilter_empty, Finset.card_empty, add_zero]
        have hge : m - (j₀.1 + 1) ≤ k := by omega
        have ht := htail ⟨k, hk⟩ hge
        by_cases hkeq : (⟨k, hk⟩ : Fin m) = j₀
        · subst hkeq
          rw [ite_eq_left rfl] at ht ⊢
          omega
        · rw [ite_eq_right hkeq] at ht ⊢
          exact ht.symm
  symm
  refine Finset.card_bij (fun π₀ _ ↦ glueBlock hBs hB_ne π₀) ?_ ?_ ?_
  · intro π₀ hπ₀
    have hc' : partBlockProfile (m - (j₀.1 + 1)) π₀ = c' := (Finset.mem_filter.mp hπ₀).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hprof_glue π₀).mpr hc'⟩
    rw [parts_glueBlock]
    exact Finset.mem_insert_self _ _
  · intro π₁ _ π₂ _ heq
    ext C
    have hparts_eq : insert B π₁.parts = insert B π₂.parts :=
      congrArg Finpartition.parts heq
    have herase := congrArg (fun S : Finset (Finset ℕ) ↦ S.erase B) hparts_eq
    rw [Finset.erase_insert (notMem_parts_sdiff hB_ne π₁),
      Finset.erase_insert (notMem_parts_sdiff hB_ne π₂)] at herase
    rw [herase]
  · intro π hπ
    obtain ⟨hB_mem, hprof⟩ := (Finset.mem_filter.mp hπ).2
    let π₀ := erasePart π hB_mem
    have hglue_eq : glueBlock hBs hB_ne π₀ = π := by
      ext C
      rw [parts_glueBlock, parts_erasePart, Finset.insert_erase hB_mem]
    refine ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hglue_eq⟩
    exact (hprof_glue π₀).mp (hglue_eq.symm ▸ hprof)

private lemma reducedDenom_mul {m : ℕ} {c : Fin m → ℕ}
    (hc : ∑ j : Fin m, (j.1 + 1) * c j = m) (j₀ : Fin m) (hj₀ : 1 ≤ c j₀) :
    (∏ j : Fin (m - (j₀.1 + 1)),
        (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩).factorial *
          ((j.1 + 1).factorial) ^
            (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩)) *
      (c j₀ * (j₀.1 + 1).factorial) =
    ∏ k : Fin m, (c k).factorial * ((k.1 + 1).factorial) ^ (c k) := by
  let c₁ : Fin m → ℕ := fun k ↦ if k = j₀ then c j₀ - 1 else c k
  have htail := (reducedProfile_sum hc j₀ hj₀).1
  have htrunc :
      (∏ j : Fin (m - (j₀.1 + 1)),
          (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩).factorial *
            ((j.1 + 1).factorial) ^
              (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩)) =
        ∏ k : Fin m, (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k) := by
    have h1 :
        (∏ j : Fin (m - (j₀.1 + 1)),
            (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩).factorial *
              ((j.1 + 1).factorial) ^
                (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, by omega⟩)) =
          ∏ r ∈ Finset.range (m - (j₀.1 + 1)),
            if hr : r < m then
              (c₁ ⟨r, hr⟩).factorial * ((r + 1).factorial) ^ (c₁ ⟨r, hr⟩) else 1 := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjm : j.1 < m := by omega
      have heq :
          (if j.1 + 1 = j₀.1 + 1 then c j₀ - 1 else c ⟨j.1, hjm⟩) =
            c₁ ⟨j.1, hjm⟩ := by
        dsimp only [c₁]
        by_cases hj : j.1 + 1 = j₀.1 + 1
        · have hjeq : (⟨j.1, hjm⟩ : Fin m) = j₀ := by ext; dsimp; omega
          rw [ite_eq_left hj, ite_eq_left hjeq]
        · have hjne : (⟨j.1, hjm⟩ : Fin m) ≠ j₀ := fun h ↦
            hj (by have := congrArg Fin.val h; dsimp at this; omega)
          rw [ite_eq_right hj, ite_eq_right hjne]
      rw [dite_eq_left hjm, heq]
    have h2 :
        ∏ k : Fin m, (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k) =
          ∏ r ∈ Finset.range m,
            if hr : r < m then
              (c₁ ⟨r, hr⟩).factorial * ((r + 1).factorial) ^ (c₁ ⟨r, hr⟩) else 1 := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
    rw [h1, h2]
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hge : m - (j₀.1 + 1) ≤ r := by rw [Finset.mem_range] at hnot; omega
    have hc0 : c₁ ⟨r, hrm⟩ = 0 := htail ⟨r, hrm⟩ hge
    rw [dite_eq_left hrm, hc0]
    simp
  rw [htrunc]
  have hmul_j₀ :
      (∏ k : Fin m, (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k)) =
        ((c₁ j₀).factorial * ((j₀.1 + 1).factorial) ^ (c₁ j₀)) *
          ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j₀,
            (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k) :=
    (Finset.mul_prod_erase Finset.univ
      (fun k : Fin m ↦ (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k))
      (Finset.mem_univ j₀)).symm
  have hmul_c :
      (∏ k : Fin m, (c k).factorial * ((k.1 + 1).factorial) ^ (c k)) =
        ((c j₀).factorial * ((j₀.1 + 1).factorial) ^ (c j₀)) *
          ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j₀,
            (c k).factorial * ((k.1 + 1).factorial) ^ (c k) :=
    (Finset.mul_prod_erase Finset.univ
      (fun k : Fin m ↦ (c k).factorial * ((k.1 + 1).factorial) ^ (c k))
      (Finset.mem_univ j₀)).symm
  have herase_eq :
      (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j₀,
          (c₁ k).factorial * ((k.1 + 1).factorial) ^ (c₁ k)) =
        ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j₀,
          (c k).factorial * ((k.1 + 1).factorial) ^ (c k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [c₁, (Finset.mem_erase.mp hk).1]
  have hfac_j₀ :
      ((c₁ j₀).factorial * ((j₀.1 + 1).factorial) ^ (c₁ j₀)) *
          (c j₀ * (j₀.1 + 1).factorial) =
        (c j₀).factorial * ((j₀.1 + 1).factorial) ^ (c j₀) := by
    simp only [c₁, ↓reduceIte]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hj₀
    have hu' : c j₀ = u + 1 := by omega
    rw [hu', Nat.add_sub_cancel, Nat.factorial_succ u, pow_succ]
    ring
  rw [hmul_j₀, herase_eq, hmul_c, ← hfac_j₀]
  ring

/-- Exact division-free enumeration of set partitions by block-size multiplicities: for any finite
set `s ⊆ ℕ` of size `m` and any profile `c : Fin m → ℕ` satisfying `∑ j, (j + 1) * c j = m`,
`(∏ j, (c j)! * ((j + 1)! ^ c j)) * #{π ∈ Π(s) | partBlockProfile m π = c} = m!`. -/
theorem prod_factorial_mul_card_finpartition_profile_eq (m : ℕ) :
    ∀ {s : Finset ℕ} (_hs : s.card = m) {c : Fin m → ℕ}
      (_hc : ∑ j : Fin m, (j.1 + 1) * c j = m),
      (∏ j : Fin m, (c j).factorial * ((j.1 + 1).factorial) ^ (c j)) *
        ((Finset.univ : Finset (Finpartition s)).filter
          (fun π ↦ partBlockProfile m π = c)).card = m.factorial := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hs c hc
    cases m with
    | zero =>
      have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs_emp
      have huniq :
          ((Finset.univ : Finset (Finpartition (∅ : Finset ℕ))).filter
            (fun π ↦ partBlockProfile 0 π = c)) = {Finpartition.empty _} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          ext C
          simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
          intro hC
          exact π.ne_empty hC (Finset.subset_empty.mp (π.subset hC))
        · intro _; ext j; exact Fin.elim0 j
      rw [huniq, Finset.card_singleton, mul_one, Nat.factorial_zero]
      simp
    | succ m' =>
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let a := s.min' hs_ne
      have ha_mem : a ∈ s := Finset.min'_mem s hs_ne
      let D : ℕ := ∏ j : Fin (m' + 1), (c j).factorial * ((j.1 + 1).factorial) ^ (c j)
      let S_c := (Finset.univ : Finset (Finpartition s)).filter
        (fun π ↦ partBlockProfile (m' + 1) π = c)
      let BlocksOfSize (j : Fin (m' + 1)) : Finset (Finset ℕ) :=
        ((s.erase a).powersetCard j.1).image (insert a)
      have hBlocks_card : ∀ j : Fin (m' + 1), (BlocksOfSize j).card = m'.choose j.1 := by
        intro j
        have hinj : Set.InjOn (insert a) ((s.erase a).powersetCard j.1 : Set (Finset ℕ)) := by
          intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
          have ha₂ : a ∉ T₂ := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
          have her := congrArg (fun U : Finset ℕ ↦ U.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using her
        rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
          Finset.card_erase_of_mem ha_mem, hs]
        rfl
      have hBlocks_spec : ∀ (j : Fin (m' + 1)) (B : Finset ℕ),
          B ∈ BlocksOfSize j ↔ B ⊆ s ∧ a ∈ B ∧ B.card = j.1 + 1 := by
        intro j B
        simp only [BlocksOfSize, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨T, ⟨hTs, hTcard⟩, rfl⟩
          have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (hTs h)).1 rfl
          refine ⟨Finset.insert_subset_iff.mpr
            ⟨ha_mem, le_trans hTs (Finset.erase_subset a s)⟩,
            Finset.mem_insert_self a T, ?_⟩
          rw [Finset.card_insert_of_notMem haT, hTcard]
        · rintro ⟨hBs, haB, hBcard⟩
          refine ⟨B.erase a, ⟨?_, ?_⟩, Finset.insert_erase haB⟩
          · intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
              hBs (Finset.mem_of_mem_erase hx)⟩
          · rw [Finset.card_erase_of_mem haB, hBcard, Nat.add_sub_cancel]
      have hS_decomp :
          S_c.card =
            ∑ j : Fin (m' + 1), ∑ B ∈ BlocksOfSize j,
              ((Finset.univ : Finset (Finpartition s)).filter
                (fun π ↦ B ∈ π.parts ∧ partBlockProfile (m' + 1) π = c)).card := by
        let partIdx : Finpartition s → Fin (m' + 1) := fun π ↦
          ⟨(π.part a).card - 1, by
            have h1 : 1 ≤ (π.part a).card := Finset.card_pos.mpr (π.part_nonempty.mpr ha_mem)
            have h2 : (π.part a).card ≤ m' + 1 := hs ▸ Finset.card_le_card (π.part_subset a)
            omega⟩
        have hfib1 := Finset.card_eq_sum_card_fiberwise
          (s := S_c) (t := Finset.univ) (f := partIdx) (fun _ _ ↦ Finset.mem_univ _)
        rw [hfib1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmapsB : ∀ π ∈ S_c.filter (fun π ↦ partIdx π = j), π.part a ∈ BlocksOfSize j := by
          intro π hπ
          have hj_eq : partIdx π = j := (Finset.mem_filter.mp hπ).2
          have h1 : 1 ≤ (π.part a).card := Finset.card_pos.mpr (π.part_nonempty.mpr ha_mem)
          have hcard : (π.part a).card = j.1 + 1 := by
            have hv := congrArg Fin.val hj_eq; dsimp [partIdx] at hv; omega
          exact (hBlocks_spec j (π.part a)).mpr ⟨π.part_subset a, π.mem_part ha_mem, hcard⟩
        rw [Finset.card_eq_sum_card_fiberwise hmapsB]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        obtain ⟨_, haB, hBcard⟩ := (hBlocks_spec j B).mp hB
        congr 1
        ext π
        simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hprof, _⟩, rfl⟩
          exact ⟨π.part_mem.mpr ha_mem, hprof⟩
        · rintro ⟨hB_mem, hprof⟩
          have hp_eq : π.part a = B := π.part_eq_of_mem hB_mem haB
          refine ⟨⟨hprof, ?_⟩, hp_eq⟩
          ext; dsimp [partIdx]; rw [hp_eq, hBcard, Nat.add_sub_cancel]
      change D * S_c.card = (m' + 1).factorial
      rw [hS_decomp, Finset.mul_sum]
      have hterm :
          ∀ j : Fin (m' + 1),
            D * (∑ B ∈ BlocksOfSize j,
              ((Finset.univ : Finset (Finpartition s)).filter
                (fun π ↦ B ∈ π.parts ∧ partBlockProfile (m' + 1) π = c)).card) =
              ((j.1 + 1) * c j) * m'.factorial := by
        intro j
        by_cases hj_pos : 1 ≤ c j
        · have hB_const :
              ∀ B ∈ BlocksOfSize j,
                D * ((Finset.univ : Finset (Finpartition s)).filter
                  (fun π ↦ B ∈ π.parts ∧ partBlockProfile (m' + 1) π = c)).card =
                  c j * (j.1 + 1).factorial * ((m' + 1) - (j.1 + 1)).factorial := by
            intro B hB
            obtain ⟨hBs, _, hBcard⟩ := (hBlocks_spec j B).mp hB
            rw [card_finpartition_part_eq_profile hs hBs j hBcard hc hj_pos]
            have hlt : (m' + 1) - (j.1 + 1) < m' + 1 := by omega
            have hsdiff_card : (s \ B).card = (m' + 1) - (j.1 + 1) := by
              rw [Finset.card_sdiff_of_subset hBs, hs, hBcard]
            have hc'_sum := (reducedProfile_sum hc j hj_pos).2
            have hih := ih ((m' + 1) - (j.1 + 1)) hlt hsdiff_card hc'_sum
            have hD_eq := reducedDenom_mul hc j hj_pos
            calc
              D * ((Finset.univ : Finset (Finpartition (s \ B))).filter
                  (fun π₀ ↦ partBlockProfile ((m' + 1) - (j.1 + 1)) π₀ = _)).card
                = c j * (j.1 + 1).factorial *
                    ((∏ k : Fin ((m' + 1) - (j.1 + 1)), _) *
                      ((Finset.univ : Finset (Finpartition (s \ B))).filter
                        (fun π₀ ↦ partBlockProfile ((m' + 1) - (j.1 + 1)) π₀ = _)).card) := by
                  dsimp only [D]; rw [← hD_eq]; ring
              _ = c j * (j.1 + 1).factorial * ((m' + 1) - (j.1 + 1)).factorial := by rw [hih]
          rw [Finset.mul_sum, Finset.sum_congr rfl fun B hB ↦ hB_const B hB,
            Finset.sum_const, smul_eq_mul, hBlocks_card j]
          have hjm' : j.1 ≤ m' := Nat.lt_succ_iff.mp j.2
          have hsub_eq : (m' + 1) - (j.1 + 1) = m' - j.1 := by omega
          have hchoose := Nat.choose_mul_factorial_mul_factorial hjm'
          rw [hsub_eq, Nat.factorial_succ j.1]
          calc
            m'.choose j.1 * (c j * ((j.1 + 1) * j.1.factorial) * (m' - j.1).factorial)
              = ((j.1 + 1) * c j) *
                  (m'.choose j.1 * j.1.factorial * (m' - j.1).factorial) := by ring
            _ = ((j.1 + 1) * c j) * m'.factorial := by rw [hchoose]
        · have hcj0 : c j = 0 := by omega
          rw [hcj0, mul_zero, zero_mul]
          refine mul_eq_zero_of_right D ?_
          refine Finset.sum_eq_zero fun B hB ↦ Finset.card_eq_zero.mpr ?_
          rw [Finset.filter_eq_empty_iff]
          intro π _ ⟨hB_mem, hprof⟩
          obtain ⟨_, _, hBcard⟩ := (hBlocks_spec j B).mp hB
          have hpos : 0 < partBlockProfile (m' + 1) π j := by
            rw [partBlockProfile_def]
            exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_mem, hBcard⟩⟩
          rw [hprof, hcj0] at hpos
          omega
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, hc, Nat.factorial_succ]

/-- Rational form of `prod_factorial_mul_card_finpartition_profile_eq` matching `k_{l_1, …, l_m}`:
the number of partitions of `Finset.Icc 1 m` with block-size profile `c` equals
`m! / ∏ j, (c j)! * ((j + 1)! ^ c j)` in `ℚ`. -/
theorem card_finpartition_profile_eq_rat (m : ℕ) {c : Fin m → ℕ}
    (hc : ∑ j : Fin m, (j.1 + 1) * c j = m) :
    (((Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
        (fun π ↦ partBlockProfile m π = c)).card : ℚ) =
      (m.factorial : ℚ) /
        (∏ j : Fin m, ((c j).factorial : ℚ) * (((j.1 + 1).factorial : ℚ) ^ (c j))) := by
  have hs : (Finset.Icc 1 m).card = m := by simp
  have hnat := prod_factorial_mul_card_finpartition_profile_eq m hs hc
  have hq :
      (∏ j : Fin m, ((c j).factorial : ℚ) * (((j.1 + 1).factorial : ℚ) ^ (c j))) *
        (((Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
          (fun π ↦ partBlockProfile m π = c)).card : ℚ) =
        (m.factorial : ℚ) := by
    exact_mod_cast hnat
  have hden_ne :
      (∏ j : Fin m, ((c j).factorial : ℚ) * (((j.1 + 1).factorial : ℚ) ^ (c j))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden_ne, mul_comm]
  exact hq

/-- There are exactly `5` set partitions of `{1, 2, 3}`. -/
theorem card_finpartition_Icc_three :
    Fintype.card (Finpartition (Finset.Icc 1 3)) = 5 := by
  rw [← Finset.card_univ]
  let ProfSet : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 4).filter
      (fun c ↦ ∑ j : Fin 3, (j.1 + 1) * c j = 3)
  have hs : (Finset.Icc 1 3).card = 3 := by simp
  have hmaps :
      ∀ π ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 3))),
        partBlockProfile 3 π ∈ ProfSet := fun π _ ↦
    Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (partBlockProfile_le_card hs π j)),
        partBlockProfile_sum_eq_card hs π⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ c ∈ ProfSet,
      ((Finset.univ : Finset (Finpartition (Finset.Icc 1 3))).filter
        (fun π ↦ partBlockProfile 3 π = c)).card =
        6 / ∏ j : Fin 3, (c j).factorial * ((j.1 + 1).factorial) ^ (c j) := by
    intro c hc
    have hnat := prod_factorial_mul_card_finpartition_profile_eq 3 hs (Finset.mem_filter.mp hc).2
    have hpos : 0 < ∏ j : Fin 3, (c j).factorial * ((j.1 + 1).factorial) ^ (c j) :=
      Finset.prod_pos fun _ _ ↦
        Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _))
    have hdiv :
        (∏ j : Fin 3, (c j).factorial * ((j.1 + 1).factorial) ^ (c j)) *
            ((Finset.univ : Finset (Finpartition (Finset.Icc 1 3))).filter
              (fun π ↦ partBlockProfile 3 π = c)).card /
            (∏ j : Fin 3, (c j).factorial * ((j.1 + 1).factorial) ^ (c j)) =
          6 / ∏ j : Fin 3, (c j).factorial * ((j.1 + 1).factorial) ^ (c j) := by
      rw [hnat]; rfl
    rwa [Nat.mul_div_cancel_left _ hpos] at hdiv
  rw [Finset.sum_congr rfl hterm]
  dsimp only [ProfSet]
  decide

end SetPartitionMultiplicity

/-! ### Powers of vector fields in terms of complete Bell polynomials -/

section BellArguments

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Right-associated white iteration `(white L)^[k] Y` of a first-order differential operator
`L ∈ vectSubmodule n R` equals `white (L ^ k) Y` (in particular `(white L)^[k] L = white (L ^ k) L`
for `Y = L`). -/
theorem iterate_white_eq_white_pow {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R)
    (k : ℕ) (Y : MvDiffOp n R) :
    (fun Z ↦ white L Z)^[k] Y = white (L ^ k) Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, white_white_eq_comp_white hL, ← pow_succ']

/-- The `1`-indexed Bell argument sequence `x_i = toBlack (L^{i - 1} ∘ L) ∈ BlackMvDiffOp n R`
(`0` at `i = 0`) associated to a differential operator `L : MvDiffOp n R`. -/
def bellArgSeq (L : MvDiffOp n R) : ℕ → BlackMvDiffOp n R
  | 0 => 0
  | i + 1 => toBlack (white (L ^ i) L)

/-- Definitional unfolding of `MvDiffOp.bellArgSeq` at `0`. -/
@[simp]
theorem bellArgSeq_zero (L : MvDiffOp n R) : bellArgSeq L 0 = 0 := rfl

/-- Definitional unfolding of `MvDiffOp.bellArgSeq` at `i + 1`:
`bellArgSeq L (i + 1) = toBlack (white (L ^ i) L)`. -/
@[simp]
theorem bellArgSeq_succ (L : MvDiffOp n R) (i : ℕ) :
    bellArgSeq L (i + 1) = toBlack (white (L ^ i) L) := rfl

private lemma partBlackProd_const_eq_prod_bellArgSeq (L : MvDiffOp n R) (m : ℕ)
    (π : Finpartition (Finset.Icc 1 m)) :
    partBlackProd (fun _ ↦ L) π =
      ∏ j : Fin m, bellArgSeq L (j.1 + 1) ^ partBlockProfile m π j := by
  have hbound : ∀ B ∈ π.parts, 1 ≤ B.card ∧ B.card ≤ m := fun B hB ↦
    ⟨Finset.card_pos.mpr (π.nonempty_of_mem_parts hB),
      (by simp : (Finset.Icc 1 m).card = m) ▸ Finset.card_le_card (π.subset hB)⟩
  let toFin : ∀ B ∈ π.parts, Fin m := fun B hB ↦
    ⟨B.card - 1, by have := hbound B hB; omega⟩
  rw [partBlackProd_def, ← Finset.prod_attach π.parts]
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := π.parts.attach) (t := Finset.univ)
    (g := fun x : {B // B ∈ π.parts} ↦ toFin x.1 x.2)
    (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ toBlack (blockOp (fun _ ↦ L) x.1))
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbij :
      (∏ x ∈ π.parts.attach.filter (fun x ↦ toFin x.1 x.2 = j),
          toBlack (blockOp (fun _ ↦ L) x.1)) =
        ∏ B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1),
          toBlack (blockOp (fun _ ↦ L) B) := by
    symm
    refine Finset.prod_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).1⟩) ?_ ?_ ?_ ?_
    · intro B hB
      have hcard : B.card = j.1 + 1 := (Finset.mem_filter.mp hB).2
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, toFin]
      ext; dsimp; omega
    · intro B₁ _ B₂ _ h; exact Subtype.mk.inj h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, toFin] at hx
      have hxb := hbound x.1 x.2
      have hcard : x.1.card = j.1 + 1 := by
        have hv := congrArg Fin.val hx; dsimp at hv; omega
      exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hcard⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hconst :
      (∏ B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1),
          toBlack (blockOp (fun _ ↦ L) B)) =
        ∏ _B ∈ π.parts.filter (fun B ↦ B.card = j.1 + 1), bellArgSeq L (j.1 + 1) := by
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    obtain ⟨hB_mem, hBcard⟩ := Finset.mem_filter.mp hB
    rw [blockOp_const L (π.nonempty_of_mem_parts hB_mem), hBcard, Nat.add_sub_cancel,
      bellArgSeq_succ]
  rw [hconst, Finset.prod_const, partBlockProfile_def]

end BellArguments

section BellPowers

variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Powers of vector fields in terms of complete Bell polynomials**: for any first-order
differential operator `L ∈ vectSubmodule n R` and any `m : ℕ`,
`toBlack (L ^ m) = Y_m^•(L, L ∘ L, …, L^{m - 1} ∘ L)` in `BlackMvDiffOp n R`. -/
theorem toBlack_pow_eq_completeBellPoly {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R)
    (m : ℕ) :
    toBlack (L ^ m) = Combinatorics.completeBellPoly m (bellArgSeq L) := by
  have hpow : L ^ m = compDesc (fun _ ↦ L) (Finset.Icc 1 m) := by
    rw [compDesc_const]; simp
  rw [hpow, toBlack_compDesc_Icc_eq_sum_finpartition (fun _ ↦ L) m (fun _ _ ↦ hL),
    Combinatorics.completeBellPoly_eq_sum_fin]
  let ProfSet : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter
      (fun c ↦ ∑ j : Fin m, (j.1 + 1) * c j = m)
  have hmaps :
      ∀ π ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 m))),
        partBlockProfile m π ∈ ProfSet := by
    intro π _
    have hs : (Finset.Icc 1 m).card = m := by simp
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,
      partBlockProfile_sum_eq_card hs π⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (partBlockProfile_le_card hs π j))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_sum : ∑ j : Fin m, (j.1 + 1) * c j = m := (Finset.mem_filter.mp hc).2
  have hconst_prod :
      (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
            (fun π ↦ partBlockProfile m π = c),
          partBlackProd (fun _ ↦ L) π) =
        (((Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
            (fun π ↦ partBlockProfile m π = c)).card : BlackMvDiffOp n R) *
          ∏ j : Fin m, bellArgSeq L (j.1 + 1) ^ c j := by
    have hcongr :
        (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
              (fun π ↦ partBlockProfile m π = c),
            partBlackProd (fun _ ↦ L) π) =
          ∑ _π ∈ (Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
              (fun π ↦ partBlockProfile m π = c),
            ∏ j : Fin m, bellArgSeq L (j.1 + 1) ^ c j := by
      refine Finset.sum_congr rfl fun π hπ ↦ ?_
      rw [partBlackProd_const_eq_prod_bellArgSeq, (Finset.mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst_prod]
  set N : ℕ := ((Finset.univ : Finset (Finpartition (Finset.Icc 1 m))).filter
    (fun π ↦ partBlockProfile m π = c)).card
  have hN_cast : (N : BlackMvDiffOp n R) = algebraMap ℚ (BlackMvDiffOp n R) (N : ℚ) := by simp
  have hN_rat : (N : ℚ) =
      (m.factorial : ℚ) /
        (∏ j : Fin m, ((c j).factorial : ℚ) * (((j.1 + 1).factorial : ℚ) ^ (c j))) :=
    card_finpartition_profile_eq_rat m hc_sum
  have hpow_split :
      (∏ j : Fin m,
          (algebraMap ℚ (BlackMvDiffOp n R) (((j.1 + 1).factorial : ℚ)⁻¹) *
            bellArgSeq L (j.1 + 1)) ^ c j) =
        algebraMap ℚ (BlackMvDiffOp n R)
            (∏ j : Fin m, (((j.1 + 1).factorial : ℚ)⁻¹) ^ c j) *
          ∏ j : Fin m, bellArgSeq L (j.1 + 1) ^ c j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [hpow_split, ← mul_assoc, ← map_mul, hN_cast, hN_rat]
  congr 2
  have hp1 : (∏ j : Fin m, ((c j).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : (∏ j : Fin m, (((j.1 + 1).factorial : ℚ) ^ (c j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Finset.prod_mul_distrib, div_mul_eq_div_div, div_eq_mul_inv _ (∏ j : Fin m, _ ^ c j),
    ← Finset.prod_inv_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ (inv_pow ((j.1 + 1).factorial : ℚ) (c j)).symm)

/-- Operator-valued form of `MvDiffOp.toBlack_pow_eq_completeBellPoly` in `MvDiffOp n R`. -/
theorem pow_eq_ofBlack_completeBellPoly {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R)
    (m : ℕ) :
    L ^ m = BlackMvDiffOp.ofBlack (Combinatorics.completeBellPoly m (bellArgSeq L)) := by
  rw [← toBlack_pow_eq_completeBellPoly hL m, BlackMvDiffOp.ofBlack_toBlack]

/-- Explicit Bell expansion of `L ^ 3` in `BlackMvDiffOp n R`:
`toBlack (L ^ 3) = (toBlack L) ^ 3 + 3 * toBlack L * toBlack (L^{∘ 2}) + toBlack (L ^ 2 ∘ L)`. -/
theorem toBlack_pow_three_eq {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R) :
    toBlack (L ^ 3) =
      toBlack L ^ 3 + 3 * toBlack L * toBlack (whitePow L 2) +
        toBlack (white (L ^ 2) L) := by
  rw [toBlack_pow_eq_completeBellPoly hL 3, Combinatorics.completeBellPoly_three]
  simp only [bellArgSeq_succ, pow_zero, one_white, pow_one, whitePow_two]
  ring

/-- Operator-valued Bell expansion of `L ^ 3`:
`L ^ 3 = L^{• 3} + 3 (L • L^{∘ 2}) + (L ^ 2 ∘ L)`. -/
theorem pow_three_eq {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R) :
    L ^ 3 =
      BlackMvDiffOp.ofBlack (toBlack L ^ 3) +
        3 • black L (whitePow L 2) +
        white (L ^ 2) L := by
  apply toBlack.injective
  rw [toBlack_pow_three_eq hL, map_add, map_add, BlackMvDiffOp.toBlack_ofBlack, map_nsmul,
    BlackMvDiffOp.toBlack_black, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Explicit Bell expansion of `L ^ 4` in `BlackMvDiffOp n R`:
`toBlack (L ^ 4) = (toBlack L) ^ 4 + 6 * toBlack (L^{∘ 2}) * (toBlack L) ^ 2 +
  4 * toBlack L * toBlack (L ^ 2 ∘ L) + 3 * (toBlack (L^{∘ 2})) ^ 2 + toBlack (L ^ 3 ∘ L)`. -/
theorem toBlack_pow_four_eq {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R) :
    toBlack (L ^ 4) =
      toBlack L ^ 4 +
        6 * toBlack (whitePow L 2) * toBlack L ^ 2 +
        4 * toBlack L * toBlack (white (L ^ 2) L) +
        3 * toBlack (whitePow L 2) ^ 2 +
        toBlack (white (L ^ 3) L) := by
  have hb4 := Combinatorics.completeBellPoly_succ_eq_sum_choose 3 (bellArgSeq L)
  rw [toBlack_pow_eq_completeBellPoly hL 4, hb4,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Combinatorics.completeBellPoly_three, Combinatorics.completeBellPoly_two,
    Combinatorics.completeBellPoly_one, Combinatorics.completeBellPoly_zero]
  simp only [Nat.choose, Nat.cast_one, bellArgSeq_succ, pow_zero, one_white,
    pow_one, whitePow_two]
  ring

/-- Operator-valued Bell expansion of `L ^ 4` for `L ∈ vectSubmodule n R`. -/
theorem pow_four_eq {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R) :
    L ^ 4 =
      BlackMvDiffOp.ofBlack (toBlack L ^ 4) +
        6 • black (whitePow L 2) (BlackMvDiffOp.ofBlack (toBlack L ^ 2)) +
        4 • black L (white (L ^ 2) L) +
        3 • BlackMvDiffOp.ofBlack (toBlack (whitePow L 2) ^ 2) +
        white (L ^ 3) L := by
  apply toBlack.injective
  rw [toBlack_pow_four_eq hL, map_add, map_add, map_add, map_add,
    map_nsmul, map_nsmul, map_nsmul, BlackMvDiffOp.toBlack_ofBlack,
    BlackMvDiffOp.toBlack_black, BlackMvDiffOp.toBlack_ofBlack,
    BlackMvDiffOp.toBlack_black, BlackMvDiffOp.toBlack_ofBlack]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! ### Exponential and logarithmic generating series of a vector field -/

/-- Formal composition exponential generating series
`exp(L z) = ∑_{m ≥ 0} (toBlack (L ^ m) / m!) z^m ∈ (BlackMvDiffOp n R)⟦X⟧`
of a differential operator `L : MvDiffOp n R` over a commutative `ℚ`-algebra `R`. -/
def compExpSeries (L : MvDiffOp n R) : (BlackMvDiffOp n R)⟦X⟧ :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ (BlackMvDiffOp n R) ((m.factorial : ℚ)⁻¹) * toBlack (L ^ m)

/-- Definitional unfolding of `MvDiffOp.compExpSeries`. -/
theorem compExpSeries_def (L : MvDiffOp n R) :
    compExpSeries L =
      PowerSeries.mk fun m ↦
        algebraMap ℚ (BlackMvDiffOp n R) ((m.factorial : ℚ)⁻¹) * toBlack (L ^ m) := rfl

/-- Coefficient of `X^m` in `MvDiffOp.compExpSeries L`. -/
@[simp]
theorem coeff_compExpSeries (L : MvDiffOp n R) (m : ℕ) :
    coeff m (compExpSeries L) =
      algebraMap ℚ (BlackMvDiffOp n R) ((m.factorial : ℚ)⁻¹) * toBlack (L ^ m) :=
  coeff_mk _ _

/-- Constant term of `MvDiffOp.compExpSeries L` is `1`. -/
@[simp]
theorem constantCoeff_compExpSeries (L : MvDiffOp n R) :
    constantCoeff (compExpSeries L) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_compExpSeries]
  simp

/-- For any first-order differential operator `L ∈ vectSubmodule n R`, `compExpSeries L` agrees
with `PowerSeries.completeBellSeries (bellArgSeq L)`. -/
theorem compExpSeries_eq_completeBellSeries {L : MvDiffOp n R} (hL : L ∈ vectSubmodule n R) :
    compExpSeries L = PowerSeries.completeBellSeries (bellArgSeq L) := by
  ext m
  rw [coeff_compExpSeries, PowerSeries.coeff_completeBellSeries,
    toBlack_pow_eq_completeBellPoly hL m]

/-- **Exponential generating identity for vector field powers**: for any first-order differential
operator `L ∈ vectSubmodule n R`,
`∑_{m ≥ 0} L^m z^m / m! = exp^•(∑_{m ≥ 1} (L^{m - 1} ∘ L) z^m / m!)`. -/
theorem compExpSeries_eq_subst_exp_expGenSeries {L : MvDiffOp n R}
    (hL : L ∈ vectSubmodule n R) :
    compExpSeries L =
      (PowerSeries.exp (BlackMvDiffOp n R)).subst (PowerSeries.expGenSeries (bellArgSeq L)) := by
  rw [compExpSeries_eq_completeBellSeries hL,
    PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]

/-- Coefficientwise black-power expansion of `compExpSeries L`:
`[z^m] exp(L z) = ∑_{k = 0}^m (1 / k!) • [z^m] (∑_{r ≥ 1} (L^{r - 1} ∘ L) z^r / r!)^{• k}`. -/
theorem coeff_compExpSeries_eq_sum_expGenSeries_pow {L : MvDiffOp n R}
    (hL : L ∈ vectSubmodule n R) (m : ℕ) :
    coeff m (compExpSeries L) =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℚ (BlackMvDiffOp n R) ((k.factorial : ℚ)⁻¹) *
          coeff m (PowerSeries.expGenSeries (bellArgSeq L) ^ k) := by
  rw [compExpSeries_eq_subst_exp_expGenSeries hL,
    PowerSeries.coeff_subst_eq_sum_range _ (PowerSeries.constantCoeff_expGenSeries (bellArgSeq L))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, one_div, smul_eq_mul]

/-- **Logarithmic form of the exponential generating identity**: for any first-order differential
operator `L ∈ vectSubmodule n R`,
`∑_{m ≥ 1} (L^{m - 1} ∘ L) z^m / m! = ln^•(compExpSeries L)`. -/
theorem expGenSeries_bellArgSeq_eq_logOf_compExpSeries {L : MvDiffOp n R}
    (hL : L ∈ vectSubmodule n R) :
    PowerSeries.expGenSeries (bellArgSeq L) = PowerSeries.logOf (compExpSeries L) := by
  rw [compExpSeries_eq_subst_exp_expGenSeries hL,
    PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_expGenSeries (bellArgSeq L))]

end BellPowers

/-! ### Euler operator benchmark `L = x ∂` -/

section EulerOperator

/-- The univariate Euler differential operator `x ∂ ∈ MvDiffOp 1 R`. -/
def eulerOp (R : Type*) [CommRing R] : MvDiffOp 1 R :=
  pderivOp 0 (MvPowerSeries.X 0)

/-- Definitional unfolding of `MvDiffOp.eulerOp`. -/
theorem eulerOp_def (R : Type*) [CommRing R] :
    eulerOp R = pderivOp 0 (MvPowerSeries.X 0) := rfl

/-- The Euler operator `x ∂` is a first-order vector field in `vectSubmodule 1 R`. -/
@[simp]
theorem eulerOp_mem_vectSubmodule (R : Type*) [CommRing R] :
    eulerOp R ∈ vectSubmodule 1 R :=
  pderivOp_mem_vectSubmodule 0 (MvPowerSeries.X 0)

/-- White-idempotence `(x ∂) ∘ (x ∂) = x ∂` of the Euler operator. -/
@[simp]
theorem white_eulerOp_self (R : Type*) [CommRing R] :
    white (eulerOp R) (eulerOp R) = eulerOp R := by
  rw [eulerOp_def, pderivOp_def, white_monomialOp, iterPderiv_single_one_apply,
    MvPowerSeries.pderiv_X_self, mul_one]

/-- Iterated white action `(x ∂)^k ∘ (x ∂) = x ∂` for all `k : ℕ`. -/
@[simp]
theorem white_pow_eulerOp (R : Type*) [CommRing R] (k : ℕ) :
    white (eulerOp R ^ k) (eulerOp R) = eulerOp R := by
  rw [← iterate_white_eq_white_pow (eulerOp_mem_vectSubmodule R) k (eulerOp R)]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, white_eulerOp_self]

/-- Positive-index evaluation `bellArgSeq (eulerOp R) (i + 1) = toBlack (eulerOp R)`. -/
theorem bellArgSeq_eulerOp_succ (R : Type*) [CommRing R] (i : ℕ) :
    bellArgSeq (eulerOp R) (i + 1) = toBlack (eulerOp R) := by
  rw [bellArgSeq_succ, white_pow_eulerOp]

/-- Black powers of the Euler operator satisfy `(x ∂)^{• k} = x^k ∂^k`. -/
theorem ofBlack_toBlack_eulerOp_pow (R : Type*) [CommRing R] (k : ℕ) :
    BlackMvDiffOp.ofBlack (toBlack (eulerOp R) ^ k) =
      monomialOp (Finsupp.single 0 k) (MvPowerSeries.X 0 ^ k) := by
  rw [eulerOp_def, pderivOp_def, BlackMvDiffOp.ofBlack_pow_monomialOp, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- **Powers of the Euler operator via Stirling numbers of the second kind**:
`(x ∂)^m = ∑_{k = 0}^m S(m, k) x^k ∂^k` over any commutative `ℚ`-algebra `R`. -/
theorem eulerOp_pow_eq_sum_stirlingSecond (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    eulerOp R ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m k : R) •
          monomialOp (Finsupp.single 0 k) (MvPowerSeries.X 0 ^ k) := by
  rw [pow_eq_ofBlack_completeBellPoly (eulerOp_mem_vectSubmodule R) m]
  have hcongr :
      Combinatorics.completeBellPoly m (bellArgSeq (eulerOp R)) =
        Combinatorics.completeBellPoly m (fun _ ↦ toBlack (eulerOp R)) := by
    refine Combinatorics.completeBellPoly_congr fun i hi _ ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact bellArgSeq_eulerOp_succ R j
  rw [hcongr, Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.touchardBellPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← nsmul_eq_mul, map_nsmul, ofBlack_toBlack_eulerOp_pow, Nat.cast_smul_eq_nsmul R]

/-- Exponential generating series of the Euler Bell arguments:
`∑_{m ≥ 1} ((x ∂)^{m - 1} ∘ (x ∂)) z^m / m! = (x ∂) (e^z - 1)` in `(BlackMvDiffOp 1 R)⟦X⟧`. -/
theorem expGenSeries_bellArgSeq_eulerOp (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.expGenSeries (bellArgSeq (eulerOp R)) =
      C (toBlack (eulerOp R)) * (PowerSeries.exp (BlackMvDiffOp 1 R) - 1) := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, bellArgSeq_eulerOp_succ, coeff_C_mul, map_sub,
      PowerSeries.coeff_exp, coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero, one_div,
      mul_comm]

/-- Exponential operator identity for `L = x ∂`:
`exp(x ∂ z) = exp^•(x ∂ (e^z - 1))` in `(BlackMvDiffOp 1 R)⟦X⟧`. -/
theorem compExpSeries_eulerOp_eq_subst_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    compExpSeries (eulerOp R) =
      (PowerSeries.exp (BlackMvDiffOp 1 R)).subst
        (C (toBlack (eulerOp R)) * (PowerSeries.exp (BlackMvDiffOp 1 R) - 1)) := by
  rw [compExpSeries_eq_subst_exp_expGenSeries (eulerOp_mem_vectSubmodule R),
    expGenSeries_bellArgSeq_eulerOp]

/-- Coefficient expansion of `exp(x ∂ z)` along `x^i ∂^i (e^z - 1)^i / i!`: for every `m : ℕ`,
`[z^m] exp(x ∂ z)` in `MvDiffOp 1 R` equals `∑_{i = 0}^m ([z^m] ((e^z - 1)^i / i!)) • (x^i ∂^i)`. -/
theorem coeff_compExpSeries_eulerOp_eq_sum_stirlingSecond (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) :
    BlackMvDiffOp.ofBlack (coeff m (compExpSeries (eulerOp R))) =
      ∑ i ∈ Finset.range (m + 1),
        coeff m (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) • (PowerSeries.exp R - 1) ^ i) •
          monomialOp (Finsupp.single 0 i) (MvPowerSeries.X 0 ^ i) := by
  rw [coeff_compExpSeries, ← Algebra.smul_def, BlackMvDiffOp.ofBlack_smul,
    BlackMvDiffOp.ofBlack_toBlack, eulerOp_pow_eq_sum_stirlingSecond, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow_i :
      algebraMap ℚ R ((i.factorial : ℚ)⁻¹) • (PowerSeries.exp R - 1) ^ i =
        PowerSeries.stirlingSecondPow R i := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, one_div]
  rw [hpow_i, PowerSeries.coeff_stirlingSecondPow]
  have hcast :
      (Nat.stirlingSecond m i : R) = algebraMap ℚ R (Nat.stirlingSecond m i : ℚ) := by simp
  rw [← IsScalarTower.algebraMap_smul R ((m.factorial : ℚ)⁻¹), smul_smul, hcast, ← map_mul,
    inv_mul_eq_div]

end EulerOperator

end MvDiffOp

end Papers.arxiv_1602_03728

end
