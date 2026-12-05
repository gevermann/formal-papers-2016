module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "Matrices about the lattice
   paths", arXiv:1609.06976v1, https://arxiv.org/abs/1609.06976v1. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Schroder
public import PaperLib.Combinatorics.LatticePath.Subdiagonal

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Rectangular Lattice Paths and Pascal Matrix Factorizations

Formalization of Sections 1 and 2 of Jishe Feng, "Matrices about the lattice paths"
(`arXiv:1609.06976v1`), proved under standard Lean axioms on canonical lattice-path and matrix
carriers:

1. **Rectangular lattice paths and last-step recurrence**: boundary counts at axes, path symmetry,
   and the last-step decomposition `b(k, r) = b(k, r - 1) + b(k - 1, r)`.
2. **Step-sequence bijection**: explicit bijection between `Combinatorics.rectPaths k r` and
   `r`-element subsets of `Fin (k + r)` (choosing horizontal step positions), yielding
   `(Combinatorics.rectPaths k r).card = (k + r).choose r`.
3. **Symmetric path matrix `Q_n`, Pascal factorization, and Vandermonde identities**: construction
   of `rectPathMatrix R n` from rectangular path counts, row-sum and recurrence relations, the
   factorization `rectPathMatrix R n = Matrix.pascal R n * (Matrix.pascal R n)ᵀ`, and the two
   binomial sum identities deduced by reading off entries of `P_n * P_nᵀ`.

## Main declarations

- `Papers.arxiv_1609_06976.rectPathMatrix`
- `Papers.arxiv_1609_06976.card_rectPaths_last_step_recurrence`
- `Papers.arxiv_1609_06976.rectPathsEquivPowersetCard`
- `Papers.arxiv_1609_06976.rectPath_count_eq_choose`
- `Papers.arxiv_1609_06976.rectPathMatrix_recurrence`
- `Papers.arxiv_1609_06976.rectPathMatrix_row_sum`
- `Papers.arxiv_1609_06976.rectPathMatrix_eq_pascal_mul_transpose`
- `Papers.arxiv_1609_06976.sum_choose_mul_choose_eq_choose`
- `Papers.arxiv_1609_06976.sum_choose_sq_eq_centralBinom`

## Source correspondence

- `main.tex` (`arXiv:1609.06976v1`, Sections 1–2):
  - Sec. 1 (Pascal minor $P_n$): `Matrix.pascal`.
  - Sec. 2 boundary & Eq. (1): `rectPath_count_zero_left`,
    `rectPath_count_zero_right`, `card_rectPaths_last_step_recurrence`.
  - Sec. 2 Table 1 & matrix $Q$: `rectPathMatrix`, `table1_rectPath_witnesses`.
  - Sec. 2 Theorem 1: `rectPathsEquivPowersetCard`, `rectPath_count_eq_choose`,
    `rectPath_count_eq_choose_left`.
  - Sec. 2 Proposition 2 (Eqs. (2)–(3)): `rectPathMatrix_axis_one`, `rectPathMatrix_symm`,
    `rectPathMatrix_recurrence`, `rectPathMatrix_row_sum`.
  - Sec. 2 Proposition 3 (Eq. (4)): `rectPathMatrix_eq_pascal_mul_transpose`.
  - Sec. 2 Proposition 4 (Eqs. (5)–(6)): `sum_choose_mul_choose_eq_choose`,
    `sum_choose_sq_eq_centralBinom`.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_1609_06976

/-! ### Last-step recurrence and symmetry for rectangular lattice paths -/

private lemma length_eq_count_sum (w : List Combinatorics.DelannoyStep) :
    w.length = w.count .north + w.count .east + w.count .northEast := by
  induction w with
  | nil => simp
  | cons s t ih =>
    cases s <;>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, ih] <;>
      omega

private lemma length_eq_of_mem_rectPaths {k r : ℕ} {w : List Combinatorics.DelannoyStep}
    (hw : w ∈ Combinatorics.rectPaths k r) : w.length = k + r := by
  rcases Combinatorics.mem_rectPaths.mp hw with ⟨hk, hr, hne⟩
  have h0 : w.count .northEast = 0 := List.count_eq_zero.mpr hne
  have hsum := length_eq_count_sum w
  omega

private lemma append_singleton_inj {a : Combinatorics.DelannoyStep} :
    Function.Injective (fun t : List Combinatorics.DelannoyStep ↦ t ++ [a]) := by
  intro t₁ t₂ h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, true_and] at hr
  exact List.reverse_inj.mp hr

private lemma append_east_ne_append_north (t₁ t₂ : List Combinatorics.DelannoyStep) :
    t₁ ++ [.east] ≠ t₂ ++ [.north] := by
  intro h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
  cases hr

/-- Boundary value for rectangular lattice paths along the vertical axis (`r = 0`). -/
theorem rectPath_count_zero_right (k : ℕ) : (Combinatorics.rectPaths k 0).card = 1 :=
  Combinatorics.card_rectPaths_zero_right k

/-- Boundary value for rectangular lattice paths along the horizontal axis (`k = 0`). -/
theorem rectPath_count_zero_left (r : ℕ) : (Combinatorics.rectPaths 0 r).card = 1 :=
  Combinatorics.card_rectPaths_zero_left r

/-- Last-step recurrence for rectangular lattice paths when `1 ≤ k` and `1 ≤ r`: every path
to `(k, r)` finishes with either a horizontal step from `(k, r - 1)` or a vertical step from
`(k - 1, r)`. -/
theorem card_rectPaths_last_step_recurrence {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (Combinatorics.rectPaths k r).card =
      (Combinatorics.rectPaths k (r - 1)).card + (Combinatorics.rectPaths (k - 1) r).card := by
  let sE : Finset (List Combinatorics.DelannoyStep) :=
    (Combinatorics.rectPaths k (r - 1)).image (· ++ [.east])
  let sN : Finset (List Combinatorics.DelannoyStep) :=
    (Combinatorics.rectPaths (k - 1) r).image (· ++ [.north])
  have hunion : Combinatorics.rectPaths k r = sE ∪ sN := by
    ext w
    simp only [sE, sN, Finset.mem_union, Finset.mem_image, Combinatorics.mem_rectPaths]
    cases w using List.reverseRecOn with
    | nil =>
      simp only [List.count_nil, List.append_eq_nil_iff, List.cons_ne_nil,
        and_false, exists_false, or_self, iff_false, not_and]
      intro h _ _
      omega
    | append_singleton t s =>
      cases s with
      | east =>
        constructor
        · rintro ⟨hN, hE, hne⟩
          left
          refine ⟨t, ⟨?_, ?_, ?_⟩, rfl⟩
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hN
            exact hN
          · simp only [List.count_append, List.count_singleton, beq_iff_eq, ↓reduceIte] at hE
            omega
          · intro hmem
            exact hne (List.mem_append_left _ hmem)
        · rintro (⟨t', ⟨htN, htE, htNE⟩, ht⟩ | ⟨t', _, ht⟩)
          · have hteq : t' = t := append_singleton_inj ht
            subst hteq
            refine ⟨?_, ?_, ?_⟩
            · simp [htN]
            · simp only [List.count_append, List.count_singleton, beq_iff_eq, ↓reduceIte, htE]
              omega
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h)
              · exact htNE h
              · cases h
          · exact (append_east_ne_append_north t t' ht.symm).elim
      | north =>
        constructor
        · rintro ⟨hN, hE, hne⟩
          right
          refine ⟨t, ⟨?_, ?_, ?_⟩, rfl⟩
          · simp only [List.count_append, List.count_singleton, beq_iff_eq, ↓reduceIte] at hN
            omega
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hE
            exact hE
          · intro hmem
            exact hne (List.mem_append_left _ hmem)
        · rintro (⟨t', _, ht⟩ | ⟨t', ⟨htN, htE, htNE⟩, ht⟩)
          · exact (append_east_ne_append_north t' t ht).elim
          · have hteq : t' = t := append_singleton_inj ht
            subst hteq
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.count_append, List.count_singleton, beq_iff_eq, ↓reduceIte, htN]
              omega
            · simp [htE]
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h)
              · exact htNE h
              · cases h
      | northEast =>
        constructor
        · rintro ⟨_, _, hne⟩
          exfalso
          exact hne (List.mem_append_right _ (by simp))
        · rintro (⟨t', _, ht⟩ | ⟨t', _, ht⟩) <;>
            · have hr := congrArg List.reverse ht
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
              cases hr
  have hdisj : Disjoint sE sN := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, h⟩
    exact append_east_ne_append_north t₁ t₂ h.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (append_singleton_inj (a := .east)),
    Finset.card_image_of_injective _ (append_singleton_inj (a := .north))]

/-! ### Explicit step-sequence bijection and binomial count -/

private lemma count_eq_card_filter_range (w : List Combinatorics.DelannoyStep)
    (a : Combinatorics.DelannoyStep) :
    w.count a = ((Finset.range w.length).filter fun i ↦ w[i]? = some a).card := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton t s ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
    have hlast : (t ++ [s])[t.length]? = some s := by simp
    have hcong : (Finset.range t.length).filter (fun i ↦ (t ++ [s])[i]? = some a) =
        (Finset.range t.length).filter (fun i ↦ t[i]? = some a) := by
      refine Finset.filter_congr fun i hi ↦ ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    have hnot : t.length ∉ (Finset.range t.length).filter fun i ↦ t[i]? = some a := by
      simp
    rw [List.count_append, List.count_singleton]
    by_cases hsa : s = a
    · subst hsa
      rw [hlast]
      simp only [beq_self_eq_true, ↓reduceIte, hcong, Finset.card_insert_of_notMem hnot, ih]
    · rw [hlast]
      have hb : (s == a) = false := beq_false_of_ne hsa
      have hsne : some s ≠ some a := fun h ↦ hsa (Option.some.inj h)
      simp only [hb, hsne, ↓reduceIte, Bool.false_eq_true, add_zero, hcong, ih]

private lemma count_eq_card_filter_fin {n : ℕ} {w : List Combinatorics.DelannoyStep}
    (hw : w.length = n) (a : Combinatorics.DelannoyStep) :
    w.count a = ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ w[i.1]? = some a).card := by
  rw [count_eq_card_filter_range, hw]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun j hj ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj⟩, Fin.eta j j.2⟩

/-- The finite set of step indices in `Fin (k + r)` where a rectangular path takes a horizontal
`.east` step. -/
def pathToEastFinset (k r : ℕ) (w : List Combinatorics.DelannoyStep) : Finset (Fin (k + r)) :=
  Finset.univ.filter fun i : Fin (k + r) ↦ w[i.1]? = some .east

/-- The rectangular lattice path of length `k + r` placing `.east` at indices in `s` and `.north`
elsewhere. -/
def eastFinsetToPath (k r : ℕ) (s : Finset (Fin (k + r))) : List Combinatorics.DelannoyStep :=
  List.ofFn fun i : Fin (k + r) ↦ if i ∈ s then .east else .north

/-- Mapping a rectangular lattice path to its `.east` indices yields an `r`-element subset. -/
theorem pathToEastFinset_mem {k r : ℕ} {w : List Combinatorics.DelannoyStep}
    (hw : w ∈ Combinatorics.rectPaths k r) :
    pathToEastFinset k r w ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard r := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  have hlen : w.length = k + r := length_eq_of_mem_rectPaths hw
  have hcnt : w.count .east = r := (Combinatorics.mem_rectPaths.mp hw).2.1
  rw [pathToEastFinset, ← count_eq_card_filter_fin hlen .east, hcnt]

/-- Building a path from an `r`-element subset of `Fin (k + r)` yields a rectangular path from
`(0, 0)` to `(k, r)`. -/
theorem eastFinsetToPath_mem {k r : ℕ} {s : Finset (Fin (k + r))}
    (hs : s ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard r) :
    eastFinsetToPath k r s ∈ Combinatorics.rectPaths k r := by
  classical
  have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
  have hlen : (eastFinsetToPath k r s).length = k + r := List.length_ofFn
  have hnot : Combinatorics.DelannoyStep.northEast ∉ eastFinsetToPath k r s := by
    simp only [eastFinsetToPath, List.mem_ofFn, not_exists]
    intro i h
    split_ifs at h
  have hE : (eastFinsetToPath k r s).count .east = r := by
    rw [count_eq_card_filter_fin hlen .east]
    have hfilt : (Finset.univ : Finset (Fin (k + r))).filter
        (fun i : Fin (k + r) ↦ (eastFinsetToPath k r s)[i.1]? = some .east) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eastFinsetToPath,
        List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
      split_ifs with his
      · simp [his]
      · simp [his]
    rw [hfilt, hcard]
  have hN : (eastFinsetToPath k r s).count .north = k := by
    rw [count_eq_card_filter_fin hlen .north]
    have hfilt : (Finset.univ : Finset (Fin (k + r))).filter
        (fun i : Fin (k + r) ↦ (eastFinsetToPath k r s)[i.1]? = some .north) =
        (Finset.univ : Finset (Fin (k + r))) \ s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, eastFinsetToPath,
        List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
      split_ifs with his
      · simp [his]
      · simp [his]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    omega
  exact Combinatorics.mem_rectPaths.mpr ⟨hN, hE, hnot⟩

/-- Recovering a rectangular path from its `.east` step-position set. -/
theorem eastFinsetToPath_pathToEastFinset {k r : ℕ} {w : List Combinatorics.DelannoyStep}
    (hw : w ∈ Combinatorics.rectPaths k r) :
    eastFinsetToPath k r (pathToEastFinset k r w) = w := by
  have hlen : w.length = k + r := length_eq_of_mem_rectPaths hw
  have hnot : Combinatorics.DelannoyStep.northEast ∉ w := (Combinatorics.mem_rectPaths.mp hw).2.2
  refine List.ext_getElem (by simp [eastFinsetToPath, hlen]) fun i hi1 hi2 ↦ ?_
  simp only [eastFinsetToPath, List.getElem_ofFn, pathToEastFinset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hmem : w[i] ∈ w := List.getElem_mem hi2
  rw [List.getElem?_eq_getElem hi2]
  cases hwi : w[i] with
  | east => simp
  | north => simp
  | northEast => exact (hnot (hwi ▸ hmem)).elim

/-- Recovering the `.east` step-position subset from its reconstructed rectangular path. -/
theorem pathToEastFinset_eastFinsetToPath {k r : ℕ} (s : Finset (Fin (k + r))) :
    pathToEastFinset k r (eastFinsetToPath k r s) = s := by
  ext i
  simp only [pathToEastFinset, Finset.mem_filter, Finset.mem_univ, true_and, eastFinsetToPath,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
  split_ifs with his
  · simp [his]
  · simp [his]

/-- Explicit bijection between rectangular lattice paths from `(0, 0)` to `(k, r)` and
`r`-element subsets of step positions `Fin (k + r)`. -/
def rectPathsEquivPowersetCard (k r : ℕ) :
    { w : List Combinatorics.DelannoyStep // w ∈ Combinatorics.rectPaths k r } ≃
      { s : Finset (Fin (k + r)) //
        s ∈ (Finset.univ : Finset (Fin (k + r))).powersetCard r } where
  toFun w := ⟨pathToEastFinset k r w.1, pathToEastFinset_mem w.2⟩
  invFun s := ⟨eastFinsetToPath k r s.1, eastFinsetToPath_mem s.2⟩
  left_inv w := Subtype.ext (eastFinsetToPath_pathToEastFinset w.2)
  right_inv s := Subtype.ext (pathToEastFinset_eastFinsetToPath s.1)

/-- The number of rectangular lattice paths from `(0, 0)` to `(k, r)` equals `(k + r).choose r`,
proved directly from the step-position bijection. -/
theorem rectPath_count_eq_choose (k r : ℕ) :
    (Combinatorics.rectPaths k r).card = (k + r).choose r := by
  have hcard :
      (Combinatorics.rectPaths k r).card =
        ((Finset.univ : Finset (Fin (k + r))).powersetCard r).card := by
    refine Finset.card_bij' (fun w _ ↦ pathToEastFinset k r w)
      (fun s _ ↦ eastFinsetToPath k r s)
      (fun _ hw ↦ pathToEastFinset_mem hw)
      (fun _ hs ↦ eastFinsetToPath_mem hs)
      (fun _ hw ↦ eastFinsetToPath_pathToEastFinset hw)
      (fun _ _ ↦ pathToEastFinset_eastFinsetToPath _)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Symmetry form of the rectangular lattice path count: `(k + r).choose k`. -/
theorem rectPath_count_eq_choose_left (k r : ℕ) :
    (Combinatorics.rectPaths k r).card = (k + r).choose k := by
  rw [rectPath_count_eq_choose, Nat.choose_symm_add]

/-- Symmetry of rectangular lattice path counts: `b(k, r) = b(r, k)`. -/
theorem rectPath_count_comm (k r : ℕ) :
    (Combinatorics.rectPaths k r).card = (Combinatorics.rectPaths r k).card := by
  rw [rectPath_count_eq_choose, rectPath_count_eq_choose_left, add_comm]

/-! ### Symmetric matrix `Q_n`, Pascal factorization, and Vandermonde identities -/

/-- The `n × n` symmetric rectangular lattice-path matrix `Q_n` over a semiring `R`, whose
`(i, j)` entry is the number of rectangular lattice paths from `(0, 0)` to `(i, j)`. -/
def rectPathMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((Combinatorics.rectPaths i j).card : R)

/-- Definitional unfolding lemma for `rectPathMatrix`. -/
theorem rectPathMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    rectPathMatrix R n = Matrix.of fun (i j : Fin n) ↦ ((Combinatorics.rectPaths i j).card : R) :=
  rfl

/-- Entrywise evaluation of `rectPathMatrix`. -/
@[simp, grind =]
theorem rectPathMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (i j : Fin n) :
    rectPathMatrix R n i j = ((Combinatorics.rectPaths i j).card : R) :=
  rfl

/-- Entries of `rectPathMatrix` in the first row (`i = 0`) and first column (`j = 0`) equal `1`.
-/
theorem rectPathMatrix_axis_one (R : Type*) [Semiring R] {n : ℕ} (i j : Fin n) :
    ((i : ℕ) = 0 ∨ (j : ℕ) = 0) → rectPathMatrix R n i j = 1 := by
  rintro (hi | hj)
  · simp [hi]
  · simp [hj]

/-- Symmetry of the matrix `Q_n`: `(rectPathMatrix R n)ᵀ = rectPathMatrix R n`. -/
theorem rectPathMatrix_symm (R : Type*) [Semiring R] (n : ℕ) :
    (rectPathMatrix R n)ᵀ = rectPathMatrix R n := by
  ext i j
  simp [rectPath_count_comm]

/-- Representative Table 1 entries for rectangular lattice-path counts. -/
theorem table1_rectPath_witnesses :
    (Combinatorics.rectPaths 3 2).card = 10 ∧
      (Combinatorics.rectPaths 3 3).card = 20 ∧
      (Combinatorics.rectPaths 6 6).card = 924 := by
  simp only [rectPath_count_eq_choose]
  decide

/-- Interior entries of `Q` equal the sum of their left and upper neighbors when `1 ≤ p` and
`1 ≤ q`. -/
theorem rectPathMatrix_recurrence {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (Combinatorics.rectPaths p q).card =
      (Combinatorics.rectPaths p (q - 1)).card + (Combinatorics.rectPaths (p - 1) q).card :=
  card_rectPaths_last_step_recurrence hp hq

/-- Row-sum expansion for `Q(p, q)` when `1 ≤ p`:
`Q(p, q) = ∑ i ≤ q, Q(p - 1, i)`. -/
theorem rectPathMatrix_row_sum {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (Combinatorics.rectPaths p q).card =
      ∑ i ∈ Finset.range (q + 1), (Combinatorics.rectPaths (p - 1) i).card := by
  induction q with
  | zero => simp
  | succ q' ih =>
    rw [Finset.sum_range_succ, ← ih,
      rectPathMatrix_recurrence hp (Nat.succ_pos q'), Nat.succ_eq_add_one, Nat.add_sub_cancel,
      add_comm]

/-- Decomposition of the rectangular lattice-path matrix `Q_n` over any commutative semiring `R`:
`rectPathMatrix R n = Matrix.pascal R n * (Matrix.pascal R n)ᵀ`. -/
theorem rectPathMatrix_eq_pascal_mul_transpose (R : Type*) [CommSemiring R] (n : ℕ) :
    rectPathMatrix R n = Matrix.pascal R n * (Matrix.pascal R n)ᵀ := by
  rw [Matrix.pascal_mul_transpose]
  ext i j
  simp [rectPath_count_eq_choose]

/-- General binomial product sum identity for `1 ≤ i` and `1 ≤ j`, obtained by extracting entry
`(i - 1, j - 1)` from `Q_n = P_n * P_nᵀ`:
`∑ k < min i j, (i - 1).choose k * (j - 1).choose k = (i + j - 2).choose (i - 1)`. -/
theorem sum_choose_mul_choose_eq_choose {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range (min i j), (i - 1).choose k * (j - 1).choose k =
      (i + j - 2).choose (i - 1) := by
  let n : ℕ := max i j
  have hi_lt : i - 1 < n := by omega
  have hj_lt : j - 1 < n := by omega
  have hmat := congrArg (fun M : Matrix (Fin n) (Fin n) ℕ ↦ M ⟨i - 1, hi_lt⟩ ⟨j - 1, hj_lt⟩)
    (rectPathMatrix_eq_pascal_mul_transpose ℕ n)
  simp only [rectPathMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.pascal_apply, rectPath_count_eq_choose_left, Nat.cast_id] at hmat
  have hfull :
      (∑ k : Fin n, (i - 1).choose (k : ℕ) * (j - 1).choose (k : ℕ)) =
        ∑ k ∈ Finset.range (min i j), (i - 1).choose k * (j - 1).choose k := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (i - 1).choose k * (j - 1).choose k) n]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : min i j ≤ n)) fun k hk hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hnot
    by_cases hki : i - 1 < k
    · rw [Nat.choose_eq_zero_of_lt hki, zero_mul]
    · have hkj : j - 1 < k := by omega
      rw [Nat.choose_eq_zero_of_lt hkj, mul_zero]
  rw [← hfull, ← hmat, show i - 1 + (j - 1) = i + j - 2 by omega]

/-- Diagonal specialization (`j = i`, `1 ≤ i`) of the binomial product sum identity:
`∑ k < i, ((i - 1).choose k) ^ 2 = (2 * i - 2).choose (i - 1)`. -/
theorem sum_choose_sq_eq_centralBinom {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range i, ((i - 1).choose k) ^ 2 = (2 * i - 2).choose (i - 1) := by
  have h := sum_choose_mul_choose_eq_choose hi hi
  rw [min_self, show i + i - 2 = 2 * i - 2 by omega] at h
  simpa [sq] using h

end Papers.arxiv_1609_06976

end
