module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin

/-!
# Combinatorics of `n`-Potent Maps, Trees, and In-Arborescences

Formalizes the definitions, small-index examples, finite-iterate characterizations, permutation
separation lemma, and tree / in-arborescence bijections for `n`-potent maps on `Fin n` (modeling
`{1, ..., n}` with root `n` represented by `lastIdx hn : Fin n`) from Darij Grinberg, Karthik
Karnik, and Anya Zhang, *From Chio Pivotal Condensation to the Matrix-Tree theorem*
(`arXiv:1606.08193v2`, `kazh-gen.tex`, revised 2026-05-07).

## Main declarations

All declarations live in `namespace Papers.arxiv_1606_08193`:

- **Boundary-index API on `Fin n`**:
  - `lastIdx`, `lastIdx_def`, `val_lastIdx`, `lastIdx_succ`, `lastIdx_ne_zero`
  - `castPredIdx`, `castPredIdx_def`, `val_castPredIdx`, `castPredIdx_ne_lastIdx`,
    `castPredIdx_injective`, `eq_castPredIdx_or_eq_lastIdx`,
    `prod_univ_castPredIdx`, `sum_univ_castPredIdx`
  - `finSuccEquiv`, `finSuccEquiv_def`, `finSuccEquiv_castSucc`, `finSuccEquiv_last`,
    `finSuccEquiv_symm_castPredIdx`, `finSuccEquiv_symm_lastIdx`
- **`n`-Potent maps on `Fin n`**:
  - `IsNPotent`, `isNPotent_def`, `isNPotent_iff`, `IsNPotent.map_last`,
    `IsNPotent.exists_iterate_eq_last`, `IsNPotent.ne_self_of_ne_last`
  - `iterate_mem_image_range_lt`, `exists_lt_iterate_eq`, `iterate_sub_one_eq_lastIdx_iff`,
    `isNPotent_iff_forall_iterate_sub_one`, `isNPotent_iff_image_iterate_sub_one`
  - `nPotentFinset`, `nPotentFinset_def`, `mem_nPotentFinset`
  - `IsNPotent.exists_perm_ne_and_ne`, `IsNPotent.exists_castPredIdx_eq_lastIdx`,
    `IsNPotent.two_le_card_filter_eq_lastIdx`
  - `example_not_isNPotent_fin3_swap`, `example_not_isNPotent_fin3_nonfixed`,
    `example_isNPotent_fin3`
- **Tree and in-arborescence correspondences**:
  - `nPotentEquivTree`, `nPotentEquivTree_apply_adj`, `nPotentEquivTree_apply_coe`,
    `nPotentEquivTree_symm_apply`, `nPotentEquivTree_apply_edgeFinset`
  - `completeDigraph`, `completeDigraph_src`, `completeDigraph_tgt`,
    `nPotentEquivInArborescence`, `nPotentEquivInArborescence_apply_val`,
    `nPotentEquivInArborescence_symm_apply_lastIdx`,
    `nPotentEquivInArborescence_symm_apply_eq_iff`

## Source correspondence

Anchored to `kazh-gen.tex` (`arXiv:1606.08193v2`, revised 2026-05-07):

- Section 2.2, Definition 2.3 (`n`-potent maps):
  `IsNPotent`, `isNPotent_def`, `isNPotent_iff`, `IsNPotent.map_last`,
  `IsNPotent.exists_iterate_eq_last`, `IsNPotent.ne_self_of_ne_last`.
- Section 2.2, Example 2.4 (`n = 3` examples):
  `example_not_isNPotent_fin3_swap`, `example_not_isNPotent_fin3_nonfixed`,
  `example_isNPotent_fin3`.
- Section 2.2, Remark 2.5 (1-to-1 correspondence with trees and rooted in-arborescences):
  `nPotentEquivTree`, `nPotentEquivTree_apply_adj`, `nPotentEquivTree_apply_edgeFinset`,
  `completeDigraph`, `nPotentEquivInArborescence`, `nPotentEquivInArborescence_apply_val`.
- Section 2.2, Remark 2.6 (and Appendix Section 4 proof):
  `IsNPotent.exists_castPredIdx_eq_lastIdx`, `IsNPotent.two_le_card_filter_eq_lastIdx`.
- Section 3.3, Proposition 3.3 (and Appendix Section 4 proof):
  `iterate_mem_image_range_lt`, `exists_lt_iterate_eq`.
- Section 3.3, Proposition 3.4 (and Appendix Section 4 proof):
  `iterate_sub_one_eq_lastIdx_iff`.
- Section 3.3, Proposition 3.5 (and Appendix Section 4 proof and finite-time enumeration remark):
  `isNPotent_iff_image_iterate_sub_one`, `isNPotent_iff_forall_iterate_sub_one`,
  `nPotentFinset`, `nPotentFinset_def`, `mem_nPotentFinset`.
- Section 3.3, Lemma 3.7:
  `IsNPotent.exists_perm_ne_and_ne`.
-/

@[expose] public section

namespace Papers.arxiv_1606_08193

/-! ### 1. Last-Index and Predecessor-Embedding API on `Fin n` -/

/-- The largest index `n - 1` in `Fin n` when `1 ≤ n`, representing `n` in `{1, ..., n}`. -/
def lastIdx {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

/-- Definitional expansion of `lastIdx`. -/
theorem lastIdx_def {n : ℕ} (hn : 1 ≤ n) :
    lastIdx hn = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := rfl

/-- The natural-number value of `lastIdx hn` is `n - 1`. -/
@[simp, grind =]
theorem val_lastIdx {n : ℕ} (hn : 1 ≤ n) : (lastIdx hn : ℕ) = n - 1 := rfl

/-- On successor types `Fin (m + 1)`, `lastIdx` coincides with `Fin.last m`. -/
theorem lastIdx_succ (m : ℕ) : lastIdx (Nat.succ_pos m) = Fin.last m :=
  Fin.ext rfl

/-- When `2 ≤ n` (with `[NeZero n]`), `lastIdx` is distinct from `0 : Fin n`. -/
theorem lastIdx_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    lastIdx (Nat.le_trans (by decide) hn) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_lastIdx, Fin.val_zero] at hv
  omega

/-- Embed `Fin (n - 1)` into the first `n - 1` elements of `Fin n`. -/
def castPredIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  Fin.castLE (Nat.sub_le n 1) i

/-- Definitional expansion of `castPredIdx`. -/
theorem castPredIdx_def {n : ℕ} (i : Fin (n - 1)) :
    castPredIdx i = Fin.castLE (Nat.sub_le n 1) i := rfl

/-- The natural-number value of `castPredIdx i` equals `(i : ℕ)`. -/
@[simp, grind =]
theorem val_castPredIdx {n : ℕ} (i : Fin (n - 1)) : (castPredIdx i : ℕ) = i := rfl

/-- No element of `Fin (n - 1)` maps to `lastIdx hn` under `castPredIdx`. -/
@[simp]
theorem castPredIdx_ne_lastIdx {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    castPredIdx i ≠ lastIdx hn := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_castPredIdx, val_lastIdx] at hv
  omega

/-- `castPredIdx` is injective. -/
theorem castPredIdx_injective {n : ℕ} : Function.Injective (castPredIdx (n := n)) :=
  Fin.castLE_injective (Nat.sub_le n 1)

/-- Every index `i : Fin n` (with `1 ≤ n`) is either `castPredIdx j` or `lastIdx hn`. -/
theorem eq_castPredIdx_or_eq_lastIdx {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (∃ j : Fin (n - 1), i = castPredIdx j) ∨ i = lastIdx hn := by
  by_cases hi : (i : ℕ) < n - 1
  · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp only [val_lastIdx]; omega))

/-- Canonical equivalence `Fin ((n - 1) + 1) ≃ Fin n` for `1 ≤ n`. -/
def finSuccEquiv {n : ℕ} (hn : 1 ≤ n) : Fin ((n - 1) + 1) ≃ Fin n :=
  finCongr (Nat.sub_add_cancel hn)

/-- Definitional expansion of `finSuccEquiv`. -/
theorem finSuccEquiv_def {n : ℕ} (hn : 1 ≤ n) :
    finSuccEquiv hn = finCongr (Nat.sub_add_cancel hn) := rfl

/-- Under `finSuccEquiv hn`, `i.castSucc` maps to `castPredIdx i`. -/
@[simp, grind =]
theorem finSuccEquiv_castSucc {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    finSuccEquiv hn i.castSucc = castPredIdx i :=
  Fin.ext rfl

/-- Under `finSuccEquiv hn`, `Fin.last (n - 1)` maps to `lastIdx hn`. -/
@[simp, grind =]
theorem finSuccEquiv_last {n : ℕ} (hn : 1 ≤ n) :
    finSuccEquiv hn (Fin.last (n - 1)) = lastIdx hn :=
  Fin.ext rfl

/-- The inverse of `finSuccEquiv hn` sends `castPredIdx i` back to `i.castSucc`. -/
@[simp, grind =]
theorem finSuccEquiv_symm_castPredIdx {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (finSuccEquiv hn).symm (castPredIdx i) = i.castSucc :=
  (Equiv.symm_apply_eq (finSuccEquiv hn)).mpr (finSuccEquiv_castSucc hn i).symm

/-- The inverse of `finSuccEquiv hn` sends `lastIdx hn` back to `Fin.last (n - 1)`. -/
@[simp, grind =]
theorem finSuccEquiv_symm_lastIdx {n : ℕ} (hn : 1 ≤ n) :
    (finSuccEquiv hn).symm (lastIdx hn) = Fin.last (n - 1) :=
  (Equiv.symm_apply_eq (finSuccEquiv hn)).mpr (finSuccEquiv_last hn).symm

/-- A product over `Fin n` (with `1 ≤ n`) splits into the product over `castPredIdx` times
the value at `lastIdx hn`. -/
@[to_additive /-- A sum over `Fin n` (with `1 ≤ n`) splits into the sum over `castPredIdx`
plus the value at `lastIdx hn`. -/]
theorem prod_univ_castPredIdx {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n) (f : Fin n → M) :
    (∏ i : Fin n, f i) = (∏ i : Fin (n - 1), f (castPredIdx i)) * f (lastIdx hn) := by
  rw [← Equiv.prod_comp (finSuccEquiv hn), Fin.prod_univ_castSucc]
  simp only [finSuccEquiv_castSucc, finSuccEquiv_last]

/-! ### 2. `n`-Potent Maps, Iterate Bounds, Finite Enumeration, and Examples -/

/-- A map `f : Fin n → Fin n` (with `1 ≤ n`) is `n`-potent (Definition 2.3) if it fixes
`lastIdx hn` and every element of `Fin n` reaches `lastIdx hn` under repeated iteration of `f`. -/
def IsNPotent {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) : Prop :=
  f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, ∃ k : ℕ, f^[k] i = lastIdx hn

/-- Definitional expansion of `IsNPotent`. -/
theorem isNPotent_def {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    IsNPotent hn f ↔
      f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, ∃ k : ℕ, f^[k] i = lastIdx hn :=
  Iff.rfl

/-- Characterization of `IsNPotent`. -/
theorem isNPotent_iff {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    IsNPotent hn f ↔
      f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, ∃ k : ℕ, f^[k] i = lastIdx hn :=
  Iff.rfl

/-- Every `n`-potent map fixes `lastIdx hn`. -/
theorem IsNPotent.map_last {n : ℕ} {hn : 1 ≤ n} {f : Fin n → Fin n} (hf : IsNPotent hn f) :
    f (lastIdx hn) = lastIdx hn :=
  hf.1

/-- Every element of `Fin n` reaches `lastIdx hn` under iteration of an `n`-potent map. -/
theorem IsNPotent.exists_iterate_eq_last {n : ℕ} {hn : 1 ≤ n} {f : Fin n → Fin n}
    (hf : IsNPotent hn f) (i : Fin n) : ∃ k : ℕ, f^[k] i = lastIdx hn :=
  hf.2 i

/-- An `n`-potent map has no fixed points other than `lastIdx hn`. -/
theorem IsNPotent.ne_self_of_ne_last {n : ℕ} {hn : 1 ≤ n} {f : Fin n → Fin n}
    (hf : IsNPotent hn f) {i : Fin n} (hi : i ≠ lastIdx hn) : f i ≠ i := by
  intro hfix
  obtain ⟨k, hk⟩ := hf.exists_iterate_eq_last i
  have hiter : ∀ m : ℕ, f^[m] i = i := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  exact hi ((hiter k).symm.trans hk)

/-- Proposition 3.3: every iterate `f^[k] i` of a self-map `f : Fin n → Fin n` lies in
`{f^[s] i | s < n}`. -/
theorem iterate_mem_image_range_lt {n : ℕ} (f : Fin n → Fin n) (i : Fin n) (k : ℕ) :
    f^[k] i ∈ Finset.univ.image (fun s : Fin n ↦ f^[s.1] i) := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) ↦ f^[t.1] i) hcard
  have hlt_aux : ∀ u v : ℕ, u < v → v ≤ n → f^[u] i = f^[v] i →
      ∀ m : ℕ, ∃ s : ℕ, s < v ∧ f^[s] i = f^[m] i := by
    intro u v huv _ hfeq m
    induction m with
    | zero => exact ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le u) huv, rfl⟩
    | succ m ih =>
      obtain ⟨s, hsv, hsm⟩ := ih
      by_cases hs1 : s + 1 < v
      · refine ⟨s + 1, hs1, ?_⟩
        rw [Function.iterate_succ_apply' f s i, hsm, Function.iterate_succ_apply' f m i]
      · have hseq : s + 1 = v := by omega
        refine ⟨u, huv, ?_⟩
        rw [Function.iterate_succ_apply' f m i, ← hsm,
          ← Function.iterate_succ_apply' f s i, Nat.succ_eq_add_one, hseq, ← hfeq]
  have ⟨s, hsn, hsk⟩ : ∃ s : ℕ, s < n ∧ f^[s] i = f^[k] i := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · obtain ⟨s, hsv, hsk⟩ := hlt_aux a.1 b.1 hlt (Nat.lt_succ_iff.mp b.2) heq k
      exact ⟨s, lt_of_lt_of_le hsv (Nat.lt_succ_iff.mp b.2), hsk⟩
    · obtain ⟨s, hsv, hsk⟩ := hlt_aux b.1 a.1 hlt (Nat.lt_succ_iff.mp a.2) heq.symm k
      exact ⟨s, lt_of_lt_of_le hsv (Nat.lt_succ_iff.mp a.2), hsk⟩
  exact Finset.mem_image.mpr ⟨⟨s, hsn⟩, Finset.mem_univ _, hsk⟩

/-- For any self-map `f : Fin n → Fin n` and `k : ℕ`, there exists `s < n` such that
`f^[s] i = f^[k] i`. -/
theorem exists_lt_iterate_eq {n : ℕ} (f : Fin n → Fin n) (i : Fin n) (k : ℕ) :
    ∃ s : ℕ, s < n ∧ f^[s] i = f^[k] i := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (iterate_mem_image_range_lt f i k)
  exact ⟨s.1, s.2, hs⟩

/-- Proposition 3.4: if `f : Fin n → Fin n` fixes `lastIdx hn` (with `1 ≤ n`), then `i` reaches
`lastIdx hn` under some iterate of `f` if and only if `f^[n - 1] i = lastIdx hn`. -/
theorem iterate_sub_one_eq_lastIdx_iff {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Fin n}
    (hf : f (lastIdx hn) = lastIdx hn) (i : Fin n) :
    f^[n - 1] i = lastIdx hn ↔ ∃ k : ℕ, f^[k] i = lastIdx hn := by
  constructor
  · intro h
    exact ⟨n - 1, h⟩
  · rintro ⟨k, hk⟩
    obtain ⟨s, hsn, hs⟩ := exists_lt_iterate_eq f i k
    have hsle : s ≤ n - 1 := Nat.le_pred_of_lt hsn
    have hfix : f^[s] i = lastIdx hn := hs.trans hk
    rw [← Nat.add_sub_of_le hsle, Nat.add_comm, Function.iterate_add_apply, hfix]
    exact Function.iterate_fixed hf ((n - 1) - s)

/-- Pointwise characterization of `n`-potency (Proposition 3.5): fixing `lastIdx hn` and
collapsing all elements under `f^[n - 1]`. -/
theorem isNPotent_iff_forall_iterate_sub_one {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    IsNPotent hn f ↔
      f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, f^[n - 1] i = lastIdx hn := by
  refine ⟨fun ⟨hfix, hall⟩ ↦ ⟨hfix, fun i ↦ ?_⟩, fun ⟨hfix, hall⟩ ↦ ⟨hfix, fun i ↦ ?_⟩⟩
  · exact (iterate_sub_one_eq_lastIdx_iff hn hfix i).mpr (hall i)
  · exact ⟨n - 1, hall i⟩

/-- Proposition 3.5: a map `f : Fin n → Fin n` fixing `lastIdx hn` (with `1 ≤ n`) is `n`-potent
if and only if the image of `Finset.univ` under `f^[n - 1]` equals `{lastIdx hn}`. -/
theorem isNPotent_iff_image_iterate_sub_one {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Fin n}
    (hf : f (lastIdx hn) = lastIdx hn) :
    IsNPotent hn f ↔ Finset.univ.image (fun i : Fin n ↦ f^[n - 1] i) = {lastIdx hn} := by
  rw [isNPotent_iff_forall_iterate_sub_one hn f, and_iff_right hf]
  constructor
  · intro h
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨?_, fun hy ↦ ⟨lastIdx hn, hy ▸ h (lastIdx hn)⟩⟩
    rintro ⟨i, rfl⟩
    exact h i
  · intro himg i
    have hmem : f^[n - 1] i ∈ Finset.univ.image (fun j : Fin n ↦ f^[n - 1] j) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [himg, Finset.mem_singleton] at hmem
    exact hmem

/-- Computable finset of all `n`-potent maps `Fin n → Fin n` for `1 ≤ n`. -/
def nPotentFinset {n : ℕ} (hn : 1 ≤ n) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f ↦
    f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, f^[n - 1] i = lastIdx hn

/-- Definitional expansion of `nPotentFinset`. -/
theorem nPotentFinset_def {n : ℕ} (hn : 1 ≤ n) :
    nPotentFinset hn = Finset.univ.filter fun f : Fin n → Fin n ↦
      f (lastIdx hn) = lastIdx hn ∧ ∀ i : Fin n, f^[n - 1] i = lastIdx hn :=
  rfl

/-- Membership in `nPotentFinset hn` coincides with `IsNPotent hn`. -/
@[simp, grind =]
theorem mem_nPotentFinset {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    f ∈ nPotentFinset hn ↔ IsNPotent hn f := by
  rw [nPotentFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ f),
    isNPotent_iff_forall_iterate_sub_one]

/-- Lemma 3.7: every nontrivial permutation `σ : Equiv.Perm (Fin n)` sends some `i : Fin n`
outside `{i, f i}` when `f` is `n`-potent. -/
theorem IsNPotent.exists_perm_ne_and_ne {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Fin n}
    (hf : IsNPotent hn f) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i : Fin n, σ i ≠ i ∧ σ i ≠ f i := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ : ∃ a : Fin n, σ a ≠ a := DFunLike.ne_iff.mp hσ
  have hiter : ∀ j : ℕ, σ^[j] a = f^[j] a := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply' σ j a, Function.iterate_succ_apply' f j a, ← ih]
      by_cases hfix : σ (σ^[j] a) = σ^[j] a
      · exfalso
        rw [← Function.iterate_succ_apply' σ j a, Function.iterate_succ_apply] at hfix
        exact ha (σ.injective.iterate j hfix)
      · exact h (σ^[j] a) hfix
  obtain ⟨k, hk⟩ := hf.exists_iterate_eq_last a
  have h1 : σ^[k] a = lastIdx hn := (hiter k).trans hk
  have h2 : σ^[k + 1] a = lastIdx hn := by
    rw [hiter (k + 1), Function.iterate_succ_apply' f k a, hk, hf.map_last]
  rw [Function.iterate_succ_apply] at h2
  exact ha (σ.injective.iterate k (h2.trans h1.symm))

/-- Remark 2.6(a): for `2 ≤ n`, every `n`-potent map `f : Fin n → Fin n` sends at least one index
`castPredIdx g` (`g : Fin (n - 1)`) to `lastIdx`. -/
theorem IsNPotent.exists_castPredIdx_eq_lastIdx {n : ℕ} (hn : 2 ≤ n) {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) :
    ∃ g : Fin (n - 1), f (castPredIdx g) = lastIdx (Nat.le_trans (by decide) hn) := by
  classical
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have : NeZero n := ⟨by omega⟩
  have hz_ne : (0 : Fin n) ≠ lastIdx hn1 := (lastIdx_ne_zero hn).symm
  have hex : ∃ k : ℕ, f^[k] 0 = lastIdx hn1 := hf.exists_iterate_eq_last 0
  let h : ℕ := Nat.find hex
  have hh_spec : f^[h] 0 = lastIdx hn1 := Nat.find_spec hex
  have hh_pos : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by
    have hz_eq := hh_spec
    rw [h0, Function.iterate_zero_apply] at hz_eq
    exact hz_ne hz_eq
  have hh_pred_lt : h - 1 < h := Nat.sub_lt hh_pos Nat.zero_lt_one
  have hh_pred_ne : f^[h - 1] 0 ≠ lastIdx hn1 := Nat.find_min hex hh_pred_lt
  rcases eq_castPredIdx_or_eq_lastIdx hn1 (f^[h - 1] 0) with ⟨g, hg⟩ | hlast
  · refine ⟨g, ?_⟩
    rw [← hg, ← Function.iterate_succ_apply' f (h - 1) 0, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hh_pos]
    exact hh_spec
  · exact absurd hlast hh_pred_ne

/-- Remark 2.6(b): for `2 ≤ n`, the preimage of `lastIdx` under an `n`-potent map
`f : Fin n → Fin n` has cardinality at least `2`. -/
theorem IsNPotent.two_le_card_filter_eq_lastIdx {n : ℕ} (hn : 2 ≤ n) {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) :
    2 ≤ (Finset.univ.filter fun i : Fin n ↦
      f i = lastIdx (Nat.le_trans (by decide) hn)).card := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  obtain ⟨g, hg⟩ := hf.exists_castPredIdx_eq_lastIdx hn
  have hsub : {castPredIdx g, lastIdx hn1} ⊆
      Finset.univ.filter fun i : Fin n ↦ f i = lastIdx hn1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · exact hg
    · exact hf.map_last
  calc
    2 = ({castPredIdx g, lastIdx hn1} : Finset (Fin n)).card :=
      (Finset.card_pair (castPredIdx_ne_lastIdx hn1 g)).symm
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ f i = lastIdx hn1).card :=
      Finset.card_le_card hsub

/-- Example 2.4(1): on `Fin 3`, `![1, 0, 2]` (swapping `0` and `1`, fixing `2`) is not
`3`-potent. -/
theorem example_not_isNPotent_fin3_swap :
    ¬ IsNPotent (by decide : 1 ≤ 3) (![1, 0, 2] : Fin 3 → Fin 3) := by
  rw [isNPotent_iff_forall_iterate_sub_one]
  decide

/-- Example 2.4(2): on `Fin 3`, `![2, 2, 1]` (not fixing `2`) is not `3`-potent. -/
theorem example_not_isNPotent_fin3_nonfixed :
    ¬ IsNPotent (by decide : 1 ≤ 3) (![2, 2, 1] : Fin 3 → Fin 3) := by
  rw [isNPotent_iff_forall_iterate_sub_one]
  decide

/-- Example 2.4(3): on `Fin 3`, `![2, 0, 2]` (`0 ↦ 2`, `1 ↦ 0`, `2 ↦ 2`) is `3`-potent. -/
theorem example_isNPotent_fin3 :
    IsNPotent (by decide : 1 ≤ 3) (![2, 0, 2] : Fin 3 → Fin 3) := by
  rw [isNPotent_iff_forall_iterate_sub_one]
  decide

/-! ### 3. Bijection Between `n`-Potent Maps and Trees on `Fin n` -/

/-- Remark 2.5: explicit bijection between `n`-potent maps `Fin n → Fin n` (`1 ≤ n`) and labeled
trees on `Fin n`, obtained from `SimpleGraph.rootedTreeEquivParentMap` rooted at `lastIdx hn`. -/
noncomputable def nPotentEquivTree {n : ℕ} (hn : 1 ≤ n) :
    {f : Fin n → Fin n // IsNPotent hn f} ≃ {T : SimpleGraph (Fin n) // T.IsTree} :=
  (Equiv.subtypeEquivRight (fun f ↦ isNPotent_iff hn f)).trans
    (SimpleGraph.rootedTreeEquivParentMap (lastIdx hn)).symm

/-- The tree underlying `nPotentEquivTree hn f` is `SimpleGraph.graphOfParentMap f.1`. -/
theorem nPotentEquivTree_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (f : {f : Fin n → Fin n // IsNPotent hn f}) :
    (nPotentEquivTree hn f).1 = SimpleGraph.graphOfParentMap f.1 :=
  rfl

/-- Adjacency in the tree `nPotentEquivTree hn f`. -/
@[simp, grind =]
theorem nPotentEquivTree_apply_adj {n : ℕ} (hn : 1 ≤ n)
    (f : {f : Fin n → Fin n // IsNPotent hn f}) (u v : Fin n) :
    (nPotentEquivTree hn f).1.Adj u v ↔ u ≠ v ∧ (f.1 u = v ∨ f.1 v = u) := by
  rw [nPotentEquivTree_apply_coe, SimpleGraph.graphOfParentMap_adj]

/-- The inverse of `nPotentEquivTree hn` sends a tree `T` to its root-parent map at
`lastIdx hn`. -/
@[simp, grind =]
theorem nPotentEquivTree_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (T : {T : SimpleGraph (Fin n) // T.IsTree}) :
    ((nPotentEquivTree hn).symm T).1 = T.2.rootParent (lastIdx hn) :=
  rfl

/-- The edge finset of the tree `nPotentEquivTree hn f` consists of the unordered pairs
`s(castPredIdx i, f.1 (castPredIdx i))` for `i : Fin (n - 1)`. -/
theorem nPotentEquivTree_apply_edgeFinset {n : ℕ} (hn : 1 ≤ n)
    (f : {f : Fin n → Fin n // IsNPotent hn f})
    [Fintype (nPotentEquivTree hn f).1.edgeSet] :
    (nPotentEquivTree hn f).1.edgeFinset =
      Finset.univ.image fun i : Fin (n - 1) ↦ s(castPredIdx i, f.1 (castPredIdx i)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, nPotentEquivTree_apply_adj,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, huv | hvu⟩
      · rcases eq_castPredIdx_or_eq_lastIdx hn u with ⟨i, rfl⟩ | rfl
        · exact ⟨i, by rw [huv]⟩
        · exact absurd (f.2.map_last.symm.trans huv) hne
      · rcases eq_castPredIdx_or_eq_lastIdx hn v with ⟨i, rfl⟩ | rfl
        · exact ⟨i, by rw [hvu, Sym2.eq_swap]⟩
        · exact absurd (hvu.symm.trans f.2.map_last) hne
    · rintro ⟨i, hi⟩
      have hne : castPredIdx i ≠ f.1 (castPredIdx i) :=
        (f.2.ne_self_of_ne_last (castPredIdx_ne_lastIdx hn i)).symm
      have hadj : (nPotentEquivTree hn f).1.Adj
          (castPredIdx i) (f.1 (castPredIdx i)) :=
        (nPotentEquivTree_apply_adj hn f _ _).mpr ⟨hne, Or.inl rfl⟩
      have he_mem : s(castPredIdx i, f.1 (castPredIdx i)) ∈
          (nPotentEquivTree hn f).1.edgeSet :=
        (SimpleGraph.mem_edgeSet (G := (nPotentEquivTree hn f).1)).mpr hadj
      rw [hi, SimpleGraph.mem_edgeSet, nPotentEquivTree_apply_adj] at he_mem
      exact he_mem

/-! ### 4. Bijection Between `n`-Potent Maps and Rooted In-Arborescences -/

/-- The complete directed graph on vertex type `V`, with edge type `V × V` where `(u, v)` goes
from `u` to `v`. -/
def completeDigraph (V : Type*) : DirectedMultigraph V (V × V) :=
  ⟨Prod.fst, Prod.snd⟩

/-- Source vertex of an edge in `completeDigraph`. -/
@[simp, grind =]
theorem completeDigraph_src {V : Type*} (e : V × V) : (completeDigraph V).src e = e.1 := rfl

/-- Target vertex of an edge in `completeDigraph`. -/
@[simp, grind =]
theorem completeDigraph_tgt {V : Type*} (e : V × V) : (completeDigraph V).tgt e = e.2 := rfl

private theorem isInArborescence_image_of_isNPotent {n : ℕ} (hn : 1 ≤ n)
    (f : {f : Fin n → Fin n // IsNPotent hn f}) :
    (completeDigraph (Fin n)).IsInArborescence (lastIdx hn)
      (Finset.univ.image fun i : Fin (n - 1) ↦ (castPredIdx i, f.1 (castPredIdx i))) := by
  let T := Finset.univ.image fun i : Fin (n - 1) ↦ (castPredIdx i, f.1 (castPredIdx i))
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
    simpa only [completeDigraph_src] using castPredIdx_ne_lastIdx hn i
  · intro v hv
    rcases eq_castPredIdx_or_eq_lastIdx hn v with ⟨i, rfl⟩ | rfl
    · refine ⟨(castPredIdx i, f.1 (castPredIdx i)),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩, ?_⟩
      rintro e ⟨he, hsrc⟩
      rcases Finset.mem_image.mp he with ⟨j, -, rfl⟩
      rw [completeDigraph_src] at hsrc
      have hij : j = i := castPredIdx_injective hsrc
      subst hij
      rfl
    · exact absurd rfl hv
  · intro v
    have hreach : ∀ k : ℕ, ∀ u : Fin n, f.1^[k] u = lastIdx hn →
        (completeDigraph (Fin n)).ReachesIn T u (lastIdx hn) := fun k ↦ by
      induction k with
      | zero =>
        intro u hu
        rw [Function.iterate_zero_apply] at hu
        subst hu
        exact DirectedMultigraph.ReachesIn.refl _ _ _
      | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply] at hu
        rcases eq_castPredIdx_or_eq_lastIdx hn u with ⟨i, rfl⟩ | rfl
        · have he : (castPredIdx i, f.1 (castPredIdx i)) ∈ T :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i)
          exact (DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin n)) he).trans
            (ih (f.1 (castPredIdx i)) hu)
        · exact DirectedMultigraph.ReachesIn.refl _ _ _
    obtain ⟨k, hk⟩ := f.2.exists_iterate_eq_last v
    exact hreach k v hk

private theorem isNPotent_of_inArborescence {n : ℕ} (hn : 1 ≤ n)
    (T : {T : Finset (Fin n × Fin n) //
      (completeDigraph (Fin n)).IsInArborescence (lastIdx hn) T})
    (g : Fin n → Fin n) (hg_last : g (lastIdx hn) = lastIdx hn)
    (hg_mem : ∀ v : Fin n, v ≠ lastIdx hn → (v, g v) ∈ T.1) :
    IsNPotent hn g := by
  refine ⟨hg_last, fun v ↦ ?_⟩
  have hrec : ∀ {u w : Fin n},
      (completeDigraph (Fin n)).ReachesIn T.1 u w →
      w = lastIdx hn → ∃ k : ℕ, g^[k] u = lastIdx hn := by
    intro u w huw hw
    rw [DirectedMultigraph.reachesIn_def] at huw
    induction huw using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hw⟩
    | @head a b hstep _ ih =>
      obtain ⟨e, he, hs, ht⟩ := hstep
      have ha : a ≠ lastIdx hn := hs ▸ T.2.1 e he
      have huniq := (T.2.2.1 a ha).unique ⟨hg_mem a ha, rfl⟩ ⟨he, hs⟩
      have hstep_val : g a = b := (congrArg Prod.snd huniq).trans ht
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep_val, hk]
  exact hrec (T.2.2.2 v) rfl

/-- Remark 2.5 (directed form): explicit bijection between `n`-potent maps `Fin n → Fin n`
(`1 ≤ n`) and `(lastIdx hn)`-rooted in-arborescences of `completeDigraph (Fin n)`. -/
noncomputable def nPotentEquivInArborescence {n : ℕ} (hn : 1 ≤ n) :
    {f : Fin n → Fin n // IsNPotent hn f} ≃
      {T : Finset (Fin n × Fin n) //
        (completeDigraph (Fin n)).IsInArborescence (lastIdx hn) T} where
  toFun f :=
    ⟨Finset.univ.image fun i : Fin (n - 1) ↦ (castPredIdx i, f.1 (castPredIdx i)),
      by exact isInArborescence_image_of_isNPotent hn f⟩
  invFun T :=
    ⟨fun v ↦ by
        classical
        exact if hv : v = lastIdx hn then lastIdx hn
          else (Classical.choose (T.2.2.1 v hv).exists).2,
      by
        classical
        refine isNPotent_of_inArborescence hn T _ (by simp) fun v hv ↦ ?_
        simp only [hv, ↓reduceDIte]
        have hspec := Classical.choose_spec (T.2.2.1 v hv).exists
        have heq : (v, (Classical.choose (T.2.2.1 v hv).exists).2) =
            Classical.choose (T.2.2.1 v hv).exists := Prod.ext hspec.2.symm rfl
        rw [heq]
        exact hspec.1⟩
  left_inv f := Subtype.ext <| funext fun v ↦ by
    classical
    by_cases hv : v = lastIdx hn
    · simp [hv, f.2.map_last]
    · simp only [hv, ↓reduceDIte]
      rcases eq_castPredIdx_or_eq_lastIdx hn v with ⟨i, rfl⟩ | rfl
      · have hT := isInArborescence_image_of_isNPotent hn f
        have hch := Classical.choose_spec (hT.2.1 (castPredIdx i) hv).exists
        rcases Finset.mem_image.mp hch.1 with ⟨j, -, heq⟩
        have hsrc := hch.2
        rw [← heq, completeDigraph_src] at hsrc
        have hij : j = i := castPredIdx_injective hsrc
        subst hij
        rw [← heq]
      · exact absurd rfl hv
  right_inv T := Subtype.ext <| by
    classical
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have hu : castPredIdx i ≠ lastIdx hn := castPredIdx_ne_lastIdx hn i
      have hspec := Classical.choose_spec (T.2.2.1 (castPredIdx i) hu).exists
      have heq : (castPredIdx i, (if hv : castPredIdx i = lastIdx hn then
            lastIdx hn else (Classical.choose (T.2.2.1 (castPredIdx i) hv).exists).2)) =
          Classical.choose (T.2.2.1 (castPredIdx i) hu).exists := by
        simp only [hu, ↓reduceDIte]
        exact Prod.ext hspec.2.symm rfl
      rw [← hi, heq]
      exact hspec.1
    · intro huv
      have hu : u ≠ lastIdx hn := T.2.1 (u, v) huv
      rcases eq_castPredIdx_or_eq_lastIdx hn u with ⟨i, rfl⟩ | rfl
      · refine ⟨i, ?_⟩
        have hch := (T.2.2.1 (castPredIdx i) hu).unique
          (Classical.choose_spec (T.2.2.1 (castPredIdx i) hu).exists) ⟨huv, rfl⟩
        simp only [hu, ↓reduceDIte, hch]
      · exact absurd rfl hu

/-- The edge set of `nPotentEquivInArborescence hn f` consists of the directed pairs
`(castPredIdx i, f.1 (castPredIdx i))` for `i : Fin (n - 1)`. -/
@[simp, grind =]
theorem nPotentEquivInArborescence_apply_val {n : ℕ} (hn : 1 ≤ n)
    (f : {f : Fin n → Fin n // IsNPotent hn f}) :
    (nPotentEquivInArborescence hn f).1 =
      Finset.univ.image fun i : Fin (n - 1) ↦ (castPredIdx i, f.1 (castPredIdx i)) :=
  rfl

/-- The map induced by an in-arborescence `T` fixes `lastIdx hn`. -/
@[simp]
theorem nPotentEquivInArborescence_symm_apply_lastIdx {n : ℕ} (hn : 1 ≤ n)
    (T : {T : Finset (Fin n × Fin n) //
      (completeDigraph (Fin n)).IsInArborescence (lastIdx hn) T}) :
    ((nPotentEquivInArborescence hn).symm T).1 (lastIdx hn) = lastIdx hn :=
  ((nPotentEquivInArborescence hn).symm T).2.map_last

/-- For any non-root vertex `v ≠ lastIdx hn`, the map induced by an in-arborescence `T` sends
`v` to `w` if and only if `(v, w) ∈ T.1`. -/
theorem nPotentEquivInArborescence_symm_apply_eq_iff {n : ℕ} (hn : 1 ≤ n)
    (T : {T : Finset (Fin n × Fin n) //
      (completeDigraph (Fin n)).IsInArborescence (lastIdx hn) T})
    {v w : Fin n} (hv : v ≠ lastIdx hn) :
    ((nPotentEquivInArborescence hn).symm T).1 v = w ↔ (v, w) ∈ T.1 := by
  have hT : T.1 = (nPotentEquivInArborescence hn ((nPotentEquivInArborescence hn).symm T)).1 :=
    congrArg Subtype.val ((nPotentEquivInArborescence hn).apply_symm_apply T).symm
  rw [hT, nPotentEquivInArborescence_apply_val, Finset.mem_image]
  rcases eq_castPredIdx_or_eq_lastIdx hn v with ⟨i, rfl⟩ | rfl
  · constructor
    · intro h
      exact ⟨i, Finset.mem_univ i, Prod.ext rfl h⟩
    · rintro ⟨j, -, hj⟩
      have hij : j = i := castPredIdx_injective (congrArg Prod.fst hj)
      subst hij
      exact congrArg Prod.snd hj
  · exact absurd rfl hv

end Papers.arxiv_1606_08193
