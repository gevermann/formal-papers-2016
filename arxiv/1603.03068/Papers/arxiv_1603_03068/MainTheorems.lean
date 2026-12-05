module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.ClassificationOne
public import Papers.arxiv_1603_03068.CommensurateSubgroup
public import Papers.arxiv_1603_03068.SmallPrimes
public import Papers.arxiv_1603_03068.SubspaceCore

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Structure Theorems for Sum-Avoiding Sets in Abelian Groups

This module completes the proofs of the four main theorems of Terence Tao and Van Vu, *Sum-avoiding
sets in groups* (`arXiv:1603.03068`):

1. **Theorem 2.5** (`\label{main-2}`, `exists_transverse_subgroups_of_isSomewhatSumClosed`):
   inductive pairwise-transverse subgroup decomposition of a somewhat sum-closed set in a
   nonstandard additive group, proved by combining
   `exists_next_transverse_subgroup_of_large_residual` with the Proposition 3.4 core upgrade
   `exists_upgraded_subgroups_closing_induction`.
2. **Theorem 2.4** (`\label{main-nonst}`, `exists_covering_subgroups_nonstandard` and
   `exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le`): nonstandard subgroup-covering
   theorem derived from Theorem 2.5 and the nonstandard pigeonhole principle (Lemma 2.3).
3. **Theorem 1.2** (`\label{main}`, `exists_covering_subgroups_of_finsetSumAvoidingNumber_le`):
   finitary covering of any finite subset $A$ of an additive commutative group $G$ satisfying
   $\phi(A) \le k$ ($k \ge 1$) by $0 \le m \le k$ finite subgroups $H_1, \dots, H_m$ with
   $|A \setminus \bigcup_{i=1}^m H_i| \le C(k)$, $|A \cap H_i| \ge |H_i| / C(k)$, and
   $A \subseteq \bigcup_{i=1}^k H_i$ when $m = k$, deduced from Theorem 2.4 via ultraproducts.
4. **Theorem 1.5** (`\label{odd}`, `exists_dense_subgroups_of_no_small_prime_divisors`) and its
   **zero-sum corollary** (`exists_add_eq_zero_of_no_small_prime_divisors`): high-density
   $(1 - \varepsilon)|H_i|$ subgroup covering and affirmative Erdős zero-sum pairs in finite
   abelian groups whose order has no small prime divisors.

## Main declarations

* `Papers.arxiv_1603_03068.exists_transverse_subgroups_of_isSomewhatSumClosed`: Theorem 2.5.
* `Papers.arxiv_1603_03068.exists_covering_subgroups_nonstandard`,
  `Papers.arxiv_1603_03068.exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le`:
  Theorem 2.4.
* `Papers.arxiv_1603_03068.exists_covering_subgroups_of_finsetSumAvoidingNumber_le`:
  Theorem 1.2.
* `Papers.arxiv_1603_03068.exists_dense_subgroups_of_no_small_prime_divisors`:
  Theorem 1.5.
* `Papers.arxiv_1603_03068.exists_add_eq_zero_of_no_small_prime_divisors`:
  affirmative resolution of Erdős's zero-sum question without small prime divisors.

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`):
  * Section 1 (`lines 210–221`, `267–275`): Theorem 1.2, Theorem 1.5, and zero-sum corollary
    (`lines 274–275`).
  * Section 2 (`lines 364–432`): Theorem 2.4, ultraproduct derivation of
    Theorem 1.2 (`lines 370–392`), Theorem 2.5, and derivation of Theorem 2.4
    from Theorem 2.5 (`lines 413–432`).
  * Section 3 (`lines 511–576`, `632`): inductive proof of Theorem 2.5.
  * Section 4 (`lines 639–658`, `737–750`): proof of Theorem 1.5.

## Formalization notes

All theorems in this module hold verbatim as stated; see `README.md` (`## Formalization Notes`)
for notes on `ClassificationOne.lean`, `SubspaceDefs.lean`, and `SubspaceCore.lean`.
-/

public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

private lemma ultraReal_const_add {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a + b : ℝ) : UltraReal α) = (a : UltraReal α) + (b : UltraReal α) := rfl

private lemma ultraReal_const_mul {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl

private lemma inter_comm_ultraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

/-! ### Theorem 2.5: Inductive Transverse Subgroup Decomposition -/

section Theorem25

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma sdiff_sdiff_eq_sdiff_sup_snoc {m : ℕ} (A : UltraFinset α G)
    (H : Fin m → UltraAddSubgroup α G) (H_next : UltraAddSubgroup α G) :
    (A \ Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) \ H_next.toUltraFinset =
      A \ coreUnion (Fin.snoc H H_next) := by
  ext z
  simp only [UltraFinset.mem_sdiff, UltraFinset.mem_finset_sup, Finset.mem_univ, true_and,
    mem_coreUnion_iff, UltraAddSubgroup.mem_toUltraFinset]
  constructor
  · rintro ⟨⟨hzA, hnotH⟩, hnotNext⟩
    refine ⟨hzA, ?_⟩
    rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hj; exact hnotNext hj
    | cast i => rw [Fin.snoc_castSucc] at hj; exact hnotH ⟨i, hj⟩
  · rintro ⟨hzA, hnotAll⟩
    refine ⟨⟨hzA, ?_⟩, fun hnext ↦ hnotAll ⟨Fin.last m, by rwa [Fin.snoc_last]⟩⟩
    rintro ⟨i, hi⟩
    exact hnotAll ⟨Fin.castSucc i, by rwa [Fin.snoc_castSucc]⟩

/-- **Theorem 2.5** (`\label{main-2}`, `taovu2016.tex:396–402`, `511–576`, `632`):
for every somewhat sum-closed internal finite subset `A` of a nonstandard additive group `G` and
every standard `m : ℕ`, there exist `m' ≤ m` and pairwise transverse large internal finite
subgroups `H : Fin m' → UltraAddSubgroup α G` such that, with `A' := A \ ⋃_{i=1}^{m'} H_i`:
1. `A` occupies each `H i` and `A'` avoids every coset `x + H i`;
2. if `A'` is large, every coset `x + H i` avoids `A'` (so `A'` is transverse to all cosets of
   `H_1, …, H_{m'}`);
3. if `m' < m`, then `A'` is small. -/
theorem exists_transverse_subgroups_of_isSomewhatSumClosed {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (m : ℕ) :
    ∃ m' ≤ m, ∃ H : Fin m' → UltraAddSubgroup α G,
      let U := Finset.univ.sup fun i : Fin m' ↦ (H i).toUltraFinset
      let A' := A \ U
      (∀ i, IsLarge (H i).toUltraFinset) ∧
      Pairwise (fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset) ∧
      (∀ i, Occupies A (H i).toUltraFinset) ∧
      (∀ i x, Avoids A' (UltraAddSubgroup.coset x (H i))) ∧
      (IsLarge A' → ∀ i x, Avoids (UltraAddSubgroup.coset x (H i)) A') ∧
      (m' < m → IsSmall A') := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun _ i ↦ i.elim0, fun h ↦ by omega⟩
  | succ m ih =>
    obtain ⟨m', hm', H, hH_large, hH_trans, hH_occ, hA'_av, hcos_av, hlt_small⟩ := ih
    let U := Finset.univ.sup fun i : Fin m' ↦ (H i).toUltraFinset
    let A' := A \ U
    rcases lt_or_eq_of_le hm' with hlt | rfl
    · refine ⟨m', Nat.le_succ_of_le hm', H, hH_large, hH_trans, hH_occ, hA'_av, hcos_av,
        fun _ ↦ hlt_small hlt⟩
    · by_cases hA'_small : IsSmall A'
      · refine ⟨m', Nat.le_succ m', H, hH_large, hH_trans, hH_occ, hA'_av, hcos_av,
          fun _ ↦ hA'_small⟩
      · have hA'_large : IsLarge A' := (isLarge_iff_not_isSmall A').mpr hA'_small
        have hA'_sub : A' ≤ A := by
          rw [UltraFinset.le_iff_subset]; intro z hz
          exact ((UltraFinset.mem_sdiff z A U).mp hz).1
        have hA'_sdiff : A \ A' ≤ U := by
          rw [UltraFinset.le_iff_subset]; intro z hz
          rw [UltraFinset.mem_sdiff] at hz
          by_contra hzU
          exact hz.2 ((UltraFinset.mem_sdiff z A U).mpr ⟨hz.1, hzU⟩)
        have h_trans_A' : ∀ l : Fin m', ∀ x : UltraAddGroup α G,
            Transverse A' (UltraAddSubgroup.coset x (H l)) :=
          fun l x ↦ ⟨hA'_av l x, hcos_av hA'_large l x⟩
        obtain ⟨H_next, hnext_large, _, hnext_occ, hnext_trans, hav_next, hav_fam⟩ :=
          exists_next_transverse_subgroup_of_large_residual hA hA'_sub hA'_sdiff hA'_large
            h_trans_A'
        let H_ext : Fin (m' + 1) → UltraAddSubgroup α G := Fin.snoc H H_next
        have h_ext_large : ∀ i, IsLarge (H_ext i).toUltraFinset := by
          intro i; induction i using Fin.lastCases with
          | last => simpa [H_ext] using hnext_large
          | cast l => simpa [H_ext] using hH_large l
        have h_ext_trans :
            Pairwise fun i j ↦ Transverse (H_ext i).toUltraFinset (H_ext j).toUltraFinset := by
          intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact False.elim (hij rfl)
            | cast l => simpa [H_ext] using hnext_trans l
          | cast l₁ =>
            induction j using Fin.lastCases with
            | last => simpa [H_ext] using (hnext_trans l₁).symm
            | cast l₂ =>
              have hl : l₁ ≠ l₂ := fun h ↦ hij (congrArg Fin.castSucc h)
              simpa [H_ext] using hH_trans hl
        have h_ext_occ : ∀ i, Occupies A (H_ext i).toUltraFinset := by
          intro i; induction i using Fin.lastCases with
          | last => simpa [H_ext] using hnext_occ
          | cast l => simpa [H_ext] using hH_occ l
        have hsdiff_eq : A' \ H_next.toUltraFinset = A \ coreUnion H_ext :=
          sdiff_sdiff_eq_sdiff_sup_snoc A H H_next
        have h_ext_av : ∀ i x, Avoids (A \ coreUnion H_ext)
            (UltraAddSubgroup.coset x (H_ext i)) := by
          rw [← hsdiff_eq]
          intro i x; induction i using Fin.lastCases with
          | last => simpa [H_ext] using hav_next x
          | cast l => simpa [H_ext] using hav_fam l x
        obtain ⟨H', _, hH'_large, hH'_trans, hH'_occ, hH'_av, hH'_cos_av⟩ :=
          exists_upgraded_subgroups_closing_induction hA h_ext_large h_ext_trans h_ext_occ h_ext_av
        refine ⟨m' + 1, le_rfl, H', hH'_large, hH'_trans, hH'_occ, ?_, ?_, fun hlt ↦ by omega⟩
        · simpa only [coreUnion_def] using hH'_av
        · simpa only [coreUnion_def] using hH'_cos_av

/-- Specialized formulation of Theorem 2.5 for nonstandard finite abelian groups
`[∀ n, Finite (G n)]`. -/
theorem exists_transverse_subgroups_of_isSomewhatSumClosed_finite [∀ n, Finite (G n)]
    {A : UltraFinset α G} (hA : IsSomewhatSumClosed A) (m : ℕ) :
    ∃ m' ≤ m, ∃ H : Fin m' → UltraAddSubgroup α G,
      let U := Finset.univ.sup fun i : Fin m' ↦ (H i).toUltraFinset
      let A' := A \ U
      (∀ i, IsLarge (H i).toUltraFinset) ∧
      Pairwise (fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset) ∧
      (∀ i, Occupies A (H i).toUltraFinset) ∧
      (∀ i x, Avoids A' (UltraAddSubgroup.coset x (H i))) ∧
      (IsLarge A' → ∀ i x, Avoids (UltraAddSubgroup.coset x (H i)) A') ∧
      (m' < m → IsSmall A') :=
  let _ := ‹∀ n, Finite (G n)›
  exists_transverse_subgroups_of_isSomewhatSumClosed hA m

end Theorem25

/-! ### Theorem 2.4: Nonstandard Covering by Subgroups -/

section Theorem24

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma pairCount_le_sdiff_add_sum_sup {m : ℕ} (S₁ S₂ A : UltraFinset α G)
    (H : Fin m → UltraAddSubgroup α G) :
    UltraNat.toUltraReal (UltraFinset.pairCount S₁ S₂ A) ≤
      UltraNat.toUltraReal
        (UltraFinset.pairCount S₁ S₂ (A \ Finset.univ.sup fun l : Fin m ↦ (H l).toUltraFinset)) +
      ∑ l : Fin m, UltraNat.toUltraReal (UltraFinset.pairCount S₁ S₂ (H l).toUltraFinset) := by
  let U := Finset.univ.sup fun l : Fin m ↦ (H l).toUltraFinset
  have h1 := UltraNat.toUltraReal_le_iff.mpr (UltraFinset.pairCount_le_sdiff_add S₁ S₂ A U)
  rw [UltraNat.toUltraReal_add] at h1
  have h2 := UltraNat.toUltraReal_le_iff.mpr
    (UltraFinset.pairCount_finset_sup_le Finset.univ S₁ S₂ fun l ↦ (H l).toUltraFinset)
  have hsum : UltraNat.toUltraReal
      (∑ l : Fin m, UltraFinset.pairCount S₁ S₂ (H l).toUltraFinset) =
      ∑ l : Fin m, UltraNat.toUltraReal (UltraFinset.pairCount S₁ S₂ (H l).toUltraFinset) := by
    have hrec : ∀ s : Finset (Fin m), UltraNat.toUltraReal
        (∑ l ∈ s, UltraFinset.pairCount S₁ S₂ (H l).toUltraFinset) =
        ∑ l ∈ s, UltraNat.toUltraReal (UltraFinset.pairCount S₁ S₂ (H l).toUltraFinset) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          UltraNat.toUltraReal_add, ih]
    exact hrec Finset.univ
  rw [hsum] at h2
  exact h1.trans (add_le_add le_rfl h2)

/-- **Theorem 2.4** (`\label{main-nonst}`, `taovu2016.tex:364–368`, `413–432`, inequality form):
if `A` is an internal finite subset of a nonstandard additive group `G` with
`ultraFinsetSumAvoidingNumber A ≤ k`, then there exist `m ≤ k` and internal finite subgroups
`H : Fin m → UltraAddSubgroup α G` (large and pairwise transverse) such that
`A \ ⋃_{i=1}^m H_i` is small, `A` occupies each `H_i`, and `A ⊆ ⋃_{i=1}^k H_i` if `m = k`. -/
theorem exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le {A : UltraFinset α G} {k : ℕ}
    (hA : ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α)) :
    ∃ m ≤ k, ∃ H : Fin m → UltraAddSubgroup α G,
      (∀ i, IsLarge (H i).toUltraFinset) ∧
      Pairwise (fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset) ∧
      IsSmall (A \ Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) ∧
      (∀ i, Occupies A (H i).toUltraFinset) ∧
      (m = k → A ≤ Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hA0 : ultraFinsetSumAvoidingNumber A = 0 :=
      le_antisymm hA (Filter.Germ.inductionOn (ultraFinsetSumAvoidingNumber A) fun f ↦
        Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun n ↦ Nat.zero_le (f n)))
    have hAe : A = ∅ := ultraFinsetSumAvoidingNumber_eq_zero_iff.mp hA0
    subst hAe
    refine ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0,
      fun _ ↦ le_rfl⟩
    have hempty : (∅ : UltraFinset α G) \ ∅ = ∅ := by ext x; simp
    simp [hempty]
  · have hclosed : IsSomewhatSumClosed A :=
      (isSomewhatSumClosed_iff_exists_le A).mpr ⟨k, hA⟩
    obtain ⟨m', hm', H, hH_large, hH_trans, hH_occ, hA'_av, _, hlt_small⟩ :=
      exists_transverse_subgroups_of_isSomewhatSumClosed hclosed k
    let U := Finset.univ.sup fun i : Fin m' ↦ (H i).toUltraFinset
    let A' := A \ U
    rcases lt_or_eq_of_le hm' with hlt | rfl
    · exact ⟨m', hm', H, hH_large, hH_trans, hlt_small hlt, hH_occ, fun heq ↦ by omega⟩
    · have hA'_eq : A' = ∅ := by
        by_contra hA'_ne
        obtain ⟨a_last, ha_last⟩ := UltraFinset.ne_empty_iff_nonempty.mp hA'_ne
        let F : Fin (m' + 1) → UltraFinset α G :=
          Fin.snoc (fun i : Fin m' ↦ A ∩ (H i).toUltraFinset) {a_last}
        have hFA : ∀ r : Fin (m' + 1), F r ≤ A := by
          intro r; induction r using Fin.lastCases with
          | last =>
            simp only [F, Fin.snoc_last, UltraFinset.le_iff_subset]
            intro z hz
            rw [UltraFinset.mem_singleton_iff] at hz; rw [hz]
            exact ((UltraFinset.mem_sdiff a_last A U).mp ha_last).1
          | cast i =>
            simp only [F, Fin.snoc_castSucc, ← UltraFinset.inf_eq_inter]
            exact inf_le_left
        have hFlarge : ∀ r : Fin (m' + 1), r.1 < m' → IsLarge (F r) := by
          intro r hr
          let i : Fin m' := ⟨r.1, hr⟩
          have hr_eq : r = Fin.castSucc i := Fin.ext rfl
          rw [hr_eq]
          simpa only [F, Fin.snoc_castSucc] using (hH_occ i).isLarge_inter (hH_large i)
        obtain ⟨r₁, r₂, hr_lt, c, hc, hpc_lower⟩ :=
          exists_lt_pos_mul_rcard_le_pairCount hk_pos hA hFA hFlarge
        have hr₁_lt : r₁.1 < m' := by have := r₂.2; omega
        let i₀ : Fin m' := ⟨r₁.1, hr₁_lt⟩
        have hr₁_eq : r₁ = Fin.castSucc i₀ := Fin.ext rfl
        have hFi₀_eq : F r₁ = A ∩ (H i₀).toUltraFinset := by simp [hr₁_eq, F]
        have hHi₀_comp : HasComparableSize (F r₁) (H i₀).toUltraFinset := by
          rw [hFi₀_eq]; exact (hH_occ i₀).hasComparableSize_inter
        induction r₂ using Fin.lastCases with
        | cast j₀ =>
          have hij_ne : i₀ ≠ j₀ := fun h ↦ by
            have : r₁ = Fin.castSucc j₀ := hr₁_eq.trans (congrArg Fin.castSucc h)
            exact (ne_of_lt hr_lt) this
          have hFj₀_eq : F (Fin.castSucc j₀) = A ∩ (H j₀).toUltraFinset := by simp [F]
          have hHj₀_comp : HasComparableSize (F (Fin.castSucc j₀)) (H j₀).toUltraFinset := by
            rw [hFj₀_eq]; exact (hH_occ j₀).hasComparableSize_inter
          have hprod_pos : 0 < (F r₁).rcard * (F (Fin.castSucc j₀)).rcard :=
            mul_pos (by rw [hFi₀_eq]; exact ((hH_occ i₀).isLarge_inter (hH_large i₀)).rcard_pos)
              (by rw [hFj₀_eq]; exact ((hH_occ j₀).isLarge_inter (hH_large j₀)).rcard_pos)
          have ho_A' : IsLittleO
              (UltraNat.toUltraReal (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) A'))
              ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) := by
            have ho₁ : IsLittleO
                (UltraNat.toUltraReal (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) A'))
                ((F r₁).rcard * (H j₀).toUltraFinset.rcard) := by
              refine isLittleO_pairCount_of_forall_left_fiber fun x _ ↦ ?_
              have hsub : (x +ᵥ F (Fin.castSucc j₀)) ∩ A' ≤
                  A' ∩ UltraAddSubgroup.coset x (H j₀) := by
                rw [hFj₀_eq, UltraFinset.le_iff_subset]; intro w hw
                rw [UltraFinset.mem_inter, UltraFinset.mem_vadd] at hw
                rcases hw with ⟨⟨b, hb, rfl⟩, hwA'⟩
                have hbH : b ∈ H j₀ :=
                  UltraAddSubgroup.mem_toUltraFinset.mp ((UltraFinset.mem_inter b _ _).mp hb).2
                rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff]
                exact ⟨hwA', by simpa using hbH⟩
              have hav := (avoids_iff _ _).mp (hA'_av j₀ x)
              rw [UltraAddSubgroup.rcard_coset] at hav
              exact hav.mono (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hsub) le_rfl
            exact ho₁.trans_isBigO
              ((IsBigO.refl (UltraFinset.rcard_nonneg _)).mul hHj₀_comp.2
                (UltraFinset.rcard_nonneg _))
          have ho_Hl : ∀ l : Fin m', IsLittleO
              (UltraNat.toUltraReal
                (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) (H l).toUltraFinset))
              ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) := by
            intro l
            by_cases hli : l = i₀
            · rw [hli]
              have hne_ji : j₀ ≠ i₀ := hij_ne.symm
              have ho_r : IsLittleO
                  (UltraNat.toUltraReal
                    (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) (H i₀).toUltraFinset))
                  ((F r₁).rcard * (H j₀).toUltraFinset.rcard) := by
                refine isLittleO_pairCount_of_forall_left_fiber fun x _ ↦ ?_
                have hsub : (x +ᵥ F (Fin.castSucc j₀)) ∩ (H i₀).toUltraFinset ≤
                    UltraAddSubgroup.coset x (H j₀) ∩ (H i₀).toUltraFinset := by
                  rw [hFj₀_eq, UltraFinset.le_iff_subset]; intro w hw
                  rw [UltraFinset.mem_inter, UltraFinset.mem_vadd] at hw
                  rcases hw with ⟨⟨b, hb, rfl⟩, hwHl⟩
                  have hbH : b ∈ H j₀ :=
                    UltraAddSubgroup.mem_toUltraFinset.mp ((UltraFinset.mem_inter b _ _).mp hb).2
                  rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff]
                  exact ⟨by simpa using hbH, hwHl⟩
                have ho_cos : IsLittleO
                    (UltraAddSubgroup.coset x (H j₀) ∩ (H i₀).toUltraFinset).rcard
                    (H j₀).toUltraFinset.rcard := by
                  have hav' : Avoids (H i₀).toUltraFinset (UltraAddSubgroup.coset x (H j₀)) := by
                    simpa only [UltraAddSubgroup.coset_zero] using
                      avoids_coset_of_avoids_subgroups (hH_trans hne_ji).2 0 x
                  rw [avoids_iff, UltraAddSubgroup.rcard_coset, inter_comm_ultraFinset] at hav'
                  exact hav'
                exact ho_cos.mono (UltraFinset.rcard_nonneg _)
                  (UltraFinset.rcard_mono hsub) le_rfl
              exact ho_r.trans_isBigO
                ((IsBigO.refl (UltraFinset.rcard_nonneg _)).mul hHj₀_comp.2
                  (UltraFinset.rcard_nonneg _))
            · have ho_l : IsLittleO
                  (UltraNat.toUltraReal
                    (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) (H l).toUltraFinset))
                  ((F (Fin.castSucc j₀)).rcard * (H i₀).toUltraFinset.rcard) := by
                refine isLittleO_pairCount_of_forall_right_fiber fun y _ ↦ ?_
                have hsub : (y +ᵥ F r₁) ∩ (H l).toUltraFinset ≤
                    (H l).toUltraFinset ∩ UltraAddSubgroup.coset y (H i₀) := by
                  rw [hFi₀_eq, UltraFinset.le_iff_subset]; intro w hw
                  rw [UltraFinset.mem_inter, UltraFinset.mem_vadd] at hw
                  rcases hw with ⟨⟨a, ha, rfl⟩, hwHl⟩
                  have haH : a ∈ H i₀ :=
                    UltraAddSubgroup.mem_toUltraFinset.mp ((UltraFinset.mem_inter a _ _).mp ha).2
                  rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff]
                  exact ⟨hwHl, by simpa using haH⟩
                have hav : Avoids (H l).toUltraFinset (UltraAddSubgroup.coset y (H i₀)) := by
                  simpa only [UltraAddSubgroup.coset_zero] using
                    avoids_coset_of_avoids_subgroups (hH_trans hli).1 0 y
                have ho_cos := (avoids_iff _ _).mp hav
                rw [UltraAddSubgroup.rcard_coset] at ho_cos
                exact ho_cos.mono (UltraFinset.rcard_nonneg _)
                  (UltraFinset.rcard_mono hsub) le_rfl
              have hcomm_mul : (F (Fin.castSucc j₀)).rcard * (F r₁).rcard =
                  (F r₁).rcard * (F (Fin.castSucc j₀)).rcard := mul_comm _ _
              rw [← hcomm_mul]
              exact ho_l.trans_isBigO
                ((IsBigO.refl (UltraFinset.rcard_nonneg _)).mul hHi₀_comp.2
                  (UltraFinset.rcard_nonneg _))
          have ho_sum : IsLittleO
              (∑ l : Fin m', UltraNat.toUltraReal
                (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) (H l).toUltraFinset))
              ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) := by
            have hrec : ∀ s : Finset (Fin m'), IsLittleO
                (∑ l ∈ s, UltraNat.toUltraReal
                  (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) (H l).toUltraFinset))
                ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty =>
                simp only [Finset.sum_empty]
                exact isLittleO_zero_left _ hprod_pos.le
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                exact (ho_Hl a).add ih
            exact hrec Finset.univ
          have ho_total : IsLittleO
              (UltraNat.toUltraReal (UltraFinset.pairCount (F r₁) (F (Fin.castSucc j₀)) A))
              ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) :=
            (ho_A'.add ho_sum).mono (UltraNat.toUltraReal_nonneg _)
              (pairCount_le_sdiff_add_sum_sup (F r₁) (F (Fin.castSucc j₀)) A H) le_rfl
          have hhalf := ho_total (c / 2) (half_pos hc)
          rw [UltraNat.toUltraReal_abs] at hhalf
          have hstrict : ((c / 2 : ℝ) : UltraReal α) *
              ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) <
              (c : UltraReal α) * ((F r₁).rcard * (F (Fin.castSucc j₀)).rcard) :=
            mul_lt_mul_of_pos_right (Filter.Germ.const_lt (half_lt_self hc)) hprod_pos
          exact (not_lt_of_ge (hpc_lower.trans hhalf)) hstrict
        | last =>
          have hFlast_eq : F (Fin.last m') = {a_last} := by simp [F]
          have hFlast_rcard : (F (Fin.last m')).rcard = 1 := by
            rw [hFlast_eq, UltraFinset.rcard_def, UltraFinset.card_singleton,
              UltraNat.toUltraReal_one]
          rw [hFlast_rcard, mul_one] at hpc_lower
          have hFlast_ne : F (Fin.last m') ≠ ∅ := by
            rw [hFlast_eq]
            exact UltraFinset.ne_empty_iff_nonempty.mpr
              ⟨a_last, (UltraFinset.mem_singleton_iff a_last a_last).mpr rfl⟩
          have hpc_le_coset : UltraNat.toUltraReal
              (UltraFinset.pairCount (F r₁) (F (Fin.last m')) A) ≤
              (A ∩ UltraAddSubgroup.coset a_last (H i₀)).rcard := by
            rw [UltraFinset.rcard_def, UltraNat.toUltraReal_le_iff]
            calc UltraFinset.pairCount (F r₁) (F (Fin.last m')) A
                = UltraFinset.pairCount (F (Fin.last m')) (F r₁) A :=
                  UltraFinset.pairCount_comm _ _ _
              _ ≤ (F (Fin.last m')).card * ((a_last +ᵥ F r₁) ∩ A).card := by
                  obtain ⟨y, hy, hle⟩ := exists_mem_pairCount_le_card_mul hFlast_ne (F r₁) A
                  rw [hFlast_eq, UltraFinset.mem_singleton_iff] at hy; subst hy
                  exact hle
              _ = ((a_last +ᵥ F r₁) ∩ A).card := by
                  rw [hFlast_eq, UltraFinset.card_singleton, one_mul]
              _ ≤ (A ∩ UltraAddSubgroup.coset a_last (H i₀)).card := by
                  refine UltraFinset.card_mono ?_
                  rw [hFi₀_eq, UltraFinset.le_iff_subset]; intro w hw
                  rw [UltraFinset.mem_inter, UltraFinset.mem_vadd] at hw
                  rcases hw with ⟨⟨a, ha, rfl⟩, hwA⟩
                  have haH : a ∈ H i₀ :=
                    UltraAddSubgroup.mem_toUltraFinset.mp ((UltraFinset.mem_inter a _ _).mp ha).2
                  rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff]
                  exact ⟨hwA, by simpa using haH⟩
          have ha_not_Hi₀ : a_last ∉ H i₀ := by
            intro hmem
            have hmemU : a_last ∈ U :=
              UltraFinset.le_iff_subset.mp
                (Finset.le_sup (f := fun l : Fin m' ↦ (H l).toUltraFinset) (Finset.mem_univ i₀))
                a_last (UltraAddSubgroup.mem_toUltraFinset.mpr hmem)
            exact ((UltraFinset.mem_sdiff a_last A U).mp ha_last).2 hmemU
          have ho_Hl_cos : ∀ l : Fin m', IsLittleO
              ((H l).toUltraFinset ∩ UltraAddSubgroup.coset a_last (H i₀)).rcard
              (H i₀).toUltraFinset.rcard := by
            intro l
            by_cases hli : l = i₀
            · rw [hli]
              have hempty : (H i₀).toUltraFinset ∩ UltraAddSubgroup.coset a_last (H i₀) = ∅ := by
                ext w
                simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset,
                  UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
                intro hwHl hwcos
                exact ha_not_Hi₀ (by simpa [sub_sub_cancel] using sub_mem hwHl hwcos)
              rw [hempty, UltraFinset.rcard_empty]
              exact isLittleO_zero_left _ (UltraFinset.rcard_nonneg _)
            · have hav : Avoids (H l).toUltraFinset (UltraAddSubgroup.coset a_last (H i₀)) := by
                simpa only [UltraAddSubgroup.coset_zero] using
                  avoids_coset_of_avoids_subgroups (hH_trans hli).1 0 a_last
              have ho := (avoids_iff _ _).mp hav
              rwa [UltraAddSubgroup.rcard_coset] at ho
          have ho_U_cos : IsLittleO (U ∩ UltraAddSubgroup.coset a_last (H i₀)).rcard
              (H i₀).toUltraFinset.rcard := by
            have hav_sup : Avoids U (UltraAddSubgroup.coset a_last (H i₀)) := by
              refine avoids_finset_sup_left Finset.univ fun l _ ↦ ?_
              rw [avoids_iff, UltraAddSubgroup.rcard_coset]
              exact ho_Hl_cos l
            have ho := (avoids_iff _ _).mp hav_sup
            rwa [UltraAddSubgroup.rcard_coset] at ho
          have ho_A'_cos : IsLittleO (A' ∩ UltraAddSubgroup.coset a_last (H i₀)).rcard
              (H i₀).toUltraFinset.rcard := by
            have ho := (avoids_iff _ _).mp (hA'_av i₀ a_last)
            rwa [UltraAddSubgroup.rcard_coset] at ho
          have hA_cos_cov : A ∩ UltraAddSubgroup.coset a_last (H i₀) ≤
              (A' ∩ UltraAddSubgroup.coset a_last (H i₀)) ∪
              (U ∩ UltraAddSubgroup.coset a_last (H i₀)) := by
            rw [UltraFinset.le_iff_subset]; intro w hw
            rw [UltraFinset.mem_inter] at hw
            by_cases hwU : w ∈ U
            · exact (UltraFinset.mem_union w _ _).mpr
                (Or.inr ((UltraFinset.mem_inter w _ _).mpr ⟨hwU, hw.2⟩))
            · exact (UltraFinset.mem_union w _ _).mpr
                (Or.inl ((UltraFinset.mem_sdiff w A U).mpr ⟨hw.1, hwU⟩ |> fun h ↦
                  (UltraFinset.mem_inter w _ _).mpr ⟨h, hw.2⟩))
          have ho_A_cos : IsLittleO (A ∩ UltraAddSubgroup.coset a_last (H i₀)).rcard
              (F r₁).rcard :=
            ((ho_A'_cos.add ho_U_cos).mono (UltraFinset.rcard_nonneg _)
              ((UltraFinset.rcard_mono hA_cos_cov).trans (UltraFinset.rcard_union_le _ _))
              le_rfl).trans_isBigO hHi₀_comp.2
          have hFr₁_pos : 0 < (F r₁).rcard := by
            rw [hFi₀_eq]; exact ((hH_occ i₀).isLarge_inter (hH_large i₀)).rcard_pos
          have hhalf := ho_A_cos (c / 2) (half_pos hc)
          rw [UltraFinset.abs_rcard] at hhalf
          have hstrict : ((c / 2 : ℝ) : UltraReal α) * (F r₁).rcard <
              (c : UltraReal α) * (F r₁).rcard :=
            mul_lt_mul_of_pos_right (Filter.Germ.const_lt (half_lt_self hc)) hFr₁_pos
          exact (not_lt_of_ge ((hpc_lower.trans hpc_le_coset).trans hhalf)) hstrict
      refine ⟨m', le_rfl, H, hH_large, hH_trans, ?_, hH_occ, fun _ ↦ ?_⟩
      · change IsSmall A'; rw [hA'_eq]; exact isSmall_empty
      · rw [UltraFinset.le_iff_subset]; intro x hxA
        by_contra hxU
        have hxA' : x ∈ A' := (UltraFinset.mem_sdiff x A U).mpr ⟨hxA, hxU⟩
        rw [hA'_eq] at hxA'
        exact UltraFinset.mem_empty_iff x hxA'

/-- **Theorem 2.4** (`\label{main-nonst}`, `taovu2016.tex:364–368`, exact equality form):
for any somewhat sum-closed subset `A` of a nonstandard additive group `G` with
`ultraFinsetSumAvoidingNumber A = k`, there exist `0 ≤ m ≤ k` and internal finite subgroups
`H_1, …, H_m` such that `A \ (H_1 ∪ ⋯ ∪ H_m)` is small, `A` occupies each `H_i`, and
`A ⊆ H_1 ∪ ⋯ ∪ H_k` when `m = k`. -/
theorem exists_covering_subgroups_nonstandard {A : UltraFinset α G} {k : ℕ}
    (hA : ultraFinsetSumAvoidingNumber A = (k : UltraNat α)) :
    ∃ m ≤ k, ∃ H : Fin m → UltraAddSubgroup α G,
      IsSmall (A \ Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) ∧
      (∀ i, Occupies A (H i).toUltraFinset) ∧
      (m = k → A ≤ Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) := by
  obtain ⟨m, hm, H, _, _, hsmall, hocc, heq⟩ :=
    exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le hA.le
  exact ⟨m, hm, H, hsmall, hocc, heq⟩

end Theorem24

/-! ### Theorem 1.2: Finitary Covering by Subgroups -/

section Theorem12

private lemma mk_finset_sup_toUltraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)] {m : ℕ}
    (H : Fin m → UltraAddSubgroup α G) :
    (Finset.univ.sup fun i : Fin m ↦ (H i).toUltraFinset) =
      UltraFinset.mk fun n ↦ Finset.univ.sup fun i : Fin m ↦ ((H i).rep n).carrier := by
  have hrec : ∀ s : Finset (Fin m),
      (s.sup fun i : Fin m ↦ (H i).toUltraFinset) =
        UltraFinset.mk fun n ↦ s.sup fun i : Fin m ↦ ((H i).rep n).carrier := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty, UltraFinset.bot_eq_empty, Finset.bot_eq_empty]
      exact UltraFinset.mk_empty.symm
    | insert a s ha ih =>
      rw [Finset.sup_insert, UltraFinset.sup_eq_union, ih,
        ← UltraAddSubgroup.mk_rep (H a), UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mk_union,
        UltraFinset.mk_eq_mk_iff]
      refine Filter.Eventually.of_forall fun n ↦ ?_
      ext x
      simp [Finset.sup_insert]
  exact hrec Finset.univ

/-- **Theorem 1.2** (`\label{main}`, `taovu2016.tex:210–221`,
`370–392`):
for every integer `k ≥ 1`, there exists a constant `C > 0` depending only on `k` such that for
every additive commutative group `G` and every finite subset `A : Finset G` with
`finsetSumAvoidingNumber A ≤ k`, there exist `0 ≤ m ≤ k` and finite subgroups
`H : Fin m → AddSubgroup G` satisfying:
1. `|A \ ⋃_{i=1}^m H_i| ≤ C` (`\eqref{amm}`);
2. `|A ∩ H_i| ≥ |H_i| / C` for all `i` (`\eqref{amm-2}`);
3. if `m = k`, then `A ⊆ ⋃_{i=1}^k H_i`. -/
theorem exists_covering_subgroups_of_finsetSumAvoidingNumber_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type u} [AddCommGroup G] (A : Finset G),
        finsetSumAvoidingNumber A ≤ k →
        ∃ m ≤ k, ∃ H : Fin m → AddSubgroup G,
          (∀ i, (H i : Set G).Finite) ∧
          (((A : Set G) \ ⋃ i, (H i : Set G)).ncard : ℝ) ≤ C ∧
          (∀ i, ((H i : Set G).ncard : ℝ) / C ≤ (((A : Set G) ∩ (H i : Set G)).ncard : ℝ)) ∧
          (m = k → (A : Set G) ⊆ ⋃ i, (H i : Set G)) := by
  classical
  let _ := hk
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ (G_n : Type u) (_ : AddCommGroup G_n) (A_n : Finset G_n),
      finsetSumAvoidingNumber A_n ≤ k ∧
      ¬ (∃ m ≤ k, ∃ H : Fin m → AddSubgroup G_n,
          (∀ i, (H i : Set G_n).Finite) ∧
          (((A_n : Set G_n) \ ⋃ i, (H i : Set G_n)).ncard : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ∧
          (∀ i, ((H i : Set G_n).ncard : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
            (((A_n : Set G_n) ∩ (H i : Set G_n)).ncard : ℝ)) ∧
          (m = k → (A_n : Set G_n) ⊆ ⋃ i, (H i : Set G_n))) := by
    intro n
    by_contra hn
    push Not at hn
    exact hnot ⟨((n + 1 : ℕ) : ℝ), by positivity, fun {G_n} inst A_n hphi ↦ hn G_n inst A_n hphi⟩
  let G : ℕ → Type u := fun n ↦ (hbad n).choose
  let instG : ∀ n, AddCommGroup (G n) := fun n ↦ (hbad n).choose_spec.choose
  let decG : ∀ n, DecidableEq (G n) := fun n ↦ Classical.decEq (G n)
  let A_seq : ∀ n, Finset (G n) := fun n ↦ (hbad n).choose_spec.choose_spec.choose
  have hphi_seq : ∀ n, finsetSumAvoidingNumber (A_seq n) ≤ k :=
    fun n ↦ (hbad n).choose_spec.choose_spec.choose_spec.1
  have hfail_seq : ∀ n, ¬ (∃ m ≤ k, ∃ H : Fin m → AddSubgroup (G n),
      (∀ i, (H i : Set (G n)).Finite) ∧
      (((A_seq n : Set (G n)) \ ⋃ i, (H i : Set (G n))).ncard : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ∧
      (∀ i, ((H i : Set (G n)).ncard : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        (((A_seq n : Set (G n)) ∩ (H i : Set (G n))).ncard : ℝ)) ∧
      (m = k → (A_seq n : Set (G n)) ⊆ ⋃ i, (H i : Set (G n)))) :=
    fun n ↦ (hbad n).choose_spec.choose_spec.choose_spec.2
  obtain ⟨α, hα⟩ := exists_nonprincipal_ultrafilter
  have hatTop : (α : Filter ℕ) ≤ Filter.atTop := le_atTop_of_le_cofinite hα
  let A_ult : UltraFinset α G := UltraFinset.mk A_seq
  have hphi_ult : ultraFinsetSumAvoidingNumber A_ult ≤ (k : UltraNat α) :=
    ultraFinsetSumAvoidingNumber_mk_le_of_forall hphi_seq
  obtain ⟨m, hm, H_ult, _, _, hsmall, hocc, hmk_sub⟩ :=
    exists_covering_subgroups_of_ultraFinsetSumAvoidingNumber_le hphi_ult
  rcases (isSmall_iff_exists_le _).mp hsmall with ⟨C₁, hC₁⟩
  have hocc_nat : ∀ i : Fin m, ∃ M : ℕ, 1 ≤ M ∧
      (H_ult i).toUltraFinset.rcard ≤
        ((M : ℝ) : UltraReal α) * (A_ult ∩ (H_ult i).toUltraFinset).rcard := by
    intro i
    rcases (occupies_iff_exists_pos_mul_le A_ult (H_ult i).toUltraFinset).mp (hocc i) with
      ⟨_, c_i, hc_i, hci_le⟩
    let M : ℕ := Nat.ceil (1 / c_i) + 1
    refine ⟨M, by omega, ?_⟩
    have h1_le : 1 ≤ (M : ℝ) * c_i := by
      have hceil : 1 / c_i ≤ (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil (1 / c_i)]
      have hmul := mul_le_mul_of_nonneg_right hceil hc_i.le
      rwa [one_div_mul_cancel hc_i.ne'] at hmul
    calc (H_ult i).toUltraFinset.rcard
        = (1 : UltraReal α) * (H_ult i).toUltraFinset.rcard := (one_mul _).symm
      _ ≤ (((M : ℝ) * c_i : ℝ) : UltraReal α) * (H_ult i).toUltraFinset.rcard :=
          mul_le_mul_of_nonneg_right (Filter.Germ.const_le h1_le) (UltraFinset.rcard_nonneg _)
      _ = ((M : ℝ) : UltraReal α) * ((c_i : UltraReal α) * (H_ult i).toUltraFinset.rcard) := by
          rw [ultraReal_const_mul, mul_assoc]
      _ ≤ ((M : ℝ) : UltraReal α) * (A_ult ∩ (H_ult i).toUltraFinset).rcard :=
          mul_le_mul_of_nonneg_left hci_le (Filter.Germ.const_le (Nat.cast_nonneg M))
  choose M_fn _ hM_le using hocc_nat
  let C_tot : ℕ := max (C₁ + 1) (Finset.univ.sup M_fn + 1)
  have hsdiff_ev : ∀ᶠ n in (α : Filter ℕ),
      (A_seq n \ Finset.univ.sup fun i : Fin m ↦ ((H_ult i).rep n).carrier).card ≤ C₁ := by
    rw [mk_finset_sup_toUltraFinset H_ult] at hC₁
    dsimp only [A_ult] at hC₁
    rw [UltraFinset.mk_sdiff, UltraFinset.card_mk] at hC₁
    change _ ≤ ((fun _ : ℕ ↦ C₁) : UltraNat α) at hC₁
    exact Filter.Germ.coe_le.mp hC₁
  have hocc_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin m,
      (((H_ult i).rep n).carrier.card : ℝ) ≤
        (M_fn i : ℝ) * ((A_seq n ∩ ((H_ult i).rep n).carrier).card : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    have hi := hM_le i
    dsimp only [A_ult] at hi
    rw [← UltraAddSubgroup.mk_rep (H_ult i), UltraAddSubgroup.toUltraFinset_mk,
      UltraFinset.mk_inter, UltraFinset.rcard_def, UltraFinset.rcard_def, UltraFinset.card_mk,
      UltraFinset.card_mk, UltraNat.toUltraReal_coe, UltraNat.toUltraReal_coe] at hi
    change _ ≤ ((fun _ : ℕ ↦ (M_fn i : ℝ)) : UltraReal α) * _ at hi
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le] at hi
    exact hi
  have hmk_ev : ∀ᶠ n in (α : Filter ℕ),
      m = k → A_seq n ⊆ Finset.univ.sup fun i : Fin m ↦ ((H_ult i).rep n).carrier := by
    by_cases hmk : m = k
    · have hsub := hmk_sub hmk
      rw [mk_finset_sup_toUltraFinset H_ult] at hsub
      dsimp only [A_ult] at hsub
      rw [UltraFinset.le_mk_iff] at hsub
      exact hsub.mono fun _ hn _ ↦ hn
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hmk h)
  have hgt_ev : ∀ᶠ n in (α : Filter ℕ), C_tot ≤ n + 1 :=
    hatTop ((Filter.eventually_ge_atTop C_tot).mono fun n hn ↦ by omega)
  rcases (hsdiff_ev.and (hocc_ev.and (hmk_ev.and hgt_ev))).exists with
    ⟨n, hsdiff_n, hocc_n, hmk_n, hgt_n⟩
  refine hfail_seq n ⟨m, hm, fun i ↦ ((H_ult i).rep n).toAddSubgroup, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((H_ult i).rep n).toAddSubgroup_finite
  · have hset_eq : ((A_seq n : Set (G n)) \
        ⋃ i : Fin m, (((H_ult i).rep n).toAddSubgroup : Set (G n))) =
        (((A_seq n \ Finset.univ.sup fun i : Fin m ↦ ((H_ult i).rep n).carrier) : Finset (G n)) :
          Set (G n)) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_sdiff,
        Finset.mem_sup, Finset.mem_univ, true_and, SetLike.mem_coe,
        FinAddSubgroup.mem_toAddSubgroup, FinAddSubgroup.mem_carrier]
    rw [hset_eq, Set.ncard_coe_finset]
    have hle_nat : (A_seq n \ Finset.univ.sup fun i : Fin m ↦ ((H_ult i).rep n).carrier).card ≤
        n + 1 := hsdiff_n.trans (by dsimp only [C_tot] at hgt_n; omega)
    exact_mod_cast hle_nat
  · intro i
    have hH_card : (((H_ult i).rep n).toAddSubgroup : Set (G n)).ncard =
        ((H_ult i).rep n).carrier.card := by
      change (((H_ult i).rep n).carrier : Set (G n)).ncard = _
      exact Set.ncard_coe_finset _
    have hint_card :
        (((A_seq n : Set (G n)) ∩ (((H_ult i).rep n).toAddSubgroup : Set (G n))).ncard) =
        (A_seq n ∩ ((H_ult i).rep n).carrier).card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp
    rw [hH_card, hint_card, div_le_iff₀ (by positivity)]
    have hMi_le : (M_fn i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hsup : M_fn i ≤ Finset.univ.sup M_fn := Finset.le_sup (Finset.mem_univ i)
      have hle_nat : M_fn i ≤ n + 1 := by dsimp only [C_tot] at hgt_n; omega
      exact_mod_cast hle_nat
    calc (((H_ult i).rep n).carrier.card : ℝ)
        ≤ (M_fn i : ℝ) * ((A_seq n ∩ ((H_ult i).rep n).carrier).card : ℝ) := hocc_n i
      _ = ((A_seq n ∩ ((H_ult i).rep n).carrier).card : ℝ) * (M_fn i : ℝ) := mul_comm _ _
      _ ≤ ((A_seq n ∩ ((H_ult i).rep n).carrier).card : ℝ) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hMi_le (Nat.cast_nonneg _)
  · intro hmk x hx
    have hx_sup := hmk_n hmk (Finset.mem_coe.mp hx)
    rw [Finset.mem_sup] at hx_sup
    rcases hx_sup with ⟨i, _, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, hxi⟩

end Theorem12

/-! ### Theorem 1.5 & Zero-Sum Corollary: Groups Without Small Prime Divisors -/

section Theorem15

private lemma two_dvd_card_of_nontrivial_two_torsion {G : Type u} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} (hHne : H ≠ ⊥) (hH2 : ∀ x ∈ H, 2 • x = 0) :
    2 ∣ Fintype.card G := by
  have hex : ∃ x ∈ H, x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hHne ((AddSubgroup.eq_bot_iff_forall H).mpr hno)
  rcases hex with ⟨x, hxH, hx0⟩
  have hord : addOrderOf x = 2 :=
    addOrderOf_eq_prime (hH2 x hxH) hx0 (hp := ⟨Nat.prime_two⟩)
  rw [← hord]
  exact addOrderOf_dvd_card (x := x)

private lemma prime_dvd_ncard_dvd_card {G : Type u} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {p : ℕ} (hdvd : p ∣ (H : Set G).ncard) :
    p ∣ Fintype.card G := by
  classical
  have hncard : (H : Set G).ncard = Nat.card H := by
    rw [Set.ncard_eq_toFinset_card']
    simp [Nat.card_eq_fintype_card]
  rw [hncard] at hdvd
  simpa [Nat.card_eq_fintype_card] using hdvd.trans (AddSubgroup.card_addSubgroup_dvd_card H)

private lemma finsetSumAvoidingNumber_subtype_inter_le {G : Type u} [AddCommGroup G]
    [DecidableEq G] (A : Finset G) (H : AddSubgroup G) [Fintype H] :
    finsetSumAvoidingNumber (Finset.univ.filter fun x : H ↦ (x : G) ∈ A) ≤
      finsetSumAvoidingNumber A := by
  classical
  let S : Finset H := Finset.univ.filter fun x : H ↦ (x : G) ∈ A
  obtain ⟨B, hBS, hBsum, hBcard⟩ := exists_isSumAvoidingIn_card_eq S
  rw [← hBcard]
  let B_G : Finset G := B.map ⟨Subtype.val, Subtype.val_injective⟩
  have hBG_card : B_G.card = B.card := Finset.card_map _
  have hBG_sub : B_G ⊆ A := fun g hg ↦ by
    rcases Finset.mem_map.mp hg with ⟨x, hxB, rfl⟩
    exact (Finset.mem_filter.mp (hBS hxB)).2
  have hBG_sum : IsSumAvoidingIn (B_G : Set G) (A : Set G) := by
    intro g₁ hg₁ g₂ hg₂ hne hsum
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hg₁) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hg₂) with ⟨x₂, hx₂, rfl⟩
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hmemS : x₁ + x₂ ∈ (S : Set H) := by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsum⟩
    exact hBsum (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂) hx_ne hmemS
  rw [← hBG_card]
  exact card_le_finsetSumAvoidingNumber hBG_sub hBG_sum

/-- **Theorem 1.5** (`\label{odd}`, `taovu2016.tex:267–272`, `639–750`):
for every natural number `k` and every `ε > 0`, there exists a threshold `B₀ > 0` depending only on
`k` and `ε` such that for every `C₀ ≥ B₀`, every finite additive commutative group `G` whose order
is not divisible by any prime strictly smaller than `C₀`, and every subset `A : Finset G` with
`finsetSumAvoidingNumber A < k`, there exist `0 ≤ m < k` and subgroups `H : Fin m → AddSubgroup G`
such that:
1. `(1 - ε) |H_i| < |A ∩ H_i|` for all `i : Fin m`;
2. `|A \ ⋃_{i=1}^m H_i| ≤ C₀`;
3. if `m + 1 = k` (i.e., `m = k - 1`), then `A ⊆ ⋃_{i=1}^m H_i`. -/
theorem exists_dense_subgroups_of_no_small_prime_divisors (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ {C₀ : ℝ}, B₀ ≤ C₀ →
        ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Finset G),
          finsetSumAvoidingNumber A < k →
          (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → C₀ ≤ (p : ℝ)) →
          ∃ m < k, ∃ H : Fin m → AddSubgroup G,
            (∀ i, (1 - ε) * ((H i : Set G).ncard : ℝ) <
              (((A : Set G) ∩ (H i : Set G)).ncard : ℝ)) ∧
            (((A : Set G) \ ⋃ i, (H i : Set G)).ncard : ℝ) ≤ C₀ ∧
            (m + 1 = k → (A : Set G) ⊆ ⋃ i, (H i : Set G)) := by
  classical
  match k with
  | 0 =>
    exact ⟨1, one_pos, fun _ _ _ _ _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)⟩
  | 1 =>
    refine ⟨1, one_pos, fun {C₀} hC₀ {G} _ _ A hlt _ ↦ ?_⟩
    have hAe : A = ∅ := by
      by_contra hne
      have := one_le_finsetSumAvoidingNumber_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    subst hAe
    refine ⟨0, zero_lt_one, Fin.elim0, fun i ↦ i.elim0, ?_, fun _ ↦ by simp⟩
    simp only [Finset.coe_empty, Set.empty_sdiff, Set.ncard_empty, Nat.cast_zero]
    linarith
  | 2 =>
    refine ⟨3, by positivity, fun {C₀} hC₀ {G} _ _ A hlt hprime ↦ ?_⟩
    rcases (by omega : finsetSumAvoidingNumber A = 0 ∨ finsetSumAvoidingNumber A = 1) with h0 | h1
    · have hAe : A = ∅ := by
        by_contra hne
        have := one_le_finsetSumAvoidingNumber_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      subst hAe
      refine ⟨0, by omega, Fin.elim0, fun i ↦ i.elim0, ?_, fun h ↦ by omega⟩
      simp only [Finset.coe_empty, Set.empty_sdiff, Set.ncard_empty, Nat.cast_zero]
      linarith
    · rw [finsetSumAvoidingNumber_eq_one_iff] at h1
      rcases h1 with ⟨H₀, hAH⟩ | ⟨H₀, hHne, hH2, _⟩ | ⟨b, hAb⟩ | ⟨b, hAb0⟩ | ⟨b, hAb0nb⟩
      · refine ⟨1, by omega, fun _ ↦ H₀, fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
        · have hpos : 0 < ((H₀ : Set G).ncard : ℝ) := by
            have h1le : 1 ≤ (H₀ : Set G).ncard :=
              (Set.ncard_pos (Set.toFinite (H₀ : Set G))).mpr ⟨0, H₀.zero_mem⟩
            exact_mod_cast h1le
          rw [hAH, Set.inter_self]
          nlinarith
        · simp [Set.iUnion_const, hAH]; linarith
        · simp [Set.iUnion_const, hAH]
      · exfalso
        have h2dvd := two_dvd_card_of_nontrivial_two_torsion hHne hH2
        have hp2 := hprime 2 Nat.prime_two h2dvd
        norm_num at hp2; linarith
      · refine ⟨0, by omega, Fin.elim0, fun i ↦ i.elim0, ?_, fun h ↦ by omega⟩
        have hcard : (A : Set G).ncard ≤ 3 := by rw [hAb]; simp
        have hR : ((A : Set G).ncard : ℝ) ≤ 3 := by exact_mod_cast hcard
        simpa using hR.trans hC₀
      · refine ⟨0, by omega, Fin.elim0, fun i ↦ i.elim0, ?_, fun h ↦ by omega⟩
        have hcard : (A : Set G).ncard ≤ 3 := by
          rw [hAb0]; exact (Set.ncard_insert_le b {0}).trans (by simp)
        have hR : ((A : Set G).ncard : ℝ) ≤ 3 := by exact_mod_cast hcard
        simpa using hR.trans hC₀
      · refine ⟨0, by omega, Fin.elim0, fun i ↦ i.elim0, ?_, fun h ↦ by omega⟩
        have hcard : (A : Set G).ncard ≤ 3 := by
          rw [hAb0nb]; exact (Set.ncard_insert_le b {0, -b}).trans
            (Nat.succ_le_succ ((Set.ncard_insert_le 0 {-b}).trans (by simp)))
        have hR : ((A : Set G).ncard : ℝ) ≤ 3 := by exact_mod_cast hcard
        simpa using hR.trans hC₀
  | k' + 3 =>
    set k_prev : ℕ := k' + 2
    have hk_prev : 1 ≤ k_prev := by omega
    obtain ⟨C_main, hC_main_pos, hmain⟩ :=
      exists_covering_subgroups_of_finsetSumAvoidingNumber_le.{u} hk_prev
    obtain ⟨C₁, hC₁_ge1, hdense⟩ :=
      dense_or_small_of_no_small_prime_divisors.{u} (k' + 3) (one_div_pos.mpr hC_main_pos) hε
    let B₀ : ℝ := max (max (C₁ + 2) (C_main + (k_prev : ℝ) + 1)) 3
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ 3)
    refine ⟨B₀, hB₀_pos, fun {C₀} hC₀ {G} _ _ A hlt hprime ↦ ?_⟩
    have hC₀_ge_C₁ : C₁ + 2 ≤ C₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hC₀
    have hC₀_ge_sum : C_main + (k_prev : ℝ) + 1 ≤ C₀ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hC₀
    have hphi_le : finsetSumAvoidingNumber A ≤ k_prev := by omega
    obtain ⟨m₀, hm₀, H₀, _, hsdiff₀, hocc₀, hcov₀⟩ := hmain A hphi_le
    let keep : Finset (Fin m₀) := Finset.univ.filter fun i ↦ 1 < (H₀ i : Set G).ncard
    let m : ℕ := keep.card
    let emb : Fin m ≃ {i : Fin m₀ // i ∈ keep} := (Finset.equivFin keep).symm
    let H : Fin m → AddSubgroup G := fun j ↦ H₀ (emb j).1
    have hm_le_m₀ : m ≤ m₀ := by
      calc keep.card ≤ (Finset.univ : Finset (Fin m₀)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m₀ := Finset.card_fin m₀
    have hm_lt : m < k' + 3 := by omega
    have hsmall_ncard : ∀ i : Fin m₀, i ∉ keep → (H₀ i : Set G).ncard ≤ 1 := by
      intro i hi
      simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    have hlarge_ncard : ∀ j : Fin m, C₀ ≤ ((H j : Set G).ncard : ℝ) := by
      intro j
      have hgt1 : 1 < (H j : Set G).ncard := (Finset.mem_filter.mp (emb j).2).2
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (H j : Set G).ncard ≠ 1)
      have hp_G : p ∣ Fintype.card G := prime_dvd_ncard_dvd_card (H j) hp_dvd
      have hp_ge : C₀ ≤ (p : ℝ) := hprime p hp_prime hp_G
      have hp_le_H : (p : ℝ) ≤ ((H j : Set G).ncard : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) hp_dvd
      exact hp_ge.trans hp_le_H
    refine ⟨m, hm_lt, H, ?_, ?_, ?_⟩
    · intro j
      let Hj := H j
      let _ : Fintype Hj := Fintype.ofFinite Hj
      let _ : DecidableEq G := Classical.decEq G
      let S_j : Finset Hj := Finset.univ.filter fun x : Hj ↦ (x : G) ∈ A
      have hHj_card : (Hj : Set G).ncard = Fintype.card Hj := by
        rw [Set.ncard_eq_toFinset_card']; simp
      have hSj_card : S_j.card = ((A : Set G) ∩ (Hj : Set G)).ncard := by
        have hbij : (S_j.map ⟨Subtype.val, Subtype.val_injective⟩ : Set G) =
            (A : Set G) ∩ (Hj : Set G) := by
          ext g
          simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, SetLike.mem_coe, S_j]
          exact ⟨fun ⟨x, hxA, hxeq⟩ ↦ ⟨hxeq ▸ hxA, hxeq ▸ x.2⟩,
            fun ⟨hgA, hgH⟩ ↦ ⟨⟨g, hgH⟩, hgA, rfl⟩⟩
        rw [← hbij, Set.ncard_coe_finset, Finset.card_map]
      have hphi_Sj : finsetSumAvoidingNumber S_j < k' + 3 :=
        (finsetSumAvoidingNumber_subtype_inter_le A Hj).trans_lt hlt
      have hprime_Hj : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Hj → C₁ ≤ (p : ℝ) := by
        intro p hp hdvd
        have hpG : p ∣ Fintype.card G := prime_dvd_ncard_dvd_card Hj (hHj_card.symm ▸ hdvd)
        linarith [hprime p hp hpG]
      have hcard_ge_C₁ : C₁ ≤ (Fintype.card Hj : ℝ) := by
        rw [← hHj_card]; linarith [hlarge_ncard j]
      have hden_Sj : (1 / C_main) * (Fintype.card Hj : ℝ) ≤ (S_j.card : ℝ) := by
        rw [← hHj_card, hSj_card, one_div_mul_eq_div]
        exact hocc₀ (emb j).1
      have hres := hdense S_j hphi_Sj hprime_Hj hcard_ge_C₁ hden_Sj
      rwa [← hHj_card, hSj_card] at hres
    · have hsdiff_cov :
          ((A : Set G) \ ⋃ j : Fin m, (H j : Set G)) ⊆
          ((A : Set G) \ ⋃ i : Fin m₀, (H₀ i : Set G)) ∪
            ⋃ i ∈ (Finset.univ \ keep : Finset (Fin m₀)), (H₀ i : Set G) := by
        intro x ⟨hxA, hxnotH⟩
        by_cases hxH₀ : x ∈ ⋃ i : Fin m₀, (H₀ i : Set G)
        · rcases Set.mem_iUnion.mp hxH₀ with ⟨i, hxi⟩
          by_cases hikeep : i ∈ keep
          · exfalso
            let j : Fin m := emb.symm ⟨i, hikeep⟩
            have hj_eq : (emb j).1 = i := by simp [j]
            exact hxnotH (Set.mem_iUnion.mpr ⟨j, by simpa [H, hj_eq] using hxi⟩)
          · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hikeep⟩) hxi)
        · exact Or.inl ⟨hxA, hxH₀⟩
      have hdrop_card :
          (⋃ i ∈ (Finset.univ \ keep : Finset (Fin m₀)), (H₀ i : Set G)).ncard ≤ m₀ := by
        have hrec : ∀ s : Finset (Fin m₀), (∀ i ∈ s, i ∉ keep) →
            (⋃ i ∈ s, (H₀ i : Set G)).ncard ≤ s.card := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
            have ha_le : (H₀ a : Set G).ncard ≤ 1 :=
              hsmall_ncard a (hs a (Finset.mem_insert_self a s))
            have hs_le : (⋃ i ∈ s, (H₀ i : Set G)).ncard ≤ s.card :=
              ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
            exact (Set.ncard_union_le _ _).trans (by omega)
        exact (hrec (Finset.univ \ keep) fun i hi ↦ (Finset.mem_sdiff.mp hi).2).trans
          ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin m₀))
      have hfin_rhs : (((A : Set G) \ ⋃ i : Fin m₀, (H₀ i : Set G)) ∪
          ⋃ i ∈ (Finset.univ \ keep : Finset (Fin m₀)), (H₀ i : Set G)).Finite :=
        Set.toFinite _
      have hncard_le : ((A : Set G) \ ⋃ j : Fin m, (H j : Set G)).ncard ≤
          ((A : Set G) \ ⋃ i : Fin m₀, (H₀ i : Set G)).ncard + m₀ :=
        (Set.ncard_le_ncard hsdiff_cov hfin_rhs).trans
          ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hdrop_card _))
      have hR_le : (((A : Set G) \ ⋃ j : Fin m, (H j : Set G)).ncard : ℝ) ≤
          (((A : Set G) \ ⋃ i : Fin m₀, (H₀ i : Set G)).ncard : ℝ) + (m₀ : ℝ) := by
        exact_mod_cast hncard_le
      have hm₀_le_R : (m₀ : ℝ) ≤ (k_prev : ℝ) := by exact_mod_cast hm₀
      linarith
    · intro hm_max
      have hm_eq_prev : m = k_prev := by omega
      have hm₀_eq : m₀ = k_prev := by omega
      have hcard_eq : keep.card = (Finset.univ : Finset (Fin m₀)).card := by
        rw [Finset.card_fin]; dsimp only [m] at hm_eq_prev; omega
      have hkeep_univ : keep = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
      intro x hxA
      rcases Set.mem_iUnion.mp (hcov₀ hm₀_eq hxA) with ⟨i, hxi⟩
      have hikeep : i ∈ keep := hkeep_univ ▸ Finset.mem_univ i
      let j : Fin m := emb.symm ⟨i, hikeep⟩
      have hj_eq : (emb j).1 = i := by simp [j]
      exact Set.mem_iUnion.mpr ⟨j, by simpa [H, hj_eq] using hxi⟩

/-- **Affirmative Resolution of Erdős's Zero-Sum Question Without Small Prime Divisors**
(`taovu2016.tex:274–275`):
for every natural number `k`, there exists a threshold `B₀ > 0` depending only on `k` such that for
every `C₀ ≥ B₀`, every finite additive commutative group `G` whose order has no prime divisor
`< C₀`, and every subset `A : Finset G` satisfying `finsetSumAvoidingNumber A < k` and `C₀ < |A|`,
`A` has density strictly greater than `1 / 2` in some subgroup `H` of `G` and contains two elements
`a₁, a₂ ∈ A ∩ H` with `a₁ + a₂ = 0`. -/
theorem exists_add_eq_zero_of_no_small_prime_divisors (k : ℕ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ {C₀ : ℝ}, B₀ ≤ C₀ →
        ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Finset G),
          finsetSumAvoidingNumber A < k →
          (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → C₀ ≤ (p : ℝ)) →
          C₀ < (A.card : ℝ) →
          ∃ H : AddSubgroup G,
            ((H : Set G).ncard : ℝ) / 2 < (((A : Set G) ∩ (H : Set G)).ncard : ℝ) ∧
            ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ∈ H ∧ a₂ ∈ H ∧ a₁ + a₂ = 0 := by
  obtain ⟨B₀, hB₀, hthm⟩ :=
    exists_dense_subgroups_of_no_small_prime_divisors.{u} k (ε := 1 / 2) (by positivity)
  refine ⟨B₀, hB₀, fun {C₀} hC₀ {G} _ _ A hphi hprime hcard ↦ ?_⟩
  obtain ⟨m, _, H, hdense, hsdiff, _⟩ := hthm hC₀ A hphi hprime
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Set.iUnion_of_empty, Set.sdiff_empty, Set.ncard_coe_finset] at hsdiff
    linarith
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have hhalf : ((H i₀ : Set G).ncard : ℝ) / 2 < (((A : Set G) ∩ (H i₀ : Set G)).ncard : ℝ) := by
    have h := hdense i₀
    linarith
  obtain ⟨a₁, ha₁A, a₂, ha₂A, ha₁H, ha₂H, hsum⟩ :=
    exists_add_eq_zero_mem_subgroup_of_gt_half (Set.toFinite (H i₀ : Set G)) hhalf
  exact ⟨H i₀, hhalf, a₁, ha₁A, a₂, ha₂A, ha₁H, ha₂H, hsum⟩

end Theorem15

/-! ### Non-Vacuity Witnesses on Genuine Finite Abelian Groups -/

section NonVacuity

/-- Joint hypothesis non-vacuity check for Theorem 1.2 (`k = 3`, `G = ZMod 7`, `A = Finset.univ`
with `φ(A) = 1 ≤ 3` and `|A| = 7`). -/
theorem nonvacuous_theorem_1_2 :
    ∃ (G : Type) (_ : AddCommGroup G) (A : Finset G),
      A.Nonempty ∧ finsetSumAvoidingNumber A ≤ 3 := by
  refine ⟨ZMod 7, inferInstance, Finset.univ, Finset.univ_nonempty, ?_⟩
  have hle1 : finsetSumAvoidingNumber (Finset.univ : Finset (ZMod 7)) ≤ 1 := by
    rw [finsetSumAvoidingNumber_le_iff]
    intro B _ hBcard
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    exact ⟨b₁, hb₁, b₂, hb₂, hne, Finset.mem_univ _⟩
  omega

/-- Joint hypothesis non-vacuity check for Theorem 1.5 and its zero-sum corollary:
for every threshold `C₀ > 0`, choosing a prime `p > C₀` via `Nat.exists_infinite_primes` produces
`G = ZMod p` and `A = Finset.univ` simultaneously satisfying `φ(A) < 3`, no prime `< C₀` dividing
`|G| = p`, and `C₀ < |A|`. -/
theorem nonvacuous_theorem_1_5 (C₀ : ℝ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (A : Finset G),
      finsetSumAvoidingNumber A < 3 ∧
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → C₀ ≤ (q : ℝ)) ∧
      C₀ < (A.card : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil C₀ + 2)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt : C₀ < (p : ℝ) := by
    have h1 : C₀ ≤ (Nat.ceil C₀ : ℝ) := Nat.le_ceil C₀
    have h2 : ((Nat.ceil C₀ + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    push_cast at h2; linarith
  refine ⟨ZMod p, inferInstance, inferInstance, Finset.univ, ?_, ?_, ?_⟩
  · have hle1 : finsetSumAvoidingNumber (Finset.univ : Finset (ZMod p)) ≤ 1 := by
      rw [finsetSumAvoidingNumber_le_iff]
      intro B _ hBcard
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      exact ⟨b₁, hb₁, b₂, hb₂, hne, Finset.mem_univ _⟩
    omega
  · intro q hq hdvd
    rw [ZMod.card] at hdvd
    have hqp : p = q := (hp_prime.dvd_iff_eq hq.ne_one).mp hdvd
    subst hqp
    exact hp_gt.le
  · simpa [ZMod.card] using hp_gt

end NonVacuity

end Papers.arxiv_1603_03068

