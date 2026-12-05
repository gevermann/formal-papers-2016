module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.SubspaceDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.4 (Core Elimination of Involved Subspaces) and Closing Theorem 2.5

This module formalizes Proposition 3.4 and the core-upgrade deduction
closing the inductive step of Theorem 2.5 from Section 3 of Terence Tao and Van
Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`), together with the genuine-carrier
counterexample documenting why the intermediate step at `taovu2016.tex:601–603` requires translated
fiber bounds and wandering-sequence avoidance rather than literal vanishing
`|(A \ \tilde A) ∩ n(x + H_I)| = 0`.

## Main declarations

* `Papers.arxiv_1603_03068.exists_nsmul_mem_of_commensurate_le`: bounded-torsion transfer from a
  commensurate supergroup `K' ≥ K` to `K`.
* `Papers.arxiv_1603_03068.isPeriodic_of_isInvolved_of_no_succ`: every `C`-involved subspace of
  codimension `d` (when no codimension-`(d + 1)` subspace is `C`-involved) is periodic.
* `Papers.arxiv_1603_03068.prop_3_4_part_i_of_no_succ_involved`,
  `Papers.arxiv_1603_03068.prop_3_4_part_i`,
  `Papers.arxiv_1603_03068.prop_3_4_part_ii`: Proposition 3.4(i) and (ii).
* `Papers.arxiv_1603_03068.exists_upgraded_subgroups_closing_induction`: upgrading a large
  pairwise-transverse family `H_1, ..., H_{m+1}` to commensurate supergroups `H'_1, ..., H'_{m+1}`
  whose residual set `A \ (H'_1 ∪ ⋯ ∪ H'_{m+1})` is transverse to all cosets of `H'_i` whenever
  large (`taovu2016.tex:632`).
* `Papers.arxiv_1603_03068.errata_prop_3_4_nonzero_residual_inter`: genuine-carrier counterexample
  in `G_n = (ZMod (n + 5))^3` showing `|(A \ \tilde A) ∩ (x + H_1)|` need not vanish (or even be
  `o(|\tilde A|)`) under all standing and local hypotheses at `taovu2016.tex:601–602`.

## Source correspondence

Section 3 of `taovu2016.tex` (`lines 590–633`):
* Proposition 3.4 (`\label{fc-complex}`, `lines 590–630`): `isPeriodic_of_isInvolved_of_no_succ`,
  `prop_3_4_part_i_of_no_succ_involved`, `prop_3_4_part_i`, `prop_3_4_part_ii`.
* Deduction of the `m + 1` case of Theorem 2.5 (`lines 632–633`):
  `exists_upgraded_subgroups_closing_induction`.

## Formalization notes

In the periodicity step of Proposition 3.4 (`taovu2016.tex:601–603`), for `j ∉ I`, `H''_j` need not
be disjoint from `n(x + H_I)` (so `|(A \ \tilde A) ∩ n(x + H_I)|` need not be `0` or even
`o(|\tilde A|)` when `|\tilde A|` is smaller than `|H_j ∩ H_I|`; see
`errata_prop_3_4_nonzero_residual_inter`). However, the codimension-`(d + 1)` induction hypothesis
ensures `|(z + \tilde A) ∩ (A \ \tilde A) ∩ n(x + H_I)| = o(|\tilde A|)` for every `z ∈ G` and
`n ≥ 1` (just as in `lines 614–615`), which yields `Occupies (2^r • x + H_I) \tilde A` for all `r`
via the nonstandard pigeonhole principle and contradicts Lemma 2.6. Proposition 3.4
itself holds without modification.
-/

public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

private lemma ultraReal_const_one {α : Ultrafilter ℕ} : ((1 : ℝ) : UltraReal α) = 1 := rfl

private lemma ultraReal_const_add {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a + b : ℝ) : UltraReal α) = (a : UltraReal α) + (b : UltraReal α) := rfl

private lemma ultraReal_const_mul {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl

private lemma inter_comm_ultraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

private lemma isLittleO_inter_of_inter_eq_empty {α : Ultrafilter ℕ} {G : ℕ → Type u}
    {X Y Z : UltraFinset α G} {M : UltraReal α} (hM : 0 ≤ M) (h : Y ∩ Z = ∅) :
    IsLittleO ((X ∩ Y ∩ Z).rcard) M := by
  have h0 : X ∩ Y ∩ Z = ∅ := by
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_assoc,
      UltraFinset.inf_eq_inter Y Z, h, ← UltraFinset.bot_eq_empty]
    exact inf_bot_eq (a := X)
  rw [h0, UltraFinset.rcard_empty]
  exact isLittleO_zero_left M hM

/-! ### Bounded-Torsion Transfer and Translated Core-Fiber Estimates -/

section CoreFiberBounds

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Pigeonhole bounded-torsion transfer for commensurate subgroups: if `K ≤ K'` are commensurate
internal finite subgroups, then every `g ∈ K'` has a positive standard multiple `m • g ∈ K`. -/
theorem exists_nsmul_mem_of_commensurate_le {K K' : UltraAddSubgroup α G}
    (hle : K ≤ K') (hcomm : Commensurate K.toUltraFinset K'.toUltraFinset)
    {g : UltraAddGroup α G} (hg : g ∈ K') :
    ∃ m : ℕ, 1 ≤ m ∧ m • g ∈ K := by
  obtain ⟨k, _, t, _, _, hcover, _⟩ := exists_coset_cover_of_commensurate_le hle hcomm
  have hmem : ∀ r : Fin (k + 1), ∃ s : Fin k, r.1 • g ∈ UltraAddSubgroup.coset (t s) K := by
    intro r
    have hrg : r.1 • g ∈ K'.toUltraFinset := UltraAddSubgroup.mem_toUltraFinset.mpr (nsmul_mem hg _)
    rw [hcover, UltraFinset.mem_finset_sup] at hrg
    rcases hrg with ⟨s, _, hrs⟩
    exact ⟨s, hrs⟩
  let idx : Fin (k + 1) → Fin k := fun r ↦ (hmem r).choose
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have hwlog : ∀ a b : Fin (k + 1), a < b → idx a = idx b → ∃ m : ℕ, 1 ≤ m ∧ m • g ∈ K := by
    intro a b hab hidx
    have ha := UltraAddSubgroup.mem_coset_iff.mp (hmem a).choose_spec
    have hb := UltraAddSubgroup.mem_coset_iff.mp (hmem b).choose_spec
    change a.1 • g - t (idx a) ∈ K at ha
    change b.1 • g - t (idx b) ∈ K at hb
    rw [← hidx] at hb
    refine ⟨b.1 - a.1, by omega, ?_⟩
    have hdiff : (b.1 - a.1) • g = (b.1 • g - t (idx a)) - (a.1 • g - t (idx a)) := by
      have hsum : (b.1 - a.1) + a.1 = b.1 := Nat.sub_add_cancel hab.le
      calc (b.1 - a.1) • g = ((b.1 - a.1) + a.1) • g - a.1 • g := by
            rw [add_nsmul, add_sub_cancel_right]
        _ = b.1 • g - a.1 • g := by rw [hsum]
        _ = (b.1 • g - t (idx a)) - (a.1 • g - t (idx a)) := by abel
    rw [hdiff]
    exact sub_mem hb ha
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
  · exact hwlog r₁ r₂ hlt' heq
  · exact hwlog r₂ r₁ hgt' heq.symm

private lemma sdiff_residual_le_coreUnion {A C' : UltraFinset α G} :
    A \ (A \ C') ≤ C' := by
  rw [UltraFinset.le_iff_subset]
  intro z hz
  rw [UltraFinset.mem_sdiff, UltraFinset.mem_sdiff] at hz
  by_contra hnot
  exact hz.2 ⟨hz.1, hnot⟩

private lemma isLittleO_inter_sdiff_of_forall_core {m : ℕ}
    {H'' : Fin (m + 1) → UltraAddSubgroup α G} {A A' X Y : UltraFinset α G} {M : UltraReal α}
    (hM : 0 ≤ M) (hA' : A' = A \ coreUnion H'')
    (h : ∀ j : Fin (m + 1), IsLittleO ((X ∩ (H'' j).toUltraFinset ∩ Y).rcard) M) :
    IsLittleO ((X ∩ (A \ A') ∩ Y).rcard) M := by
  have hcov : X ∩ (A \ A') ∩ Y ≤ Finset.univ.sup fun j ↦ X ∩ (H'' j).toUltraFinset ∩ Y := by
    rw [UltraFinset.le_iff_subset]
    intro w hw
    rw [UltraFinset.mem_inter, UltraFinset.mem_inter] at hw
    have hwC : w ∈ coreUnion H'' := by
      have hle : A \ A' ≤ coreUnion H'' := hA' ▸ sdiff_residual_le_coreUnion
      exact UltraFinset.le_iff_subset.mp hle w hw.1.2
    rcases mem_coreUnion_iff.mp hwC with ⟨j, hwj⟩
    rw [UltraFinset.mem_finset_sup]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [UltraFinset.mem_inter, UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset]
    exact ⟨⟨hw.1.1, hwj⟩, hw.2⟩
  have hsum : (X ∩ (A \ A') ∩ Y).rcard ≤
      ∑ j : Fin (m + 1), (X ∩ (H'' j).toUltraFinset ∩ Y).rcard :=
    (UltraFinset.rcard_mono hcov).trans (UltraFinset.rcard_finset_sup_le _ _)
  exact (IsLittleO.sum Finset.univ hM fun j _ ↦ h j).mono
    (UltraFinset.rcard_nonneg _) hsum le_rfl

private lemma core_inter_nsmul_coset_eq_empty_of_isAperiodic {m : ℕ}
    {H H'' : Fin (m + 1) → UltraAddSubgroup α G} (hH'' : IsCoreTuple H H'')
    {S : Subspace m α G} (hI : S.indices.Nonempty) (hap : S.IsAperiodic H)
    {j : Fin (m + 1)} (hj : j ∈ S.indices) {n : ℕ} (hn : 1 ≤ n) :
    (H'' j).toUltraFinset ∩
        UltraAddSubgroup.coset (n • S.base) (interSubgroup H S.indices hI) = ∅ := by
  rw [isCoreTuple_def] at hH''
  ext w
  simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset,
    UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
  intro hwH'' hwcoset
  have hwHj : w - n • S.base ∈ H'' j := by
    have hle : interSubgroup H S.indices hI ≤ H'' j :=
      (interSubgroup_le hI hj).trans (hH'' j).1
    exact UltraAddSubgroup.le_iff_subset.mp hle _ hwcoset
  have hnx : n • S.base ∈ H'' j := by
    have hsub : n • S.base = w - (w - n • S.base) := by abel
    exact hsub ▸ sub_mem hwH'' hwHj
  obtain ⟨k, hk, hknx⟩ := exists_nsmul_mem_of_commensurate_le (hH'' j).1 (hH'' j).2 hnx
  rw [← mul_nsmul] at hknx
  exact (Subspace.isAperiodic_iff H S).mp hap j hj (n * k) (Nat.mul_pos hn hk) hknx

private lemma core_inter_sum_coset_eq_empty_of_captures_aperiodic {m : ℕ}
    {H H'' : Fin (m + 1) → UltraAddSubgroup α G} (hH'' : IsCoreTuple H H'')
    {S₀ : Subspace m α G} (hap : S₀.IsAperiodic H)
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty) {x₁ x₂ : UltraAddGroup α G}
    (hcap₁ : S₀.Captures H ⟨x₁, I⟩) (hcap₂ : S₀.Captures H ⟨x₂, I⟩)
    {j : Fin (m + 1)} (hj : j ∈ S₀.indices) :
    (H'' j).toUltraFinset ∩ UltraAddSubgroup.coset (x₁ + x₂) (interSubgroup H I hI) = ∅ := by
  rw [isCoreTuple_def] at hH''
  rw [Subspace.captures_def] at hcap₁ hcap₂
  ext w
  simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset,
    UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
  intro hwH'' hwcoset
  have hjI : j ∈ I := hcap₁.1 hj
  have hle : interSubgroup H I hI ≤ H'' j := (interSubgroup_le hI hjI).trans (hH'' j).1
  have hw_diff : w - (x₁ + x₂) ∈ H'' j := UltraAddSubgroup.le_iff_subset.mp hle _ hwcoset
  have hx₁ : x₁ - S₀.base ∈ H'' j :=
    UltraAddSubgroup.le_iff_subset.mp (hH'' j).1 _ (hcap₁.2 j hj)
  have hx₂ : x₂ - S₀.base ∈ H'' j :=
    UltraAddSubgroup.le_iff_subset.mp (hH'' j).1 _ (hcap₂.2 j hj)
  have h2y : 2 • S₀.base ∈ H'' j := by
    have heq : 2 • S₀.base = w - (w - (x₁ + x₂)) - ((x₁ - S₀.base) + (x₂ - S₀.base)) := by
      rw [two_nsmul]
      abel
    rw [heq]
    exact sub_mem (sub_mem hwH'' hw_diff) (add_mem hx₁ hx₂)
  obtain ⟨k, hk, hk2y⟩ := exists_nsmul_mem_of_commensurate_le (hH'' j).1 (hH'' j).2 h2y
  rw [← mul_nsmul] at hk2y
  exact (Subspace.isAperiodic_iff H S₀).mp hap j hj (2 * k) (by omega) hk2y

private lemma isLittleO_vadd_inter_core_coset_of_notMem {m : ℕ}
    {H H'' : Fin (m + 1) → UltraAddSubgroup α G} (hH'' : IsCoreTuple H H'')
    {A C A' : UltraFinset α G} (hres : IsCoreResidual H A C A') (hlarge : IsLarge A')
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty)
    (hno_succ : ∀ W : Subspace m α G, W.codim = I.card + 1 → ¬ IsInvolved H A C W)
    {j : Fin (m + 1)} (hj : j ∉ I) (u z : UltraAddGroup α G) :
    IsLittleO
      (((z +ᵥ A') ∩ (H'' j).toUltraFinset ∩
          UltraAddSubgroup.coset u (interSubgroup H I hI)).rcard)
      A'.rcard := by
  rw [isCoreTuple_def] at hH''
  obtain ⟨k_j, _, t, _, _, hcover, _⟩ :=
    exists_coset_cover_of_commensurate_le (hH'' j).1 (hH'' j).2
  let K_I := interSubgroup H I hI
  have hcov : (z +ᵥ A') ∩ (H'' j).toUltraFinset ∩ UltraAddSubgroup.coset u K_I ≤
      Finset.univ.sup fun s : Fin k_j ↦
        (z +ᵥ A') ∩ (UltraAddSubgroup.coset (t s) (H j) ∩ UltraAddSubgroup.coset u K_I) := by
    rw [UltraFinset.le_iff_subset]
    intro y hy
    rw [UltraFinset.mem_inter, UltraFinset.mem_inter, hcover, UltraFinset.mem_finset_sup] at hy
    rcases hy with ⟨⟨hyz, s, _, hys⟩, hyu⟩
    rw [UltraFinset.mem_finset_sup]
    exact ⟨s, Finset.mem_univ s,
      (UltraFinset.mem_inter y _ _).mpr ⟨hyz, (UltraFinset.mem_inter y _ _).mpr ⟨hys, hyu⟩⟩⟩
  have hsum_le : ((z +ᵥ A') ∩ (H'' j).toUltraFinset ∩ UltraAddSubgroup.coset u K_I).rcard ≤
      ∑ s : Fin k_j,
        ((z +ᵥ A') ∩ (UltraAddSubgroup.coset (t s) (H j) ∩ UltraAddSubgroup.coset u K_I)).rcard :=
    (UltraFinset.rcard_mono hcov).trans (UltraFinset.rcard_finset_sup_le _ _)
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin k_j)),
      IsLittleO
        (((z +ᵥ A') ∩ (UltraAddSubgroup.coset (t s) (H j) ∩ UltraAddSubgroup.coset u K_I)).rcard)
        A'.rcard := by
    intro s _
    rcases coset_inter_coset_eq_empty_or_coset_inf (t s) u (H j) K_I with hempty | ⟨w, _, hw_eq⟩
    · have h0 : (z +ᵥ A') ∩ (UltraAddSubgroup.coset (t s) (H j) ∩ UltraAddSubgroup.coset u K_I) =
          ∅ := by
        rw [hempty]
        ext y
        simp only [UltraFinset.mem_inter, UltraFinset.mem_empty_iff, and_false]
      rw [h0, UltraFinset.rcard_empty]
      exact isLittleO_zero_left A'.rcard (UltraFinset.rcard_nonneg A')
    · rw [hw_eq]
      let hins : (insert j I).Nonempty := Finset.insert_nonempty j I
      have hinf_eq : H j ⊓ K_I = interSubgroup H (insert j I) hins :=
        (interSubgroup_insert H j hI).symm
      rw [hinf_eq]
      let W : Subspace m α G := ⟨w - z, insert j I⟩
      have hW_codim : W.codim = I.card + 1 := by
        rw [Subspace.codim_def]
        exact Finset.card_insert_of_notMem hj
      have hW_not_inv := hno_succ W hW_codim
      rw [isInvolved_def] at hW_not_inv
      have hW_avoids : Avoids (W.toUltraFinset H hins) A' := by
        by_contra hnot
        exact hW_not_inv ⟨hins, A', hres, hlarge, (occupies_iff_not_avoids _ _).mpr hnot⟩
      have hvadd_eq : (-z) +ᵥ ((z +ᵥ A') ∩
          UltraAddSubgroup.coset w (interSubgroup H (insert j I) hins)) =
          W.toUltraFinset H hins ∩ A' := by
        rw [Subspace.toUltraFinset_def]
        ext y
        simp only [UltraFinset.mem_vadd_iff, UltraFinset.mem_inter,
          UltraAddSubgroup.mem_coset_iff, W]
        constructor
        · rintro ⟨hyA, hyW⟩
          have h₁ : y - (-z) - z = y := by abel
          have h₂ : y - (w - z) = y - (-z) - w := by abel
          exact ⟨h₂ ▸ hyW, h₁ ▸ hyA⟩
        · rintro ⟨hyW, hyA⟩
          have h₁ : y - (-z) - z = y := by abel
          have h₂ : y - (-z) - w = y - (w - z) := by abel
          exact ⟨h₁.symm ▸ hyA, h₂.symm ▸ hyW⟩
      have hrcard_eq : ((z +ᵥ A') ∩
          UltraAddSubgroup.coset w (interSubgroup H (insert j I) hins)).rcard =
          (W.toUltraFinset H hins ∩ A').rcard := by
        rw [← hvadd_eq, UltraFinset.rcard_vadd]
      rw [hrcard_eq]
      exact (avoids_iff _ _).mp hW_avoids
  exact (IsLittleO.sum Finset.univ (UltraFinset.rcard_nonneg _) hterm).mono
    (UltraFinset.rcard_nonneg _) hsum_le le_rfl

private lemma pairCount_le_inter_add_local {S₁ S₂ B₁ B₂ A : UltraFinset α G}
    (h₁ : S₁ ≤ B₁) (h₂ : S₂ ≤ B₂) :
    UltraFinset.pairCount S₁ S₂ A ≤ UltraFinset.pairCount S₁ S₂ (A ∩ (B₁ + B₂)) := by
  induction S₁ using UltraFinset.ind with | _ S₁ => ?_
  induction S₂ using UltraFinset.ind with | _ S₂ => ?_
  induction B₁ using UltraFinset.ind with | _ B₁ => ?_
  induction B₂ using UltraFinset.ind with | _ B₂ => ?_
  induction A using UltraFinset.ind with | _ A => ?_
  rw [UltraFinset.mk_add, UltraFinset.mk_inter, UltraFinset.pairCount_mk,
    UltraFinset.pairCount_mk, Filter.Germ.coe_le]
  refine (h₁.and h₂).mono fun n ⟨h1n, h2n⟩ ↦ ?_
  classical
  dsimp only
  rw [UltraFinset.finsetPairCount_eq_sum, UltraFinset.finsetPairCount_eq_sum]
  refine Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.card_le_card fun z hz ↦ ?_
  rw [Finset.mem_inter, Finset.mem_vadd_finset] at hz
  rcases hz with ⟨⟨a₂, ha₂, rfl⟩, hzA⟩
  rw [Finset.mem_inter, Finset.mem_vadd_finset]
  refine ⟨⟨a₂, ha₂, rfl⟩, ?_⟩
  convert Finset.mem_inter.mpr ⟨hzA,
    (by simpa [vadd_eq_add] using Finset.add_mem_add (h1n ha₁) (h2n ha₂))⟩

/-- Key periodicity step of Proposition 3.4 (`taovu2016.tex:601–603`): if `A` is somewhat sum-closed
and `C` has no `C`-involved subspaces of codimension `S.codim + 1`, then every `C`-involved subspace
`S` is periodic. -/
theorem isPeriodic_of_isInvolved_of_no_succ {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H : Fin (m + 1) → UltraAddSubgroup α G}
    {C : UltraFinset α G} {S : Subspace m α G}
    (hno_succ : ∀ W : Subspace m α G, W.codim = S.codim + 1 → ¬ IsInvolved H A C W)
    (hinv : IsInvolved H A C S) : S.IsPeriodic H := by
  by_contra hap_not
  have hap : S.IsAperiodic H := by rwa [Subspace.isAperiodic_def]
  rw [isInvolved_def] at hinv
  rcases hinv with ⟨hI, tildeA, hres, hlarge, hocc₀⟩
  have htildeA_subA : tildeA ≤ A := hres.le_self
  have hres_copy := hres
  rw [isCoreResidual_def] at hres_copy
  rcases hres_copy with ⟨C'', hC''_core, _, htildeA_eq⟩
  rw [isCore_def] at hC''_core
  rcases hC''_core with ⟨H'', hH'', rfl⟩
  let K_I := interSubgroup H S.indices hI
  have hno_succ' : ∀ W : Subspace m α G, W.codim = S.indices.card + 1 → ¬ IsInvolved H A C W := by
    rwa [← Subspace.codim_def]
  have hfiber_n : ∀ n : ℕ, 1 ≤ n → ∀ z : UltraAddGroup α G,
      IsLittleO
        (((z +ᵥ tildeA) ∩ (A \ tildeA) ∩ UltraAddSubgroup.coset (n • S.base) K_I).rcard)
        tildeA.rcard := by
    intro n hn z
    refine isLittleO_inter_sdiff_of_forall_core (UltraFinset.rcard_nonneg _) htildeA_eq fun j ↦ ?_
    by_cases hj : j ∈ S.indices
    · exact isLittleO_inter_of_inter_eq_empty (UltraFinset.rcard_nonneg _)
        (core_inter_nsmul_coset_eq_empty_of_isAperiodic hH'' hI hap hj hn)
    · exact isLittleO_vadd_inter_core_coset_of_notMem hH'' hres hlarge hI hno_succ' hj
        (n • S.base) z
  let B : ℕ → UltraFinset α G := fun r ↦ UltraAddSubgroup.coset ((2 ^ r) • S.base) K_I
  have hocc_all : ∀ r : ℕ, Occupies (B r) tildeA := by
    intro r
    induction r with
    | zero =>
      dsimp only [B]
      rw [pow_zero, one_nsmul]
      rwa [Subspace.toUltraFinset_def] at hocc₀
    | succ r ih =>
      let T := B r ∩ tildeA
      have hT_comp : HasComparableSize T tildeA := ih.hasComparableSize_inter
      have hT_large : IsLarge T := ih.isLarge_inter hlarge
      have hT_sub_tildeA : T ≤ tildeA := by
        dsimp only [T]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
      have hT_subA : T ≤ A := hT_sub_tildeA.trans htildeA_subA
      have hT_subB : T ≤ B r := by
        dsimp only [T]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_left
      obtain ⟨c₀, hc₀, hpc_low⟩ :=
        exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed hA hT_subA hT_large
      have hB_add : B r + B r = B (r + 1) := by
        dsimp only [B]
        rw [UltraAddSubgroup.coset_add_coset, ← add_nsmul, ← Nat.mul_two, ← pow_succ]
      have hcov_AB : A ∩ B (r + 1) ≤ (B (r + 1) ∩ tildeA) ∪ ((A \ tildeA) ∩ B (r + 1)) := by
        rw [UltraFinset.le_iff_subset]
        intro w hw
        rw [UltraFinset.mem_inter] at hw
        by_cases hwt : w ∈ tildeA
        · exact (UltraFinset.mem_union w _ _).mpr
            (Or.inl ((UltraFinset.mem_inter w _ _).mpr ⟨hw.2, hwt⟩))
        · refine (UltraFinset.mem_union w _ _).mpr (Or.inr ?_)
          rw [UltraFinset.mem_inter, UltraFinset.mem_sdiff]
          exact ⟨⟨hw.1, hwt⟩, hw.2⟩
      have hpc_split : UltraFinset.pairCount T T A ≤
          UltraFinset.pairCount T T (B (r + 1) ∩ tildeA) +
            UltraFinset.pairCount T T ((A \ tildeA) ∩ B (r + 1)) := by
        calc UltraFinset.pairCount T T A
            ≤ UltraFinset.pairCount T T (A ∩ (B r + B r)) :=
              pairCount_le_inter_add_local hT_subB hT_subB
          _ = UltraFinset.pairCount T T (A ∩ B (r + 1)) := by rw [hB_add]
          _ ≤ UltraFinset.pairCount T T ((B (r + 1) ∩ tildeA) ∪ ((A \ tildeA) ∩ B (r + 1))) :=
              UltraFinset.pairCount_mono le_rfl le_rfl hcov_AB
          _ ≤ _ := UltraFinset.pairCount_union_le _ _ _ _
      have hpc_rem_o : IsLittleO
          (UltraNat.toUltraReal (UltraFinset.pairCount T T ((A \ tildeA) ∩ B (r + 1))))
          (T.rcard * T.rcard) := by
        refine isLittleO_pairCount_of_forall_left_fiber fun a₁ _ ↦ ?_
        have hsub_fib : (a₁ +ᵥ T) ∩ ((A \ tildeA) ∩ B (r + 1)) ≤
            (a₁ +ᵥ tildeA) ∩ (A \ tildeA) ∩ B (r + 1) := by
          rw [UltraFinset.le_iff_subset]
          intro w hw
          rw [UltraFinset.mem_inter, UltraFinset.mem_inter] at hw
          rw [UltraFinset.mem_inter, UltraFinset.mem_inter]
          exact ⟨⟨UltraFinset.le_iff_subset.mp (UltraFinset.vadd_mono a₁ hT_sub_tildeA) w hw.1,
            hw.2.1⟩, hw.2.2⟩
        have ho₁ := (hfiber_n (2 ^ (r + 1)) Nat.one_le_two_pow a₁).mono
          (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hsub_fib) le_rfl
        exact ho₁.trans_isBigO hT_comp.2
      have hpc_rem_le := hpc_rem_o (c₀ / 2) (half_pos hc₀)
      rw [UltraNat.toUltraReal_abs] at hpc_rem_le
      have hpc_main_upper : UltraNat.toUltraReal (UltraFinset.pairCount T T (B (r + 1) ∩ tildeA)) ≤
          (B (r + 1) ∩ tildeA).rcard * T.rcard := by
        rw [UltraFinset.rcard_def, UltraFinset.rcard_def, ← UltraNat.toUltraReal_mul,
          UltraNat.toUltraReal_le_iff]
        exact UltraFinset.pairCount_le_target_mul_left _ _ _
      have hsplit_real : UltraNat.toUltraReal (UltraFinset.pairCount T T A) ≤
          (B (r + 1) ∩ tildeA).rcard * T.rcard +
            ((c₀ / 2 : ℝ) : UltraReal α) * (T.rcard * T.rcard) := by
        have h1 := UltraNat.toUltraReal_le_iff.mpr hpc_split
        rw [UltraNat.toUltraReal_add] at h1
        exact h1.trans (add_le_add hpc_main_upper hpc_rem_le)
      have hhalf_le : ((c₀ / 2 : ℝ) : UltraReal α) * (T.rcard * T.rcard) ≤
          (B (r + 1) ∩ tildeA).rcard * T.rcard := by
        have hsum_eq : (c₀ : UltraReal α) * (T.rcard * T.rcard) =
            ((c₀ / 2 : ℝ) : UltraReal α) * (T.rcard * T.rcard) +
              ((c₀ / 2 : ℝ) : UltraReal α) * (T.rcard * T.rcard) := by
          rw [← add_mul, ← ultraReal_const_add]
          congr 2
          ring
        have hcomb := hpc_low.trans hsplit_real
        rw [hsum_eq] at hcomb
        exact le_of_add_le_add_right hcomb
      have hstep : ((c₀ / 2 : ℝ) : UltraReal α) * T.rcard ≤ (B (r + 1) ∩ tildeA).rcard := by
        have hmul : (((c₀ / 2 : ℝ) : UltraReal α) * T.rcard) * T.rcard ≤
            (B (r + 1) ∩ tildeA).rcard * T.rcard :=
          (mul_assoc _ _ _).trans_le hhalf_le
        exact le_of_mul_le_mul_right hmul hT_large.rcard_pos
      rcases (occupies_iff_exists_pos_mul_le (B r) tildeA).mp ih with ⟨_, c_r, hc_r, hcr_le⟩
      rw [occupies_iff_exists_pos_mul_le]
      refine ⟨hlarge.ne_empty, (c₀ / 2) * c_r, mul_pos (half_pos hc₀) hc_r, ?_⟩
      calc (((c₀ / 2) * c_r : ℝ) : UltraReal α) * tildeA.rcard
          = ((c₀ / 2 : ℝ) : UltraReal α) * ((c_r : UltraReal α) * tildeA.rcard) := by
            rw [ultraReal_const_mul, mul_assoc]
        _ ≤ ((c₀ / 2 : ℝ) : UltraReal α) * T.rcard :=
            mul_le_mul_of_nonneg_left hcr_le (Filter.Germ.const_le (half_pos hc₀).le)
        _ ≤ (B (r + 1) ∩ tildeA).rcard := hstep
  have hB_eq : B = fun r ↦ UltraFinset.iterSumset (2 ^ r) (S.toUltraFinset H hI) := by
    ext r y
    rw [Subspace.toUltraFinset_def, iterSumset_coset Nat.one_le_two_pow]
  have hB_wand : IsWanderingSeq B := by
    rw [hB_eq]
    exact (S.hasWanderingProperty_of_isAperiodic hI hap).isWanderingSeq_two_pow
  have htrick : ∀ r : ℕ, ∃ M₀ : ℕ, ∀ m_idx : ℕ, M₀ ≤ m_idx → ∀ z : UltraAddGroup α G,
      IsLittleO (((z +ᵥ tildeA) ∩ (A \ tildeA) ∩ (B r + B m_idx)).rcard) tildeA.rcard := by
    intro r
    refine ⟨0, fun m_idx _ z ↦ ?_⟩
    have hadd : B r + B m_idx = UltraAddSubgroup.coset ((2 ^ r + 2 ^ m_idx) • S.base) K_I := by
      dsimp only [B]
      rw [UltraAddSubgroup.coset_add_coset, add_nsmul]
    rw [hadd]
    exact hfiber_n (2 ^ r + 2 ^ m_idx) (Nat.le_add_right_of_le Nat.one_le_two_pow) z
  obtain ⟨r, hr_av⟩ := exists_avoids_of_isWanderingSeq hA hB_wand
    (fun _ ↦ htildeA_subA) (fun _ ↦ hlarge) htrick
  exact (occupies_iff_not_avoids _ _).mp (hocc_all r) hr_av

end CoreFiberBounds

/-! ### Proposition 3.4 and Upgrading Cores for Theorem 2.5 -/

section Proposition34

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private structure InvolvedSubspaceStep {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    (A C : UltraFinset α G) (S₀ : Subspace m α G) (I : Finset (Fin (m + 1))) (hI : I.Nonempty) where
  x : UltraAddGroup α G
  H'' : Fin (m + 1) → UltraAddSubgroup α G
  hcap : S₀.Captures H ⟨x, I⟩
  hcore : IsCoreTuple H H''
  hres : IsCoreResidual H A C (A \ coreUnion H'')
  hlarge : IsLarge (A \ coreUnion H'')
  hocc : Occupies (UltraAddSubgroup.coset x (interSubgroup H I hI)) (A \ coreUnion H'')

private noncomputable def badSubspacesForItemAndIndex {m : ℕ}
    (H : Fin (m + 1) → UltraAddSubgroup α G) {A C : UltraFinset α G}
    {S₀ : Subspace m α G} {I : Finset (Fin (m + 1))} {hI : I.Nonempty}
    (item : InvolvedSubspaceStep H A C S₀ I hI) (j : Fin (m + 1)) :
    List (Subspace m α G) := by
  classical
  have hj_core := (isCoreTuple_def H item.H'').mp item.hcore j
  let cov := exists_coset_cover_of_commensurate_le hj_core.1 hj_core.2
  let k_j := cov.choose
  let t_j : Fin k_j → UltraAddGroup α G := cov.choose_spec.2.choose
  exact (List.finRange k_j).flatMap fun s ↦
    if he : ∃ w : UltraAddGroup α G, w - (-item.x + t_j s) ∈ H j ∧ S₀.Mem H w then
      [⟨he.choose, insert j S₀.indices⟩]
    else
      []

private lemma badSubspacesForItemAndIndex_codim_and_captures {m : ℕ}
    {H : Fin (m + 1) → UltraAddSubgroup α G} {A C : UltraFinset α G}
    {S₀ : Subspace m α G} {I : Finset (Fin (m + 1))} {hI : I.Nonempty}
    (item : InvolvedSubspaceStep H A C S₀ I hI) {j : Fin (m + 1)} (hj : j ∉ S₀.indices)
    {W : Subspace m α G} (hW : W ∈ badSubspacesForItemAndIndex H item j) :
    W.codim = S₀.codim + 1 ∧ S₀.Captures H W := by
  classical
  unfold badSubspacesForItemAndIndex at hW
  rw [List.mem_flatMap] at hW
  rcases hW with ⟨s, _, hs⟩
  split_ifs at hs with he
  · rw [List.mem_singleton] at hs
    subst hs
    refine ⟨?_, ?_⟩
    · rw [Subspace.codim_def, Subspace.codim_def]
      exact Finset.card_insert_of_notMem hj
    · rw [Subspace.captures_def]
      exact ⟨Finset.subset_insert j S₀.indices,
        (Subspace.mem_iff H he.choose S₀).mp he.choose_spec.2⟩
  · simp at hs

private lemma core_inter_sum_eq_empty_of_avoids_badSubspaces {m : ℕ}
    {H : Fin (m + 1) → UltraAddSubgroup α G} {A C : UltraFinset α G}
    {S₀ : Subspace m α G} {I : Finset (Fin (m + 1))} {hI : I.Nonempty} (hJI : S₀.indices ⊆ I)
    (item : InvolvedSubspaceStep H A C S₀ I hI) {j : Fin (m + 1)} (hjI : j ∈ I)
    {x_new : UltraAddGroup α G} (hcap_new : S₀.Captures H ⟨x_new, I⟩)
    (havoid : ∀ W ∈ badSubspacesForItemAndIndex H item j, ¬ W.Captures H ⟨x_new, I⟩) :
    (item.H'' j).toUltraFinset ∩
        UltraAddSubgroup.coset (item.x + x_new) (interSubgroup H I hI) = ∅ := by
  classical
  have hj_core := (isCoreTuple_def H item.H'').mp item.hcore j
  let cov := exists_coset_cover_of_commensurate_le hj_core.1 hj_core.2
  let k_j := cov.choose
  let t_j : Fin k_j → UltraAddGroup α G := cov.choose_spec.2.choose
  have hcover : (item.H'' j).toUltraFinset =
      Finset.univ.sup fun s : Fin k_j ↦ UltraAddSubgroup.coset (t_j s) (H j) :=
    cov.choose_spec.2.choose_spec.2.2.1
  ext u
  simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset,
    UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
  intro huH'' hucoset
  have hle : interSubgroup H I hI ≤ item.H'' j := (interSubgroup_le hI hjI).trans hj_core.1
  have hsum_mem : item.x + x_new ∈ (item.H'' j).toUltraFinset := by
    rw [UltraAddSubgroup.mem_toUltraFinset]
    have hdiff : item.x + x_new = u - (u - (item.x + x_new)) := by abel
    rw [hdiff]
    exact sub_mem huH'' (UltraAddSubgroup.le_iff_subset.mp hle _ hucoset)
  rw [hcover, UltraFinset.mem_finset_sup] at hsum_mem
  rcases hsum_mem with ⟨s, _, hs_coset⟩
  rw [UltraAddSubgroup.mem_coset_iff] at hs_coset
  have hx_shift : x_new - (-item.x + t_j s) ∈ H j := by
    have heq : x_new - (-item.x + t_j s) = (item.x + x_new) - t_j s := by abel
    rwa [heq]
  have hx_memS₀ : S₀.Mem H x_new :=
    (Subspace.mem_iff H x_new S₀).mpr ((Subspace.captures_def H S₀ ⟨x_new, I⟩).mp hcap_new).2
  have he : ∃ w : UltraAddGroup α G, w - (-item.x + t_j s) ∈ H j ∧ S₀.Mem H w :=
    ⟨x_new, hx_shift, hx_memS₀⟩
  let W : Subspace m α G := ⟨he.choose, insert j S₀.indices⟩
  have hW_mem : W ∈ badSubspacesForItemAndIndex H item j := by
    unfold badSubspacesForItemAndIndex
    rw [List.mem_flatMap]
    refine ⟨s, List.mem_finRange s, ?_⟩
    change W ∈ (if h : ∃ w : UltraAddGroup α G, w - (-item.x + t_j s) ∈ H j ∧ S₀.Mem H w then
      [⟨h.choose, insert j S₀.indices⟩] else [])
    simp only [he, dite_true, List.mem_singleton, W]
  apply havoid W hW_mem
  rw [Subspace.captures_def]
  refine ⟨Finset.insert_subset hjI hJI, fun l hl ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | hlS₀
  · have hw_shift := he.choose_spec.1
    have hdiff : x_new - he.choose =
        (x_new - (-item.x + t_j s)) - (he.choose - (-item.x + t_j s)) := by abel
    rw [hdiff]
    exact sub_mem hx_shift hw_shift
  · have hw_S₀ := (Subspace.mem_iff H he.choose S₀).mp he.choose_spec.2 l hlS₀
    have hx_S₀ := (Subspace.mem_iff H x_new S₀).mp hx_memS₀ l hlS₀
    have hdiff : x_new - he.choose = (x_new - S₀.base) - (he.choose - S₀.base) := by abel
    rw [hdiff]
    exact sub_mem hx_S₀ hw_S₀

private noncomputable def badSubspacesForItem {m : ℕ}
    (H : Fin (m + 1) → UltraAddSubgroup α G) {A C : UltraFinset α G}
    {S₀ : Subspace m α G} {I : Finset (Fin (m + 1))} {hI : I.Nonempty}
    (i₀ : Fin (m + 1)) (item : InvolvedSubspaceStep H A C S₀ I hI) :
    List (Subspace m α G) := by
  classical
  exact ⟨item.x, insert i₀ S₀.indices⟩ ::
    ((I \ S₀.indices).toList.flatMap fun j ↦ badSubspacesForItemAndIndex H item j)

private lemma badSubspacesForItem_codim_and_captures {m : ℕ}
    {H : Fin (m + 1) → UltraAddSubgroup α G} {A C : UltraFinset α G}
    {S₀ : Subspace m α G} {I : Finset (Fin (m + 1))} {hI : I.Nonempty}
    {i₀ : Fin (m + 1)} (hi₀ : i₀ ∉ S₀.indices)
    (item : InvolvedSubspaceStep H A C S₀ I hI)
    {W : Subspace m α G} (hW : W ∈ badSubspacesForItem H i₀ item) :
    W.codim = S₀.codim + 1 ∧ S₀.Captures H W := by
  classical
  unfold badSubspacesForItem at hW
  rcases List.mem_cons.mp hW with rfl | hrest
  · refine ⟨?_, ?_⟩
    · rw [Subspace.codim_def, Subspace.codim_def]
      exact Finset.card_insert_of_notMem hi₀
    · rw [Subspace.captures_def]
      exact ⟨Finset.subset_insert i₀ S₀.indices, ((Subspace.captures_def H S₀ _).mp item.hcap).2⟩
  · rw [List.mem_flatMap] at hrest
    rcases hrest with ⟨j, hj_mem, hjW⟩
    rw [Finset.mem_toList, Finset.mem_sdiff] at hj_mem
    exact badSubspacesForItemAndIndex_codim_and_captures item hj_mem.2 hjW

private lemma disjoint_and_fiber_of_avoids_badSubspacesForItem {m : ℕ}
    {H : Fin (m + 1) → UltraAddSubgroup α G} {A C : UltraFinset α G}
    {S₀ : Subspace m α G} (hap : S₀.IsAperiodic H)
    {I : Finset (Fin (m + 1))} {hI : I.Nonempty} (hJI : S₀.indices ⊆ I)
    (hno_succ : ∀ W : Subspace m α G, W.codim = I.card + 1 → ¬ IsInvolved H A C W)
    {i₀ : Fin (m + 1)} (hi₀I : i₀ ∈ I)
    (item : InvolvedSubspaceStep H A C S₀ I hI)
    {x_new : UltraAddGroup α G} (hcap_new : S₀.Captures H ⟨x_new, I⟩)
    (havoid : ∀ W ∈ badSubspacesForItem H i₀ item, ¬ W.Captures H ⟨x_new, I⟩) :
    UltraAddSubgroup.coset item.x (interSubgroup H I hI) ∩
        UltraAddSubgroup.coset x_new (interSubgroup H I hI) = ∅ ∧
      ∀ z : UltraAddGroup α G,
        IsLittleO
          (((z +ᵥ (A \ coreUnion item.H'')) ∩ (A \ (A \ coreUnion item.H'')) ∩
              (UltraAddSubgroup.coset item.x (interSubgroup H I hI) +
                UltraAddSubgroup.coset x_new (interSubgroup H I hI))).rcard)
          (A \ coreUnion item.H'').rcard := by
  classical
  let K_I := interSubgroup H I hI
  refine ⟨?_, ?_⟩
  · ext u
    simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff,
      iff_false, not_and]
    intro hu₁ hu₂
    have hdiff_mem : x_new - item.x ∈ K_I := by
      have heq : x_new - item.x = (u - item.x) - (u - x_new) := by abel
      exact heq ▸ sub_mem hu₁ hu₂
    have hhead : ¬ (⟨item.x, insert i₀ S₀.indices⟩ : Subspace m α G).Captures H ⟨x_new, I⟩ :=
      havoid ⟨item.x, insert i₀ S₀.indices⟩
        (by unfold badSubspacesForItem; exact List.mem_cons_self)
    apply hhead
    rw [Subspace.captures_def]
    refine ⟨Finset.insert_subset hi₀I hJI, fun l hl ↦ ?_⟩
    have hlI : l ∈ I := Finset.insert_subset hi₀I hJI hl
    exact (mem_interSubgroup_iff hI).mp hdiff_mem l hlI
  · intro z
    rw [UltraAddSubgroup.coset_add_coset]
    refine isLittleO_inter_sdiff_of_forall_core (UltraFinset.rcard_nonneg _) rfl fun j ↦ ?_
    by_cases hjS₀ : j ∈ S₀.indices
    · exact isLittleO_inter_of_inter_eq_empty (UltraFinset.rcard_nonneg _)
        (core_inter_sum_coset_eq_empty_of_captures_aperiodic
          item.hcore hap hI item.hcap hcap_new hjS₀)
    · by_cases hjI : j ∈ I
      · have hj_sdiff : j ∈ (I \ S₀.indices).toList :=
          Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hjI, hjS₀⟩)
        have havoid_j : ∀ W ∈ badSubspacesForItemAndIndex H item j, ¬ W.Captures H ⟨x_new, I⟩ :=
          fun W hW ↦ havoid W
            (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, hj_sdiff, hW⟩))
        exact isLittleO_inter_of_inter_eq_empty (UltraFinset.rcard_nonneg _)
          (core_inter_sum_eq_empty_of_avoids_badSubspaces hJI item hjI hcap_new havoid_j)
      · exact isLittleO_vadd_inter_core_coset_of_notMem item.hcore item.hres item.hlarge hI
          hno_succ hjI (item.x + x_new) z

private lemma exists_capturing_family_for_indices {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H : Fin (m + 1) → UltraAddSubgroup α G}
    {C : UltraFinset α G} {d d' : ℕ} (hd_pos : 1 ≤ d) (hd' : d' ≤ d)
    (hno_succ : ∀ W : Subspace m α G, W.codim = d + 1 → ¬ IsInvolved H A C W)
    {S₀ : Subspace m α G} (hS₀_codim : S₀.codim = d') (hS₀_ap : S₀.IsAperiodic H)
    {I : Finset (Fin (m + 1))} (hI_card : I.card = d) :
    ∃ ℱ : List (Subspace m α G),
      (∀ W ∈ ℱ, W.codim = d' + 1 ∧ S₀.Captures H W) ∧
      ∀ x : UltraAddGroup α G, IsInvolved H A C ⟨x, I⟩ → S₀.Captures H ⟨x, I⟩ →
        ∃ W ∈ ℱ, W.Captures H ⟨x, I⟩ := by
  rcases eq_or_lt_of_le hd' with rfl | hd'_lt
  · refine ⟨[], by simp, fun x hinv hcap ↦ ?_⟩
    have hcodim_eq : (⟨x, I⟩ : Subspace m α G).codim = d' := by
      rw [Subspace.codim_def]
      exact hI_card
    have hper : (⟨x, I⟩ : Subspace m α G).IsPeriodic H :=
      isPeriodic_of_isInvolved_of_no_succ hA (fun W hW ↦ hno_succ W (hcodim_eq ▸ hW)) hinv
    have hsame := Subspace.sameCoset_of_captures_of_codim_eq hcap (hS₀_codim.trans hcodim_eq.symm)
    exact False.elim (((Subspace.isAperiodic_def H S₀).mp hS₀_ap) (hper.of_sameCoset hsame.symm))
  · classical
    by_cases hJI : S₀.indices ⊆ I
    · have hI : I.Nonempty := Finset.card_pos.mp (by omega)
      have hsdiff_ne : (I \ S₀.indices).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        rw [hI_card, ← Subspace.codim_def, hS₀_codim] at hle
        omega
      rcases hsdiff_ne with ⟨i₀, hi₀_mem⟩
      rw [Finset.mem_sdiff] at hi₀_mem
      rcases hi₀_mem with ⟨hi₀I, hi₀_not⟩
      by_contra hfail
      push Not at hfail
      have hchoose_step : ∀ prev : List (InvolvedSubspaceStep H A C S₀ I hI),
          ∃ next : InvolvedSubspaceStep H A C S₀ I hI,
            ∀ item ∈ prev, ∀ W ∈ badSubspacesForItem H i₀ item, ¬ W.Captures H ⟨next.x, I⟩ := by
        intro prev
        let ℱ := prev.flatMap (badSubspacesForItem H i₀)
        have hℱ : ∀ W ∈ ℱ, W.codim = d' + 1 ∧ S₀.Captures H W := by
          intro W hW
          rw [List.mem_flatMap] at hW
          rcases hW with ⟨item, _, hWi⟩
          have hpair := badSubspacesForItem_codim_and_captures hi₀_not item hWi
          exact ⟨hS₀_codim ▸ hpair.1, hpair.2⟩
        obtain ⟨x_next, hinv_next, hcap_next, havoid_next⟩ := hfail ℱ hℱ
        rw [isInvolved_def] at hinv_next
        rcases hinv_next with ⟨_, A'_next, hres_next, hlarge_next, hocc_next⟩
        have hres_copy := hres_next
        rw [isCoreResidual_def] at hres_copy
        rcases hres_copy with ⟨C'_next, hC'_core, _, hA'_eq⟩
        rw [isCore_def] at hC'_core
        rcases hC'_core with ⟨H''_next, hcore_next, rfl⟩
        subst hA'_eq
        rw [Subspace.toUltraFinset_def] at hocc_next
        refine ⟨⟨x_next, H''_next, hcap_next, hcore_next, hres_next, hlarge_next, hocc_next⟩, ?_⟩
        intro item hitem W hW
        exact havoid_next W (List.mem_flatMap.mpr ⟨item, hitem, hW⟩)
      let prefixSeq : ℕ → List (InvolvedSubspaceStep H A C S₀ I hI) := fun n ↦
        Nat.rec [] (fun _ prev ↦ (hchoose_step prev).choose :: prev) n
      let seq : ℕ → InvolvedSubspaceStep H A C S₀ I hI := fun n ↦
        (hchoose_step (prefixSeq n)).choose
      have hprefix_succ : ∀ n, prefixSeq (n + 1) = seq n :: prefixSeq n := fun _ ↦ rfl
      have hmem_prefix : ∀ n₁ n₂ : ℕ, n₁ < n₂ → seq n₁ ∈ prefixSeq n₂ := by
        intro n₁ n₂ hlt
        induction n₂ with
        | zero => omega
        | succ n₂ ih =>
          rw [hprefix_succ]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hlt')
      have hno_succ' : ∀ W : Subspace m α G, W.codim = I.card + 1 → ¬ IsInvolved H A C W := by
        rwa [hI_card]
      have hpair_prop : ∀ n₁ n₂ : ℕ, n₁ < n₂ →
          UltraAddSubgroup.coset (seq n₁).x (interSubgroup H I hI) ∩
              UltraAddSubgroup.coset (seq n₂).x (interSubgroup H I hI) = ∅ ∧
            ∀ z : UltraAddGroup α G,
              IsLittleO
                (((z +ᵥ (A \ coreUnion (seq n₁).H'')) ∩ (A \ (A \ coreUnion (seq n₁).H'')) ∩
                    (UltraAddSubgroup.coset (seq n₁).x (interSubgroup H I hI) +
                      UltraAddSubgroup.coset (seq n₂).x (interSubgroup H I hI))).rcard)
                (A \ coreUnion (seq n₁).H'').rcard := by
        intro n₁ n₂ hlt
        have havoid := (hchoose_step (prefixSeq n₂)).choose_spec (seq n₁) (hmem_prefix n₁ n₂ hlt)
        exact disjoint_and_fiber_of_avoids_badSubspacesForItem
          hS₀_ap hJI hno_succ' hi₀I (seq n₁) (seq n₂).hcap havoid
      let B : ℕ → UltraFinset α G :=
        fun n ↦ UltraAddSubgroup.coset (seq n).x (interSubgroup H I hI)
      have hB_disj : Pairwise fun n₁ n₂ ↦ B n₁ ∩ B n₂ = ∅ := by
        intro n₁ n₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hpair_prop n₁ n₂ hlt).1
        · rw [inter_comm_ultraFinset]
          exact (hpair_prop n₂ n₁ hgt).1
      have hB_wand : IsWanderingSeq B := isWanderingSeq_coset (interSubgroup H I hI) hB_disj
      let A'_seq : ℕ → UltraFinset α G := fun n ↦ A \ coreUnion (seq n).H''
      have hA'_sub : ∀ n, A'_seq n ≤ A := fun n ↦ (seq n).hres.le_self
      have hA'_large : ∀ n, IsLarge (A'_seq n) := fun n ↦ (seq n).hlarge
      have htrick : ∀ n₁ : ℕ, ∃ M₀ : ℕ, ∀ n₂ : ℕ, M₀ ≤ n₂ → ∀ z : UltraAddGroup α G,
          IsLittleO (((z +ᵥ A'_seq n₁) ∩ (A \ A'_seq n₁) ∩ (B n₁ + B n₂)).rcard)
            (A'_seq n₁).rcard := by
        intro n₁
        exact ⟨n₁ + 1, fun n₂ hn₂ z ↦ (hpair_prop n₁ n₂ (by omega)).2 z⟩
      obtain ⟨n, hn_av⟩ :=
        exists_avoids_of_isWanderingSeq hA hB_wand hA'_sub hA'_large htrick
      exact (occupies_iff_not_avoids _ _).mp (seq n).hocc hn_av
    · refine ⟨[], by simp, fun x _ hcap ↦ ?_⟩
      exact False.elim (hJI ((Subspace.captures_def H S₀ ⟨x, I⟩).mp hcap).1)

/-- Inductive step of Proposition 3.4(i) (`taovu2016.tex:599–626`): for any core `C` that has no
`C`-involved subspaces of codimension `d + 1`, and any aperiodic subspace `S₀` of codimension
`d' ≤ d`, there exists a finite family `ℱ` of subspaces of codimension `d' + 1` (with `ℱ = []` when
`d' = d`) capturing every `C`-involved subspace of codimension `d` captured by `S₀`. -/
theorem prop_3_4_part_i_of_no_succ_involved {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H : Fin (m + 1) → UltraAddSubgroup α G}
    {C : UltraFinset α G} {d d' : ℕ} (hd_pos : 1 ≤ d) (hd' : d' ≤ d)
    (hno_succ : ∀ W : Subspace m α G, W.codim = d + 1 → ¬ IsInvolved H A C W)
    {S₀ : Subspace m α G} (hS₀_codim : S₀.codim = d') (hS₀_ap : S₀.IsAperiodic H) :
    ∃ ℱ : List (Subspace m α G),
      (∀ W ∈ ℱ, W.codim = d' + 1 ∧ S₀.Captures H W) ∧
      (d' = d → ℱ = []) ∧
      ∀ S : Subspace m α G, S.codim = d → IsInvolved H A C S → S₀.Captures H S →
        ∃ W ∈ ℱ, W.Captures H S := by
  by_cases hd'd : d' = d
  · subst hd'd
    refine ⟨[], ⟨by simp, fun _ ↦ rfl, fun S hS_codim hinv hcap ↦ ?_⟩⟩
    have hper : S.IsPeriodic H :=
      isPeriodic_of_isInvolved_of_no_succ hA (fun W hW ↦ hno_succ W (hS_codim ▸ hW)) hinv
    have hsame := Subspace.sameCoset_of_captures_of_codim_eq hcap (hS₀_codim.trans hS_codim.symm)
    exact False.elim (((Subspace.isAperiodic_def H S₀).mp hS₀_ap) (hper.of_sameCoset hsame.symm))
  · classical
    let all_I := ((Finset.univ : Finset (Finset (Fin (m + 1)))).filter fun I ↦ I.card = d).toList
    have hex_I : ∀ I : Finset (Fin (m + 1)), I.card = d →
        ∃ ℱ_I : List (Subspace m α G),
          (∀ W ∈ ℱ_I, W.codim = d' + 1 ∧ S₀.Captures H W) ∧
          ∀ x : UltraAddGroup α G, IsInvolved H A C ⟨x, I⟩ → S₀.Captures H ⟨x, I⟩ →
            ∃ W ∈ ℱ_I, W.Captures H ⟨x, I⟩ :=
      fun I hI ↦ exists_capturing_family_for_indices hA hd_pos hd' hno_succ hS₀_codim hS₀_ap hI
    let ℱ := all_I.flatMap fun I ↦
      if hI : I.card = d then (hex_I I hI).choose else []
    refine ⟨ℱ, ?_, fun heq ↦ False.elim (hd'd heq), ?_⟩
    · intro W hW
      rw [List.mem_flatMap] at hW
      rcases hW with ⟨I, _, hWI⟩
      split_ifs at hWI with hI
      · exact (hex_I I hI).choose_spec.1 W hWI
      · simp at hWI
    · intro S hS_codim hinv hcap
      have hSI : S.indices.card = d := by rwa [← Subspace.codim_def]
      have hS_eta : (⟨S.base, S.indices⟩ : Subspace m α G) = S := rfl
      obtain ⟨W, hW_mem, hW_cap⟩ := (hex_I S.indices hSI).choose_spec.2 S.base
        (hS_eta.symm ▸ hinv) (hS_eta.symm ▸ hcap)
      refine ⟨W, List.mem_flatMap.mpr ⟨S.indices, ?_, ?_⟩, hW_cap⟩
      · rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hSI⟩
      · simp only [hSI, dite_true]
        exact hW_mem

private lemma exists_periodic_capturing_family_from {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H : Fin (m + 1) → UltraAddSubgroup α G}
    {C : UltraFinset α G} {d : ℕ} (hd_pos : 1 ≤ d)
    (hno_succ : ∀ W : Subspace m α G, W.codim = d + 1 → ¬ IsInvolved H A C W) :
    ∀ rem : ℕ, ∀ U : Subspace m α G, U.codim ≤ d → d - U.codim ≤ rem →
      ∃ ℱ : List (Subspace m α G),
        (∀ W ∈ ℱ, W.IsPeriodic H) ∧
        ∀ S : Subspace m α G, S.codim = d → IsInvolved H A C S → U.Captures H S →
          ∃ W ∈ ℱ, W.Captures H S := by
  intro rem
  induction rem with
  | zero =>
    intro U hU_le hrem
    have hU_eq : U.codim = d := by omega
    by_cases hper : U.IsPeriodic H
    · exact ⟨[U], by simp [hper], fun S _ _ hcap ↦ ⟨U, List.mem_cons_self, hcap⟩⟩
    · have hap : U.IsAperiodic H := by rwa [Subspace.isAperiodic_def]
      obtain ⟨ℱ, _, hnil, hcap_all⟩ :=
        prop_3_4_part_i_of_no_succ_involved hA hd_pos le_rfl hno_succ hU_eq hap
      rw [hnil rfl] at hcap_all
      exact ⟨[], by simp, hcap_all⟩
  | succ rem ih =>
    intro U hU_le hrem
    by_cases hper : U.IsPeriodic H
    · exact ⟨[U], by simp [hper], fun S _ _ hcap ↦ ⟨U, List.mem_cons_self, hcap⟩⟩
    · rcases eq_or_lt_of_le hU_le with hU_eq | hU_lt
      · exact ih U hU_le (by omega)
      · have hap : U.IsAperiodic H := by rwa [Subspace.isAperiodic_def]
        obtain ⟨ℱ_step, hstep_codim, _, hstep_cap⟩ :=
          prop_3_4_part_i_of_no_succ_involved hA hd_pos hU_le hno_succ rfl hap
        have hrec : ∀ L : List (Subspace m α G),
            (∀ V ∈ L, V.codim = U.codim + 1) →
            ∃ ℱ_L : List (Subspace m α G),
              (∀ W ∈ ℱ_L, W.IsPeriodic H) ∧
              ∀ V ∈ L, ∀ S : Subspace m α G, S.codim = d → IsInvolved H A C S → V.Captures H S →
                ∃ W ∈ ℱ_L, W.Captures H S := by
          intro L
          induction L with
          | nil => exact fun _ ↦ ⟨[], by simp, by simp⟩
          | cons V L' ihL =>
            intro hL
            have hV_codim : V.codim = U.codim + 1 := hL V List.mem_cons_self
            obtain ⟨ℱ_V, hℱ_V_per, hℱ_V_cap⟩ := ih V (by omega) (by omega)
            obtain ⟨ℱ_rest, hrest_per, hrest_cap⟩ :=
              ihL fun V' hV' ↦ hL V' (List.mem_cons_of_mem V hV')
            refine ⟨ℱ_V ++ ℱ_rest, ?_, ?_⟩
            · intro W hW
              rcases List.mem_append.mp hW with h₁ | h₂
              · exact hℱ_V_per W h₁
              · exact hrest_per W h₂
            · intro V' hV' S hSd hinv hcapV'
              rcases List.mem_cons.mp hV' with rfl | hV'mem
              · obtain ⟨W, hW, hWcap⟩ := hℱ_V_cap S hSd hinv hcapV'
                exact ⟨W, List.mem_append_left _ hW, hWcap⟩
              · obtain ⟨W, hW, hWcap⟩ := hrest_cap V' hV'mem S hSd hinv hcapV'
                exact ⟨W, List.mem_append_right _ hW, hWcap⟩
        obtain ⟨ℱ_all, hall_per, hall_cap⟩ := hrec ℱ_step fun V hV ↦ (hstep_codim V hV).1
        refine ⟨ℱ_all, hall_per, fun S hSd hinv hcapU ↦ ?_⟩
        obtain ⟨V, hV_mem, hV_cap⟩ := hstep_cap S hSd hinv hcapU
        exact hall_cap V hV_mem S hSd hinv hV_cap

private lemma exists_coreTuple_absorbing_periodic_list {m : ℕ}
    {H : Fin (m + 1) → UltraAddSubgroup α G}
    {H₀ : Fin (m + 1) → UltraAddSubgroup α G} (hH₀ : IsCoreTuple H H₀)
    (ℱ : List (Subspace m α G)) (hper : ∀ W ∈ ℱ, W.IsPeriodic H) :
    ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      coreUnion H₀ ≤ coreUnion H' ∧
      ∀ W ∈ ℱ, ∀ S : Subspace m α G, (hS : S.indices.Nonempty) → W.Captures H S →
        S.toUltraFinset H hS ≤ coreUnion H' := by
  induction ℱ with
  | nil => exact ⟨H₀, hH₀, le_rfl, by simp⟩
  | cons W ℱ' ih =>
    obtain ⟨H₁, hH₁, h₀₁, hcap₁⟩ := ih fun W' hW' ↦ hper W' (List.mem_cons_of_mem W hW')
    obtain ⟨H_W, hH_W, habs_W⟩ := exists_coreTuple_absorbing_periodic (hper W List.mem_cons_self)
    obtain ⟨H', hH', hle₁, hleW⟩ := exists_sup_coreTuple hH₁ hH_W
    have hcu₁ : coreUnion H₁ ≤ coreUnion H' := coreUnion_mono hle₁
    have hcuW : coreUnion H_W ≤ coreUnion H' := coreUnion_mono hleW
    refine ⟨H', hH', h₀₁.trans hcu₁, fun V hV S hS hcap ↦ ?_⟩
    rcases List.mem_cons.mp hV with rfl | hV'
    · exact (habs_W S hS hcap).trans hcuW
    · exact (hcap₁ V hV' S hS hcap).trans hcu₁

private lemma prop_3_4_part_ii_step {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H H₀ : Fin (m + 1) → UltraAddSubgroup α G}
    (hH₀ : IsCoreTuple H H₀) {d : ℕ} (hd_pos : 1 ≤ d)
    (hno_succ : ∀ W : Subspace m α G, W.codim = d + 1 → ¬ IsInvolved H A (coreUnion H₀) W) :
    ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      ∀ S : Subspace m α G, S.codim = d → ¬ IsInvolved H A (coreUnion H') S := by
  let U₀ : Subspace m α G := ⟨0, ∅⟩
  have hU₀_codim : U₀.codim = 0 := by simp [U₀, Subspace.codim_def]
  obtain ⟨ℱ_d, hℱ_per, hℱ_cap⟩ :=
    exists_periodic_capturing_family_from hA hd_pos hno_succ d U₀ (by omega) (by omega)
  obtain ⟨H', hH', hcu_le, habs⟩ := exists_coreTuple_absorbing_periodic_list hH₀ ℱ_d hℱ_per
  refine ⟨H', hH', fun S hSd hinv' ↦ ?_⟩
  have hinv₀ : IsInvolved H A (coreUnion H₀) S := hinv'.mono_core hcu_le
  have hU₀_cap : U₀.Captures H S := Subspace.captures_of_indices_empty H rfl S
  obtain ⟨W, hW_mem, hW_cap⟩ := hℱ_cap S hSd hinv₀ hU₀_cap
  have hS_ne : S.indices.Nonempty := Subspace.codim_pos_iff_nonempty.mp (by omega)
  exact not_isInvolved_of_toUltraFinset_le hS_ne (habs W hW_mem S hS_ne hW_cap) hinv'

/-- Proposition 3.4(ii) (`\label{fc-complex}`, `taovu2016.tex:593–594`): for any somewhat sum-closed
set `A`, any family `H` of `m + 1` internal finite subgroups, and any `1 ≤ d ≤ m + 2`, there exists
a core `C = coreUnion H'` (`IsCoreTuple H H'`) with no `C`-involved subspaces of codimension `d`. -/
theorem prop_3_4_part_ii {m : ℕ} {A : UltraFinset α G} (hA : IsSomewhatSumClosed A)
    (H : Fin (m + 1) → UltraAddSubgroup α G) {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ m + 2) :
    ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      ∀ S : Subspace m α G, S.codim = d → ¬ IsInvolved H A (coreUnion H') S := by
  suffices hrec : ∀ t : ℕ, ∀ d : ℕ, 1 ≤ d → d ≤ m + 2 → m + 2 - d = t →
      ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
        IsCoreTuple H H' ∧
        ∀ S : Subspace m α G, S.codim = d → ¬ IsInvolved H A (coreUnion H') S from
    hrec (m + 2 - d) d hd₁ hd₂ rfl
  intro t
  induction t with
  | zero =>
    intro d _ hd_le hsub
    have hd_eq : d = m + 2 := by omega
    subst hd_eq
    refine ⟨H, isCoreTuple_refl H, fun S hS _ ↦ ?_⟩
    exact Subspace.not_exists_of_codim_gt (Nat.lt_succ_self (m + 1)) ⟨S, hS⟩
  | succ t ih =>
    intro d hd_pos hd_le hsub
    have hd_succ_le : d + 1 ≤ m + 2 := by omega
    obtain ⟨H₀, hH₀, hno_succ⟩ := ih (d + 1) (by omega) hd_succ_le (by omega)
    exact prop_3_4_part_ii_step hA hH₀ hd_pos hno_succ

/-- Proposition 3.4(i) (`\label{fc-complex}`, `taovu2016.tex:592`): for any somewhat sum-closed set
`A`, any `1 ≤ d ≤ m + 2`, any `d' ≤ d`, and any aperiodic subspace `S₀` of codimension `d'`, there
exists a core `C` and a finite family `ℱ` of subspaces of codimension `d' + 1` (empty when `d' = d`)
such that every `C`-involved subspace `S` of codimension `d` captured by `S₀` is captured by some
`W ∈ ℱ`. -/
theorem prop_3_4_part_i {m : ℕ} {A : UltraFinset α G} (hA : IsSomewhatSumClosed A)
    (H : Fin (m + 1) → UltraAddSubgroup α G) {d d' : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ m + 2)
    (hd' : d' ≤ d) {S₀ : Subspace m α G} (hS₀_codim : S₀.codim = d') (hS₀_ap : S₀.IsAperiodic H) :
    ∃ C : UltraFinset α G, IsCore H C ∧
      ∃ ℱ : List (Subspace m α G),
        (∀ W ∈ ℱ, W.codim = d' + 1) ∧
        (d' = d → ℱ = []) ∧
        ∀ S : Subspace m α G, S.codim = d → IsInvolved H A C S → S₀.Captures H S →
          ∃ W ∈ ℱ, W.Captures H S := by
  by_cases hd_max : d = m + 2
  · subst hd_max
    refine ⟨coreUnion H, isCore_coreUnion_self H, [], by simp, fun _ ↦ rfl, fun S hS _ _ ↦ ?_⟩
    exact False.elim (Subspace.not_exists_of_codim_gt (Nat.lt_succ_self (m + 1)) ⟨S, hS⟩)
  · obtain ⟨H₀, hH₀, hno_succ⟩ := prop_3_4_part_ii hA H (d := d + 1) (by omega) (by omega)
    obtain ⟨ℱ, hℱ_codim, hℱ_nil, hℱ_cap⟩ :=
      prop_3_4_part_i_of_no_succ_involved hA hd₁ hd' hno_succ hS₀_codim hS₀_ap
    exact ⟨coreUnion H₀, (isCore_def H _).mpr ⟨H₀, hH₀, rfl⟩, ℱ,
      fun W hW ↦ (hℱ_codim W hW).1, hℱ_nil, hℱ_cap⟩

/-- Core upgrade closing the inductive step of Theorem 2.5 (`taovu2016.tex:632`): given a somewhat
sum-closed set `A` and large pairwise-transverse subgroups `H_1, ..., H_{m+1}` each occupied by `A`
whose residual `A \ (H_1 ∪ ⋯ ∪ H_{m+1})` avoids every coset `x + H_i`, there exist commensurate
supergroups `H'_1, ..., H'_{m+1}` (`IsCoreTuple H H'`) that remain large, pairwise transverse, and
occupied by `A`, such that `A \ (H'_1 ∪ ⋯ ∪ H'_{m+1})` avoids every coset `x + H'_i` and, whenever
large, is also avoided by every coset `x + H'_i`. -/
theorem exists_upgraded_subgroups_closing_induction {m : ℕ} {A : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) {H : Fin (m + 1) → UltraAddSubgroup α G}
    (hH_large : ∀ i, IsLarge (H i).toUltraFinset)
    (hH_trans : Pairwise fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset)
    (hH_occ : ∀ i, Occupies A (H i).toUltraFinset)
    (hH_avoids : ∀ i x, Avoids (A \ coreUnion H) (UltraAddSubgroup.coset x (H i))) :
    ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      (∀ i, IsLarge (H' i).toUltraFinset) ∧
      Pairwise (fun i j ↦ Transverse (H' i).toUltraFinset (H' j).toUltraFinset) ∧
      (∀ i, Occupies A (H' i).toUltraFinset) ∧
      (∀ i x, Avoids (A \ coreUnion H') (UltraAddSubgroup.coset x (H' i))) ∧
      (IsLarge (A \ coreUnion H') →
        ∀ i x, Avoids (UltraAddSubgroup.coset x (H' i)) (A \ coreUnion H')) := by
  obtain ⟨H', hcore, hno_hyp⟩ := prop_3_4_part_ii hA H (d := 1) le_rfl (by omega)
  have hcore' := (isCoreTuple_def H H').mp hcore
  have hsdiff_sub : A \ coreUnion H' ≤ A \ coreUnion H := by
    have hcu : coreUnion H ≤ coreUnion H' := coreUnion_mono fun i ↦ (hcore' i).1
    rw [UltraFinset.le_iff_subset]
    intro z hz
    rw [UltraFinset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun hzH ↦ hz.2 (UltraFinset.le_iff_subset.mp hcu z hzH)⟩
  refine ⟨H', hcore, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (hcore' i).2.isLarge_iff.mp (hH_large i)
  · intro i j hij
    exact (transverse_of_commensurate (hcore' i).2 (hcore' j).2).mp (hH_trans hij)
  · intro i
    have hne : (H' i).toUltraFinset ≠ ∅ :=
      UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem (H' i)⟩
    have hbig₁ : IsBigO (H' i).toUltraFinset.rcard (H i).toUltraFinset.rcard :=
      (hcore' i).2.hasComparableSize.2
    have hbig₂ : IsBigO (H i).toUltraFinset.rcard (A ∩ (H i).toUltraFinset).rcard :=
      ((occupies_iff_isBigO A (H i).toUltraFinset).mp (hH_occ i)).2
    have hinter_le : (A ∩ (H i).toUltraFinset).rcard ≤ (A ∩ (H' i).toUltraFinset).rcard := by
      refine UltraFinset.rcard_mono ?_
      rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter]
      exact inf_le_inf_left A (hcore' i).1
    rw [occupies_iff_isBigO]
    exact ⟨hne, (hbig₁.trans hbig₂).mono (UltraFinset.rcard_nonneg _) le_rfl hinter_le⟩
  · intro i x
    exact avoids_coset_of_commensurate_le (hcore' i).1 (hcore' i).2
      (fun z ↦ (hH_avoids i z).mono_left hsdiff_sub) x
  · intro hA''_large i x
    have hC_core : IsCore H (coreUnion H') := (isCore_def H _).mpr ⟨H', hcore, rfl⟩
    have hA''_res : IsCoreResidual H A (coreUnion H') (A \ coreUnion H') :=
      isCoreResidual_sdiff_self A hC_core
    have hav_H : ∀ z : UltraAddGroup α G,
        Avoids (UltraAddSubgroup.coset z (H i)) (A \ coreUnion H') := by
      intro z
      by_contra hnot
      have hocc_z : Occupies (UltraAddSubgroup.coset z (H i)) (A \ coreUnion H') :=
        (occupies_iff_not_avoids _ _).mpr hnot
      let S : Subspace m α G := ⟨z, {i}⟩
      have hS_codim : S.codim = 1 := by simp [S, Subspace.codim_def]
      refine hno_hyp S hS_codim ((isInvolved_def H A (coreUnion H') S).mpr ?_)
      refine ⟨Finset.singleton_nonempty i, A \ coreUnion H', hA''_res, hA''_large, ?_⟩
      simpa [S] using hocc_z
    exact coset_avoids_of_commensurate_le (hcore' i).1 (hcore' i).2 hav_H x

end Proposition34

/-! ### Formalization Note Counterexample for Proposition 3.4 (`taovu2016.tex:602`) -/

section ErrataProp34

private lemma ultraFinsetSumAvoidingNumber_subgroup_le_one {α : Ultrafilter ℕ}
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] (K : UltraAddSubgroup α G) :
    ultraFinsetSumAvoidingNumber K.toUltraFinset ≤ (1 : UltraNat α) := by
  rw [show (1 : UltraNat α) = ((1 : ℕ) : UltraNat α) from rfl,
    ultraFinsetSumAvoidingNumber_le_natCast_iff]
  intro x hx _
  refine ⟨0, 1, by decide, ?_⟩
  rw [UltraAddSubgroup.mem_toUltraFinset]
  exact add_mem (UltraAddSubgroup.mem_toUltraFinset.mp (hx 0))
    (UltraAddSubgroup.mem_toUltraFinset.mp (hx 1))

private lemma card_le_one_of_subsingleton {α : Ultrafilter ℕ} {G : ℕ → Type u}
    [∀ n, Nonempty (G n)] {U : UltraFinset α G}
    (h : ∀ x ∈ U, ∀ y ∈ U, x = y) : U.card ≤ 1 := by
  induction U using UltraFinset.ind with | _ U_seq => ?_
  by_contra hnot
  have hgt : (1 : UltraNat α) < (UltraFinset.mk U_seq).card := not_le.mp hnot
  rw [UltraFinset.card_mk] at hgt
  change ((fun _ ↦ 1 : ℕ → ℕ) : UltraNat α) < ((fun n ↦ (U_seq n).card) : UltraNat α) at hgt
  rw [Filter.Germ.coe_lt] at hgt
  have hex : ∀ n, ∃ x y : G n, 1 < (U_seq n).card → x ∈ U_seq n ∧ y ∈ U_seq n ∧ x ≠ y :=
    fun n ↦ by
      by_cases hn : 1 < (U_seq n).card
      · rcases Finset.one_lt_card.mp hn with ⟨x, hx, y, hy, hne⟩
        exact ⟨x, y, fun _ ↦ ⟨hx, hy, hne⟩⟩
      · exact ⟨Classical.arbitrary _, Classical.arbitrary _, fun hc ↦ False.elim (hn hc)⟩
  let x_seq : ∀ n, G n := fun n ↦ (hex n).choose
  let y_seq : ∀ n, G n := fun n ↦ (hex n).choose_spec.choose
  have hx : UltraAddGroup.mk x_seq ∈ UltraFinset.mk U_seq :=
    (UltraFinset.mem_mk_iff _ _).mpr
      (hgt.mono fun n hn ↦ ((hex n).choose_spec.choose_spec hn).1)
  have hy : UltraAddGroup.mk y_seq ∈ UltraFinset.mk U_seq :=
    (UltraFinset.mem_mk_iff _ _).mpr
      (hgt.mono fun n hn ↦ ((hex n).choose_spec.choose_spec hn).2.1)
  have heq : UltraAddGroup.mk x_seq = UltraAddGroup.mk y_seq := h _ hx _ hy
  rw [UltraAddGroup.mk_eq_mk_iff] at heq
  rcases (hgt.and heq).exists with ⟨n, hn, heqn⟩
  exact ((hex n).choose_spec.choose_spec hn).2.2 heqn

/-- Genuine-carrier counterexample in `G_n = (ZMod (n + 4 + 1))^3` (`α ≤ cofinite`) under all
standing and local hypotheses of Proposition 3.4 (`d = 1`, `m = 1`): `A` is somewhat sum-closed,
`H_0 = * × * × {0}` and `H_1 = {0} × * × *` are large, pairwise transverse, and occupied by `A`,
`C = H_0 ∪ H_1` has no `C`-involved codimension-`2` subspaces, `tildeA = A \ C` is a large
`C`-residual set, and `S = (0, 0, 1) + H_0` is an aperiodic hyperplane, yet
`((A \ tildeA) ∩ 1 • S).card ≠ 0` and is not even `o(|tildeA|)`. -/
theorem errata_prop_3_4_nonzero_residual_inter {α : Ultrafilter ℕ}
    (hα : (α : Filter ℕ) ≤ Filter.cofinite) :
    let G : ℕ → Type :=
      fun n ↦ ZMod (n + 4 + 1) × ZMod (n + 4 + 1) × ZMod (n + 4 + 1)
    ∃ (A : UltraFinset α G) (H : Fin 2 → UltraAddSubgroup α G) (S : Subspace 1 α G),
      let C := coreUnion H
      let tildeA := A \ C
      IsSomewhatSumClosed A ∧
      (∀ i, IsLarge (H i).toUltraFinset) ∧
      Pairwise (fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset) ∧
      (∀ i, Occupies A (H i).toUltraFinset) ∧
      IsCore H C ∧
      (∀ W : Subspace 1 α G, W.codim = 2 → ¬ IsInvolved H A C W) ∧
      IsCoreResidual H A C tildeA ∧
      IsLarge tildeA ∧
      S.codim = 1 ∧
      S.IsAperiodic H ∧
      ∃ hS : S.indices.Nonempty,
        ((A \ tildeA) ∩ UltraFinset.iterSumset 1 (S.toUltraFinset H hS)).card ≠ 0 ∧
        ¬ IsLittleO
            (((A \ tildeA) ∩ UltraFinset.iterSumset 1 (S.toUltraFinset H hS)).rcard)
            tildeA.rcard := by
  classical
  intro G
  have hatTop : (α : Filter ℕ) ≤ Filter.atTop := le_atTop_of_le_cofinite hα
  let H₁_seq : ∀ n : ℕ, FinAddSubgroup (G n) := fun n ↦
    { carrier := (Finset.univ : Finset (ZMod (n + 4 + 1) × ZMod (n + 4 + 1))).image
        fun q ↦ (q.1, (q.2, 0))
      zero_mem' := Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩
      add_mem' := fun hx hy ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(a.1 + b.1, a.2 + b.2), Finset.mem_univ _,
          Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)⟩
      neg_mem' := fun hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(-a.1, -a.2), Finset.mem_univ _,
          Prod.ext rfl (Prod.ext rfl neg_zero.symm)⟩ }
  let H₂_seq : ∀ n : ℕ, FinAddSubgroup (G n) := fun n ↦
    { carrier := (Finset.univ : Finset (ZMod (n + 4 + 1) × ZMod (n + 4 + 1))).image
        fun q ↦ (0, (q.1, q.2))
      zero_mem' := Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩
      add_mem' := fun hx hy ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(a.1 + b.1, a.2 + b.2), Finset.mem_univ _,
          Prod.ext (add_zero 0).symm (Prod.ext rfl rfl)⟩
      neg_mem' := fun hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(-a.1, -a.2), Finset.mem_univ _,
          Prod.ext neg_zero.symm (Prod.ext rfl rfl)⟩ }
  let H₃_seq : ∀ n : ℕ, FinAddSubgroup (G n) := fun n ↦
    { carrier := (Finset.univ : Finset (ZMod (n + 4 + 1))).image fun t ↦ (t, (t, t))
      zero_mem' := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      add_mem' := fun hx hy ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_image.mpr ⟨a + b, Finset.mem_univ _, rfl⟩
      neg_mem' := fun hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_image.mpr ⟨-a, Finset.mem_univ _, rfl⟩ }
  have mem_H₁_seq : ∀ n (p : G n), p ∈ (H₁_seq n).carrier ↔ p.2.2 = 0 := fun n p ↦
    ⟨fun hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨q, _, hq⟩
        exact (congrArg (fun x : G n ↦ x.2.2) hq).symm,
      fun hp ↦ Finset.mem_image.mpr ⟨(p.1, p.2.1), Finset.mem_univ _,
        Prod.ext rfl (Prod.ext rfl hp.symm)⟩⟩
  have mem_H₂_seq : ∀ n (p : G n), p ∈ (H₂_seq n).carrier ↔ p.1 = 0 := fun n p ↦
    ⟨fun hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨q, _, hq⟩
        exact (congrArg Prod.fst hq).symm,
      fun hp ↦ Finset.mem_image.mpr ⟨(p.2.1, p.2.2), Finset.mem_univ _, Prod.ext hp.symm rfl⟩⟩
  let H₁ : UltraAddSubgroup α G := UltraAddSubgroup.mk H₁_seq
  let H₂ : UltraAddSubgroup α G := UltraAddSubgroup.mk H₂_seq
  let H₃ : UltraAddSubgroup α G := UltraAddSubgroup.mk H₃_seq
  let H : Fin 2 → UltraAddSubgroup α G := fun i ↦ if i = 0 then H₁ else H₂
  let A : UltraFinset α G := (H₁.toUltraFinset ∪ H₂.toUltraFinset) ∪ H₃.toUltraFinset
  let x₀ : UltraAddGroup α G := UltraAddGroup.mk fun _ ↦ (0, (0, 1))
  let S : Subspace 1 α G := ⟨x₀, {0}⟩
  let N_card : UltraNat α := ((fun n ↦ n + 4 + 1) : UltraNat α)
  have hN_large : IsUnbounded (UltraNat.toUltraReal N_card) := by
    rw [isUnbounded_toUltraReal_iff_forall_lt]
    intro m
    change ((fun _ ↦ m : ℕ → ℕ) : UltraNat α) < ((fun n ↦ n + 4 + 1) : UltraNat α)
    exact Filter.Germ.coe_lt.2 (hatTop ((Filter.eventually_gt_atTop m).mono fun n hn ↦ by omega))
  have hH₁_card : H₁.toUltraFinset.card = N_card * N_card := by
    rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk, ← Filter.Germ.coe_mul]
    refine Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only [H₁_seq]
    rw [Finset.card_image_of_injective _ fun q₁ q₂ h ↦
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]; rfl
  have hH₂_card : H₂.toUltraFinset.card = N_card * N_card := by
    rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk, ← Filter.Germ.coe_mul]
    refine Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only [H₂_seq]
    rw [Finset.card_image_of_injective _ fun q₁ q₂ h ↦
      Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]; rfl
  have hinter_eq_mk : H₁.toUltraFinset ∩ H₂.toUltraFinset = UltraFinset.mk fun n ↦
      (Finset.univ : Finset (ZMod (n + 4 + 1))).image fun b ↦ (0, (b, 0)) := by
    ext z
    induction z using UltraAddGroup.ind with | _ z => ?_
    dsimp only [H₁, H₂]
    rw [UltraFinset.mem_inter, UltraAddSubgroup.toUltraFinset_mk,
      UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff, UltraFinset.mem_mk_iff,
      UltraFinset.mem_mk_iff, ← Filter.eventually_and]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [mem_H₁_seq, mem_H₂_seq]
    exact ⟨fun ⟨hz₃, hz₁⟩ ↦ Finset.mem_image.mpr ⟨(z n).2.1, Finset.mem_univ _,
        Prod.ext hz₁.symm (Prod.ext rfl hz₃.symm)⟩,
      fun hz ↦ by rcases Finset.mem_image.mp hz with ⟨b, _, hb⟩; rw [← hb]; exact ⟨rfl, rfl⟩⟩
  have hinter_card : (H₁.toUltraFinset ∩ H₂.toUltraFinset).card = N_card := by
    rw [hinter_eq_mk, UltraFinset.card_mk]
    refine Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [Finset.card_image_of_injective _ fun b₁ b₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1,
      Finset.card_univ, ZMod.card]
  have hH₁_large : IsLarge H₁.toUltraFinset := by
    rw [isLarge_iff_forall_lt, hH₁_card]
    intro m
    change ((fun _ ↦ m : ℕ → ℕ) : UltraNat α) < ((fun n ↦ (n + 4 + 1) * (n + 4 + 1)) : UltraNat α)
    exact Filter.Germ.coe_lt.2
      (hatTop ((Filter.eventually_gt_atTop m).mono fun n hn ↦ by nlinarith))
  have hH₂_large : IsLarge H₂.toUltraFinset := by
    rw [isLarge_iff_forall_lt, hH₂_card, ← hH₁_card, ← isLarge_iff_forall_lt]
    exact hH₁_large
  have havoids_N_Nsq : IsLittleO (UltraNat.toUltraReal N_card)
      (UltraNat.toUltraReal N_card * UltraNat.toUltraReal N_card) := by
    intro ε hε
    have hpos : 0 < UltraNat.toUltraReal N_card := by
      rw [UltraNat.toUltraReal_pos_iff, UltraNat.pos_iff_ne_zero]
      intro h0
      have hlt0 := (isUnbounded_toUltraReal_iff_forall_lt N_card).mp hN_large 0
      exact lt_irrefl 0 (h0 ▸ hlt0)
    have hinv := isInfinitesimal_inv_of_isUnbounded hN_large ε hε
    rw [abs_div, abs_one, abs_of_pos hpos, div_le_iff₀ hpos] at hinv
    rw [UltraNat.toUltraReal_abs]
    calc UltraNat.toUltraReal N_card = 1 * UltraNat.toUltraReal N_card := (one_mul _).symm
      _ ≤ ((ε : UltraReal α) * UltraNat.toUltraReal N_card) * UltraNat.toUltraReal N_card :=
          mul_le_mul_of_nonneg_right hinv hpos.le
      _ = (ε : UltraReal α) * (UltraNat.toUltraReal N_card * UltraNat.toUltraReal N_card) :=
          mul_assoc _ _ _
  have htrans₁₂ : Transverse H₁.toUltraFinset H₂.toUltraFinset := by
    rw [transverse_iff, avoids_iff, avoids_iff, inter_comm_ultraFinset H₂.toUltraFinset,
      UltraFinset.rcard_def, UltraFinset.rcard_def, UltraFinset.rcard_def,
      hinter_card, hH₁_card, hH₂_card, UltraNat.toUltraReal_mul]
    exact ⟨havoids_N_Nsq, havoids_N_Nsq⟩
  have hcoreH : coreUnion H = H₁.toUltraFinset ∪ H₂.toUltraFinset := by
    ext z
    rw [mem_coreUnion_iff, UltraFinset.mem_union, UltraAddSubgroup.mem_toUltraFinset,
      UltraAddSubgroup.mem_toUltraFinset]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi],
      fun h ↦ h.elim (fun h₁ ↦ ⟨0, h₁⟩) (fun h₂ ↦ ⟨1, h₂⟩)⟩
  have htildeA_eq_mk : A \ coreUnion H = UltraFinset.mk fun n ↦
      ((Finset.univ : Finset (ZMod (n + 4 + 1))).erase 0).image fun t ↦ (t, (t, t)) := by
    ext z
    induction z using UltraAddGroup.ind with | _ z => ?_
    rw [UltraFinset.mem_sdiff, hcoreH]
    dsimp only [A]
    rw [UltraFinset.mem_union, UltraFinset.mem_union]
    dsimp only [H₁, H₂, H₃]
    rw [UltraAddSubgroup.toUltraFinset_mk, UltraAddSubgroup.toUltraFinset_mk,
      UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff, UltraFinset.mem_mk_iff,
      UltraFinset.mem_mk_iff, UltraFinset.mem_mk_iff,
      ← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or,
      ← Ultrafilter.eventually_not, ← Filter.eventually_and]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [mem_H₁_seq, mem_H₂_seq]
    constructor
    · rintro ⟨(h12 | h3), hnot12⟩
      · exact False.elim (hnot12 h12)
      · rcases Finset.mem_image.mp h3 with ⟨t, _, ht⟩
        refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩, ht⟩
        exact fun ht0 ↦ hnot12 (Or.inl (by rw [← ht, ht0]))
    · intro h
      rcases Finset.mem_image.mp h with ⟨t, ht_er, ht⟩
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht_er).1
      refine ⟨Or.inr (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩), ?_⟩
      rw [← ht]
      exact fun h12 ↦ h12.elim ht0 ht0
  have htildeA_card : (A \ coreUnion H).card = ((fun n ↦ n + 4) : UltraNat α) := by
    rw [htildeA_eq_mk, UltraFinset.card_mk]
    refine Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).1),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  have htildeA_large : IsLarge (A \ coreUnion H) := by
    rw [isLarge_iff_forall_lt, htildeA_card]
    intro m
    change ((fun _ ↦ m : ℕ → ℕ) : UltraNat α) < ((fun n ↦ n + 4) : UltraNat α)
    exact Filter.Germ.coe_lt.2 (hatTop ((Filter.eventually_gt_atTop m).mono fun n hn ↦ by omega))
  let E : UltraFinset α G := UltraFinset.mk fun n ↦
    (Finset.univ : Finset (ZMod (n + 4 + 1))).image fun b ↦ (0, (b, 1))
  have hE_card : E.card = N_card := by
    rw [UltraFinset.card_mk]
    refine Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [Finset.card_image_of_injective _ fun b₁ b₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1,
      Finset.card_univ, ZMod.card]
  have hE_sub : E ≤
      (A \ (A \ coreUnion H)) ∩
        UltraFinset.iterSumset 1 (S.toUltraFinset H (Finset.singleton_nonempty 0)) := by
    rw [UltraFinset.iterSumset_one, Subspace.toUltraFinset_singleton, UltraFinset.le_iff_subset]
    intro z hz
    induction z using UltraAddGroup.ind with | _ z => ?_
    rw [UltraFinset.mem_mk_iff] at hz
    have hzH₂ : UltraAddGroup.mk z ∈ H₂.toUltraFinset := by
      dsimp only [H₂]
      rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff]
      exact hz.mono fun n hzn ↦ by
        rcases Finset.mem_image.mp hzn with ⟨b, _, hb⟩; rw [mem_H₂_seq, ← hb]
    have hz_coset : UltraAddGroup.mk z ∈ UltraAddSubgroup.coset x₀ H₁ := by
      rw [UltraAddSubgroup.mem_coset_iff, ← UltraAddSubgroup.mem_toUltraFinset]
      dsimp only [x₀, H₁]
      rw [UltraAddGroup.mk_sub, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff]
      refine hz.mono fun n hzn ↦ ?_
      rcases Finset.mem_image.mp hzn with ⟨b, _, hb⟩
      rw [mem_H₁_seq, ← hb]
      exact sub_self (1 : ZMod (n + 4 + 1))
    rw [UltraFinset.mem_inter, UltraFinset.mem_sdiff, UltraFinset.mem_sdiff]
    have hzA : UltraAddGroup.mk z ∈ A := by
      dsimp only [A]
      rw [UltraFinset.mem_union, UltraFinset.mem_union]
      exact Or.inl (Or.inr hzH₂)
    have hzC : UltraAddGroup.mk z ∈ coreUnion H := by
      rw [hcoreH, UltraFinset.mem_union]; exact Or.inr hzH₂
    exact ⟨⟨hzA, fun h ↦ h.2 hzC⟩, hz_coset⟩
  have hge_N : N_card ≤
      ((A \ (A \ coreUnion H)) ∩
        UltraFinset.iterSumset 1 (S.toUltraFinset H (Finset.singleton_nonempty 0))).card :=
    hE_card ▸ UltraFinset.card_mono hE_sub
  refine ⟨A, H, S, ?_, ?_, ?_, ?_, isCore_coreUnion_self H, ?_,
    isCoreResidual_sdiff_self A (isCore_coreUnion_self H), htildeA_large, ?_, ?_,
    Finset.singleton_nonempty 0, ?_, ?_⟩
  · rw [isSomewhatSumClosed_iff_exists_le]
    refine ⟨3, ?_⟩
    have h₁ := ultraFinsetSumAvoidingNumber_subgroup_le_one H₁
    have h₂ := ultraFinsetSumAvoidingNumber_subgroup_le_one H₂
    have h₃ := ultraFinsetSumAvoidingNumber_subgroup_le_one H₃
    calc ultraFinsetSumAvoidingNumber A
        ≤ ultraFinsetSumAvoidingNumber (H₁.toUltraFinset ∪ H₂.toUltraFinset) +
            ultraFinsetSumAvoidingNumber H₃.toUltraFinset :=
          ultraFinsetSumAvoidingNumber_union_le _ _
      _ ≤ (ultraFinsetSumAvoidingNumber H₁.toUltraFinset +
            ultraFinsetSumAvoidingNumber H₂.toUltraFinset) +
            ultraFinsetSumAvoidingNumber H₃.toUltraFinset :=
          add_le_add (ultraFinsetSumAvoidingNumber_union_le _ _) le_rfl
      _ ≤ (1 + 1) + 1 := add_le_add (add_le_add h₁ h₂) h₃
      _ = (3 : UltraNat α) := by norm_num
  · intro i; fin_cases i; exacts [hH₁_large, hH₂_large]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact htrans₁₂
    · exact htrans₁₂.symm
    · exact False.elim (hij rfl)
  · intro i
    have hle : (H i).toUltraFinset ≤ A := by
      rw [UltraFinset.le_iff_subset]
      intro z hz; dsimp only [A]; rw [UltraFinset.mem_union, UltraFinset.mem_union]
      fin_cases i; exacts [Or.inl (Or.inl hz), Or.inl (Or.inr hz)]
    have hinter : A ∩ (H i).toUltraFinset = (H i).toUltraFinset := by
      rw [← UltraFinset.inf_eq_inter]; exact inf_of_le_right hle
    have hne : (H i).toUltraFinset ≠ ∅ :=
      UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem (H i)⟩
    rw [occupies_iff_exists_pos_mul_le]
    exact ⟨hne, 1, one_pos, by rw [hinter, ultraReal_const_one, one_mul]⟩
  · intro W hW_codim hW_inv
    rw [isInvolved_def] at hW_inv
    rcases hW_inv with ⟨hWI, B, hB_res, hB_large, hB_occ⟩
    rw [isCoreResidual_def] at hB_res
    rcases hB_res with ⟨C', _, hCC', rfl⟩
    have hWI_eq : W.indices = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [← Subspace.codim_def, hW_codim]; simp
    have hB_le_H₃ : A \ C' ≤ H₃.toUltraFinset := by
      rw [UltraFinset.le_iff_subset]
      intro z hz
      rw [UltraFinset.mem_sdiff] at hz
      have hzC_not : z ∉ coreUnion H := fun hzC ↦ hz.2 (UltraFinset.le_iff_subset.mp hCC' z hzC)
      rw [hcoreH] at hzC_not
      exact ((UltraFinset.mem_union z _ _).mp hz.1).elim (fun h₁₂ ↦ False.elim (hzC_not h₁₂)) id
    have hcard_le_one : (W.toUltraFinset H hWI ∩ (A \ C')).card ≤ 1 := by
      refine card_le_one_of_subsingleton fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rw [UltraFinset.mem_inter, ← Subspace.mem_iff_mem_toUltraFinset] at hz₁ hz₂
      have h₁H₂ : z₁ - W.base ∈ H₂ := by
        simpa [H] using (Subspace.mem_iff H z₁ W).mp hz₁.1 1 (hWI_eq ▸ Finset.mem_univ 1)
      have h₂H₂ : z₂ - W.base ∈ H₂ := by
        simpa [H] using (Subspace.mem_iff H z₂ W).mp hz₂.1 1 (hWI_eq ▸ Finset.mem_univ 1)
      have hdiff_H₂ : z₁ - z₂ ∈ H₂ := by
        have heq : z₁ - z₂ = (z₁ - W.base) - (z₂ - W.base) := by abel
        exact heq ▸ sub_mem h₁H₂ h₂H₂
      have h₁H₃ : z₁ ∈ H₃ :=
        UltraAddSubgroup.mem_toUltraFinset.mp (UltraFinset.le_iff_subset.mp hB_le_H₃ z₁ hz₁.2)
      have h₂H₃ : z₂ ∈ H₃ :=
        UltraAddSubgroup.mem_toUltraFinset.mp (UltraFinset.le_iff_subset.mp hB_le_H₃ z₂ hz₂.2)
      have hdiff_H₃ : z₁ - z₂ ∈ H₃ := sub_mem h₁H₃ h₂H₃
      have hdiff_zero : z₁ - z₂ = 0 := by
        revert hdiff_H₂ hdiff_H₃
        generalize z₁ - z₂ = d
        induction d using UltraAddGroup.ind with | _ d => ?_
        intro hd₂ hd₃
        rw [← UltraAddSubgroup.mem_toUltraFinset] at hd₂ hd₃
        dsimp only [H₂, H₃] at hd₂ hd₃
        rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff] at hd₂ hd₃
        rw [← UltraAddGroup.mk_zero, UltraAddGroup.mk_eq_mk_iff]
        refine (hd₂.and hd₃).mono fun n ⟨hn₂, hn₃⟩ ↦ ?_
        have hfst : (d n).1 = 0 := (mem_H₂_seq n (d n)).mp hn₂
        rcases Finset.mem_image.mp hn₃ with ⟨t, _, ht⟩
        have ht0 : t = 0 := (congrArg Prod.fst ht).trans hfst
        rw [← ht, ht0]; rfl
      exact sub_eq_zero.mp hdiff_zero
    have hav : Avoids (W.toUltraFinset H hWI) (A \ C') := by
      rw [avoids_iff]
      intro ε hε
      have hpos : 0 < (A \ C').rcard := hB_large.rcard_pos
      have hinv := isInfinitesimal_inv_of_isUnbounded
        ((isLarge_iff_isUnbounded_rcard (A \ C')).mp hB_large) ε hε
      rw [abs_div, abs_one, abs_of_pos hpos, div_le_iff₀ hpos] at hinv
      have hrcard_le : (W.toUltraFinset H hWI ∩ (A \ C')).rcard ≤ 1 := by
        rw [UltraFinset.rcard_def, ← UltraNat.toUltraReal_one, UltraNat.toUltraReal_le_iff]
        exact hcard_le_one
      rw [UltraFinset.abs_rcard]
      exact hrcard_le.trans hinv
    exact (occupies_iff_not_avoids _ _).mp hB_occ hav
  · simp [S, Subspace.codim_def]
  · rw [Subspace.isAperiodic_iff]
    intro i hi k hk hmem
    rw [Finset.mem_singleton] at hi; subst hi
    change k • x₀ ∈ H₁ at hmem
    rw [← UltraAddSubgroup.mem_toUltraFinset] at hmem
    dsimp only [x₀, H₁] at hmem
    rw [UltraAddGroup.mk_nsmul, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff] at hmem
    have hgt : ∀ᶠ n in (α : Filter ℕ), k < n + 4 + 1 :=
      hatTop ((Filter.eventually_gt_atTop k).mono fun n hn ↦ by omega)
    rcases (hmem.and hgt).exists with ⟨n, hmem_n, hlt_n⟩
    have hzero : (k : ZMod (n + 4 + 1)) = 0 := by
      have htrd : (k • ((0, (0, 1)) : G n)).2.2 = 0 := (mem_H₁_seq n _).mp hmem_n
      simpa using htrd
    have hdvd : n + 4 + 1 ∣ k := (ZMod.natCast_eq_zero_iff k (n + 4 + 1)).mp hzero
    exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd)) hlt_n
  · intro h0
    have hlt0 := (isUnbounded_toUltraReal_iff_forall_lt N_card).mp hN_large 0
    rw [h0] at hge_N
    exact (not_lt_of_ge hge_N) hlt0
  · intro ho
    have hhalf := ho (1 / 2) (by positivity)
    rw [UltraFinset.abs_rcard] at hhalf
    have htilde_le_N : (A \ coreUnion H).card ≤ N_card := by
      rw [htildeA_card]
      change ((fun n ↦ n + 4) : UltraNat α) ≤ ((fun n ↦ n + 4 + 1) : UltraNat α)
      refine Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only; omega
    have hrcard_le : (A \ coreUnion H).rcard ≤
        ((A \ (A \ coreUnion H)) ∩
          UltraFinset.iterSumset 1 (S.toUltraFinset H (Finset.singleton_nonempty 0))).rcard :=
      UltraNat.toUltraReal_le_iff.mpr (htilde_le_N.trans hge_N)
    have hpos : 0 < (A \ coreUnion H).rcard := htildeA_large.rcard_pos
    have hlt_self : ((1 / 2 : ℝ) : UltraReal α) * (A \ coreUnion H).rcard <
        (A \ coreUnion H).rcard := by
      conv_rhs => rw [← one_mul (A \ coreUnion H).rcard, ← ultraReal_const_one]
      exact mul_lt_mul_of_pos_right (Filter.Germ.const_lt (by norm_num)) hpos
    exact (not_lt_of_ge (hrcard_le.trans hhalf)) hlt_self

end ErrataProp34

end Papers.arxiv_1603_03068
