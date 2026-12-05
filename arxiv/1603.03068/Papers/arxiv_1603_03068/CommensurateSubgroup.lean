module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.CosetProgression

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wandering Elimination on Coset Progressions and Proposition 3.1

This module completes the first half of Section 3 (`lines 552–575`) of Terence Tao and Van Vu,
*Sum-avoiding sets in groups* (`arXiv:1603.03068`):

1. **Coset avoidance and finite translate covers** (`lines 552–554`, `559`): double-counting via
   `Q - Q ⊆ H + ultraSymBoxProg v N` shows that any coset avoiding `A'` also avoids `H + P`, and
   Euclidean division covers dilated symmetric progressions and iterated sumsets by standardly
   finitely many translates of `H + P`, yielding `|(A \ A') ∩ l B| = o(|A'|)`.
2. **Wandering elimination and rank `r = 0`** (`lines 552–563`): both the basepoint-independent case
   (`¬ \eqref{nanv}`) and positive rank (`r ≥ 1` under `\eqref{nvr}`, partitioned into `2^r` signed
   annular boxes plus `r` thin slices) contradict `Commensurate A' (H + P)` via Lemma 2.7
   (`avoids_of_hasWanderingProperty`), forcing `r = 0` and producing a large subgroup `H`
   commensurate with `A'`.
3. **Proposition 3.1** (`\label{fc}`, `lines 566–575`): adjoining the standardly finitely many
   bounded-torsion `H`-coset representatives that occupy `A'` produces a commensurate supergroup
   `H_{m+1} ≥ H` such that `A' \ H_{m+1}` avoids all cosets of `H_{m+1}`.

## Main declarations

* `Papers.arxiv_1603_03068.isLittleO_coset_inter_toUltraFinset`,
  `Papers.arxiv_1603_03068.avoids_coset_ultraCosetProgression`: double-counting coset avoidance.
* `Papers.arxiv_1603_03068.add_ultraSymBoxProg_le_sup_vadd`: finite translate cover of
  `H + ultraSymBoxProg v (K • N)` by `(2 K + 2)^r` translates of `H + P`.
* `Papers.arxiv_1603_03068.ultraSignedAnnularProg`,
  `Papers.arxiv_1603_03068.hasWanderingProperty_add_ultraSignedAnnularProg`: signed annular
  progressions `P'` and their wandering property.
* `Papers.arxiv_1603_03068.exists_commensurate_subgroup_of_large_residual`: rank `r = 0` collapse
  yielding a commensurate large subgroup `H` (`lines 517–563`).
* `Papers.arxiv_1603_03068.exists_commensurate_supergroup_sdiff_avoids_cosets`: Proposition 3.1
  (`\label{fc}`, `lines 566–572`).
* `Papers.arxiv_1603_03068.exists_next_transverse_subgroup_of_large_residual`: combined Section 3
  induction-step subgroup construction (`lines 514–575`).

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 3 (`lines
  552–575`), including Proposition 3.1.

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

private lemma ultraReal_const_div {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a / b : ℝ) : UltraReal α) = (a : UltraReal α) / (b : UltraReal α) := rfl

private lemma inter_comm_ultraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

private lemma ultraInt_nonneg_or_nonpos {α : Ultrafilter ℕ} (m : UltraInt α) :
    (0 : UltraInt α) ≤ m ∨ m ≤ 0 := by
  refine Filter.Germ.inductionOn m fun f ↦ ?_
  rcases α.em (fun n ↦ 0 ≤ f n) with hpos | hneg
  · exact Or.inl (Filter.Germ.coe_le.2 hpos)
  · exact Or.inr (Filter.Germ.coe_le.2 (hneg.mono fun _ hn ↦ le_of_not_ge hn))

/-! ### Double-Counting Coset Avoidance and Finite Translate Covers (`taovu2016.tex:552–554`) -/

section CosetAvoidanceAndCovers

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma finset_card_mul_le_pairCount_of_add_neg_subset {H : Type u} [AddCommGroup H]
    [DecidableEq H] {U S D : Finset H} (hsub : U + (-S) ⊆ D) :
    U.card * S.card ≤ UltraFinset.finsetPairCount D S U := by
  rw [UltraFinset.finsetPairCount_eq_sum]
  have hinj : (U ×ˢ S).card ≤ ((D ×ˢ S).filter fun p : H × H ↦ p.1 + p.2 ∈ U).card := by
    refine Finset.card_le_card_of_injOn (fun p : H × H ↦ (p.1 - p.2, p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hp ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_product] at hp
      have hd : p.1 - p.2 ∈ D := hsub (by
        rw [sub_eq_add_neg]
        exact Finset.add_mem_add hp.1 (Finset.mem_neg.mpr ⟨p.2, hp.2, rfl⟩))
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hd, hp.2⟩, by simpa using hp.1⟩)
    · simp only [Prod.mk.injEq] at hp
      refine Prod.ext ?_ hp.2
      calc p₁.1 = (p₁.1 - p₁.2) + p₁.2 := (sub_add_cancel _ _).symm
        _ = (p₂.1 - p₂.2) + p₂.2 := by rw [hp.1, hp.2]
        _ = p₂.1 := sub_add_cancel _ _
  have hfiber : ((D ×ˢ S).filter fun p : H × H ↦ p.1 + p.2 ∈ U).card =
      ∑ d ∈ D, ((d +ᵥ S) ∩ U).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : H × H ↦ p.1) (t := D)
      (fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact hp.1.1)]
    refine Finset.sum_congr rfl fun d hd ↦ Finset.card_bij (fun p _ ↦ p.1 + p.2)
      (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) (fun z hz ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_vadd_finset.mpr ⟨p.2, hp.1.1.2, by rw [← hp.2, vadd_eq_add]⟩, hp.1.2⟩
    · simp only [Finset.mem_filter] at hp hq
      have hp1 : p.1 = q.1 := hp.2.trans hq.2.symm
      exact Prod.ext hp1 (add_left_cancel (hp1 ▸ hpq))
    · rcases Finset.mem_inter.mp hz with ⟨hzv, hzU⟩
      rcases Finset.mem_vadd_finset.mp hzv with ⟨s, hs, rfl⟩
      exact ⟨(d, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hd, hs⟩, by simpa [vadd_eq_add] using hzU⟩, rfl⟩, rfl⟩
  rw [← hfiber, ← Finset.card_product]
  exact hinj

private lemma card_mul_le_pairCount_of_add_neg_le {U S D : UltraFinset α G}
    (hsub : U + (-S) ≤ D) : U.card * S.card ≤ UltraFinset.pairCount D S U := by
  induction U using UltraFinset.ind with | _ U => ?_
  induction S using UltraFinset.ind with | _ S => ?_
  induction D using UltraFinset.ind with | _ D => ?_
  rw [UltraFinset.mk_neg, UltraFinset.mk_add, UltraFinset.le_mk_iff] at hsub
  rw [UltraFinset.card_mk, UltraFinset.card_mk, UltraFinset.pairCount_mk,
    ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  exact hsub.mono fun n hn ↦ by
    let := Classical.decEq (G n)
    exact finset_card_mul_le_pairCount_of_add_neg_subset hn

private lemma toUltraFinset_add_neg_le_symBoxProg (P : UltraCosetProgression α G) :
    P.toUltraFinset + (-P.toUltraFinset) ≤
      P.H.toUltraFinset + ultraSymBoxProg P.v P.N := by
  rw [UltraFinset.le_iff_subset]
  intro z hz
  rcases UltraFinset.mem_add.mp hz with ⟨u, hu, w, hw, rfl⟩
  rw [UltraFinset.mem_neg] at hw
  have hneg_mem : -w ∈ P.toUltraFinset := hw
  rw [UltraCosetProgression.toUltraFinset_def, UltraFinset.mem_add] at hu hneg_mem
  rcases hu with ⟨h₁, hh₁, p₁, hp₁, rfl⟩
  rcases hneg_mem with ⟨h₂, hh₂, p₂, hp₂, hweq⟩
  rcases mem_ultraOneIdxProg_iff.mp hp₁ with ⟨m₁, hm₁, rfl⟩
  rcases mem_ultraOneIdxProg_iff.mp hp₂ with ⟨m₂, hm₂, rfl⟩
  rw [UltraAddSubgroup.mem_toUltraFinset] at hh₁ hh₂
  have hw_val : w = -(h₂ + (P.a + ∑ i : Fin P.r, m₂ i • P.v i)) := by
    rw [hweq, neg_neg]
  rw [hw_val]
  refine UltraFinset.mem_add.mpr ⟨h₁ - h₂,
    UltraAddSubgroup.mem_toUltraFinset.mpr (sub_mem hh₁ hh₂),
    ∑ i : Fin P.r, (m₁ i - m₂ i) • P.v i, ?_, ?_⟩
  · refine mem_ultraSymBoxProg_iff.mpr ⟨fun i ↦ m₁ i - m₂ i, fun i ↦ ?_, rfl⟩
    have h01 : (0 : UltraInt α) ≤ 1 := by
      rw [← UltraNat.toUltraInt_one]; exact UltraNat.toUltraInt_nonneg 1
    rcases hm₁ i with ⟨h1a, h1b⟩
    rcases hm₂ i with ⟨h2a, h2b⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc -UltraNat.toUltraInt (P.N i)
          ≤ 1 - UltraNat.toUltraInt (P.N i) := by
            rw [sub_eq_add_neg]; exact le_add_of_nonneg_left h01
        _ ≤ m₁ i - m₂ i := sub_le_sub h1a h2b
    · calc m₁ i - m₂ i ≤ UltraNat.toUltraInt (P.N i) - 1 := sub_le_sub h1b h2a
        _ ≤ UltraNat.toUltraInt (P.N i) := sub_le_self _ h01
  · simp only [sub_smul, Finset.sum_sub_distrib]
    abel

/-- Double-counting coset avoidance (`taovu2016.tex:552`): if every coset of `K` avoids `A'` and
`P` is a good coset-progression approximation to `A'`, then `|(y + K) ∩ (H + P)| = o(|A'|)` for
every `y ∈ G`. -/
theorem isLittleO_coset_inter_toUltraFinset {A' : UltraFinset α G}
    {P : UltraCosetProgression α G} (hP : IsGoodProgressionFor A' P)
    {K : UltraAddSubgroup α G}
    (hK : ∀ x : UltraAddGroup α G, Avoids (UltraAddSubgroup.coset x K) A')
    (y : UltraAddGroup α G) :
    IsLittleO (UltraAddSubgroup.coset y K ∩ P.toUltraFinset).rcard A'.rcard := by
  rw [isGoodProgressionFor_def] at hP
  rcases hP with ⟨hN1, hP_comm, hP_vol⟩
  let Q := P.toUltraFinset
  let U := UltraAddSubgroup.coset y K ∩ Q
  let S := A' ∩ Q
  let D := P.H.toUltraFinset + ultraSymBoxProg P.v P.N
  have hUQ : U ≤ Q := by dsimp only [U]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
  have hSQ : S ≤ Q := by dsimp only [S]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
  have hnegS : -S ≤ -Q := by
    rw [UltraFinset.le_iff_subset]; intro z hz
    rw [UltraFinset.mem_neg] at hz ⊢
    exact UltraFinset.le_iff_subset.mp hSQ (-z) hz
  have hUS_le_D : U + (-S) ≤ D :=
    (UltraFinset.add_mono hUQ hnegS).trans (toUltraFinset_add_neg_le_symBoxProg P)
  have hmul_pc : U.rcard * S.rcard ≤ UltraNat.toUltraReal (UltraFinset.pairCount D S U) := by
    rw [UltraFinset.rcard_def, UltraFinset.rcard_def, ← UltraNat.toUltraReal_mul,
      UltraNat.toUltraReal_le_iff]
    exact card_mul_le_pairCount_of_add_neg_le hUS_le_D
  have hpc_o : IsLittleO (UltraNat.toUltraReal (UltraFinset.pairCount D S U))
      (D.rcard * A'.rcard) := by
    refine isLittleO_pairCount_of_forall_left_fiber fun d _ ↦ ?_
    have hsub_fib : (d +ᵥ S) ∩ U ≤ d +ᵥ (UltraAddSubgroup.coset (y - d) K ∩ A') := by
      rw [UltraFinset.le_iff_subset]
      intro z hz
      rw [UltraFinset.mem_inter, UltraFinset.mem_vadd_iff] at hz
      rcases hz with ⟨hzS, hzU⟩
      have hzA' : z - d ∈ A' := ((UltraFinset.mem_inter _ _ _).mp hzS).1
      have hzy : z ∈ UltraAddSubgroup.coset y K := ((UltraFinset.mem_inter _ _ _).mp hzU).1
      rw [UltraAddSubgroup.mem_coset_iff] at hzy
      rw [UltraFinset.mem_vadd_iff, UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff]
      refine ⟨?_, hzA'⟩
      have heq : z - d - (y - d) = z - y := by abel
      rwa [heq]
    have hle_fib : ((d +ᵥ S) ∩ U).rcard ≤ (UltraAddSubgroup.coset (y - d) K ∩ A').rcard :=
      (UltraFinset.rcard_mono hsub_fib).trans_eq (UltraFinset.rcard_vadd d _)
    exact ((avoids_iff _ _).mp (hK (y - d))).mono (UltraFinset.rcard_nonneg _) hle_fib le_rfl
  rcases (occupies_iff_exists_pos_mul_le A' Q).mp hP_comm.1 with ⟨hQ_ne, c₁, hc₁, hc₁_le⟩
  have hQ_pos : 0 < Q.rcard := UltraFinset.rcard_pos_iff_ne_empty.mpr hQ_ne
  have hS_pos : 0 < S.rcard := (mul_pos (Filter.Germ.const_lt hc₁) hQ_pos).trans_le hc₁_le
  have hD_bigO_Q : IsBigO D.rcard Q.rcard := by
    have hD_fvol : IsBigO D.rcard P.formalVol :=
      ⟨(3 : ℝ) ^ P.r, by positivity, by
        rw [UltraFinset.abs_rcard, P.formalVol_def]
        exact rcard_add_ultraSymBoxProg_le_three_pow P.H P.v hN1⟩
    exact hD_fvol.trans hP_vol
  have hQ_bigO_S : IsBigO Q.rcard S.rcard := ((occupies_iff_isBigO A' Q).mp hP_comm.1).2
  have hDA'_bigO : IsBigO (D.rcard * A'.rcard) (S.rcard * A'.rcard) :=
    (hD_bigO_Q.trans hQ_bigO_S).mul (IsBigO.refl (UltraFinset.rcard_nonneg A'))
      (UltraFinset.rcard_nonneg S)
  have hUS_o : IsLittleO (U.rcard * S.rcard) (S.rcard * A'.rcard) :=
    (hpc_o.trans_isBigO hDA'_bigO).mono
      (mul_nonneg (UltraFinset.rcard_nonneg U) (UltraFinset.rcard_nonneg S)) hmul_pc le_rfl
  intro ε hε
  have hε_mul := hUS_o ε hε
  rw [abs_of_nonneg (mul_nonneg (UltraFinset.rcard_nonneg U) (UltraFinset.rcard_nonneg S)),
    show (ε : UltraReal α) * (S.rcard * A'.rcard) = ((ε : UltraReal α) * A'.rcard) * S.rcard by
      ring] at hε_mul
  rw [UltraFinset.abs_rcard]
  exact le_of_mul_le_mul_right hε_mul hS_pos

/-- Every coset `y + K` that avoids `A'` also avoids any good coset-progression approximation `P`
to `A'` (`taovu2016.tex:552`). -/
theorem avoids_coset_ultraCosetProgression {A' : UltraFinset α G}
    {P : UltraCosetProgression α G} (hP : IsGoodProgressionFor A' P)
    {K : UltraAddSubgroup α G}
    (hK : ∀ x : UltraAddGroup α G, Avoids (UltraAddSubgroup.coset x K) A')
    (y : UltraAddGroup α G) :
    Avoids (UltraAddSubgroup.coset y K) P.toUltraFinset := by
  have ⟨_, hP_comm, _⟩ := isGoodProgressionFor_def A' P ▸ hP
  rw [avoids_iff]
  exact (isLittleO_coset_inter_toUltraFinset hP hK y).trans_isBigO hP_comm.hasComparableSize.1

private lemma exists_int_div_oneIdx (K : ℕ) {N : UltraNat α} (hN : (1 : UltraNat α) ≤ N)
    {m : UltraInt α} (hm : |m| ≤ (K : UltraInt α) * UltraNat.toUltraInt N) :
    ∃ (q : ℤ) (rem : UltraInt α),
      -(K : ℤ) - 1 ≤ q ∧ q ≤ (K : ℤ) ∧
      (1 : UltraInt α) ≤ rem ∧ rem ≤ UltraNat.toUltraInt N ∧
      m = (q : UltraInt α) * UltraNat.toUltraInt N + rem := by
  refine Filter.Germ.inductionOn N (fun N_seq hN hm ↦ ?_) hN hm
  refine Filter.Germ.inductionOn m (fun m_seq hm ↦ ?_) hm
  have hN_ev : ∀ᶠ n in (α : Filter ℕ), 1 ≤ N_seq n := Filter.Germ.coe_le.mp hN
  have hm_ev : ∀ᶠ n in (α : Filter ℕ), |m_seq n| ≤ (K : ℤ) * (N_seq n : ℤ) := by
    have hK : (K : UltraInt α) = ((fun _ : ℕ ↦ (K : ℤ)) : UltraInt α) :=
      Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [Filter.Germ.abs_def, Filter.Germ.map_coe, hK, UltraNat.toUltraInt_coe,
      ← Filter.Germ.coe_mul, Filter.Germ.coe_le] at hm
    exact hm
  let q_seq : ℕ → ℤ := fun n ↦ if 1 ≤ N_seq n then (m_seq n - 1) / (N_seq n : ℤ) else 0
  let rem_seq : ℕ → ℤ := fun n ↦ if 1 ≤ N_seq n then (m_seq n - 1) % (N_seq n : ℤ) + 1 else 1
  have hqr_ev : ∀ᶠ n in (α : Filter ℕ),
      -(K : ℤ) - 1 ≤ q_seq n ∧ q_seq n ≤ (K : ℤ) ∧
      1 ≤ rem_seq n ∧ rem_seq n ≤ (N_seq n : ℤ) ∧
      m_seq n = q_seq n * (N_seq n : ℤ) + rem_seq n := by
    refine (hN_ev.and hm_ev).mono fun n ⟨hNn, hmn⟩ ↦ ?_
    have hNpos : (0 : ℤ) < (N_seq n : ℤ) := by omega
    have hm_lo : -(K : ℤ) * (N_seq n : ℤ) ≤ m_seq n := by linarith [(abs_le.mp hmn).1]
    have hm_hi : m_seq n ≤ (K : ℤ) * (N_seq n : ℤ) := (abs_le.mp hmn).2
    have hq_def : q_seq n = (m_seq n - 1) / (N_seq n : ℤ) := by
      dsimp only [q_seq]; simp only [hNn, ↓reduceIte]
    have hr_def : rem_seq n = (m_seq n - 1) % (N_seq n : ℤ) + 1 := by
      dsimp only [rem_seq]; simp only [hNn, ↓reduceIte]
    have hediv := Int.mul_ediv_add_emod (m_seq n - 1) (N_seq n : ℤ)
    have hmod0 : 0 ≤ (m_seq n - 1) % (N_seq n : ℤ) := Int.emod_nonneg _ hNpos.ne'
    have hmodN : (m_seq n - 1) % (N_seq n : ℤ) < (N_seq n : ℤ) := Int.emod_lt_of_pos _ hNpos
    have hmeq : m_seq n = q_seq n * (N_seq n : ℤ) + rem_seq n := by
      rw [hq_def, hr_def]; linarith
    have hr1 : 1 ≤ rem_seq n := by rw [hr_def]; omega
    have hrN : rem_seq n ≤ (N_seq n : ℤ) := by rw [hr_def]; omega
    have hq_lo : -(K : ℤ) - 1 ≤ q_seq n := by
      by_contra hlt; have : q_seq n ≤ -(K : ℤ) - 2 := by omega
      nlinarith
    have hq_hi : q_seq n ≤ (K : ℤ) := by
      by_contra hgt; have : (K : ℤ) + 1 ≤ q_seq n := by omega
      nlinarith
    exact ⟨hq_lo, hq_hi, hr1, hrN, hmeq⟩
  have hnat_bd :
      (((fun n ↦ (q_seq n + (K : ℤ) + 1).toNat) : ℕ → ℕ) : UltraNat α) ≤
        ((2 * K + 1 : ℕ) : UltraNat α) := by
    change _ ≤ ((fun _ : ℕ ↦ 2 * K + 1) : UltraNat α)
    rw [Filter.Germ.coe_le]
    exact hqr_ev.mono fun n hn ↦ Int.toNat_le.mpr (by
      rcases hn with ⟨_, h2, _⟩; dsimp only; omega)
  obtain ⟨u, hu_le, hu_eq⟩ := UltraNat.exists_eq_const_of_le_const hnat_bd
  have hu_ev : ∀ᶠ n in (α : Filter ℕ), (q_seq n + (K : ℤ) + 1).toNat = u := by
    rw [← Filter.Germ.natCast_def u] at hu_eq
    exact Filter.Germ.coe_eq.mp hu_eq
  let q : ℤ := (u : ℤ) - (K : ℤ) - 1
  have hq_ev : ∀ᶠ n in (α : Filter ℕ), q_seq n = q :=
    (hqr_ev.and hu_ev).mono fun n ⟨hn, hun⟩ ↦ by
      have hcast := Int.toNat_of_nonneg (by omega : 0 ≤ q_seq n + (K : ℤ) + 1)
      rw [hun] at hcast; dsimp only [q]; omega
  refine ⟨q, (rem_seq : UltraInt α), by dsimp only [q]; omega, by dsimp only [q]; omega,
    Filter.Germ.coe_le.2 (hqr_ev.mono fun _ hn ↦ hn.2.2.1),
    by rw [UltraNat.toUltraInt_coe, Filter.Germ.coe_le]; exact hqr_ev.mono fun _ hn ↦ hn.2.2.2.1,
    ?_⟩
  have hqcast : (q : UltraInt α) = ((fun _ : ℕ ↦ q) : UltraInt α) :=
    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hqcast, UltraNat.toUltraInt_coe, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_add,
    Filter.Germ.coe_eq]
  exact (hqr_ev.and hq_ev).mono fun n ⟨hn, hqn⟩ ↦ by
    change m_seq n = q * (N_seq n : ℤ) + rem_seq n
    rw [← hqn]; exact hn.2.2.2.2

/-- For every standard `K : ℕ`, the dilated symmetric progression `H + ultraSymBoxProg v (K • N)`
is covered by `(2 K + 2)^r` translates of `H + ultraOneIdxProg a v N`. -/
theorem add_ultraSymBoxProg_le_sup_vadd (P : UltraCosetProgression α G)
    (hN : ∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) (K : ℕ) :
    P.H.toUltraFinset + ultraSymBoxProg P.v (fun i ↦ (K : UltraNat α) * P.N i) ≤
      (Fintype.piFinset fun _ : Fin P.r ↦ Finset.Icc (-(K : ℤ) - 1) (K : ℤ)).sup
        fun q ↦ (-P.a + ∑ i : Fin P.r, ((q i : UltraInt α) * UltraNat.toUltraInt (P.N i)) • P.v i)
          +ᵥ P.toUltraFinset := by
  classical
  rw [UltraFinset.le_iff_subset]
  intro x hx
  rcases UltraFinset.mem_add.mp hx with ⟨h, hh, p, hp, rfl⟩
  rcases mem_ultraSymBoxProg_iff.mp hp with ⟨m, hm, rfl⟩
  have hdiv : ∀ i : Fin P.r, ∃ (q : ℤ) (rem : UltraInt α),
      -(K : ℤ) - 1 ≤ q ∧ q ≤ (K : ℤ) ∧
      (1 : UltraInt α) ≤ rem ∧ rem ≤ UltraNat.toUltraInt (P.N i) ∧
      m i = (q : UltraInt α) * UltraNat.toUltraInt (P.N i) + rem := fun i ↦ by
    refine exists_int_div_oneIdx K (hN i) ?_
    simpa only [UltraNat.toUltraInt_mul, UltraNat.toUltraInt_natCast] using hm i
  choose q rem hq_lo hq_hi hrem1 hremN hm_eq using hdiv
  rw [UltraFinset.mem_finset_sup]
  refine ⟨q, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hq_lo i, hq_hi i⟩, ?_⟩
  rw [UltraFinset.mem_vadd]
  refine ⟨h + (P.a + ∑ i : Fin P.r, rem i • P.v i),
    P.toUltraFinset_def.symm ▸ UltraFinset.mem_add.mpr ⟨h, hh, _, mem_ultraOneIdxProg_iff.mpr
      ⟨rem, fun i ↦ ⟨hrem1 i, hremN i⟩, rfl⟩, rfl⟩, ?_⟩
  have hsum_split : (∑ i : Fin P.r, m i • P.v i) =
      (∑ i : Fin P.r, ((q i : UltraInt α) * UltraNat.toUltraInt (P.N i)) • P.v i) +
        ∑ i : Fin P.r, rem i • P.v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_eq i, add_smul]
  rw [hsum_split]
  abel

private lemma add_symBoxProg_add_le (H : UltraAddSubgroup α G) {r : ℕ}
    (v : Fin r → UltraAddGroup α G) (N₁ N₂ : Fin r → UltraNat α) :
    (H.toUltraFinset + ultraSymBoxProg v N₁) + (H.toUltraFinset + ultraSymBoxProg v N₂) ≤
      H.toUltraFinset + ultraSymBoxProg v (fun i ↦ N₁ i + N₂ i) := by
  rw [UltraFinset.le_iff_subset]
  intro z hz
  rcases UltraFinset.mem_add.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases UltraFinset.mem_add.mp hx₁ with ⟨h₁, hh₁, p₁, hp₁, rfl⟩
  rcases UltraFinset.mem_add.mp hx₂ with ⟨h₂, hh₂, p₂, hp₂, rfl⟩
  rcases mem_ultraSymBoxProg_iff.mp hp₁ with ⟨m₁, hm₁, rfl⟩
  rcases mem_ultraSymBoxProg_iff.mp hp₂ with ⟨m₂, hm₂, rfl⟩
  rw [UltraAddSubgroup.mem_toUltraFinset] at hh₁ hh₂
  refine UltraFinset.mem_add.mpr ⟨h₁ + h₂,
    UltraAddSubgroup.mem_toUltraFinset.mpr (add_mem hh₁ hh₂),
    ∑ i : Fin r, (m₁ i + m₂ i) • v i, ?_, ?_⟩
  · refine mem_ultraSymBoxProg_iff.mpr ⟨fun i ↦ m₁ i + m₂ i, fun i ↦ ?_, rfl⟩
    rw [UltraNat.toUltraInt_add]
    exact (abs_add_le _ _).trans (add_le_add (hm₁ i) (hm₂ i))
  · simp only [add_smul, Finset.sum_add_distrib]
    abel

private lemma iterSumset_le_vadd_symBoxProg {r : ℕ} (H : UltraAddSubgroup α G)
    (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α)
    {B : UltraFinset α G} {z₀ : UltraAddGroup α G} {K₀ : ℕ}
    (hB : B ≤ z₀ +ᵥ (H.toUltraFinset + ultraSymBoxProg v (fun i ↦ (K₀ : UltraNat α) * N i))) :
    ∀ {l : ℕ}, 1 ≤ l →
      UltraFinset.iterSumset l B ≤
        (l • z₀) +ᵥ
          (H.toUltraFinset + ultraSymBoxProg v (fun i ↦ ((l * K₀ : ℕ) : UltraNat α) * N i)) := by
  intro l hl
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  induction d with
  | zero =>
    simpa only [Nat.zero_add, UltraFinset.iterSumset_one, one_nsmul, one_mul] using hB
  | succ d ih =>
    rw [UltraFinset.iterSumset_succ]
    have hd := ih (Nat.succ_pos d)
    calc UltraFinset.iterSumset (d + 1) B + B
        ≤ ((d + 1) • z₀ +ᵥ (H.toUltraFinset +
              ultraSymBoxProg v (fun i ↦ (((d + 1) * K₀ : ℕ) : UltraNat α) * N i))) +
            (z₀ +ᵥ (H.toUltraFinset + ultraSymBoxProg v (fun i ↦ (K₀ : UltraNat α) * N i))) :=
          UltraFinset.add_mono hd hB
      _ = ((d + 2) • z₀) +ᵥ ((H.toUltraFinset +
              ultraSymBoxProg v (fun i ↦ (((d + 1) * K₀ : ℕ) : UltraNat α) * N i)) +
            (H.toUltraFinset + ultraSymBoxProg v (fun i ↦ (K₀ : UltraNat α) * N i))) := by
          rw [← UltraFinset.vadd_add, ← UltraFinset.add_vadd, UltraFinset.vadd_assoc,
            ← succ_nsmul z₀ (d + 1)]
      _ ≤ ((d + 2) • z₀) +ᵥ (H.toUltraFinset +
            ultraSymBoxProg v (fun i ↦ (((d + 2) * K₀ : ℕ) : UltraNat α) * N i)) := by
          refine UltraFinset.vadd_mono _ ((add_symBoxProg_add_le H v _ _).trans_eq ?_)
          congr 2; ext i; push_cast; ring

private lemma isLittleO_sdiff_inter_iterSumset_of_le_vadd_symBox {m : ℕ} {A A' : UltraFinset α G}
    {H_fam : Fin m → UltraAddSubgroup α G}
    (hA'_sdiff : A \ A' ≤ Finset.univ.sup fun j : Fin m ↦ (H_fam j).toUltraFinset)
    {P : UltraCosetProgression α G} (hP : IsGoodProgressionFor A' P)
    (h_avoid_A' : ∀ j : Fin m, ∀ x : UltraAddGroup α G,
      Avoids (UltraAddSubgroup.coset x (H_fam j)) A')
    {B : UltraFinset α G} {z₀ : UltraAddGroup α G} {K₀ : ℕ}
    (hB : B ≤ z₀ +ᵥ (P.H.toUltraFinset + ultraSymBoxProg P.v (fun i ↦ (K₀ : UltraNat α) * P.N i))) :
    ∀ l : ℕ, 1 ≤ l → IsLittleO ((A \ A') ∩ UltraFinset.iterSumset l B).rcard A'.rcard := by
  classical
  have ⟨hPN1, _, _⟩ := isGoodProgressionFor_def A' P ▸ hP
  intro l hl
  let S_box := Fintype.piFinset fun _ : Fin P.r ↦ Finset.Icc (-(l * K₀ : ℤ) - 1) (l * K₀ : ℤ)
  let shift (q : Fin P.r → ℤ) : UltraAddGroup α G :=
    l • z₀ + (-P.a + ∑ i : Fin P.r, ((q i : UltraInt α) * UltraNat.toUltraInt (P.N i)) • P.v i)
  have hcov_iter : UltraFinset.iterSumset l B ≤ S_box.sup fun q ↦ shift q +ᵥ P.toUltraFinset := by
    have h1 := iterSumset_le_vadd_symBoxProg P.H P.v P.N hB hl
    have h2 := UltraFinset.vadd_mono (l • z₀) (add_ultraSymBoxProg_le_sup_vadd P hPN1 (l * K₀))
    refine (h1.trans h2).trans ?_
    rw [UltraFinset.le_iff_subset]
    intro x hx
    rw [UltraFinset.mem_vadd_iff, UltraFinset.mem_finset_sup] at hx
    rcases hx with ⟨q, hq, hxq⟩
    have hq' : q ∈ S_box := by simpa only [S_box, Nat.cast_mul] using hq
    rw [UltraFinset.mem_finset_sup]
    refine ⟨q, hq', ?_⟩
    rw [UltraFinset.mem_vadd_iff] at hxq ⊢
    dsimp only [shift]
    have heq : x - (l • z₀ + (-P.a + ∑ i : Fin P.r,
        ((q i : UltraInt α) * UltraNat.toUltraInt (P.N i)) • P.v i)) =
        x - l • z₀ - (-P.a + ∑ i : Fin P.r,
          ((q i : UltraInt α) * UltraNat.toUltraInt (P.N i)) • P.v i) := by abel
    rwa [heq]
  have hcov_all : (A \ A') ∩ UltraFinset.iterSumset l B ≤
      (Finset.univ ×ˢ S_box).sup fun p : Fin m × (Fin P.r → ℤ) ↦
        (H_fam p.1).toUltraFinset ∩ (shift p.2 +ᵥ P.toUltraFinset) := by
    rw [UltraFinset.le_iff_subset]
    intro x hx
    rw [UltraFinset.mem_inter] at hx
    have hxH := UltraFinset.le_iff_subset.mp hA'_sdiff x hx.1
    have hxB := UltraFinset.le_iff_subset.mp hcov_iter x hx.2
    rw [UltraFinset.mem_finset_sup] at hxH hxB
    rcases hxH with ⟨j, hj, hxj⟩
    rcases hxB with ⟨q, hq, hxq⟩
    rw [UltraFinset.mem_finset_sup]
    exact ⟨(j, q), Finset.mem_product.mpr ⟨hj, hq⟩, (UltraFinset.mem_inter x _ _).mpr ⟨hxj, hxq⟩⟩
  have hsum_le : ((A \ A') ∩ UltraFinset.iterSumset l B).rcard ≤
      ∑ p ∈ Finset.univ ×ˢ S_box,
        ((H_fam p.1).toUltraFinset ∩ (shift p.2 +ᵥ P.toUltraFinset)).rcard :=
    (UltraFinset.rcard_mono hcov_all).trans (UltraFinset.rcard_finset_sup_le _ _)
  have hterm : ∀ p ∈ Finset.univ ×ˢ S_box,
      IsLittleO ((H_fam p.1).toUltraFinset ∩ (shift p.2 +ᵥ P.toUltraFinset)).rcard A'.rcard := by
    intro p _
    have hshift_eq : ((H_fam p.1).toUltraFinset ∩ (shift p.2 +ᵥ P.toUltraFinset)).rcard =
        (UltraAddSubgroup.coset (-shift p.2) (H_fam p.1) ∩ P.toUltraFinset).rcard := by
      rw [← UltraFinset.rcard_vadd (-shift p.2)
          ((H_fam p.1).toUltraFinset ∩ (shift p.2 +ᵥ P.toUltraFinset)),
        UltraFinset.vadd_inter, UltraFinset.vadd_assoc, neg_add_cancel, UltraFinset.zero_vadd]
      rfl
    rw [hshift_eq]
    exact isLittleO_coset_inter_toUltraFinset hP (h_avoid_A' p.1) (-shift p.2)
  exact (IsLittleO.sum (Finset.univ ×ˢ S_box) (UltraFinset.rcard_nonneg _) hterm).mono
    (UltraFinset.rcard_nonneg _) hsum_le le_rfl

end CosetAvoidanceAndCovers

/-! ### Wandering Elimination, Signed Annular Boxes, and Rank `r = 0` (`taovu2016.tex:552–563`) -/

section WanderingElimination

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma mem_iterSumset_toUltraFinset (P : UltraCosetProgression α G) :
    ∀ {l : ℕ}, 1 ≤ l → ∀ {x : UltraAddGroup α G}, x ∈ UltraFinset.iterSumset l P.toUltraFinset →
      ∃ h ∈ P.H, ∃ m : Fin P.r → UltraInt α,
        (∀ i : Fin P.r, |m i| ≤ (l : UltraInt α) * UltraNat.toUltraInt (P.N i)) ∧
        x = h + (l : ℤ) • P.a + ∑ i : Fin P.r, m i • P.v i := by
  intro l hl
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  induction d with
  | zero =>
    intro x hx
    rw [Nat.zero_add, UltraFinset.iterSumset_one, UltraCosetProgression.toUltraFinset_def,
      UltraFinset.mem_add] at hx
    rcases hx with ⟨h, hh, p, hp, rfl⟩
    rcases mem_ultraOneIdxProg_iff.mp hp with ⟨m, hm, rfl⟩
    rw [UltraAddSubgroup.mem_toUltraFinset] at hh
    refine ⟨h, hh, m, fun i ↦ ?_, by simp [add_assoc]⟩
    have h01 : (0 : UltraInt α) ≤ 1 := by
      rw [← UltraNat.toUltraInt_one]; exact UltraNat.toUltraInt_nonneg 1
    have hpos : 0 ≤ m i := h01.trans (hm i).1
    simpa [abs_of_nonneg hpos] using (hm i).2
  | succ d ih =>
    intro x hx
    rw [UltraFinset.iterSumset_succ, UltraFinset.mem_add] at hx
    rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨h₁, hh₁, m₁, hm₁, rfl⟩ := ih (Nat.succ_pos d) hx₁
    rw [UltraCosetProgression.toUltraFinset_def, UltraFinset.mem_add] at hx₂
    rcases hx₂ with ⟨h₂, hh₂, p₂, hp₂, rfl⟩
    rcases mem_ultraOneIdxProg_iff.mp hp₂ with ⟨m₂, hm₂, rfl⟩
    rw [UltraAddSubgroup.mem_toUltraFinset] at hh₂
    refine ⟨h₁ + h₂, add_mem hh₁ hh₂, fun i ↦ m₁ i + m₂ i, fun i ↦ ?_, ?_⟩
    · have h01 : (0 : UltraInt α) ≤ 1 := by
        rw [← UltraNat.toUltraInt_one]; exact UltraNat.toUltraInt_nonneg 1
      have hm₂_abs : |m₂ i| ≤ UltraNat.toUltraInt (P.N i) := by
        simpa [abs_of_nonneg (h01.trans (hm₂ i).1)] using (hm₂ i).2
      calc |m₁ i + m₂ i| ≤ |m₁ i| + |m₂ i| := abs_add_le _ _
        _ ≤ ((d + 1 : ℕ) : UltraInt α) * UltraNat.toUltraInt (P.N i) +
              UltraNat.toUltraInt (P.N i) := add_le_add (hm₁ i) hm₂_abs
        _ = ((d + 2 : ℕ) : UltraInt α) * UltraNat.toUltraInt (P.N i) := by push_cast; ring
    · push_cast
      simp only [one_zsmul, add_smul, Finset.sum_add_distrib]
      abel

/-- If no non-trivial relation `n₀ • a + ∑ i, m i • v i ∈ H` (`(n₀, m) ≠ 0`, `m i = O(N i)`) holds,
then `H + P` has the wandering property (`taovu2016.tex:552`). -/
theorem hasWanderingProperty_of_no_basepoint_relation (P : UltraCosetProgression α G)
    (hno_rel : ∀ (n₀ : ℤ) (coeff : Fin P.r → UltraInt α), (n₀ ≠ 0 ∨ coeff ≠ 0) →
      (∀ i : Fin P.r, IsBigO (UltraInt.toUltraReal (coeff i)) (UltraNat.toUltraReal (P.N i))) →
      n₀ • P.a + ∑ i : Fin P.r, coeff i • P.v i ∉ P.H) :
    HasWanderingProperty P.toUltraFinset := by
  intro n hn
  refine ⟨n + 1, fun n' hn' ↦ ?_⟩
  ext x
  simp only [UltraFinset.mem_inter, UltraFinset.mem_empty_iff, iff_false, not_and]
  intro hxn hxn'
  obtain ⟨h₁, hh₁, m₁, hm₁, hxeq₁⟩ := mem_iterSumset_toUltraFinset P hn hxn
  obtain ⟨h₂, hh₂, m₂, hm₂, hxeq₂⟩ := mem_iterSumset_toUltraFinset P (by omega : 1 ≤ n') hxn'
  have hrel : ((n' : ℤ) - (n : ℤ)) • P.a + ∑ i : Fin P.r, (m₂ i - m₁ i) • P.v i ∈ P.H := by
    have heq : ((n' : ℤ) - (n : ℤ)) • P.a + ∑ i : Fin P.r, (m₂ i - m₁ i) • P.v i = h₁ - h₂ := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h12 := hxeq₁.symm.trans hxeq₂
      calc (n' : ℤ) • P.a - (n : ℤ) • P.a +
              (∑ i : Fin P.r, m₂ i • P.v i - ∑ i : Fin P.r, m₁ i • P.v i)
          = (h₁ + (n : ℤ) • P.a + ∑ i : Fin P.r, m₁ i • P.v i) -
              (h₂ + (n : ℤ) • P.a + ∑ i : Fin P.r, m₁ i • P.v i) := by
            rw [h12]; abel
        _ = h₁ - h₂ := by abel
    rw [heq]
    exact sub_mem hh₁ hh₂
  have hbig : ∀ i : Fin P.r,
      IsBigO (UltraInt.toUltraReal (m₂ i - m₁ i)) (UltraNat.toUltraReal (P.N i)) :=
    (UltraCosetProgression.forall_isBigO_iff_exists_nat_mul_le _ P.N).mpr
      ⟨n' + n, by omega, fun i ↦ by
        calc |m₂ i - m₁ i| ≤ |m₂ i| + |m₁ i| := abs_sub _ _
          _ ≤ (n' : UltraInt α) * UltraNat.toUltraInt (P.N i) +
                (n : UltraInt α) * UltraNat.toUltraInt (P.N i) := add_le_add (hm₂ i) (hm₁ i)
          _ = ((n' + n : ℕ) : UltraInt α) * UltraNat.toUltraInt (P.N i) := by push_cast; ring⟩
  exact hno_rel ((n' : ℤ) - (n : ℤ)) (fun i ↦ m₂ i - m₁ i) (Or.inl (by omega)) hbig hrel

private def boolSign (b : Bool) : ℤ := if b then 1 else -1

private lemma abs_boolSign_real (b : Bool) : |(boolSign b : ℝ)| = 1 := by
  cases b <;> norm_num [boolSign]

private lemma boolSign_eq_ite (b : Bool) : (boolSign b : ℝ) = if b then 1 else -1 := by
  cases b <;> simp [boolSign]

private noncomputable def signedAnnularProg {H : Type u} [AddCommGroup H] [DecidableEq H] {r : ℕ}
    (v : Fin r → H) (N : Fin r → ℕ) (α_lo β_hi : Fin r → ℝ) (ε : Fin r → Bool) : Finset H :=
  let B : Fin r → ℕ := fun i ↦ Nat.ceil (max 0 (β_hi i) * (N i : ℝ))
  ((Fintype.piFinset fun i : Fin r ↦ Finset.Icc (-(B i : ℤ)) (B i : ℤ)).filter
    fun m ↦ ∀ i : Fin r,
      α_lo i * (N i : ℝ) ≤ (boolSign (ε i) : ℝ) * (m i : ℝ) ∧
        (boolSign (ε i) : ℝ) * (m i : ℝ) ≤ β_hi i * (N i : ℝ)).image
    fun m ↦ ∑ i : Fin r, m i • v i

private lemma mem_signedAnnularProg_iff {H : Type u} [AddCommGroup H] [DecidableEq H] {r : ℕ}
    {v : Fin r → H} {N : Fin r → ℕ} {α_lo β_hi : Fin r → ℝ}
    (hα0 : ∀ i : Fin r, 0 ≤ α_lo i) (hαβ : ∀ i : Fin r, α_lo i ≤ β_hi i)
    {ε : Fin r → Bool} {x : H} :
    x ∈ signedAnnularProg v N α_lo β_hi ε ↔
      ∃ m : Fin r → ℤ,
        (∀ i : Fin r,
          α_lo i * (N i : ℝ) ≤ (boolSign (ε i) : ℝ) * (m i : ℝ) ∧
            (boolSign (ε i) : ℝ) * (m i : ℝ) ≤ β_hi i * (N i : ℝ)) ∧
        ∑ i : Fin r, m i • v i = x := by
  simp only [signedAnnularProg, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hβ0 : 0 ≤ β_hi i := (hα0 i).trans (hαβ i)
  have hprod_nn : 0 ≤ (boolSign (ε i) : ℝ) * (m i : ℝ) :=
    (mul_nonneg (hα0 i) (Nat.cast_nonneg (N i))).trans (h i).1
  have habs : |(m i : ℝ)| ≤ (Nat.ceil (max 0 (β_hi i) * (N i : ℝ)) : ℝ) := by
    calc |(m i : ℝ)| = |(boolSign (ε i) : ℝ) * (m i : ℝ)| := by
          rw [abs_mul, abs_boolSign_real, one_mul]
      _ = (boolSign (ε i) : ℝ) * (m i : ℝ) := abs_of_nonneg hprod_nn
      _ ≤ β_hi i * (N i : ℝ) := (h i).2
      _ = max 0 (β_hi i) * (N i : ℝ) := by rw [max_eq_right hβ0]
      _ ≤ (Nat.ceil (max 0 (β_hi i) * (N i : ℝ)) : ℝ) := Nat.le_ceil _
  exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩

/-- Nonstandard signed annular progression (`taovu2016.tex:556–557`):
`P' = {∑ i, n_i • v_i : α_i N_i ≤ ε_i n_i ≤ β_i N_i ∀ i}` for standard `α_lo, β_hi : Fin r → ℝ`
and signs `ε : Fin r → Bool`. -/
noncomputable def ultraSignedAnnularProg {r : ℕ} (v : Fin r → UltraAddGroup α G)
    (N : Fin r → UltraNat α) (α_lo β_hi : Fin r → ℝ) (ε : Fin r → Bool) : UltraFinset α G :=
  UltraFinset.mk fun n ↦
    let := Classical.decEq (G n)
    signedAnnularProg (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n)
      α_lo β_hi ε

private lemma ultraSignedAnnularProg_def {r : ℕ} (v : Fin r → UltraAddGroup α G)
    (N : Fin r → UltraNat α) (α_lo β_hi : Fin r → ℝ) (ε : Fin r → Bool) :
    ultraSignedAnnularProg v N α_lo β_hi ε =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        signedAnnularProg (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n)
          α_lo β_hi ε := by
  rfl

private lemma mem_ultraSignedAnnularProg_boolSign_iff {r : ℕ} {v : Fin r → UltraAddGroup α G}
    {N : Fin r → UltraNat α} {α_lo β_hi : Fin r → ℝ}
    (hα0 : ∀ i : Fin r, 0 ≤ α_lo i) (hαβ : ∀ i : Fin r, α_lo i ≤ β_hi i)
    {ε : Fin r → Bool} {x : UltraAddGroup α G} :
    x ∈ ultraSignedAnnularProg v N α_lo β_hi ε ↔
      ∃ m : Fin r → UltraInt α,
        (∀ i : Fin r,
          (α_lo i : UltraReal α) * UltraNat.toUltraReal (N i) ≤
              ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m i) ∧
            ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m i) ≤
              (β_hi i : UltraReal α) * UltraNat.toUltraReal (N i)) ∧
        ∑ i : Fin r, m i • v i = x := by
  classical
  let N_seq : Fin r → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  have hN_eq : ∀ i, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦ Quotient.out_eq (N i)
  have hv_eq : ∀ i, UltraAddGroup.mk (v i).rep = v i := fun i ↦ UltraAddGroup.mk_rep (v i)
  conv_lhs => rw [← UltraAddGroup.mk_rep x, ultraSignedAnnularProg_def, UltraFinset.mem_mk_iff]
  constructor
  · intro hx
    let m_seq : Fin r → ℕ → ℤ := fun i n ↦
      let := Classical.decEq (G n)
      if h : x.rep n ∈ signedAnnularProg (fun j ↦ (v j).rep n) (fun j ↦ N_seq j n)
          α_lo β_hi ε then
        ((mem_signedAnnularProg_iff hα0 hαβ).mp h).choose i
      else 0
    refine ⟨fun i ↦ (m_seq i : UltraInt α), fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [← hN_eq i, UltraNat.toUltraReal_coe, UltraInt.toUltraReal_coe]
      change ((fun _ : ℕ ↦ α_lo i) : UltraReal α) * _ ≤
        ((fun _ : ℕ ↦ (boolSign (ε i) : ℝ)) : UltraReal α) * _
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
      exact hx.mono fun n hxn ↦ by
        let := Classical.decEq (G n)
        dsimp only [Pi.mul_apply, m_seq]; rw [dite_eq_left hxn]
        exact (((mem_signedAnnularProg_iff hα0 hαβ).mp hxn).choose_spec.1 i).1
    · rw [← hN_eq i, UltraNat.toUltraReal_coe, UltraInt.toUltraReal_coe]
      change ((fun _ : ℕ ↦ (boolSign (ε i) : ℝ)) : UltraReal α) * _ ≤
        ((fun _ : ℕ ↦ β_hi i) : UltraReal α) * _
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
      exact hx.mono fun n hxn ↦ by
        let := Classical.decEq (G n)
        dsimp only [Pi.mul_apply, m_seq]; rw [dite_eq_left hxn]
        exact (((mem_signedAnnularProg_iff hα0 hαβ).mp hxn).choose_spec.1 i).2
    · have hsum : (∑ i : Fin r, (m_seq i : UltraInt α) • v i) =
          UltraAddGroup.mk fun n ↦ ∑ i : Fin r, m_seq i n • (v i).rep n := by
        conv_lhs => arg 2; ext i; rw [← hv_eq i, UltraAddGroup.mk_ultraInt_smul]
        exact Finset.induction_on Finset.univ rfl fun a s ha ih ↦ by
          simp_rw [Finset.sum_insert ha]; rw [ih, UltraAddGroup.mk_add]
      rw [hsum, ← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff]
      exact hx.mono fun n hxn ↦ by
        let := Classical.decEq (G n)
        exact (Finset.sum_congr rfl fun i _ ↦ by dsimp only [m_seq]; rw [dite_eq_left hxn]).trans
          ((mem_signedAnnularProg_iff hα0 hαβ).mp hxn).choose_spec.2
  · rintro ⟨m, hm, hsum⟩
    let m_seq : Fin r → ℕ → ℤ := fun i ↦ Quotient.out (m i)
    have hm_eq : ∀ i, (m_seq i : UltraInt α) = m i := fun i ↦ Quotient.out_eq (m i)
    have hbd_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin r,
        α_lo i * (N_seq i n : ℝ) ≤ (boolSign (ε i) : ℝ) * (m_seq i n : ℝ) ∧
          (boolSign (ε i) : ℝ) * (m_seq i n : ℝ) ≤ β_hi i * (N_seq i n : ℝ) := by
      rw [Filter.eventually_all]
      intro i
      rcases hm i with ⟨h1, h2⟩
      rw [← hN_eq i, ← hm_eq i, UltraNat.toUltraReal_coe, UltraInt.toUltraReal_coe] at h1 h2
      change ((fun _ : ℕ ↦ α_lo i) : UltraReal α) * _ ≤
        ((fun _ : ℕ ↦ (boolSign (ε i) : ℝ)) : UltraReal α) * _ at h1
      change ((fun _ : ℕ ↦ (boolSign (ε i) : ℝ)) : UltraReal α) * _ ≤
        ((fun _ : ℕ ↦ β_hi i) : UltraReal α) * _ at h2
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, Filter.Germ.coe_le] at h1 h2
      exact h1.and h2
    have hsum_mk : UltraAddGroup.mk (fun n ↦ ∑ i : Fin r, m_seq i n • (v i).rep n) = x := by
      have hmk_sum :
          (UltraAddGroup.mk (fun n ↦ ∑ i : Fin r, m_seq i n • (v i).rep n) : UltraAddGroup α G) =
            ∑ i : Fin r,
              (UltraAddGroup.mk (fun n ↦ m_seq i n • (v i).rep n) : UltraAddGroup α G) := by
        have hsub : ∀ s : Finset (Fin r),
            (UltraAddGroup.mk (fun n ↦ ∑ i ∈ s, m_seq i n • (v i).rep n) : UltraAddGroup α G) =
              ∑ i ∈ s,
                (UltraAddGroup.mk (fun n ↦ m_seq i n • (v i).rep n) : UltraAddGroup α G) := by
          intro s; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [← ih, ← UltraAddGroup.mk_add]
        exact hsub Finset.univ
      rw [hmk_sum, ← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← UltraAddGroup.mk_ultraInt_smul, hm_eq i, hv_eq i]
    have hsum_ev : ∀ᶠ n in (α : Filter ℕ), ∑ i : Fin r, m_seq i n • (v i).rep n = x.rep n := by
      rwa [← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff] at hsum_mk
    exact (hbd_ev.and hsum_ev).mono fun n ⟨hbdn, hsumn⟩ ↦ by
      let := Classical.decEq (G n)
      exact (mem_signedAnnularProg_iff hα0 hαβ).mpr ⟨fun i ↦ m_seq i n, hbdn, hsumn⟩

/-- Membership characterization of `ultraSignedAnnularProg` for `0 ≤ α_lo i ≤ β_hi i`. -/
theorem mem_ultraSignedAnnularProg_iff {r : ℕ} {v : Fin r → UltraAddGroup α G}
    {N : Fin r → UltraNat α} {α_lo β_hi : Fin r → ℝ}
    (hα0 : ∀ i : Fin r, 0 ≤ α_lo i) (hαβ : ∀ i : Fin r, α_lo i ≤ β_hi i)
    {ε : Fin r → Bool} {x : UltraAddGroup α G} :
    x ∈ ultraSignedAnnularProg v N α_lo β_hi ε ↔
      ∃ m : Fin r → UltraInt α,
        (∀ i : Fin r,
          (α_lo i : UltraReal α) * UltraNat.toUltraReal (N i) ≤
              (((if ε i then (1 : ℝ) else -1) : ℝ) : UltraReal α) *
                UltraInt.toUltraReal (m i) ∧
            (((if ε i then (1 : ℝ) else -1) : ℝ) : UltraReal α) *
                UltraInt.toUltraReal (m i) ≤
              (β_hi i : UltraReal α) * UltraNat.toUltraReal (N i)) ∧
        ∑ i : Fin r, m i • v i = x := by
  simp_rw [← boolSign_eq_ite]
  exact mem_ultraSignedAnnularProg_boolSign_iff hα0 hαβ

private lemma mem_iterSumset_add_signedAnnularProg (P : UltraCosetProgression α G)
    {α_lo β_hi : Fin P.r → ℝ} (hα0 : ∀ i, 0 ≤ α_lo i) (hαβ : ∀ i, α_lo i ≤ β_hi i)
    (ε : Fin P.r → Bool) :
    ∀ {l : ℕ}, 1 ≤ l → ∀ {x : UltraAddGroup α G},
      x ∈ UltraFinset.iterSumset l
        (P.H.toUltraFinset + ultraSignedAnnularProg P.v P.N α_lo β_hi ε) →
      ∃ h ∈ P.H, ∃ m : Fin P.r → UltraInt α,
        (∀ i : Fin P.r,
          (((l : ℝ) * α_lo i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) ≤
              ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m i) ∧
            ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m i) ≤
              (((l : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i)) ∧
        x = h + ∑ i : Fin P.r, m i • P.v i := by
  intro l hl
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  induction d with
  | zero =>
    intro x hx
    rw [Nat.zero_add, UltraFinset.iterSumset_one, UltraFinset.mem_add] at hx
    rcases hx with ⟨h, hh, p, hp, rfl⟩
    rcases (mem_ultraSignedAnnularProg_boolSign_iff hα0 hαβ).mp hp with ⟨m, hm, rfl⟩
    rw [UltraAddSubgroup.mem_toUltraFinset] at hh
    exact ⟨h, hh, m, fun i ↦ by simpa using hm i, rfl⟩
  | succ d ih =>
    intro x hx
    rw [UltraFinset.iterSumset_succ, UltraFinset.mem_add] at hx
    rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨h₁, hh₁, m₁, hm₁, rfl⟩ := ih (Nat.succ_pos d) hx₁
    rcases UltraFinset.mem_add.mp hx₂ with ⟨h₂, hh₂, p₂, hp₂, rfl⟩
    rcases (mem_ultraSignedAnnularProg_boolSign_iff hα0 hαβ).mp hp₂ with ⟨m₂, hm₂, rfl⟩
    rw [UltraAddSubgroup.mem_toUltraFinset] at hh₂
    refine ⟨h₁ + h₂, add_mem hh₁ hh₂, fun i ↦ m₁ i + m₂ i, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have hcoeff : ((d + 1 + 1 : ℕ) : ℝ) * α_lo i =
          ((d + 1 : ℕ) : ℝ) * α_lo i + α_lo i := by push_cast; ring
      rw [UltraInt.toUltraReal_add, mul_add, hcoeff, ultraReal_const_add, add_mul]
      exact add_le_add (hm₁ i).1 (hm₂ i).1
    · have hcoeff : ((d + 1 + 1 : ℕ) : ℝ) * β_hi i =
          ((d + 1 : ℕ) : ℝ) * β_hi i + β_hi i := by push_cast; ring
      rw [UltraInt.toUltraReal_add, mul_add, hcoeff, ultraReal_const_add, add_mul]
      exact add_le_add (hm₁ i).2 (hm₂ i).2
    · simp only [add_smul, Finset.sum_add_distrib]; abel

/-- Properness of `P` implies the wandering property for every positive-rank signed annular coset
progression `H + ultraSignedAnnularProg v N α_lo β_hi ε` with `0 < α_lo i ≤ β_hi i`
(`taovu2016.tex:558`). -/
theorem hasWanderingProperty_add_ultraSignedAnnularProg (P : UltraCosetProgression α G)
    (hr : 1 ≤ P.r) (hN : ∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) (hproper : P.IsProper)
    {α_lo β_hi : Fin P.r → ℝ} (hα_pos : ∀ i : Fin P.r, 0 < α_lo i)
    (hαβ : ∀ i : Fin P.r, α_lo i ≤ β_hi i) (ε : Fin P.r → Bool) :
    HasWanderingProperty (P.H.toUltraFinset + ultraSignedAnnularProg P.v P.N α_lo β_hi ε) := by
  have hα0 : ∀ i, 0 ≤ α_lo i := fun i ↦ (hα_pos i).le
  let i₀ : Fin P.r := ⟨0, hr⟩
  intro n hn
  let M₀ : ℕ := Nat.ceil ((n : ℝ) * β_hi i₀ / α_lo i₀) + 1
  refine ⟨M₀, fun n' hn' ↦ ?_⟩
  ext x
  simp only [UltraFinset.mem_inter, UltraFinset.mem_empty_iff, iff_false, not_and]
  intro hxn hxn'
  obtain ⟨h₁, hh₁, m₁, hm₁, hxeq₁⟩ :=
    mem_iterSumset_add_signedAnnularProg P hα0 hαβ ε hn hxn
  have hn'1 : 1 ≤ n' := (Nat.succ_pos _).trans_le hn'
  obtain ⟨h₂, hh₂, m₂, hm₂, hxeq₂⟩ :=
    mem_iterSumset_add_signedAnnularProg P hα0 hαβ ε hn'1 hxn'
  have hm_ne : (fun i ↦ m₂ i - m₁ i) ≠ 0 := by
    intro hzero
    have heq0 : m₂ i₀ = m₁ i₀ := sub_eq_zero.mp (congrFun hzero i₀)
    have hcoeff_lt : (n : ℝ) * β_hi i₀ < (n' : ℝ) * α_lo i₀ := by
      have hdiv_lt : (n : ℝ) * β_hi i₀ / α_lo i₀ < (M₀ : ℝ) := by
        dsimp only [M₀]; push_cast; linarith [Nat.le_ceil ((n : ℝ) * β_hi i₀ / α_lo i₀)]
      have hM_lt := (div_lt_iff₀ (hα_pos i₀)).mp hdiv_lt
      have hMn' : (M₀ : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
      exact hM_lt.trans_le (mul_le_mul_of_nonneg_right hMn' (hα0 i₀))
    have hN0_pos : 0 < UltraNat.toUltraReal (P.N i₀) :=
      lt_of_lt_of_le (by rw [UltraNat.toUltraReal_one]; exact Filter.Germ.const_lt zero_lt_one)
        (UltraNat.toUltraReal_le_iff.mpr (hN i₀))
    have hstrict := mul_lt_mul_of_pos_right (Filter.Germ.const_lt hcoeff_lt) hN0_pos
    exact lt_irrefl _ (((hm₁ i₀).2.trans_lt hstrict).trans_le (heq0 ▸ (hm₂ i₀).1))
  have hbig : ∀ i : Fin P.r,
      IsBigO (UltraInt.toUltraReal (m₂ i - m₁ i)) (UltraNat.toUltraReal (P.N i)) := by
    intro i
    have hβ_pos : 0 < β_hi i := (hα_pos i).trans_le (hαβ i)
    have h1_abs : |UltraInt.toUltraReal (m₁ i)| ≤
        (((n : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) := by
      have hnn : 0 ≤ ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₁ i) :=
        (mul_nonneg (Filter.Germ.const_le (mul_nonneg (Nat.cast_nonneg _) (hα0 i)))
          (UltraNat.toUltraReal_nonneg _)).trans (hm₁ i).1
      calc |UltraInt.toUltraReal (m₁ i)|
          = |((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₁ i)| := by
            rw [abs_mul, ← Filter.Germ.const_abs, abs_boolSign_real, ultraReal_const_one, one_mul]
        _ = ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₁ i) :=
            abs_of_nonneg hnn
        _ ≤ (((n : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) := (hm₁ i).2
    have h2_abs : |UltraInt.toUltraReal (m₂ i)| ≤
        (((n' : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) := by
      have hnn : 0 ≤ ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₂ i) :=
        (mul_nonneg (Filter.Germ.const_le (mul_nonneg (Nat.cast_nonneg _) (hα0 i)))
          (UltraNat.toUltraReal_nonneg _)).trans (hm₂ i).1
      calc |UltraInt.toUltraReal (m₂ i)|
          = |((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₂ i)| := by
            rw [abs_mul, ← Filter.Germ.const_abs, abs_boolSign_real, ultraReal_const_one, one_mul]
        _ = ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m₂ i) :=
            abs_of_nonneg hnn
        _ ≤ (((n' : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) := (hm₂ i).2
    refine ⟨((n' : ℝ) + (n : ℝ)) * β_hi i, by positivity, ?_⟩
    rw [UltraInt.toUltraReal_sub]
    calc |UltraInt.toUltraReal (m₂ i) - UltraInt.toUltraReal (m₁ i)|
        ≤ |UltraInt.toUltraReal (m₂ i)| + |UltraInt.toUltraReal (m₁ i)| := abs_sub _ _
      _ ≤ (((n' : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) +
            (((n : ℝ) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) :=
          add_le_add h2_abs h1_abs
      _ = ((((n' : ℝ) + (n : ℝ)) * β_hi i : ℝ) : UltraReal α) * UltraNat.toUltraReal (P.N i) := by
          rw [← add_mul, ← ultraReal_const_add]; congr 2; ring
  have hrel : ∑ i : Fin P.r, (m₂ i - m₁ i) • P.v i ∈ P.H := by
    have heq : ∑ i : Fin P.r, (m₂ i - m₁ i) • P.v i = h₁ - h₂ := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h12 := hxeq₁.symm.trans hxeq₂
      calc ∑ i : Fin P.r, m₂ i • P.v i - ∑ i : Fin P.r, m₁ i • P.v i
          = (h₁ + ∑ i : Fin P.r, m₁ i • P.v i) - (h₂ + ∑ i : Fin P.r, m₁ i • P.v i) := by
            rw [h12]; abel
        _ = h₁ - h₂ := by abel
    rw [heq]; exact sub_mem hh₁ hh₂
  exact (P.isProper_def ▸ hproper) (fun i ↦ m₂ i - m₁ i) hm_ne hbig hrel

private noncomputable def finitaryThinSlice {H : Type u} [AddCommGroup H] [DecidableEq H] {r : ℕ}
    (v : Fin r → H) (N : Fin r → ℕ) (δ : ℝ) (i₀ : Fin r) : Finset H :=
  let D : ℕ := Nat.floor (δ * (N i₀ : ℝ))
  (Fintype.piFinset fun j : Fin r ↦
    if j = i₀ then Finset.Icc (-(D : ℤ)) (D : ℤ)
    else Finset.Icc (-(2 * N j : ℤ)) (2 * N j : ℤ)).image
    fun m ↦ ∑ j : Fin r, m j • v j

private lemma card_add_finitaryThinSlice_le {H : Type u} [AddCommGroup H] [DecidableEq H] {r₀ : ℕ}
    (K : FinAddSubgroup H) (v : Fin (r₀ + 1) → H) (N : Fin (r₀ + 1) → ℕ) (δ : ℝ)
    (i₀ : Fin (r₀ + 1)) :
    (K.carrier + finitaryThinSlice v N δ i₀).card ≤
      K.carrier.card *
        ((2 * Nat.floor (δ * (N i₀ : ℝ)) + 1) *
          ∏ j : Fin r₀, (4 * N (i₀.succAbove j) + 1)) := by
  classical
  refine Finset.card_add_le.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_))
  rw [Fintype.card_piFinset]
  let f : Fin (r₀ + 1) → ℕ := fun j ↦
    (if j = i₀ then
      Finset.Icc (-(Nat.floor (δ * (N i₀ : ℝ)) : ℤ)) (Nat.floor (δ * (N i₀ : ℝ)) : ℤ)
    else Finset.Icc (-(2 * N j : ℤ)) (2 * N j : ℤ)).card
  change ∏ j : Fin (r₀ + 1), f j ≤ _
  rw [Fin.prod_univ_succAbove f i₀]
  have hsame : f i₀ = 2 * Nat.floor (δ * (N i₀ : ℝ)) + 1 := by
    dsimp only [f]; simp only [↓reduceIte, Int.card_Icc]; omega
  have hrest : ∀ j : Fin r₀, f (i₀.succAbove j) = 4 * N (i₀.succAbove j) + 1 := fun j ↦ by
    dsimp only [f]; simp only [Fin.succAbove_ne i₀ j, ↓reduceIte, Int.card_Icc]; omega
  rw [hsame, Finset.prod_congr rfl fun j _ ↦ hrest j]

private noncomputable def ultraThinSlice {r : ℕ} (v : Fin r → UltraAddGroup α G)
    (N : Fin r → UltraNat α) (δ : ℝ) (i₀ : Fin r) : UltraFinset α G :=
  UltraFinset.mk fun n ↦
    let := Classical.decEq (G n)
    finitaryThinSlice (fun j ↦ (v j).rep n) (fun j ↦ (Quotient.out (N j) : ℕ → ℕ) n) δ i₀

private lemma rcard_add_ultraThinSlice_le (P : UltraCosetProgression α G)
    (hN : ∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i)
    (hunbd : ∀ i : Fin P.r, IsUnbounded (UltraNat.toUltraReal (P.N i)))
    {δ : ℝ} (hδ : 0 < δ) (i₀ : Fin P.r) :
    (P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard ≤
      (((3 * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) * P.formalVol := by
  rw [P.formalVol_def]
  cases P with | mk r_P H_P a_P v_P N_P => ?_
  dsimp only at hN hunbd i₀ ⊢
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r_P = r₀ + 1 := ⟨r_P - 1, by have := i₀.2; omega⟩
  let N_seq : Fin (r₀ + 1) → ℕ → ℕ := fun i ↦ Quotient.out (N_P i)
  have hN_eq : ∀ i, ((N_seq i : ℕ → ℕ) : UltraNat α) = N_P i := fun i ↦ Quotient.out_eq (N_P i)
  have hN1_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin (r₀ + 1), 1 ≤ N_seq i n :=
    Filter.eventually_all.mpr fun i ↦ by
      have hi := hN i; rw [← hN_eq i] at hi; exact Filter.Germ.coe_le.mp hi
  let M_δ : ℕ := Nat.ceil (1 / δ) + 1
  have hlarge_ev : ∀ᶠ n in (α : Filter ℕ), 1 ≤ δ * (N_seq i₀ n : ℝ) := by
    have hlt := (isUnbounded_toUltraReal_iff_forall_lt (N_P i₀)).mp (hunbd i₀) M_δ
    rw [← hN_eq i₀, ← Filter.Germ.natCast_def M_δ, Filter.Germ.coe_lt] at hlt
    refine hlt.mono fun n hn ↦ (div_le_iff₀' hδ).mp ?_
    have h1 : 1 / δ ≤ (M_δ : ℝ) := by dsimp only [M_δ]; push_cast; linarith [Nat.le_ceil (1 / δ)]
    exact h1.trans (by exact_mod_cast hn.le)
  have hprod_eq : (∏ i : Fin (r₀ + 1), UltraNat.toUltraReal (N_P i)) =
      ((fun n ↦ ∏ i : Fin (r₀ + 1), (N_seq i n : ℝ)) : UltraReal α) :=
    Finset.induction_on Finset.univ
      (Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl))
      fun a s ha ih ↦ by
        rw [Finset.prod_insert ha, ih, ← hN_eq a, UltraNat.toUltraReal_coe, ← Filter.Germ.coe_mul]
        exact Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun n ↦
          (Finset.prod_insert (f := fun i ↦ (N_seq i n : ℝ)) ha).symm)
  rw [hprod_eq]
  conv_rhs =>
    rw [UltraFinset.rcard_def, ← UltraAddSubgroup.mk_rep H_P, UltraAddSubgroup.toUltraFinset_mk,
      UltraFinset.card_mk, UltraNat.toUltraReal_coe, ← Filter.Germ.coe_mul]
  conv_lhs =>
    rw [UltraFinset.rcard_def, ← UltraAddSubgroup.mk_rep H_P, UltraAddSubgroup.toUltraFinset_mk,
      ultraThinSlice, UltraFinset.mk_add, UltraFinset.card_mk, UltraNat.toUltraReal_coe]
  change _ ≤ ((fun _ : ℕ ↦ 3 * (5 : ℝ) ^ (r₀ + 1) * δ) : UltraReal α) * _
  rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  refine (hN1_ev.and hlarge_ev).mono fun n ⟨h1n, hδn⟩ ↦ ?_
  let := Classical.decEq (G n)
  dsimp only [Pi.mul_apply]
  have hcard_real : (((H_P.rep n).carrier + finitaryThinSlice (fun j ↦ (v_P j).rep n)
      (fun j ↦ N_seq j n) δ i₀).card : ℝ) ≤
      ((H_P.rep n).carrier.card : ℝ) *
        (((2 * Nat.floor (δ * (N_seq i₀ n : ℝ)) + 1 : ℕ) : ℝ) *
          ∏ j : Fin r₀, ((4 * N_seq (i₀.succAbove j) n + 1 : ℕ) : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (card_add_finitaryThinSlice_le (H_P.rep n)
      (fun j ↦ (v_P j).rep n) (fun j ↦ N_seq j n) δ i₀)
    simpa only [Nat.cast_mul, Nat.cast_prod] using h
  have hslice_factor : ((2 * Nat.floor (δ * (N_seq i₀ n : ℝ)) + 1 : ℕ) : ℝ) ≤
      3 * δ * (N_seq i₀ n : ℝ) := by
    have hfl := Nat.floor_le (a := δ * (N_seq i₀ n : ℝ)) (by positivity)
    push_cast; linarith
  have hrest_factor :
      (∏ j : Fin r₀, ((4 * N_seq (i₀.succAbove j) n + 1 : ℕ) : ℝ)) ≤
        (5 : ℝ) ^ (r₀ + 1) * ∏ j : Fin r₀, (N_seq (i₀.succAbove j) n : ℝ) := by
    have hstep : ∀ s : Finset (Fin r₀),
        (∏ j ∈ s, ((4 * N_seq (i₀.succAbove j) n + 1 : ℕ) : ℝ)) ≤
          ∏ j ∈ s, (5 * (N_seq (i₀.succAbove j) n : ℝ)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have h1a : (1 : ℝ) ≤ (N_seq (i₀.succAbove a) n : ℝ) := by exact_mod_cast h1n _
        have ha_le : ((4 * N_seq (i₀.succAbove a) n + 1 : ℕ) : ℝ) ≤
            5 * (N_seq (i₀.succAbove a) n : ℝ) := by push_cast; linarith
        exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    calc ∏ j : Fin r₀, ((4 * N_seq (i₀.succAbove j) n + 1 : ℕ) : ℝ)
        ≤ ∏ j : Fin r₀, (5 * (N_seq (i₀.succAbove j) n : ℝ)) := hstep Finset.univ
      _ = (5 : ℝ) ^ r₀ * ∏ j : Fin r₀, (N_seq (i₀.succAbove j) n : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (5 : ℝ) ^ (r₀ + 1) * ∏ j : Fin r₀, (N_seq (i₀.succAbove j) n : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r₀))
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hprod_split : (∏ i : Fin (r₀ + 1), (N_seq i n : ℝ)) =
      (N_seq i₀ n : ℝ) * ∏ j : Fin r₀, (N_seq (i₀.succAbove j) n : ℝ) :=
    Fin.prod_univ_succAbove (fun i ↦ (N_seq i n : ℝ)) i₀
  calc (((H_P.rep n).carrier + finitaryThinSlice (fun j ↦ (v_P j).rep n)
          (fun j ↦ N_seq j n) δ i₀).card : ℝ)
      ≤ ((H_P.rep n).carrier.card : ℝ) *
          ((3 * δ * (N_seq i₀ n : ℝ)) *
            ((5 : ℝ) ^ (r₀ + 1) * ∏ j : Fin r₀, (N_seq (i₀.succAbove j) n : ℝ))) :=
        hcard_real.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hslice_factor hrest_factor (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (by positivity)) (Nat.cast_nonneg _))
    _ = 3 * (5 : ℝ) ^ (r₀ + 1) * δ *
          (((H_P.rep n).carrier.card : ℝ) * ∏ i : Fin (r₀ + 1), (N_seq i n : ℝ)) := by
        rw [hprod_split]; ring

private lemma symBox_two_le_signedAnnular_sup_thinSlice {r : ℕ}
    (H : UltraAddSubgroup α G) (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    H.toUltraFinset + ultraSymBoxProg v (fun i ↦ (2 : UltraNat α) * N i) ≤
      (Finset.univ.sup fun ε : Fin r → Bool ↦
        H.toUltraFinset + ultraSignedAnnularProg v N (fun _ ↦ δ) (fun _ ↦ 2) ε) ∪
      (Finset.univ.sup fun i₀ : Fin r ↦ H.toUltraFinset + ultraThinSlice v N δ i₀) := by
  classical
  rw [UltraFinset.le_iff_subset]; intro x hx
  rcases UltraFinset.mem_add.mp hx with ⟨h, hh, p, hp, rfl⟩
  rcases mem_ultraSymBoxProg_iff.mp hp with ⟨m, hm, rfl⟩
  by_cases hall : ∀ i : Fin r,
      (δ : UltraReal α) * UltraNat.toUltraReal (N i) ≤ |UltraInt.toUltraReal (m i)|
  · let ε : Fin r → Bool := fun i ↦ decide ((0 : UltraInt α) ≤ m i)
    refine (UltraFinset.mem_union _ _ _).mpr (Or.inl ?_)
    rw [UltraFinset.mem_finset_sup]
    refine ⟨ε, Finset.mem_univ ε, UltraFinset.mem_add.mpr ⟨h, hh, _, ?_, rfl⟩⟩
    refine (mem_ultraSignedAnnularProg_boolSign_iff (fun _ ↦ hδ0.le) (fun _ ↦ hδ2)).mpr
      ⟨m, fun i ↦ ?_, rfl⟩
    have hsign_eq : ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m i) =
        |UltraInt.toUltraReal (m i)| := by
      dsimp only [ε]
      by_cases hmi : (0 : UltraInt α) ≤ m i
      · rw [decide_eq_true hmi]
        have hnn : (0 : UltraReal α) ≤ UltraInt.toUltraReal (m i) := by
          rwa [← UltraInt.toUltraReal_zero, UltraInt.toUltraReal_le_iff]
        have hbs : ((boolSign true : ℝ) : UltraReal α) = 1 :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ by norm_num [boolSign])
        rw [hbs, one_mul, abs_of_nonneg hnn]
      · rw [decide_eq_false hmi]
        have hnp : UltraInt.toUltraReal (m i) ≤ 0 := by
          rw [← UltraInt.toUltraReal_zero, UltraInt.toUltraReal_le_iff]
          exact (ultraInt_nonneg_or_nonpos (m i)).resolve_left hmi
        have hbs : ((boolSign false : ℝ) : UltraReal α) = -1 :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ by norm_num [boolSign])
        rw [hbs, neg_one_mul, abs_of_nonpos hnp]
    rw [hsign_eq]
    have hm_real := UltraInt.toUltraReal_le_iff.mpr (hm i)
    rw [← UltraInt.toUltraReal_abs, UltraNat.toUltraReal_toUltraInt, UltraNat.toUltraReal_mul]
      at hm_real
    have h2 : UltraNat.toUltraReal (2 : UltraNat α) = ((2 : ℝ) : UltraReal α) :=
      Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    exact ⟨hall i, h2 ▸ hm_real⟩
  · push Not at hall; rcases hall with ⟨i₀, hi₀_lt⟩
    refine (UltraFinset.mem_union _ _ _).mpr (Or.inr ?_)
    rw [UltraFinset.mem_finset_sup]
    refine ⟨i₀, Finset.mem_univ i₀, UltraFinset.mem_add.mpr ⟨h, hh, _, ?_, rfl⟩⟩
    let N_seq : Fin r → ℕ → ℕ := fun j ↦ Quotient.out (N j)
    let m_seq : Fin r → ℕ → ℤ := fun j ↦ Quotient.out (m j)
    have hN_eq : ∀ j, ((N_seq j : ℕ → ℕ) : UltraNat α) = N j := fun j ↦ Quotient.out_eq (N j)
    have hm_eq : ∀ j, (m_seq j : UltraInt α) = m j := fun j ↦ Quotient.out_eq (m j)
    have hsum_eq : (∑ j : Fin r, m j • v j) =
        UltraAddGroup.mk fun n ↦ ∑ j : Fin r, m_seq j n • (v j).rep n := by
      conv_lhs =>
        arg 2; ext j; rw [← hm_eq j, ← UltraAddGroup.mk_rep (v j), UltraAddGroup.mk_ultraInt_smul]
      exact Finset.induction_on Finset.univ rfl fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]; rw [ih, UltraAddGroup.mk_add]
    have hlt_ev : ∀ᶠ n in (α : Filter ℕ),
        |m_seq i₀ n| ≤ (Nat.floor (δ * (N_seq i₀ n : ℝ)) : ℤ) := by
      rw [← hm_eq i₀, ← hN_eq i₀, UltraInt.toUltraReal_coe, UltraNat.toUltraReal_coe,
        Filter.Germ.abs_def, Filter.Germ.map_coe] at hi₀_lt
      change _ < ((fun _ : ℕ ↦ δ) : UltraReal α) * _ at hi₀_lt
      rw [← Filter.Germ.coe_mul, Filter.Germ.coe_lt] at hi₀_lt
      refine hi₀_lt.mono fun n hn ↦ ?_
      dsimp only [Function.comp_apply, Pi.mul_apply] at hn
      rw [← Int.natCast_natAbs]
      refine Int.ofNat_le.mpr (Nat.le_floor ?_)
      have hcast : ((m_seq i₀ n).natAbs : ℝ) = |(m_seq i₀ n : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs (m_seq i₀ n), Int.cast_natCast]
      linarith
    have hbd_ev : ∀ᶠ n in (α : Filter ℕ), ∀ j : Fin r, |m_seq j n| ≤ 2 * (N_seq j n : ℤ) :=
      Filter.eventually_all.mpr fun j ↦ by
        have hj := hm j
        have h2cast : (2 : UltraNat α) = ((2 : ℕ) : UltraNat α) := rfl
        rw [← hm_eq j, ← hN_eq j, h2cast, UltraNat.toUltraInt_mul, UltraNat.toUltraInt_natCast]
          at hj
        have h2int : ((2 : ℕ) : UltraInt α) = ((fun _ : ℕ ↦ (2 : ℤ)) : UltraInt α) :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
        rw [Filter.Germ.abs_def, Filter.Germ.map_coe, h2int, UltraNat.toUltraInt_coe,
          ← Filter.Germ.coe_mul, Filter.Germ.coe_le] at hj
        exact hj
    rw [hsum_eq, ultraThinSlice, UltraFinset.mem_mk_iff]
    refine (hlt_ev.and hbd_ev).mono fun n ⟨hltn, hbdn⟩ ↦ ?_
    let := Classical.decEq (G n)
    dsimp only [N_seq] at hltn hbdn
    refine Finset.mem_image.mpr ⟨fun j ↦ m_seq j n, Fintype.mem_piFinset.mpr fun j ↦ ?_, rfl⟩
    by_cases hj : j = i₀
    · subst hj; simp only [↓reduceIte, Finset.mem_Icc]; exact abs_le.mp hltn
    · simp only [hj, ↓reduceIte, Finset.mem_Icc]; exact abs_le.mp (hbdn j)

/-- Elimination of positive rank under `\eqref{nvr}` and basepoint-independent relations, yielding
a commensurate large subgroup `H` (`taovu2016.tex:517–563`). -/
theorem exists_commensurate_subgroup_of_large_residual {m : ℕ} {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A)
    {H_fam : Fin m → UltraAddSubgroup α G}
    (hA'_sdiff : A \ A' ≤ Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset)
    (hA'_large : IsLarge A')
    (h_avoid_A' : ∀ l : Fin m, ∀ x : UltraAddGroup α G,
      Avoids (UltraAddSubgroup.coset x (H_fam l)) A') :
    ∃ H : UltraAddSubgroup α G,
      IsLarge H.toUltraFinset ∧
      Commensurate A' H.toUltraFinset ∧
      Occupies A H.toUltraFinset ∧
      (∀ l : Fin m, Avoids (H_fam l).toUltraFinset H.toUltraFinset) ∧
      (∀ z : UltraAddGroup α G, Avoids (A \ A') (UltraAddSubgroup.coset z H)) := by
  classical
  obtain ⟨P, hP, hproper, hunbd, hdichot⟩ :=
    exists_proper_unbounded_basepoint_dichotomy hA hA'_sub hA'_sdiff hA'_large h_avoid_A'
  have ⟨hPN1, hP_comm, hP_vol⟩ := isGoodProgressionFor_def A' P ▸ hP
  rcases hdichot with hno_rel | ⟨c_vec, hPa, hc_bd⟩
  · exfalso
    have hwand := hasWanderingProperty_of_no_basepoint_relation P hno_rel
    have hP_sub : P.toUltraFinset ≤
        P.a +ᵥ (P.H.toUltraFinset + ultraSymBoxProg P.v (fun i ↦ (1 : UltraNat α) * P.N i)) := by
      rw [UltraFinset.le_iff_subset]; intro x hx
      rw [P.toUltraFinset_def] at hx
      rcases UltraFinset.mem_add.mp hx with ⟨h, hh, p, hp, rfl⟩
      rcases mem_ultraOneIdxProg_iff.mp hp with ⟨m_p, hm_p, rfl⟩
      rw [UltraFinset.mem_vadd]
      refine ⟨h + ∑ i : Fin P.r, m_p i • P.v i,
        UltraFinset.mem_add.mpr ⟨h, hh, _, ?_, rfl⟩, by abel⟩
      refine mem_ultraSymBoxProg_iff.mpr ⟨m_p, fun i ↦ ?_, rfl⟩
      have h01 : (0 : UltraInt α) ≤ 1 := by
        rw [← UltraNat.toUltraInt_one]; exact UltraNat.toUltraInt_nonneg 1
      simpa [one_mul, abs_of_nonneg (h01.trans (hm_p i).1)] using (hm_p i).2
    have hsmal := isLittleO_sdiff_inter_iterSumset_of_le_vadd_symBox hA'_sdiff hP h_avoid_A' hP_sub
    exact (occupies_iff_not_avoids _ _).mp hP_comm.2
      (avoids_of_hasWanderingProperty hwand hA hA'_sub hA'_large ⟨1, hsmal⟩)
  · have hr0 : P.r = 0 := by
      by_contra hr_ne
      have hr1 : 1 ≤ P.r := by omega
      have hP_le_sym2 : P.toUltraFinset ≤
          P.H.toUltraFinset + ultraSymBoxProg P.v (fun i ↦ (2 : UltraNat α) * P.N i) := by
        rw [UltraFinset.le_iff_subset]; intro x hx
        rw [P.toUltraFinset_def] at hx
        rcases UltraFinset.mem_add.mp hx with ⟨h, hh, p, hp, rfl⟩
        rcases mem_ultraOneIdxProg_iff.mp hp with ⟨m_p, hm_p, rfl⟩
        refine UltraFinset.mem_add.mpr ⟨h, hh, P.a + ∑ i : Fin P.r, m_p i • P.v i, ?_, rfl⟩
        rw [hPa, ← Finset.sum_add_distrib]
        refine mem_ultraSymBoxProg_iff.mpr ⟨fun i ↦ c_vec i + m_p i, fun i ↦ ?_,
          Finset.sum_congr rfl fun i _ ↦ add_smul (c_vec i) (m_p i) (P.v i)⟩
        have h01 : (0 : UltraInt α) ≤ 1 := by
          rw [← UltraNat.toUltraInt_one]; exact UltraNat.toUltraInt_nonneg 1
        have hm_abs : |m_p i| ≤ UltraNat.toUltraInt (P.N i) := by
          simpa [abs_of_nonneg (h01.trans (hm_p i).1)] using (hm_p i).2
        have h2 : UltraNat.toUltraInt ((2 : UltraNat α) * P.N i) =
            2 * UltraNat.toUltraInt (P.N i) := by
          have h2n : (2 : UltraNat α) = ((2 : ℕ) : UltraNat α) := rfl
          rw [h2n, UltraNat.toUltraInt_mul, UltraNat.toUltraInt_natCast]; rfl
        rw [h2, two_mul]
        exact (abs_add_le _ _).trans (add_le_add (hc_bd i) hm_abs)
      have hfvol_bigO_A' : IsBigO P.formalVol A'.rcard := hP_vol.trans hP_comm.hasComparableSize.2
      rcases hfvol_bigO_A' with ⟨C_vol, hC_vol, hC_vol_le⟩
      rw [abs_of_nonneg P.formalVol_nonneg] at hC_vol_le
      have hav_PA' : Avoids P.toUltraFinset A' := by
        rw [avoids_iff]
        intro η hη
        rw [UltraFinset.abs_rcard]
        let K_const : ℝ := 3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * C_vol + 1
        have hK_pos : 0 < K_const := by dsimp only [K_const]; positivity
        let δ : ℝ := min 1 (η / (2 * K_const))
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη (by positivity))
        have hδ_le2 : δ ≤ 2 := (min_le_left _ _).trans (by norm_num)
        have hbox_av : ∀ ε : Fin P.r → Bool,
            Avoids (P.H.toUltraFinset +
              ultraSignedAnnularProg P.v P.N (fun _ ↦ δ) (fun _ ↦ 2) ε) A' := fun ε ↦ by
          have hwand_ε := hasWanderingProperty_add_ultraSignedAnnularProg P hr1 hPN1 hproper
            (fun _ ↦ hδ_pos) (fun _ ↦ hδ_le2) ε
          have hsub_ε : P.H.toUltraFinset +
              ultraSignedAnnularProg P.v P.N (fun _ ↦ δ) (fun _ ↦ 2) ε ≤
              (0 : UltraAddGroup α G) +ᵥ (P.H.toUltraFinset +
                ultraSymBoxProg P.v (fun i ↦ ((2 : ℕ) : UltraNat α) * P.N i)) := by
            rw [UltraFinset.zero_vadd]
            refine UltraFinset.add_mono le_rfl ?_
            rw [UltraFinset.le_iff_subset]; intro x hx
            rcases (mem_ultraSignedAnnularProg_boolSign_iff (fun _ ↦ hδ_pos.le)
              (fun _ ↦ hδ_le2)).mp hx with ⟨m_x, hm_x, rfl⟩
            refine mem_ultraSymBoxProg_iff.mpr ⟨m_x, fun i ↦ ?_, rfl⟩
            rw [← UltraInt.toUltraReal_le_iff, ← UltraInt.toUltraReal_abs,
              UltraNat.toUltraReal_toUltraInt, UltraNat.toUltraReal_mul,
              UltraNat.toUltraReal_natCast]
            have hnn : 0 ≤ ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m_x i) :=
              (mul_nonneg (Filter.Germ.const_le hδ_pos.le)
                (UltraNat.toUltraReal_nonneg _)).trans (hm_x i).1
            have habs_eq : |UltraInt.toUltraReal (m_x i)| =
                ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m_x i) := by
              calc |UltraInt.toUltraReal (m_x i)|
                  = |((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m_x i)| := by
                    rw [abs_mul, ← Filter.Germ.const_abs, abs_boolSign_real, ultraReal_const_one,
                      one_mul]
                _ = ((boolSign (ε i) : ℝ) : UltraReal α) * UltraInt.toUltraReal (m_x i) :=
                    abs_of_nonneg hnn
            have h2c : ((2 : ℝ) : UltraReal α) = ((2 : ℕ) : UltraReal α) :=
              Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ by norm_num)
            rw [habs_eq, ← h2c]
            exact (hm_x i).2
          have hsmal_ε := isLittleO_sdiff_inter_iterSumset_of_le_vadd_symBox hA'_sdiff hP
            h_avoid_A' hsub_ε
          exact avoids_of_hasWanderingProperty hwand_ε hA hA'_sub hA'_large ⟨1, hsmal_ε⟩
        have hunion_av : Avoids (Finset.univ.sup fun ε : Fin P.r → Bool ↦
            P.H.toUltraFinset + ultraSignedAnnularProg P.v P.N (fun _ ↦ δ) (fun _ ↦ 2) ε) A' :=
          avoids_finset_sup_left Finset.univ fun ε _ ↦ hbox_av ε
        have hpart₁ := (avoids_iff _ _).mp hunion_av (η / 2) (half_pos hη)
        rw [UltraFinset.abs_rcard] at hpart₁
        have hstrip_le : (Finset.univ.sup fun i₀ : Fin P.r ↦
            P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard ≤
            ((η / 2 : ℝ) : UltraReal α) * A'.rcard := by
          have hsum_strip : (Finset.univ.sup fun i₀ : Fin P.r ↦
              P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard ≤
              ∑ i₀ : Fin P.r, (P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard :=
            UltraFinset.rcard_finset_sup_le Finset.univ _
          have hsum_bd : (∑ i₀ : Fin P.r,
              (P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard) ≤
              (((3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) * P.formalVol := by
            calc ∑ i₀ : Fin P.r, (P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard
                ≤ ∑ _i₀ : Fin P.r,
                    (((3 * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) * P.formalVol :=
                  Finset.sum_le_sum fun i₀ _ ↦ rcard_add_ultraThinSlice_le P hPN1 hunbd hδ_pos i₀
              _ = (((3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) * P.formalVol := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have hrcast : (P.r : UltraReal α) = ((P.r : ℝ) : UltraReal α) :=
                    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
                  rw [hrcast, ← mul_assoc, ← ultraReal_const_mul]
                  congr 2; ring
          have hcoeff_le : 3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ * C_vol ≤ η / 2 := by
            have hδ_eta : δ ≤ η / (2 * K_const) := min_le_right _ _
            have hprod_le : 3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * C_vol ≤ K_const := by
              dsimp only [K_const]; linarith
            calc 3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ * C_vol
                = (3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * C_vol) * δ := by ring
              _ ≤ K_const * (η / (2 * K_const)) :=
                  mul_le_mul hprod_le hδ_eta hδ_pos.le hK_pos.le
              _ = η / 2 := by field_simp [hK_pos.ne']
          calc (Finset.univ.sup fun i₀ : Fin P.r ↦
                P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard
              ≤ (((3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) * P.formalVol :=
                hsum_strip.trans hsum_bd
            _ ≤ (((3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ : ℝ)) : UltraReal α) *
                  ((C_vol : UltraReal α) * A'.rcard) :=
                mul_le_mul_of_nonneg_left hC_vol_le (Filter.Germ.const_le (by positivity))
            _ = (((3 * (P.r : ℝ) * (5 : ℝ) ^ P.r * δ * C_vol : ℝ)) : UltraReal α) * A'.rcard := by
                rw [← mul_assoc, ← ultraReal_const_mul]
            _ ≤ ((η / 2 : ℝ) : UltraReal α) * A'.rcard :=
                mul_le_mul_of_nonneg_right (Filter.Germ.const_le hcoeff_le)
                  (UltraFinset.rcard_nonneg _)
        have hcov_P := hP_le_sym2.trans
          (symBox_two_le_signedAnnular_sup_thinSlice P.H P.v P.N hδ_pos hδ_le2)
        have hcov_inter : P.toUltraFinset ∩ A' ≤
            ((Finset.univ.sup fun ε : Fin P.r → Bool ↦
              P.H.toUltraFinset + ultraSignedAnnularProg P.v P.N (fun _ ↦ δ) (fun _ ↦ 2) ε) ∩ A') ∪
            (Finset.univ.sup fun i₀ : Fin P.r ↦
              P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀) := by
          rw [UltraFinset.le_iff_subset]; intro x hx
          rw [UltraFinset.mem_inter] at hx
          have hxu := UltraFinset.le_iff_subset.mp hcov_P x hx.1
          rw [UltraFinset.mem_union] at hxu ⊢
          exact hxu.imp (fun h1 ↦ (UltraFinset.mem_inter x _ _).mpr ⟨h1, hx.2⟩) id
        calc (P.toUltraFinset ∩ A').rcard
            ≤ ((Finset.univ.sup fun ε : Fin P.r → Bool ↦
                P.H.toUltraFinset +
                  ultraSignedAnnularProg P.v P.N (fun _ ↦ δ) (fun _ ↦ 2) ε) ∩ A').rcard +
              (Finset.univ.sup fun i₀ : Fin P.r ↦
                P.H.toUltraFinset + ultraThinSlice P.v P.N δ i₀).rcard :=
              (UltraFinset.rcard_mono hcov_inter).trans (UltraFinset.rcard_union_le _ _)
          _ ≤ ((η / 2 : ℝ) : UltraReal α) * A'.rcard + ((η / 2 : ℝ) : UltraReal α) * A'.rcard :=
              add_le_add hpart₁ hstrip_le
          _ = (η : UltraReal α) * A'.rcard := by
              rw [← add_mul, ← ultraReal_const_add]; congr 2; ring
      exact (occupies_iff_not_avoids _ _).mp hP_comm.2 hav_PA'
    have hset_eq : P.toUltraFinset = P.H.toUltraFinset := by
      cases P with | mk r_P H_P a_P v_P N_P => ?_
      dsimp only at hr0 hPa ⊢; subst hr0
      have ha0 : a_P = 0 := by simpa using hPa
      subst ha0
      rw [UltraCosetProgression.toUltraFinset_def]; dsimp only
      rw [ultraOneIdxProg_zero_rank, UltraFinset.add_zero_singleton]
    have hcomm : Commensurate A' P.H.toUltraFinset := hset_eq ▸ hP_comm
    have hH_large : IsLarge P.H.toUltraFinset :=
      hcomm.hasComparableSize.isLarge_iff.mp hA'_large
    have hocc_AH : Occupies A P.H.toUltraFinset := hcomm.1.mono_left hA'_sub
    have hav_fam : ∀ l : Fin m, Avoids (H_fam l).toUltraFinset P.H.toUltraFinset :=
      fun l ↦ avoids_subgroups_of_commensurate_coset_avoids hcomm (h_avoid_A' l)
    have hsdiff_av : ∀ z : UltraAddGroup α G, Avoids (A \ A') (UltraAddSubgroup.coset z P.H) := by
      intro z
      have hsup_av : Avoids (Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset)
          (UltraAddSubgroup.coset z P.H) := by
        refine avoids_finset_sup_left Finset.univ fun l _ ↦ ?_
        simpa only [UltraAddSubgroup.coset_zero] using
          avoids_coset_of_avoids_subgroups (hav_fam l) 0 z
      exact hsup_av.mono_left hA'_sdiff
    exact ⟨P.H, hH_large, hcomm, hocc_AH, hav_fam, hsdiff_av⟩

end WanderingElimination

/-! ### Proposition 3.1: Commensurate Supergroup Avoiding Residual Cosets -/

section Proposition31

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma exists_finite_cosets_occupying {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A) {H : UltraAddSubgroup α G}
    (hH_large : IsLarge H.toUltraFinset) (hcomm : Commensurate A' H.toUltraFinset)
    (h_sdiff_avoids : ∀ z : UltraAddGroup α G, Avoids (A \ A') (UltraAddSubgroup.coset z H)) :
    ∃ xs : List (UltraAddGroup α G),
      (∀ y ∈ xs, Occupies (UltraAddSubgroup.coset y H) A') ∧
      ∀ x : UltraAddGroup α G, Occupies (UltraAddSubgroup.coset x H) A' →
        ∃ y ∈ xs, UltraAddSubgroup.coset x H = UltraAddSubgroup.coset y H := by
  classical
  have hA'_large : IsLarge A' := hcomm.hasComparableSize.isLarge_iff.mpr hH_large
  by_contra hno; push Not at hno
  let next (xs : List (UltraAddGroup α G)) : UltraAddGroup α G :=
    if h : ∀ y ∈ xs, Occupies (UltraAddSubgroup.coset y H) A' then (hno xs h).choose else 0
  let pref : ℕ → List (UltraAddGroup α G) := fun n ↦ Nat.rec [] (fun _ ls ↦ next ls :: ls) n
  have hpref_occ : ∀ n : ℕ, ∀ y ∈ pref n, Occupies (UltraAddSubgroup.coset y H) A' := by
    intro n; induction n with
    | zero => intro _ hy; simp [pref] at hy
    | succ n ih =>
      intro y hy; change y ∈ next (pref n) :: pref n at hy
      rcases List.mem_cons.mp hy with rfl | htail
      · dsimp only [next]; rw [dite_eq_left ih]; exact (hno (pref n) ih).choose_spec.1
      · exact ih y htail
  let x_seq : ℕ → UltraAddGroup α G := fun n ↦ next (pref n)
  have hx_occ : ∀ n : ℕ, Occupies (UltraAddSubgroup.coset (x_seq n) H) A' := fun n ↦ by
    dsimp only [x_seq, next]; rw [dite_eq_left (hpref_occ n)]
    exact (hno (pref n) (hpref_occ n)).choose_spec.1
  have hx_mem_pref : ∀ {m n : ℕ}, m < n → x_seq m ∈ pref n := by
    intro m n hmn; induction n with
    | zero => omega
    | succ n ih =>
      change x_seq m ∈ next (pref n) :: pref n
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt)
  have hdisj : Pairwise fun n m : ℕ ↦
      UltraAddSubgroup.coset (x_seq n) H ∩ UltraAddSubgroup.coset (x_seq m) H = ∅ := by
    have hlt_disj : ∀ {m n : ℕ}, m < n →
        UltraAddSubgroup.coset (x_seq n) H ∩ UltraAddSubgroup.coset (x_seq m) H = ∅ := by
      intro m n hmn
      have hne_coset :
          UltraAddSubgroup.coset (x_seq n) H ≠ UltraAddSubgroup.coset (x_seq m) H := by
        dsimp only [x_seq, next]; rw [dite_eq_left (hpref_occ n)]
        exact (hno (pref n) (hpref_occ n)).choose_spec.2 (x_seq m) (hx_mem_pref hmn)
      rw [← UltraFinset.disjoint_iff_inter_eq_empty]
      exact UltraAddSubgroup.coset_disjoint_of_notMem
        (fun hmem ↦ hne_coset (UltraAddSubgroup.coset_eq_coset_iff.mpr hmem))
    intro n m hnm; rcases lt_or_gt_of_ne hnm with hlt | hgt
    · rw [inter_comm_ultraFinset]; exact hlt_disj hlt
    · exact hlt_disj hgt
  have hwand : IsWanderingSeq (fun n ↦ UltraAddSubgroup.coset (x_seq n) H) :=
    isWanderingSeq_coset H hdisj
  have htrick : ∀ n : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ z : UltraAddGroup α G,
      IsLittleO ((z +ᵥ A') ∩ (A \ A') ∩
        (UltraAddSubgroup.coset (x_seq n) H + UltraAddSubgroup.coset (x_seq m) H)).rcard
        A'.rcard := fun n ↦ ⟨0, fun m _ z ↦ by
    rw [UltraAddSubgroup.coset_add_coset]
    have hsub : (z +ᵥ A') ∩ (A \ A') ∩ UltraAddSubgroup.coset (x_seq n + x_seq m) H ≤
        (A \ A') ∩ UltraAddSubgroup.coset (x_seq n + x_seq m) H := by
      rw [UltraFinset.le_iff_subset]; intro w hw
      rw [UltraFinset.mem_inter, UltraFinset.mem_inter] at hw
      exact (UltraFinset.mem_inter w _ _).mpr ⟨hw.1.2, hw.2⟩
    have ho_H : IsLittleO ((A \ A') ∩ UltraAddSubgroup.coset (x_seq n + x_seq m) H).rcard
        H.toUltraFinset.rcard := by
      have h := (avoids_iff _ _).mp (h_sdiff_avoids (x_seq n + x_seq m))
      rwa [UltraAddSubgroup.rcard_coset] at h
    exact (ho_H.trans_isBigO hcomm.hasComparableSize.2).mono
      (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hsub) le_rfl⟩
  obtain ⟨n₀, hn₀_av⟩ :=
    exists_avoids_of_isWanderingSeq hA hwand (fun _ ↦ hA'_sub) (fun _ ↦ hA'_large) htrick
  exact (occupies_iff_not_avoids _ _).mp (hx_occ n₀) hn₀_av

/-- **Proposition 3.1** (`\label{fc}`, `taovu2016.tex:566–572`): if `H` is a large subgroup
commensurate with `A' ≤ A` (`A` somewhat sum-closed) and `A \ A'` avoids all cosets of `H`, then
`H` is contained in a commensurate subgroup `H_next` such that `A' \ H_next` avoids all cosets of
`H_next`. -/
theorem exists_commensurate_supergroup_sdiff_avoids_cosets {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A) {H : UltraAddSubgroup α G}
    (hH_large : IsLarge H.toUltraFinset) (hcomm : Commensurate A' H.toUltraFinset)
    (h_sdiff_avoids : ∀ z : UltraAddGroup α G, Avoids (A \ A') (UltraAddSubgroup.coset z H)) :
    ∃ H_next : UltraAddSubgroup α G,
      H ≤ H_next ∧
      Commensurate H.toUltraFinset H_next.toUltraFinset ∧
      ∀ x : UltraAddGroup α G,
        Avoids (A' \ H_next.toUltraFinset) (UltraAddSubgroup.coset x H_next) := by
  have hA'_large : IsLarge A' := hcomm.hasComparableSize.isLarge_iff.mpr hH_large
  obtain ⟨xs, hxs_occ, hxs_cov⟩ :=
    exists_finite_cosets_occupying hA hA'_sub hH_large hcomm h_sdiff_avoids
  have hxs_tor : ∀ y ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • y ∈ H.toAddSubgroup := by
    intro y hy; by_contra hno_tor; push Not at hno_tor
    have hwand : HasWanderingProperty (UltraAddSubgroup.coset y H) :=
      (hasWanderingProperty_coset_iff y H).mpr fun m hm hmy ↦ hno_tor m hm hmy
    have hsmal : ∃ L₀ : ℕ, ∀ l : ℕ, L₀ ≤ l →
        IsLittleO ((A \ A') ∩ UltraFinset.iterSumset l (UltraAddSubgroup.coset y H)).rcard
          A'.rcard := ⟨1, fun l hl ↦ by
      rw [iterSumset_coset hl]
      have ho_H : IsLittleO ((A \ A') ∩ UltraAddSubgroup.coset (l • y) H).rcard
          H.toUltraFinset.rcard := by
        have h := (avoids_iff _ _).mp (h_sdiff_avoids (l • y))
        rwa [UltraAddSubgroup.rcard_coset] at h
      exact ho_H.trans_isBigO hcomm.hasComparableSize.2⟩
    exact (occupies_iff_not_avoids _ _).mp (hxs_occ y hy)
      (avoids_of_hasWanderingProperty hwand hA hA'_sub hA'_large hsmal)
  let H_next := UltraAddSubgroup.adjoinBoundedTorsion H xs hxs_tor
  have hle : H ≤ H_next := UltraAddSubgroup.le_adjoinBoundedTorsion H xs hxs_tor
  have hcomm_next : Commensurate H.toUltraFinset H_next.toUltraFinset :=
    commensurate_adjoinBoundedTorsion H xs hxs_tor
  refine ⟨H_next, hle, hcomm_next, fun x ↦ ?_⟩
  refine avoids_coset_of_commensurate_le hle hcomm_next (fun z ↦ ?_) x
  by_cases hav_z : Avoids (UltraAddSubgroup.coset z H) A'
  · have hav_A'z : Avoids A' (UltraAddSubgroup.coset z H) := by
      rw [avoids_iff, UltraAddSubgroup.rcard_coset, inter_comm_ultraFinset]
      exact ((avoids_iff _ _).mp hav_z).trans_isBigO hcomm.hasComparableSize.1
    exact hav_A'z.mono_left (by
      rw [UltraFinset.le_iff_subset]; intro w hw; exact ((UltraFinset.mem_sdiff w _ _).mp hw).1)
  · obtain ⟨y, hy_mem, hcoset_eq⟩ := hxs_cov z ((occupies_iff_not_avoids _ _).mpr hav_z)
    have hy_in_next : y ∈ H_next :=
      UltraAddSubgroup.mem_adjoinBoundedTorsion H xs hxs_tor y hy_mem
    have hempty : (A' \ H_next.toUltraFinset) ∩ UltraAddSubgroup.coset z H = ∅ := by
      rw [hcoset_eq]; ext w
      simp only [UltraFinset.mem_inter, UltraFinset.mem_sdiff, UltraAddSubgroup.mem_toUltraFinset,
        UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
      intro hw hwy
      exact hw.2 (by
        have hmem : (w - y) + y ∈ H_next.toAddSubgroup :=
          H_next.toAddSubgroup.add_mem
            (UltraAddSubgroup.le_iff_toAddSubgroup.mp hle hwy) hy_in_next
        simpa [sub_add_cancel, UltraAddSubgroup.mem_toAddSubgroup] using hmem)
    rw [avoids_iff, hempty, UltraFinset.rcard_empty]
    exact isLittleO_zero_left _ (UltraFinset.rcard_nonneg _)

/-- Combined Section 3 induction-step construction (`taovu2016.tex:514–575`):
given a somewhat sum-closed set `A`, subgroups `H_1, …, H_m`, and a large residual set `A' ≤ A`
with `A \ A' ≤ ⋃_{l=1}^m H_l` that is transverse to all cosets of `H_1, …, H_m`, there exists a
large subgroup `H_{m+1}` commensurate with `A'`, occupied by `A`, and transverse to `H_1, …, H_m`
such that `A' \ H_{m+1}` avoids all cosets of `H_1, …, H_{m+1}`. -/
theorem exists_next_transverse_subgroup_of_large_residual {m : ℕ} {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A)
    {H_fam : Fin m → UltraAddSubgroup α G}
    (hA'_sdiff : A \ A' ≤ Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset)
    (hA'_large : IsLarge A')
    (h_trans_A' : ∀ l : Fin m, ∀ x : UltraAddGroup α G,
      Transverse A' (UltraAddSubgroup.coset x (H_fam l))) :
    ∃ H_next : UltraAddSubgroup α G,
      IsLarge H_next.toUltraFinset ∧
      Commensurate A' H_next.toUltraFinset ∧
      Occupies A H_next.toUltraFinset ∧
      (∀ l : Fin m, Transverse H_next.toUltraFinset (H_fam l).toUltraFinset) ∧
      (∀ x : UltraAddGroup α G,
        Avoids (A' \ H_next.toUltraFinset) (UltraAddSubgroup.coset x H_next)) ∧
      (∀ l : Fin m, ∀ x : UltraAddGroup α G,
        Avoids (A' \ H_next.toUltraFinset) (UltraAddSubgroup.coset x (H_fam l))) := by
  obtain ⟨H, hH_large, hcomm_A'H, _, _, hsdiff_av⟩ :=
    exists_commensurate_subgroup_of_large_residual hA hA'_sub hA'_sdiff hA'_large
      (fun l x ↦ (h_trans_A' l x).2)
  obtain ⟨H_next, hle, hcomm_HHnext, hav_next⟩ :=
    exists_commensurate_supergroup_sdiff_avoids_cosets hA hA'_sub hH_large hcomm_A'H hsdiff_av
  have hHnext_large : IsLarge H_next.toUltraFinset := hH_large.mono hle
  have hcomm_A'Hnext : Commensurate A' H_next.toUltraFinset := by
    have hocc_right : Occupies H_next.toUltraFinset A' := hcomm_A'H.2.mono_left hle
    have hA'_to_int : IsBigO A'.rcard (A' ∩ H_next.toUltraFinset).rcard := by
      rw [inter_comm_ultraFinset]
      exact ((occupies_iff_isBigO H_next.toUltraFinset A').mp hocc_right).2
    have hHnext_to_A' : IsBigO H_next.toUltraFinset.rcard A'.rcard :=
      hcomm_HHnext.hasComparableSize.2.trans hcomm_A'H.hasComparableSize.2
    exact ⟨(occupies_iff_isBigO A' H_next.toUltraFinset).mpr
      ⟨hHnext_large.ne_empty, hHnext_to_A'.trans hA'_to_int⟩, hocc_right⟩
  have hocc_A : Occupies A H_next.toUltraFinset := hcomm_A'Hnext.1.mono_left hA'_sub
  have htrans_H : ∀ l : Fin m, Transverse H.toUltraFinset (H_fam l).toUltraFinset :=
    fun l ↦ transverse_subgroups_of_commensurate_transverse_coset hcomm_A'H (h_trans_A' l)
  have htrans_Hnext : ∀ l : Fin m, Transverse H_next.toUltraFinset (H_fam l).toUltraFinset :=
    fun l ↦ (transverse_of_commensurate hcomm_HHnext
      (commensurate_of_le_of_isBigO
        (UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem (H_fam l)⟩) le_rfl
        (IsBigO.refl (UltraFinset.rcard_nonneg _)))).mp
      (htrans_H l)
  have hav_fam : ∀ l : Fin m, ∀ x : UltraAddGroup α G,
      Avoids (A' \ H_next.toUltraFinset) (UltraAddSubgroup.coset x (H_fam l)) := fun l x ↦
    (h_trans_A' l x).1.mono_left (by
      rw [UltraFinset.le_iff_subset]; intro w hw; exact ((UltraFinset.mem_sdiff w _ _).mp hw).1)
  exact ⟨H_next, hHnext_large, hcomm_A'Hnext, hocc_A, htrans_Hnext, hav_next, hav_fam⟩

end Proposition31

end Papers.arxiv_1603_03068
