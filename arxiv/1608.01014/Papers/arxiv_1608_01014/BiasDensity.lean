module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr topology and
   difference sets for some abelian groups", arXiv:1608.01014v5
   (Bohr_and_recurrence_revision2_Nov17.tex), https://arxiv.org/abs/1608.01014. Original paper
   copyright (c) 2016–2017 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1608_01014.BiasPartition

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_1608_01014.BohrCriteria
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Cardinality and Asymptotic Density Estimates for the $(C, F)$ Sumset Families

Formalization of the cardinality and density limits in Sections 4.2, 4.3, 5.3, and 5.4 of
`Bohr_and_recurrence_revision2_Nov17.tex`:

- **Section 4.2 ($p = 2$)**: Lemma 4.9 (`lem_baseCardinality`), Equation (4.2)
  (`ncard_iterC2_eq_pow`), Lemma 4.11 (`lem_cCount`), Lemma 4.14 (`lem_cardinality`), and the
  rapidly growing scale sequence constructor (`exists_scaleSeq_C2`).
- **Section 5.3 (general prime $p$)**: Lemma 5.10 (`lem_basepCard`), Equation (5.4)
  (`ncard_iterCp_eq_pow`, `tendsto_ncard_iterCp_div`), Lemma 5.14 (`lem_pCard`), and the rapidly
  growing scale sequence constructor (`exists_scaleSeq_Cp`).

## Main declarations

- **Base cardinality limits (Lemmas 4.9 and 5.10)**:
  `Papers.arxiv_1608_01014.lem_basepCard`, `Papers.arxiv_1608_01014.lem_baseCardinality`.
- **Iterated product counts and density limits (Lemmas 4.11, 4.14, and 5.14)**:
  `Papers.arxiv_1608_01014.ncard_iterCp_eq_pow`, `Papers.arxiv_1608_01014.ncard_iterC2_eq_pow`,
  `Papers.arxiv_1608_01014.tendsto_ncard_iterCp_div`, `Papers.arxiv_1608_01014.lem_cCount`,
  `Papers.arxiv_1608_01014.lem_pCard`, `Papers.arxiv_1608_01014.lem_cardinality`.
- **Inductive scale-sequence constructors (Sections 4.3 and 5.4)**:
  `Papers.arxiv_1608_01014.exists_scaleSeq_C2`, `Papers.arxiv_1608_01014.exists_scaleSeq_Cp`.

## Source correspondence

- Lemma 4.9: `lem_baseCardinality`.
- Equation (4.2) and Lemma 4.11: `ncard_iterC2_eq_pow`, `lem_cCount`.
- Lemma 4.14: `lem_cardinality`.
- Lemma 5.10: `lem_basepCard`.
- Equation (5.4) and Lemma 5.14: `ncard_iterCp_eq_pow`, `tendsto_ncard_iterCp_div`, `lem_pCard`.
- Sections 4.3 and 5.4 scale selection: `exists_scaleSeq_C2`, `exists_scaleSeq_Cp`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open Filter Topology
open scoped Pointwise

/-! ### Remainder accounting and binomial window estimate (Lemma 5.10) -/

private lemma finite_gpLevel_subset {p n : ℕ} [Fact p.Prime] {S : Set (Gp p)}
    (hS : S ⊆ (gpLevel p n : Set (Gp p))) : S.Finite :=
  (finite_gpLevel p n).subset hS

private noncomputable def baseCpRemainder (p : ℕ) [Fact p.Prime] (n k : ℕ) : Set (Gp p) :=
  (gpLevel p n : Set (Gp p)) \ ⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k

private lemma sum_cylContent_zmod {p n : ℕ} [NeZero p] {g : Gp p} (hg : g ∈ gpLevel p n) :
    ∑ y : ZMod p, cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) = 2 ^ n := by
  classical
  have hdisj : Pairwise (Function.onFun Disjoint fun y : ZMod p ↦
      Finset.univ.filter fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ = y) := by
    intro y₁ y₂ hy
    rw [Function.onFun, Finset.disjoint_left]
    intro τ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hy (h₁.symm.trans h₂)
  have hcov :
      Finset.univ.biUnion
          (fun y : ZMod p ↦
            Finset.univ.filter fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ = y) =
        Finset.univ := by
    ext τ
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨gpLevelFinEquiv p n ⟨g, hg⟩ τ, rfl⟩
  have hcard :
      ∑ y : ZMod p, cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) =
        (Finset.univ : Finset (CantorPrefix n)).card := by
    rw [← hcov, Finset.card_biUnion fun y₁ _ y₂ _ hy ↦ hdisj hy]
    exact Finset.sum_congr rfl fun y _ ↦ cylContent_preimage_singleton_eq hg y
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard

private lemma mem_baseCpRemainder_implies_middle (p : ℕ) [Fact p.Prime] {n k : ℕ} (hk : 1 ≤ k)
    {g : Gp p} (hg : g ∈ baseCpRemainder p n k) :
    g ∈ gpLevel p n ∧
      ∃ y : ZMod p,
        (2 ^ n : ℝ) / p - k ≤ cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) ∧
        (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) ≤ (2 ^ n : ℝ) / p + k := by
  classical
  rcases hg with ⟨hg_lvl, hnot⟩
  refine ⟨hg_lvl, ?_⟩
  by_contra hnone
  push Not at hnone
  let S : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p ↦
    (2 ^ n : ℝ) / p + k ≤ cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y})
  have hge : ∀ y ∈ S,
      (2 ^ n : ℝ) / p + k ≤ cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) := fun y hy ↦
    (Finset.mem_filter.mp hy).2
  have hle : ∀ y ∉ S,
      (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) ≤ (2 ^ n : ℝ) / p - k := by
    intro y hy
    have hlt : (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) < (2 ^ n : ℝ) / p + k :=
      not_le.mp fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    by_contra hgt
    have hge_low : (2 ^ n : ℝ) / p - k ≤ cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) :=
      le_of_not_ge hgt
    exact absurd hlt.le (not_le.mpr (hnone y hge_low))
  have hsum_eq : ∑ y : ZMod p, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) =
      (2 ^ n : ℝ) := by
    exact_mod_cast sum_cylContent_zmod hg_lvl
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS_ne : S ≠ ∅ := by
    intro hS
    have hsum_le :
        ∑ y : ZMod p, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) ≤
          ∑ _y : ZMod p, ((2 ^ n : ℝ) / p - k) :=
      Finset.sum_le_sum fun y _ ↦ hle y (hS ▸ Finset.notMem_empty y)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_sub,
      mul_div_cancel₀ _ hp_pos.ne'] at hsum_le
    nlinarith
  have hS_ne_univ : S ≠ Finset.univ := by
    intro huniv
    have hsum_ge :
        ∑ _y : ZMod p, ((2 ^ n : ℝ) / p + k) ≤
          ∑ y : ZMod p, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) : ℝ) :=
      Finset.sum_le_sum fun y _ ↦ hge y (huniv ▸ Finset.mem_univ y)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_add,
      mul_div_cancel₀ _ hp_pos.ne'] at hsum_ge
    nlinarith
  have hS_union : S ∈ ⋃ x : ZMod p, equivariantFinsetClass p x := by
    rw [iUnion_equivariantFinsetClass]
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hS_ne, hS_ne_univ⟩
  obtain ⟨x, hxS⟩ := Set.mem_iUnion.mp hS_union
  have hnegS : (-x) +ᵥ S ∈ equivariantFinsetClass p 0 := by
    have h := (vadd_mem_equivariantFinsetClass_iff (S := S) x (-x)).mpr hxS
    simpa [add_neg_cancel] using h
  have hg_bias : g ∈ biasSetP p n S k := ⟨hg_lvl, hge, hle⟩
  have hshift : constFn p (-x) +ᵥ g ∈ biasSetP p n ((-x) +ᵥ S) k :=
    lem_biasBase_shift p n S k (-x) ▸ Set.mem_vadd_set.mpr ⟨g, hg_bias, rfl⟩
  have hbase : constFn p (-x) +ᵥ g ∈ baseCp p n k :=
    (mem_baseCp_iff p n k _).mpr ⟨(-x) +ᵥ S, hnegS, hshift⟩
  refine hnot (Set.mem_iUnion.mpr ⟨x, Set.mem_vadd_set.mpr ⟨constFn p (-x) +ᵥ g, hbase, ?_⟩⟩)
  simp only [vadd_eq_add, ← add_assoc, ← constFn_add, add_neg_cancel, constFn_zero, zero_add]

private lemma sum_ncard_baseCp_add_remainder (p : ℕ) [Fact p.Prime] {n k : ℕ} (hk : 1 ≤ k) :
    p * (baseCp p n k).ncard + (baseCpRemainder p n k).ncard = p ^ (2 ^ n) := by
  classical
  have hfin : ∀ x : ZMod p, (constFn p x +ᵥ baseCp p n k).Finite := fun x ↦
    finite_gpLevel_subset fun _ h ↦ by
      rcases h with ⟨g, hg, rfl⟩
      exact (gpLevel p n).add_mem (constFn_mem_gpLevel p n x) (baseCp_subset_gpLevel p n k hg)
  have hdisj : Pairwise (Function.onFun Disjoint fun x : ZMod p ↦ constFn p x +ᵥ baseCp p n k) := by
    intro x y hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have h1 : constFn p (x - y) +ᵥ g₁ = g₂ := by
      have h2 : constFn p y + g₂ = constFn p x + g₁ := heq
      have h3 : constFn p x - constFn p y = constFn p (x - y) := by
        ext ω; simp
      rw [vadd_eq_add, ← h3]
      apply eq_of_sub_eq_zero
      calc constFn p x - constFn p y + g₁ - g₂
          = (constFn p x + g₁) - (constFn p y + g₂) := by abel
        _ = 0 := by rw [← h2, sub_self]
    exact Set.disjoint_left.mp (lem_cpDisjoint p hne (by omega))
      ⟨g₁, hg₁, h1⟩ hg₂
  have hU_fin : (⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k).Finite := Set.finite_iUnion hfin
  have hU_sub : (⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k) ⊆ (gpLevel p n : Set (Gp p)) :=
    Set.iUnion_subset fun x _ h ↦ by
      rcases h with ⟨g, hg, rfl⟩
      exact (gpLevel p n).add_mem (constFn_mem_gpLevel p n x) (baseCp_subset_gpLevel p n k hg)
  have hU_card : (⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k).ncard = p * (baseCp p n k).ncard := by
    let F : Finset (Gp p) := (Finset.univ : Finset (ZMod p)).biUnion fun x ↦ (hfin x).toFinset
    have hF_coe : (F : Set (Gp p)) = ⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k := by
      ext g; simp [F]
    rw [← hF_coe, Set.ncard_coe_finset, Finset.card_biUnion]
    · have hterm : ∀ x : ZMod p, ((hfin x).toFinset).card = (baseCp p n k).ncard := fun x ↦ by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact Set.ncard_image_of_injective _ (add_right_injective (constFn p x))
      simp [hterm, Finset.card_univ, ZMod.card]
    · intro x _ y _ hxy
      change Disjoint ((hfin x).toFinset) ((hfin y).toFinset)
      rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hdisj hxy
  have hrem_disj : Disjoint (⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k) (baseCpRemainder p n k) :=
    Set.disjoint_sdiff_right
  have hrem_fin : (baseCpRemainder p n k).Finite :=
    finite_gpLevel_subset Set.sdiff_subset
  have hcov : (⋃ x : ZMod p, constFn p x +ᵥ baseCp p n k) ∪ baseCpRemainder p n k =
      (gpLevel p n : Set (Gp p)) := Set.union_sdiff_cancel hU_sub
  have hadd := Set.ncard_union_eq hrem_disj hU_fin hrem_fin
  rw [hcov, hU_card] at hadd
  rw [← hadd, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_gpLevel]

private lemma card_finset_fun_preimage_eq {p n : ℕ} [Fact p.Prime] (y : ZMod p) (t : ℕ) :
    (Finset.univ.filter fun f : CantorPrefix n → ZMod p ↦
        (Finset.univ.filter fun τ : CantorPrefix n ↦ f τ = y).card = t).card =
      Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) := by
  classical
  let fiber : Finset (CantorPrefix n) → Finset (CantorPrefix n → ZMod p) := fun A ↦
    Finset.univ.filter fun f : CantorPrefix n → ZMod p ↦ ∀ τ : CantorPrefix n, f τ = y ↔ τ ∈ A
  have hcov :
      (Finset.univ.filter fun f : CantorPrefix n → ZMod p ↦
          (Finset.univ.filter fun τ : CantorPrefix n ↦ f τ = y).card = t) =
        ((Finset.univ : Finset (CantorPrefix n)).powersetCard t).biUnion fiber := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, fiber]
    constructor
    · intro hf
      refine ⟨Finset.univ.filter fun τ ↦ f τ = y, hf, fun τ ↦ ?_⟩
      simp
    · rintro ⟨A, hA, hfA⟩
      have hfilt : (Finset.univ.filter fun τ : CantorPrefix n ↦ f τ = y) = A := by
        ext τ; simp [hfA τ]
      rw [hfilt, hA]
  have hdisj :
      Set.Pairwise (((Finset.univ : Finset (CantorPrefix n)).powersetCard t : Set _))
        (Function.onFun Disjoint fiber) := by
    intro A _ B _ hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfA hfB
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hfA hfB
    apply hAB; ext τ; exact (hfA τ).symm.trans (hfB τ)
  have hfiber_card : ∀ A : Finset (CantorPrefix n), A.card = t →
      (fiber A).card = (p - 1) ^ (2 ^ n - t) := by
    intro A hAt
    let e : {f : CantorPrefix n → ZMod p // f ∈ fiber A} ≃
        ({τ : CantorPrefix n // τ ∉ A} → {z : ZMod p // z ≠ y}) :=
      { toFun := fun f τ ↦ ⟨f.1 τ.1, fun h ↦ τ.2 ((Finset.mem_filter.mp f.2).2 τ.1 |>.mp h)⟩
        invFun := fun h ↦ ⟨fun τ ↦ if hτ : τ ∈ A then y else (h ⟨τ, hτ⟩).1, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun τ ↦ ?_⟩
          by_cases hτ : τ ∈ A
          · simp [hτ]
          · simp [hτ, (h ⟨τ, hτ⟩).2]⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          ext τ; dsimp only
          have hfτ := (Finset.mem_filter.mp hf).2 τ
          by_cases hτ : τ ∈ A
          · rw [dite_eq_left hτ, hfτ.mpr hτ]
          · rw [dite_eq_right hτ]
        right_inv := fun h ↦ by
          funext ⟨τ, hτ⟩; apply Subtype.ext; dsimp only; rw [dite_eq_right hτ] }
    rw [← Fintype.card_coe (fiber A), Fintype.card_congr e, Fintype.card_fun]
    have hdom : Fintype.card {τ : CantorPrefix n // τ ∉ A} = 2 ^ n - t := by
      have hcompl : Fintype.card {τ : CantorPrefix n // τ ∉ A} =
          Fintype.card {τ : CantorPrefix n // τ ∈ Aᶜ} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun τ ↦ by simp)
      rw [hcompl, Fintype.card_coe, Finset.card_compl, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, hAt]
    have hcod : Fintype.card {z : ZMod p // z ≠ y} = p - 1 := by
      have hcompl : Fintype.card {z : ZMod p // z ≠ y} =
          Fintype.card {z : ZMod p // z ∈ ({y} : Finset (ZMod p))ᶜ} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp)
      rw [hcompl, Fintype.card_coe, Finset.card_compl, Finset.card_singleton, ZMod.card]
    rw [hdom, hcod]
  rw [hcov, Finset.card_biUnion hdisj]
  calc
    ∑ A ∈ (Finset.univ : Finset (CantorPrefix n)).powersetCard t, (fiber A).card
        = ∑ _A ∈ (Finset.univ : Finset (CantorPrefix n)).powersetCard t,
            (p - 1) ^ (2 ^ n - t) :=
          Finset.sum_congr rfl fun A hA ↦ hfiber_card A (Finset.mem_powersetCard.mp hA).2
    _ = ((Finset.univ : Finset (CantorPrefix n)).powersetCard t).card * (p - 1) ^ (2 ^ n - t) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]

private lemma binomTerm_rec_eq {N p t : ℕ} (ht : t < N) :
    (Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1))) * ((p - 1) * (t + 1)) =
      (Nat.choose N t * (p - 1) ^ (N - t)) * (N - t) := by
  have hsub : N - t = (N - (t + 1)) + 1 := by omega
  have hrec := Nat.choose_succ_right_eq N t
  calc
    (Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1))) * ((p - 1) * (t + 1))
        = (Nat.choose N (t + 1) * (t + 1)) * ((p - 1) ^ (N - (t + 1)) * (p - 1)) := by ring
    _ = (Nat.choose N t * (N - t)) * (p - 1) ^ (N - t) := by rw [hrec, hsub, pow_succ]
    _ = (Nat.choose N t * (p - 1) ^ (N - t)) * (N - t) := by ring

private lemma binomTerm_mul_le_binomTerm_of_lt {N p t : ℕ} (hp : 1 < p) (ht : p * (t + 1) ≤ N) :
    Nat.choose N t * (p - 1) ^ (N - t) ≤ Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1)) := by
  have htN : t < N := by nlinarith
  have hsub : N - t = (N - (t + 1)) + 1 := by omega
  have hrec : Nat.choose N t * (N - t) = Nat.choose N (t + 1) * (t + 1) :=
    (Nat.choose_succ_right_eq N t).symm
  have hmul_ineq : (p - 1) * (t + 1) ≤ N - t := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.le).symm
    have h1 : p * (t + 1) = (p - 1) * (t + 1) + (t + 1) := by
      calc p * (t + 1) = ((p - 1) + 1) * (t + 1) := by rw [← hp1]
        _ = (p - 1) * (t + 1) + (t + 1) := by ring
    omega
  have hstep : Nat.choose N t * (p - 1) * (t + 1) ≤ Nat.choose N (t + 1) * (t + 1) := by
    calc Nat.choose N t * (p - 1) * (t + 1)
        = Nat.choose N t * ((p - 1) * (t + 1)) := by ring
      _ ≤ Nat.choose N t * (N - t) := Nat.mul_le_mul_left _ hmul_ineq
      _ = Nat.choose N (t + 1) * (t + 1) := hrec
  have hch : Nat.choose N t * (p - 1) ≤ Nat.choose N (t + 1) :=
    Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos t)
  rw [hsub, pow_succ]
  calc Nat.choose N t * ((p - 1) ^ (N - (t + 1)) * (p - 1))
      = Nat.choose N t * (p - 1) * (p - 1) ^ (N - (t + 1)) := by ring
    _ ≤ Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1)) := Nat.mul_le_mul_right _ hch

private lemma binomTerm_mul_le_binomTerm_of_ge {N p t : ℕ} (hp : 1 < p)
    (ht : N < p * (t + 1)) (htN : t + 1 ≤ N) :
    Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1)) ≤ Nat.choose N t * (p - 1) ^ (N - t) := by
  have hsub : N - t = (N - (t + 1)) + 1 := by omega
  have hrec : Nat.choose N (t + 1) * (t + 1) = Nat.choose N t * (N - t) :=
    Nat.choose_succ_right_eq N t
  have hmul_ineq : N - t ≤ (p - 1) * (t + 1) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.le).symm
    have h1 : p * (t + 1) = (p - 1) * (t + 1) + (t + 1) := by
      calc p * (t + 1) = ((p - 1) + 1) * (t + 1) := by rw [← hp1]
        _ = (p - 1) * (t + 1) + (t + 1) := by ring
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  have hstep : Nat.choose N (t + 1) * (t + 1) ≤ Nat.choose N t * (p - 1) * (t + 1) := by
    calc Nat.choose N (t + 1) * (t + 1)
        = Nat.choose N t * (N - t) := hrec
      _ ≤ Nat.choose N t * ((p - 1) * (t + 1)) := Nat.mul_le_mul_left _ hmul_ineq
      _ = Nat.choose N t * (p - 1) * (t + 1) := by ring
  have hch : Nat.choose N (t + 1) ≤ Nat.choose N t * (p - 1) :=
    Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos t)
  rw [hsub, pow_succ]
  calc Nat.choose N (t + 1) * (p - 1) ^ (N - (t + 1))
      ≤ Nat.choose N t * (p - 1) * (p - 1) ^ (N - (t + 1)) := Nat.mul_le_mul_right _ hch
    _ = Nat.choose N t * ((p - 1) ^ (N - (t + 1)) * (p - 1)) := by ring

private lemma sum_binomTerm_eq_pow {N p : ℕ} (hp : 0 < p) :
    ∑ t ∈ Finset.range (N + 1), Nat.choose N t * (p - 1) ^ (N - t) = p ^ N := by
  have h := (add_pow (1 : ℕ) (p - 1) N).symm
  have hp1 : 1 + (p - 1) = p := by omega
  rw [hp1] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [one_pow, one_mul, Nat.cast_id, Nat.mul_comm]

private lemma binomTerm_sum_le_pow {N p : ℕ} (hp : 0 < p) {S : Finset ℕ}
    (hS : ∀ k ∈ S, k ≤ N) :
    ∑ k ∈ S, Nat.choose N k * (p - 1) ^ (N - k) ≤ p ^ N := by
  have hsub : S ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hS k hk))
  exact (Finset.sum_le_sum_of_subset hsub).trans_eq (sum_binomTerm_eq_pow hp)

private lemma binomTerm_step_ratio_ineq {p : ℝ} {N t₀ K u : ℝ} (hp : 2 ≤ p) (ht₀_pos : 0 < t₀)
    (hN_ub : N ≤ p * t₀ + p - 1) (hu0 : 0 ≤ u) (huK : u + 1 ≤ K) (h2K : 2 * K ≤ t₀) :
    (N - (t₀ - (u + 1))) * (1 - 2 * K / t₀) ≤ (p - 1) * (t₀ - u) := by
  have hN_sub : N - (t₀ - (u + 1)) ≤ (p - 1) * t₀ + (p - 1) + K := by linarith
  have hx1 : 0 ≤ 1 - 2 * K / t₀ := by
    rw [sub_nonneg, div_le_one ht₀_pos]; exact h2K
  have hmul : (N - (t₀ - (u + 1))) * (1 - 2 * K / t₀) ≤
      ((p - 1) * t₀ + (p - 1) + K) * (1 - 2 * K / t₀) :=
    mul_le_mul_of_nonneg_right hN_sub hx1
  have hgap : (p - 1) * u * t₀ ≤ (2 * (p - 1) * K - (p - 1) - K) * t₀ := by
    have h1 : (p - 1) * u ≤ 2 * (p - 1) * K - (p - 1) - K := by
      have hp1 : 1 ≤ p - 1 := by linarith
      have huK_sub : u ≤ K - 1 := by linarith
      have hpu : (p - 1) * u ≤ (p - 1) * (K - 1) := mul_le_mul_of_nonneg_left huK_sub (by linarith)
      have h2K_sub : (p - 1) * (K - 1) = (p - 1) * K - (p - 1) := by ring
      have hK_mul : K ≤ (p - 1) * K := le_mul_of_one_le_left (by linarith) hp1
      linarith
    exact mul_le_mul_of_nonneg_right h1 ht₀_pos.le
  have h2pK : 0 ≤ 2 * (p - 1 + K) * K := by
    have hp1 : 0 ≤ p - 1 := by linarith
    have hK0 : 0 ≤ K := by linarith
    positivity
  have hpoly : ((p - 1) * t₀ + (p - 1) + K) * (t₀ - 2 * K) ≤ ((p - 1) * (t₀ - u)) * t₀ := by
    have hL : ((p - 1) * t₀ + (p - 1) + K) * (t₀ - 2 * K) =
        (p - 1) * t₀ ^ 2 - (2 * (p - 1) * K - (p - 1) - K) * t₀ - 2 * (p - 1 + K) * K := by
      ring
    have hR : ((p - 1) * (t₀ - u)) * t₀ = (p - 1) * t₀ ^ 2 - (p - 1) * u * t₀ := by ring
    linarith
  have hdiv : ((p - 1) * t₀ + (p - 1) + K) * (1 - 2 * K / t₀) ≤ (p - 1) * (t₀ - u) := by
    rw [show (1 - 2 * K / t₀) = (t₀ - 2 * K) / t₀ by field_simp [ht₀_pos.ne']]
    rw [mul_div_assoc', div_le_iff₀ ht₀_pos]
    exact hpoly
  exact hmul.trans hdiv

private lemma binomTerm_le_t0 {N p t : ℕ} (hp : 1 < p) (htN : t ≤ N) :
    Nat.choose N t * (p - 1) ^ (N - t) ≤ Nat.choose N (N / p) * (p - 1) ^ (N - N / p) := by
  let f : ℕ → ℕ := fun k ↦ Nat.choose N k * (p - 1) ^ (N - k)
  let t₀ : ℕ := N / p
  have hmono_left : ∀ a b, a ≤ b → b ≤ t₀ → f a ≤ f b := by
    intro a b hab hbt
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih =>
      have hmul : p * (b + 1) ≤ p * t₀ := Nat.mul_le_mul_left p hbt
      have hdiv : p * t₀ ≤ N := Nat.mul_div_le N p
      exact (ih (Nat.le_of_succ_le hbt)).trans
        (binomTerm_mul_le_binomTerm_of_lt hp (hmul.trans hdiv))
  have hmono_right : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ N → f b ≤ f a := by
    intro a b hta hab hbN
    induction hab with
    | refl => exact le_rfl
    | @step b hbc ih =>
      have htb : t₀ + 1 ≤ b + 1 := Nat.succ_le_succ (hta.trans hbc)
      have hdiv_lt : N < p * (t₀ + 1) := Nat.lt_mul_div_succ N (by omega : 0 < p)
      have hmul : p * (t₀ + 1) ≤ p * (b + 1) := Nat.mul_le_mul_left p htb
      exact (binomTerm_mul_le_binomTerm_of_ge hp (lt_of_lt_of_le hdiv_lt hmul)
        hbN).trans (ih (Nat.le_of_succ_le hbN))
  rcases le_total t t₀ with hle | hge
  · exact hmono_left t t₀ hle le_rfl
  · exact hmono_right t₀ t le_rfl hge htN

private lemma binomTerm_le_div_of_window {N p t K : ℕ} (hp : 1 < p) (hK : 1 ≤ K)
    (htN : t ≤ N) (hKN : 8 * p * K ^ 2 ≤ N) :
    ((Nat.choose N t * (p - 1) ^ (N - t) : ℕ) : ℝ) * K ≤ 2 * (p ^ N : ℝ) := by
  let f : ℕ → ℕ := fun k ↦ Nat.choose N k * (p - 1) ^ (N - k)
  let t₀ : ℕ := N / p
  have ht₀_le : t₀ ≤ N := Nat.div_le_self N p
  have hf_le_t₀ : f t ≤ f t₀ := binomTerm_le_t0 hp htN
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have h4K2 : 4 * K ^ 2 ≤ t₀ := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by nlinarith)
  have h4K : 4 * K ≤ t₀ := by nlinarith
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr (by omega)
  have h4K_R : (4 : ℝ) * K ≤ t₀ := by exact_mod_cast h4K
  have h4K2_R : (4 : ℝ) * K ^ 2 ≤ t₀ := by exact_mod_cast h4K2
  have hx0 : 0 ≤ (2 * (K : ℝ)) / t₀ := by positivity
  have hx1 : (2 * (K : ℝ)) / t₀ ≤ 1 := (div_le_one ht₀_pos).mpr (by linarith)
  have hstep_R : ∀ u : ℕ, u < K →
      (f (t₀ - u) : ℝ) * (1 - (2 * (K : ℝ)) / t₀) ≤ (f (t₀ - (u + 1)) : ℝ) := by
    intro u hu
    have htu : t₀ - (u + 1) < t₀ := by omega
    have htu_add : t₀ - (u + 1) + 1 = t₀ - u := by omega
    have hsN : t₀ - (u + 1) < N := lt_of_lt_of_le htu ht₀_le
    have hrec_nat : f (t₀ - u) * ((p - 1) * (t₀ - u)) =
        f (t₀ - (u + 1)) * (N - (t₀ - (u + 1))) := by
      have hid := binomTerm_rec_eq (p := p) hsN
      rwa [htu_add] at hid
    have hrec : (f (t₀ - u) : ℝ) * (((p : ℝ) - 1) * ((t₀ : ℝ) - u)) =
        (f (t₀ - (u + 1)) : ℝ) * ((N : ℝ) - ((t₀ : ℝ) - (u + 1))) := by
      have hidR : (f (t₀ - u) : ℝ) * (((p - 1 : ℕ) : ℝ) * ((t₀ - u : ℕ) : ℝ)) =
          (f (t₀ - (u + 1)) : ℝ) * ((N - (t₀ - (u + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hrec_nat
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
        Nat.cast_sub (by omega : u ≤ t₀),
        Nat.cast_sub hsN.le, Nat.cast_sub (by omega : u + 1 ≤ t₀), Nat.cast_add, Nat.cast_one]
        at hidR
      exact hidR
    have hN_ub : (N : ℝ) ≤ (p : ℝ) * t₀ + p - 1 := by
      have h2 : N + 1 ≤ p * (t₀ + 1) := Nat.lt_mul_div_succ N (by omega : 0 < p)
      have h2R : (N : ℝ) + 1 ≤ (p : ℝ) * ((t₀ : ℝ) + 1) := by exact_mod_cast h2
      linarith
    have hratio := binomTerm_step_ratio_ineq (p := (p : ℝ)) (N := (N : ℝ)) (t₀ := (t₀ : ℝ))
      (K := (K : ℝ)) (u := (u : ℝ)) (by exact_mod_cast hp) ht₀_pos hN_ub (Nat.cast_nonneg u)
      (by exact_mod_cast hu) (by linarith)
    have hN_sub_pos : (0 : ℝ) < (N : ℝ) - ((t₀ : ℝ) - (u + 1)) := by
      have h1 : (t₀ - (u + 1) : ℕ) < N := hsN
      have h1R : ((t₀ - (u + 1) : ℕ) : ℝ) < N := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : u + 1 ≤ t₀), Nat.cast_add, Nat.cast_one] at h1R
      linarith
    have hmul_rec :
        (f (t₀ - u) : ℝ) * ((N : ℝ) - ((t₀ : ℝ) - (u + 1))) * (1 - 2 * (K : ℝ) / t₀) ≤
          (f (t₀ - (u + 1)) : ℝ) * ((N : ℝ) - ((t₀ : ℝ) - (u + 1))) := by
      calc (f (t₀ - u) : ℝ) * ((N : ℝ) - ((t₀ : ℝ) - (u + 1))) * (1 - 2 * (K : ℝ) / t₀)
          = (f (t₀ - u) : ℝ) *
              (((N : ℝ) - ((t₀ : ℝ) - (u + 1))) * (1 - 2 * (K : ℝ) / t₀)) := by ring
        _ ≤ (f (t₀ - u) : ℝ) * (((p : ℝ) - 1) * ((t₀ : ℝ) - u)) :=
            mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (f (t₀ - (u + 1)) : ℝ) * ((N : ℝ) - ((t₀ : ℝ) - (u + 1))) := hrec
    exact le_of_mul_le_mul_right (by linarith) hN_sub_pos
  have hpow_ge : ∀ j : ℕ, j ≤ K →
      (f t₀ : ℝ) * (1 - (2 * (K : ℝ)) / t₀) ^ j ≤ (f (t₀ - j) : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjK : j < K := hj
      calc (f t₀ : ℝ) * (1 - (2 * (K : ℝ)) / t₀) ^ (j + 1)
          = ((f t₀ : ℝ) * (1 - (2 * (K : ℝ)) / t₀) ^ j) * (1 - (2 * (K : ℝ)) / t₀) := by
              rw [pow_succ, mul_assoc]
        _ ≤ (f (t₀ - j) : ℝ) * (1 - (2 * (K : ℝ)) / t₀) :=
            mul_le_mul_of_nonneg_right (ih hjK.le) (sub_nonneg.mpr hx1)
        _ ≤ (f (t₀ - (j + 1)) : ℝ) := hstep_R j hjK
  have hterm_half : ∀ j ∈ Finset.range K, (f t₀ : ℝ) ≤ 2 * (f (t₀ - j) : ℝ) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have h1 : 1 / 2 ≤ 1 - (j : ℝ) * ((2 * (K : ℝ)) / t₀) := by
      have hj_le : (j : ℝ) ≤ K := by exact_mod_cast hjK.le
      have hmul : (j : ℝ) * (2 * K) ≤ 2 * K ^ 2 := by nlinarith
      have hdiv : (j : ℝ) * ((2 * (K : ℝ)) / t₀) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ ht₀_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hbern : 1 - (j : ℝ) * ((2 * (K : ℝ)) / t₀) ≤ (1 - (2 * (K : ℝ)) / t₀) ^ j := by
      have hH : (-2 : ℝ) ≤ -(2 * (K : ℝ) / t₀) := by linarith
      have hb := one_add_mul_le_pow hH j
      simpa [sub_eq_add_neg, mul_neg] using hb
    have h2 : (1 / 2 : ℝ) ≤ (1 - (2 * (K : ℝ)) / t₀) ^ j := h1.trans hbern
    have h3 : (f t₀ : ℝ) * (1 / 2 : ℝ) ≤ (f (t₀ - j) : ℝ) :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (hpow_ge j hjK.le)
    linarith
  let S : Finset ℕ := (Finset.range K).image (fun j ↦ t₀ - j)
  have hS_inj : Set.InjOn (fun j ↦ t₀ - j) (Finset.range K : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have haK : a < K := Finset.mem_range.mp ha
    have hbK : b < K := Finset.mem_range.mp hb
    have hK_le_t₀ : K ≤ t₀ := by omega
    have ha_le : a ≤ t₀ := haK.le.trans hK_le_t₀
    have hb_le : b ≤ t₀ := hbK.le.trans hK_le_t₀
    omega
  have hS_sub : ∀ k ∈ S, k ≤ N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
    exact (Nat.sub_le t₀ j).trans ht₀_le
  have hsum_le : (∑ k ∈ S, (f k : ℝ)) ≤ (p ^ N : ℝ) := by
    exact_mod_cast binomTerm_sum_le_pow (N := N) (by omega : 0 < p) hS_sub
  have hsum_ge : (K : ℝ) * (f t₀ : ℝ) ≤ 2 * ∑ k ∈ S, (f k : ℝ) := by
    rw [Finset.sum_image hS_inj, Finset.mul_sum]
    have hsum_step : ∑ _j ∈ Finset.range K, (f t₀ : ℝ) ≤
        ∑ j ∈ Finset.range K, 2 * (f (t₀ - j) : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ hterm_half j hj
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_step
  have hf_leR : (f t : ℝ) ≤ (f t₀ : ℝ) := by exact_mod_cast hf_le_t₀
  have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc ((f t : ℕ) : ℝ) * K
      ≤ (f t₀ : ℝ) * K := mul_le_mul_of_nonneg_right hf_leR hK_nonneg
    _ = (K : ℝ) * (f t₀ : ℝ) := mul_comm _ _
    _ ≤ 2 * ∑ k ∈ S, (f k : ℝ) := hsum_ge
    _ ≤ 2 * (p ^ N : ℝ) := by linarith

private lemma ncard_baseCpRemainder_le_sum (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ((baseCpRemainder p n k).ncard : ℝ) ≤
      (p : ℝ) * ∑ t ∈ Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k))
          (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩ Finset.range (2 ^ n + 1),
        ((Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) : ℕ) : ℝ) := by
  classical
  let T : Finset ℕ :=
    Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k)) (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩
      Finset.range (2 ^ n + 1)
  let B : Finset (CantorPrefix n → ZMod p) :=
    Finset.univ.filter fun f ↦
      ∃ y : ZMod p,
        (2 ^ n : ℝ) / p - k ≤ (Finset.univ.filter fun τ ↦ f τ = y).card ∧
        ((Finset.univ.filter fun τ ↦ f τ = y).card : ℝ) ≤ (2 ^ n : ℝ) / p + k
  let toFin : Gp p → CantorPrefix n → ZMod p := fun g τ ↦
    (g : CantorSpace → ZMod p) (concatPrefix τ (fun _ ↦ 0))
  have hsub_inj : Set.InjOn toFin (baseCpRemainder p n k) := by
    intro g₁ hg₁ g₂ hg₂ heq
    have h1 : gpLevelFinEquiv p n ⟨g₁, hg₁.1⟩ = toFin g₁ := rfl
    have h2 : gpLevelFinEquiv p n ⟨g₂, hg₂.1⟩ = toFin g₂ := rfl
    exact congrArg Subtype.val ((gpLevelFinEquiv p n).injective (h1.trans (heq.trans h2.symm)))
  have hmaps : Set.MapsTo toFin (baseCpRemainder p n k) (B : Set _) := by
    intro g hg
    obtain ⟨hg_lvl, y, hy1, hy2⟩ := mem_baseCpRemainder_implies_middle p hk hg
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, ?_⟩)
    have hcnt : cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {y}) =
        (Finset.univ.filter fun τ : CantorPrefix n ↦ toFin g τ = y).card :=
      cylContent_preimage_singleton_eq hg_lvl y
    rw [← hcnt]
    exact ⟨hy1, hy2⟩
  have hcard_rem : (baseCpRemainder p n k).ncard ≤ B.card := by
    have h1 := Set.ncard_le_ncard (Set.mapsTo_iff_image_subset.mp hmaps) B.finite_toSet
    rwa [Set.InjOn.ncard_image hsub_inj, Set.ncard_coe_finset] at h1
  let Fy : ZMod p → ℕ → Finset (CantorPrefix n → ZMod p) := fun y t ↦
    Finset.univ.filter fun f : CantorPrefix n → ZMod p ↦
      (Finset.univ.filter fun τ : CantorPrefix n ↦ f τ = y).card = t
  have hB_cov : B ⊆ (Finset.univ : Finset (ZMod p)).biUnion fun y ↦ T.biUnion (Fy y) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨y, hy1, hy2⟩
    let t : ℕ := (Finset.univ.filter fun τ : CantorPrefix n ↦ f τ = y).card
    have ht_le : t ≤ 2 ^ n := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (CantorPrefix n)) fun τ ↦ f τ = y
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1
    have ht_T : t ∈ T := by
      rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨Nat.floor_le_of_le hy1, ?_⟩, Nat.lt_succ_of_le ht_le⟩
      have hceil := Nat.ceil_mono hy2
      simpa [Nat.ceil_natCast] using hceil
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
      Finset.mem_biUnion.mpr ⟨t, ht_T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hB_le : B.card ≤ p * ∑ t ∈ T, Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) := by
    calc B.card
        ≤ ((Finset.univ : Finset (ZMod p)).biUnion fun y ↦ T.biUnion (Fy y)).card :=
            Finset.card_le_card hB_cov
      _ ≤ ∑ y : ZMod p, (T.biUnion (Fy y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y : ZMod p, ∑ t ∈ T, Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun t _ ↦ (card_finset_fun_preimage_eq y t).le)
      _ = p * ∑ t ∈ T, Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) := by
            simp [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hcast := (Nat.cast_le (α := ℝ)).mpr (hcard_rem.trans hB_le)
  simpa [T, Nat.cast_mul, Nat.cast_sum] using hcast

private lemma tendsto_ncard_baseCpRemainder_div (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ ((baseCpRemainder p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * (p : ℝ) * (2 * k + 3) / ε)
  let K' : ℕ := max 1 K
  have hK'_ge1 : 1 ≤ K' := le_max_left 1 K
  have hK'_gt : 2 * (p : ℝ) * (2 * k + 3) / ε < K' :=
    lt_of_lt_of_le hK_gt (by exact_mod_cast le_max_right 1 K)
  refine ⟨8 * p * K' ^ 2, fun n hn ↦ ?_⟩
  have h2n_ge : 8 * p * K' ^ 2 ≤ 2 ^ n := by
    have hn_le : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (2 ^ n) := pow_pos hp_pos _
  have hT_le :
      (Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k)) (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩
        Finset.range (2 ^ n + 1)).card ≤ 2 * k + 3 := by
    have hcard_icc :
        (Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k)) (Nat.ceil ((2 ^ n : ℝ) / p + k))).card ≤
          2 * k + 3 := by
      rw [Nat.card_Icc]
      have hceil_lt : (Nat.ceil ((2 ^ n : ℝ) / p + k) : ℝ) < (2 ^ n : ℝ) / p + k + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hfl_gt : (2 ^ n : ℝ) / p - k - 1 < Nat.floor ((2 ^ n : ℝ) / p - k) := by
        by_cases hnonneg : 0 ≤ (2 ^ n : ℝ) / p - k
        · exact Nat.sub_one_lt_floor _
        · rw [Nat.floor_of_nonpos (le_of_not_ge hnonneg), Nat.cast_zero]; linarith
      have hdiffR :
          ((Nat.ceil ((2 ^ n : ℝ) / p + k) : ℝ) + 1 - Nat.floor ((2 ^ n : ℝ) / p - k)) <
            2 * k + 3 := by linarith
      by_cases hle : Nat.floor ((2 ^ n : ℝ) / p - k) ≤ Nat.ceil ((2 ^ n : ℝ) / p + k)
      · have hcast :
            ((Nat.ceil ((2 ^ n : ℝ) / p + k) + 1 - Nat.floor ((2 ^ n : ℝ) / p - k) : ℕ) : ℝ) <
              ((2 * k + 3 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (hle.trans (Nat.le_succ _))]; push_cast; exact hdiffR
        exact Nat.le_of_lt (Nat.cast_lt.mp hcast)
      · have h0 : Nat.ceil ((2 ^ n : ℝ) / p + k) + 1 - Nat.floor ((2 ^ n : ℝ) / p - k) = 0 := by
          omega
        omega
    exact (Finset.card_le_card Finset.inter_subset_left).trans hcard_icc
  have hsum_term :
      ∑ t ∈ Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k)) (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩
          Finset.range (2 ^ n + 1),
        ((Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) : ℕ) : ℝ) ≤
        (2 * k + 3 : ℝ) * (2 * (p : ℝ) ^ (2 ^ n) / K') := by
    have hK'_pos : (0 : ℝ) < K' := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ t ∈ Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k))
        (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩ Finset.range (2 ^ n + 1),
        ((Nat.choose (2 ^ n) t * (p - 1) ^ (2 ^ n - t) : ℕ) : ℝ) ≤
          2 * (p : ℝ) ^ (2 ^ n) / K' := by
      intro t ht
      have htN : t ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_inter.mp ht).2)
      rw [le_div_iff₀ hK'_pos]
      exact_mod_cast binomTerm_le_div_of_window hp_gt1 hK'_ge1 htN h2n_ge
    calc ∑ t ∈ _, _ ≤ ∑ _t ∈ _, (2 * (p : ℝ) ^ (2 ^ n) / K') := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (Nat.floor ((2 ^ n : ℝ) / p - k)) (Nat.ceil ((2 ^ n : ℝ) / p + k)) ∩
            Finset.range (2 ^ n + 1)).card : ℝ) * (2 * (p : ℝ) ^ (2 ^ n) / K') := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * k + 3 : ℝ) * (2 * (p : ℝ) ^ (2 ^ n) / K') := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hT_le
  have hrem_le := (ncard_baseCpRemainder_le_sum p n hk).trans
    (mul_le_mul_of_nonneg_left hsum_term hp_pos.le)
  have hdiv_lt : ((baseCpRemainder p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)) < ε := by
    have hK'_pos : (0 : ℝ) < K' := Nat.cast_pos.mpr (by omega)
    have hnum_lt : (p : ℝ) * ((2 * (k : ℝ) + 3) * (2 * (p : ℝ) ^ (2 ^ n) / K')) <
        ε * (p : ℝ) ^ (2 ^ n) := by
      have hK_ineq : 2 * (p : ℝ) * (2 * (k : ℝ) + 3) < ε * K' := by
        simpa [mul_comm] using (div_lt_iff₀ hε).mp hK'_gt
      have hdiv_ineq : 2 * (p : ℝ) * (2 * (k : ℝ) + 3) / K' < ε := (div_lt_iff₀ hK'_pos).mpr hK_ineq
      have heq_lhs :
          (p : ℝ) * ((2 * (k : ℝ) + 3) * (2 * (p : ℝ) ^ (2 ^ n) / K')) =
            (2 * (p : ℝ) * (2 * (k : ℝ) + 3) / K') * (p : ℝ) ^ (2 ^ n) := by ring
      rw [heq_lhs]
      exact mul_lt_mul_of_pos_right hdiv_ineq hpow_pos
    exact (div_lt_iff₀ hpow_pos).mpr (hrem_le.trans_lt hnum_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hdiv_lt

private lemma lem_basepCard_of_pos (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ ((baseCp p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrem := tendsto_ncard_baseCpRemainder_div p hk
  have hsum : ∀ n : ℕ,
      (p : ℝ) * (((baseCp p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n))) +
        ((baseCpRemainder p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)) = 1 := by
    intro n
    have hpow_ne : (p : ℝ) ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    have hcardR : (p : ℝ) * ((baseCp p n k).ncard : ℝ) + ((baseCpRemainder p n k).ncard : ℝ) =
        (p : ℝ) ^ (2 ^ n) := by
      exact_mod_cast sum_ncard_baseCp_add_remainder p (n := n) hk
    rw [mul_div_assoc', ← add_div, hcardR, div_self hpow_ne]
  have hmul : Tendsto (fun n ↦ (p : ℝ) * (((baseCp p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n))))
      atTop (𝓝 1) := by
    have heq : (fun n ↦ (p : ℝ) * (((baseCp p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))) =
        fun n ↦ 1 - ((baseCpRemainder p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)) := by
      funext n; linarith [hsum n]
    rw [heq]
    simpa using (tendsto_const_nhds.sub hrem)
  have hdiv := hmul.div_const (p : ℝ)
  simpa [mul_div_cancel_left₀ _ hp_pos.ne'] using hdiv

/-- **Lemma 5.10**: for any prime $p$ and fixed $k \in \mathbb{N} \cup \{0\}$,
$\lim_{n \to \infty} |C_p(0, n; k)| / |G_p^{(n)}| = 1 / p$. -/
theorem lem_basepCard (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Tendsto (fun n ↦ ((baseCp p n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (1 / (p : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · classical
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have h1 := lem_basepCard_of_pos p (k := 1) le_rfl
    have hupper : Tendsto
        (fun n ↦ 1 - ((p : ℝ) - 1) * (((baseCp p n 1).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n))))
        atTop (𝓝 (1 / (p : ℝ))) := by
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (p : ℝ) - 1)).mul h1)
      have hval : (1 : ℝ) - ((p : ℝ) - 1) * (1 / (p : ℝ)) = 1 / (p : ℝ) := by
        field_simp [hp_pos.ne']; ring
      rwa [hval] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hupper (fun n ↦ ?_) (fun n ↦ ?_)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Set.ncard_le_ncard (baseCp_anti_radius p (Nat.zero_le 1))
        (finite_gpLevel_subset (baseCp_subset_gpLevel p n 0))
    · have hfin_c0 : (baseCp p n 0).Finite := finite_gpLevel_subset (baseCp_subset_gpLevel p n 0)
      have hfin_tr : ∀ x : ZMod p, (constFn p x +ᵥ baseCp p n 1).Finite := fun x ↦
        finite_gpLevel_subset fun _ h ↦ by
          rcases h with ⟨g, hg, rfl⟩
          exact (gpLevel p n).add_mem (constFn_mem_gpLevel p n x) (baseCp_subset_gpLevel p n 1 hg)
      let nz : Finset (ZMod p) := Finset.univ.erase 0
      let U : Set (Gp p) := ⋃ x ∈ nz, constFn p x +ᵥ baseCp p n 1
      have hU_fin : U.Finite := Set.Finite.biUnion (Finset.finite_toSet nz) fun x _ ↦ hfin_tr x
      have hU_card : U.ncard = (p - 1) * (baseCp p n 1).ncard := by
        let F : Finset (Gp p) := nz.biUnion fun x ↦ (hfin_tr x).toFinset
        have hF_coe : (F : Set (Gp p)) = U := by ext g; simp [F, U]
        rw [← hF_coe, Set.ncard_coe_finset, Finset.card_biUnion]
        · have hterm : ∀ x : ZMod p,
              ((hfin_tr x).toFinset).card = (baseCp p n 1).ncard := fun x ↦ by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            exact Set.ncard_image_of_injective _ (add_right_injective (constFn p x))
          have hnz_card : nz.card = p - 1 := by
            simp [nz, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), ZMod.card]
          simp [hterm, hnz_card]
        · intro x _ y _ hxy
          change Disjoint ((hfin_tr x).toFinset) ((hfin_tr y).toFinset)
          rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset,
            Set.disjoint_left]
          rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
          have h1' : constFn p (x - y) +ᵥ g₁ = g₂ := by
            have h2 : constFn p y + g₂ = constFn p x + g₁ := heq
            have h3 : constFn p x - constFn p y = constFn p (x - y) := by ext ω; simp
            rw [vadd_eq_add, ← h3]
            apply eq_of_sub_eq_zero
            calc constFn p x - constFn p y + g₁ - g₂
                = (constFn p x + g₁) - (constFn p y + g₂) := by abel
              _ = 0 := by rw [← h2, sub_self]
          exact Set.disjoint_left.mp (lem_cpDisjoint p (sub_ne_zero.mpr hxy) (by omega))
            ⟨g₁, hg₁, h1'⟩ hg₂
      have hdisj : Disjoint (baseCp p n 0) U := by
        rw [Set.disjoint_left]
        intro g hg0 hgU
        rcases Set.mem_iUnion₂.mp hgU with ⟨x, hx, hgx⟩
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact Set.disjoint_left.mp (lem_cpDisjoint p hx0 (by omega)) hgx hg0
      have hsub : baseCp p n 0 ∪ U ⊆ (gpLevel p n : Set (Gp p)) :=
        Set.union_subset (baseCp_subset_gpLevel p n 0)
          (Set.iUnion₂_subset fun x _ _ h ↦ by
            rcases h with ⟨g, hg, rfl⟩
            exact (gpLevel p n).add_mem (constFn_mem_gpLevel p n x)
              (baseCp_subset_gpLevel p n 1 hg))
      have hle_nat : (baseCp p n 0).ncard + (p - 1) * (baseCp p n 1).ncard ≤ p ^ (2 ^ n) := by
        have h1' := Set.ncard_le_ncard hsub (finite_gpLevel p n)
        have hgp : (gpLevel p n : Set (Gp p)).ncard = p ^ (2 ^ n) := by
          rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_gpLevel]
        rw [Set.ncard_union_eq hdisj hfin_c0 hU_fin, hU_card, hgp] at h1'
        exact h1'
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (2 ^ n) := pow_pos hp_pos _
      have hp_ge1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      have hleR : ((baseCp p n 0).ncard : ℝ) + ((p : ℝ) - 1) * ((baseCp p n 1).ncard : ℝ) ≤
          (p : ℝ) ^ (2 ^ n) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hle_nat
        push_cast [hp_ge1] at h
        exact h
      rw [le_sub_iff_add_le, mul_div_assoc', ← add_div, div_le_one hpow_pos]
      exact hleR
  · exact lem_basepCard_of_pos p hk

/-- **Lemma 4.9**: for fixed $k \in \mathbb{N} \cup \{0\}$,
$\lim_{n \to \infty} |C(0, n; k)| / |G_2^{(n)}| = 1 / 2$. -/
theorem lem_baseCardinality (k : ℕ) :
    Tendsto (fun n ↦ ((baseC2 n k).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa [baseCp_two_eq_baseC2] using lem_basepCard 2 k

/-! ### Exact product formulas and iterated density limits (Lemmas 4.11, 4.14, and 5.14) -/

/-- Exact product formula for $C_p(m, n; k)$: $|C_p(m, n; k)| = |C_p(0, n - m; k)|^{2^m}$. -/
theorem ncard_iterCp_eq_pow (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (iterCp p m n k).ncard = (baseCp p (n - m) k).ncard ^ (2 ^ m) := by
  classical
  have hadd : m + (n - m) = n := Nat.add_sub_cancel' hmn
  let eSplit : gpLevel p n ≃ₗ[ZMod p] (CantorPrefix m → gpLevel p (n - m)) :=
    (LinearEquiv.ofEq (gpLevel p n) (gpLevel p (m + (n - m))) (by rw [hadd])).trans
      (gpLevelSplitEquiv p m (n - m))
  let eSub : {g : Gp p // g ∈ iterCp p m n k} ≃
      (CantorPrefix m → {h : Gp p // h ∈ baseCp p (n - m) k}) :=
    { toFun := fun g τ ↦ ⟨restrictCyl τ g.1, g.2.2 τ⟩
      invFun := fun f ↦
        let g0 : gpLevel p n := eSplit.symm fun τ ↦ ⟨(f τ).1, baseCp_subset_gpLevel p _ k (f τ).2⟩
        ⟨g0.1, g0.2, fun τ ↦ by
          have hres : restrictCyl τ g0.1 = (f τ).1 := by
            change (eSplit g0 τ).1 = (f τ).1
            rw [show g0 = eSplit.symm fun σ ↦ ⟨(f σ).1, baseCp_subset_gpLevel p _ k (f σ).2⟩
              from rfl, eSplit.apply_symm_apply]
          rw [hres]; exact (f τ).2⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hfun : (fun τ : CantorPrefix m ↦
            (⟨restrictCyl τ g, baseCp_subset_gpLevel p _ k (hg.2 τ)⟩ : gpLevel p (n - m))) =
            eSplit ⟨g, hg.1⟩ := by
          funext τ; apply Subtype.ext; simp [eSplit]
        rw [hfun, eSplit.symm_apply_apply]
      right_inv := fun f ↦ by
        funext τ; apply Subtype.ext
        change (eSplit (eSplit.symm fun σ ↦ ⟨(f σ).1, baseCp_subset_gpLevel p _ k (f σ).2⟩) τ).1 =
          (f τ).1
        rw [eSplit.apply_symm_apply] }
  have _ : Finite {g : Gp p // g ∈ iterCp p m n k} :=
    (finite_gpLevel_subset (iterCp_subset_gpLevel p m n k)).to_subtype
  have _ : Finite {h : Gp p // h ∈ baseCp p (n - m) k} :=
    (finite_gpLevel_subset (baseCp_subset_gpLevel p (n - m) k)).to_subtype
  have hcp : Nat.card (CantorPrefix m) = 2 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (cantorPrefixEquivFin m), Fintype.card_fin]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr eSub, Nat.card_fun, hcp]

/-- **Equation (4.2)**: $|C(m, n; k)| = |C(0, n - m; k)|^{|\Omega_m|}$. -/
theorem ncard_iterC2_eq_pow {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (iterC2 m n k).ncard = (baseC2 (n - m) k).ncard ^ (2 ^ m) := by
  have heq : iterC2 m n k = iterCp 2 m n k := by
    ext g; simp [mem_iterC2_iff, mem_iterCp_iff, baseCp_two_eq_baseC2]
  rw [heq, ncard_iterCp_eq_pow 2 hmn k, baseCp_two_eq_baseC2]

/-- **Equation (5.4)**: for prime $p$ and fixed $m, k$,
$|C_p(m, n; k)| / |G_p^{(n)}| \to 1 / |G_p^{(m)}|$ as $n \to \infty$. -/
theorem tendsto_ncard_iterCp_div (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    Tendsto (fun n ↦ ((iterCp p m n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (1 / ((p : ℝ) ^ (2 ^ m)))) := by
  have hbase : Tendsto (fun n ↦ ((baseCp p (n - m) k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ (n - m))))
      atTop (𝓝 (1 / (p : ℝ))) :=
    (lem_basepCard p k).comp (tendsto_sub_atTop_nat m)
  have hpow : Tendsto
      (fun n ↦ (((baseCp p (n - m) k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ (n - m)))) ^ (2 ^ m))
      atTop (𝓝 ((1 / (p : ℝ)) ^ (2 ^ m))) := hbase.pow (2 ^ m)
  have hev : (fun n ↦ (((baseCp p (n - m) k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ (n - m)))) ^ (2 ^ m))
      =ᶠ[atTop] fun n ↦ ((iterCp p m n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    rw [ncard_iterCp_eq_pow p hmn k, div_pow, Nat.cast_pow, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel hmn]
  simpa [one_div_pow] using hpow.congr' hev

/-- **Lemma 4.11**: for fixed $m, k$, $|C(m, n; k)| / |G_2^{(n)}| \to 1 / |G_2^{(m)}|$ as
$n \to \infty$. -/
theorem lem_cCount (m k : ℕ) :
    Tendsto (fun n ↦ ((iterC2 m n k).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (1 / ((2 : ℝ) ^ (2 ^ m)))) := by
  have heq : ∀ n, iterC2 m n k = iterCp 2 m n k := fun n ↦ by
    ext g; simp [mem_iterC2_iff, mem_iterCp_iff, baseCp_two_eq_baseC2]
  simpa [heq] using tendsto_ncard_iterCp_div 2 m k

/-- **Lemma 5.14**: for prime $p$, fixed $m$, $k > 0$, and $F \subseteq G_p^{(m)}$,
$\lim_{n \to \infty} |F + C_p(m, n; k)| / |G_p^{(n)}| = |F| / |G_p^{(m)}|$. -/
theorem lem_pCard (p : ℕ) [Fact p.Prime] {m k : ℕ} (hk : 0 < k) {F : Set (Gp p)}
    (hF : F ⊆ (gpLevel p m : Set (Gp p))) :
    Tendsto (fun n ↦ ((F + iterCp p m n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)))
      atTop (𝓝 ((F.ncard : ℝ) / ((p : ℝ) ^ (2 ^ m)))) := by
  have hmul := tendsto_const_nhds (x := (F.ncard : ℝ)).mul (tendsto_ncard_iterCp_div p m k)
  have hev : (fun n ↦ (F.ncard : ℝ) * (((iterCp p m n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n))))
      =ᶠ[atTop] fun n ↦ ((F + iterCp p m n k).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n)) := by
    filter_upwards [eventually_ge_atTop m] with n _
    rw [cor_pSumset p hk hF, Nat.cast_mul, mul_div_assoc]
  simpa [mul_one_div, div_eq_mul_inv] using hmul.congr' hev

/-- **Lemma 4.14**: for fixed $m$, $k > 0$, and $F \subseteq G_2^{(m)}$,
$\lim_{n \to \infty} |F + C(m, n; k)| / |G_2^{(n)}| = |F| / |G_2^{(m)}|$. -/
theorem lem_cardinality {m k : ℕ} (hk : 0 < k) {F : Set (Gp 2)}
    (hF : F ⊆ (gpLevel 2 m : Set (Gp 2))) :
    Tendsto (fun n ↦ ((F + iterC2 m n k).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n)))
      atTop (𝓝 ((F.ncard : ℝ) / ((2 : ℝ) ^ (2 ^ m)))) := by
  have heq : ∀ n, iterC2 m n k = iterCp 2 m n k := fun n ↦ by
    ext g; simp [mem_iterC2_iff, mem_iterCp_iff, baseCp_two_eq_baseC2]
  simpa [heq] using lem_pCard 2 hk hF

/-! ### Inductive scale-sequence constructors for Sections 4.3 and 5.4 -/

private def snocNat {l : ℕ} (f : Fin (l + 1) → ℕ) (x : ℕ) (i : Fin (l + 2)) : ℕ :=
  if h : i.1 < l + 1 then f ⟨i.1, h⟩ else x

private lemma snocNat_castSucc {l : ℕ} (f : Fin (l + 1) → ℕ) (x : ℕ) (i : Fin (l + 1)) :
    snocNat f x i.castSucc = f i := by
  simp [snocNat, i.isLt]

private lemma snocNat_last {l : ℕ} (f : Fin (l + 1) → ℕ) (x : ℕ) :
    snocNat f x (Fin.last (l + 1)) = x := by
  simp [snocNat]

private def ScaleSeqCpInv (p : ℕ) [Fact p.Prime] (ε : ℝ) (l : ℕ) (seq : Fin (l + 1) → ℕ) : Prop :=
  seq 0 = 0 ∧
  (∀ i : Fin l, seq i.castSucc < seq i.succ ∧
    p * (3 * (i.1 + 1)) ≤ 2 ^ (seq i.succ - seq i.castSucc) ∧
    i.1 + 1 ≤ seq i.succ) ∧
  ∀ (i : Fin (l + 1)), 1 ≤ i.1 →
    (1 - ε * (1 - 1 / (2 : ℝ) ^ i.1)) / (p : ℝ) <
      ((sumIterCp p (fun j ↦ if h : j ≤ l then seq ⟨j, Nat.lt_succ_of_le h⟩ else 0)
          (fun j ↦ 3 * j) i.1).ncard : ℝ) / ((p : ℝ) ^ (2 ^ seq i))

private lemma exists_scaleSeqCp_extend (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    {seqPrev : Fin (l + 1) → ℕ} (hprev : ScaleSeqCpInv p ε l seqPrev) :
    ∃ N : ℕ, ScaleSeqCpInv p ε (l + 1) (snocNat seqPrev N) := by
  rcases hprev with ⟨h0, hstep, hdens⟩
  let nPrev : ℕ → ℕ := fun j ↦ if h : j ≤ l then seqPrev ⟨j, Nat.lt_succ_of_le h⟩ else 0
  have hmonoPrev : ∀ a b, a ≤ b → b ≤ l → nPrev a ≤ nPrev b := by
    intro a b hab hbl
    induction hab with
    | refl => exact le_rfl
    | @step m ham ih =>
      have hml : m < l := hbl
      have hlt := (hstep ⟨m, hml⟩).1
      have h1 : nPrev m = seqPrev ⟨m, Nat.lt_succ_of_le hml.le⟩ := by simp [nPrev, hml.le]
      have h2 : nPrev (m + 1) = seqPrev ⟨m + 1, Nat.lt_succ_of_le hbl⟩ := by simp [nPrev, hbl]
      have hih := ih hml.le
      change nPrev a ≤ nPrev (m + 1)
      rw [h2]
      exact hih.trans (h1 ▸ hlt.le)
  let F : Set (Gp p) := sumIterCp p nPrev (fun j ↦ 3 * j) l
  have hF_sub : F ⊆ (gpLevel p (seqPrev (Fin.last l)) : Set (Gp p)) := by
    have hsub : ∀ r (hr : r ≤ l),
        sumIterCp p nPrev (fun j ↦ 3 * j) r ⊆ (gpLevel p (nPrev r) : Set (Gp p)) := by
      intro r
      induction r with
      | zero =>
        intro _ g hg
        rw [sumIterCp_zero, Set.mem_singleton_iff] at hg
        exact hg ▸ (gpLevel p (nPrev 0)).zero_mem
      | succ r ih =>
        intro hr _ h
        rcases h with ⟨a, ha, c, hc, rfl⟩
        exact (gpLevel p (nPrev (r + 1))).add_mem
          (gpLevel_mono (hmonoPrev r (r + 1) (Nat.le_succ r) hr) (ih (Nat.le_of_succ_le hr) ha))
          hc.1
    have hnL : nPrev l = seqPrev (Fin.last l) := by simp [nPrev]; rfl
    rw [← hnL]
    exact hsub l le_rfl
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hthr_lt : (1 - ε * (1 - 1 / (2 : ℝ) ^ (l + 1))) / (p : ℝ) <
      (F.ncard : ℝ) / ((p : ℝ) ^ (2 ^ seqPrev (Fin.last l))) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hF0 : F = {0} := rfl
      have hs0 : seqPrev (Fin.last 0) = 0 := h0
      rw [hF0, Set.ncard_singleton, hs0]
      simp only [Nat.cast_one, pow_zero, pow_one]
      have hε2 : (0 : ℝ) < ε * (1 - 1 / 2) := by linarith
      exact div_lt_div_of_pos_right (by linarith) hp_pos
    · have hprev_d := hdens (Fin.last l) hl_pos
      have hpow_lt : (1 / (2 : ℝ) ^ (l + 1)) < 1 / (2 : ℝ) ^ l := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) l]
      have hlt_thr : (1 - ε * (1 - 1 / (2 : ℝ) ^ (l + 1))) / (p : ℝ) <
          (1 - ε * (1 - 1 / (2 : ℝ) ^ l)) / (p : ℝ) :=
        div_lt_div_of_pos_right (by nlinarith) hp_pos
      exact hlt_thr.trans hprev_d
  have hlim := lem_pCard p (m := seqPrev (Fin.last l)) (k := 3 * (l + 1)) (by omega) hF_sub
  have hev_d := hlim.eventually (eventually_gt_nhds hthr_lt)
  have hev_big : ∀ᶠ N in atTop,
      seqPrev (Fin.last l) < N ∧
      p * (3 * (l + 1)) ≤ 2 ^ (N - seqPrev (Fin.last l)) ∧
      l + 1 ≤ N := by
    filter_upwards
      [eventually_ge_atTop (seqPrev (Fin.last l) + p * (3 * (l + 1)) + l + 1)] with N hN
    refine ⟨by omega, ?_, by omega⟩
    have hlt : N - seqPrev (Fin.last l) < 2 ^ (N - seqPrev (Fin.last l)) := Nat.lt_two_pow_self
    omega
  obtain ⟨N, hN_dens, hN_gt, hN_margin, hN_ge⟩ := (hev_d.and hev_big).exists
  have hsnoc_cast : ∀ i : Fin (l + 1), snocNat seqPrev N i.castSucc = seqPrev i :=
    snocNat_castSucc seqPrev N
  have hsnoc_last : snocNat seqPrev N (Fin.last (l + 1)) = N := snocNat_last seqPrev N
  have h0_next : snocNat seqPrev N 0 = 0 := by
    have : (0 : Fin (l + 2)) = (0 : Fin (l + 1)).castSucc := rfl
    rw [this, hsnoc_cast, h0]
  let nNext : ℕ → ℕ :=
    fun j ↦ if h : j ≤ l + 1 then snocNat seqPrev N ⟨j, Nat.lt_succ_of_le h⟩ else 0
  have hnEq : ∀ j ≤ l, nNext j = nPrev j := by
    intro j hj
    have hj1 : j ≤ l + 1 := Nat.le_succ_of_le hj
    simp only [nNext, nPrev, hj1, hj, ↓reduceDIte]
    have hcast : (⟨j, Nat.lt_succ_of_le hj1⟩ : Fin (l + 2)) =
        (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (l + 1)).castSucc := rfl
    rw [hcast, hsnoc_cast]
  have hsum_eq : ∀ r ≤ l,
      sumIterCp p nNext (fun j ↦ 3 * j) r = sumIterCp p nPrev (fun j ↦ 3 * j) r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [sumIterCp_succ, sumIterCp_succ, ih (Nat.le_of_succ_le hr),
        hnEq r (Nat.le_of_succ_le hr), hnEq (r + 1) hr]
  refine ⟨N, h0_next, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hsc : (Fin.last l : Fin (l + 1)).succ = Fin.last (l + 1) := rfl
      rw [hsnoc_cast, hsc, hsnoc_last]
      exact ⟨hN_gt, hN_margin, hN_ge⟩
    · have h1 : snocNat seqPrev N j.castSucc.castSucc = seqPrev j.castSucc :=
        hsnoc_cast j.castSucc
      have h2 : snocNat seqPrev N j.castSucc.succ = seqPrev j.succ := hsnoc_cast j.succ
      rw [h1, h2]
      exact hstep j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro _
      rw [hsnoc_last]
      change (1 - ε * (1 - 1 / (2 : ℝ) ^ (l + 1))) / (p : ℝ) <
        ((sumIterCp p nNext (fun j ↦ 3 * j) (l + 1)).ncard : ℝ) / ((p : ℝ) ^ (2 ^ N))
      rw [sumIterCp_succ, hsum_eq l le_rfl, hnEq l le_rfl]
      have hnL : nPrev l = seqPrev (Fin.last l) := by simp [nPrev]; rfl
      have hnN : nNext (l + 1) = N := by simp [nNext, snocNat]
      rw [hnL, hnN]
      exact hN_dens
    · intro hj1
      rw [hsnoc_cast]
      have hj_le : j.1 ≤ l := Nat.le_of_lt_succ j.isLt
      change (1 - ε * (1 - 1 / (2 : ℝ) ^ j.1)) / (p : ℝ) <
        ((sumIterCp p nNext (fun k ↦ 3 * k) j.1).ncard : ℝ) / ((p : ℝ) ^ (2 ^ seqPrev j))
      rw [hsum_eq j.1 hj_le]
      exact hdens j hj1

private noncomputable def scaleSeqCpStep (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    (l : ℕ) → {seq : Fin (l + 1) → ℕ // ScaleSeqCpInv p ε l seq}
  | 0 =>
    ⟨fun _ ↦ 0, rfl, fun i ↦ Fin.elim0 i, fun i hi ↦ by have := i.isLt; omega⟩
  | l + 1 =>
    let prev := scaleSeqCpStep p hε l
    let hex := exists_scaleSeqCp_extend p hε prev.2
    ⟨snocNat prev.1 (Classical.choose hex), Classical.choose_spec hex⟩

private lemma scaleSeqCpStep_agree (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∀ {l m : ℕ} (h : l ≤ m) (i : Fin (l + 1)),
      (scaleSeqCpStep p hε m).1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right h 1)⟩ =
        (scaleSeqCpStep p hε l).1 i := by
  intro l m h
  induction h with
  | refl => intro i; rfl
  | @step m hlm ih =>
    intro i
    let j : Fin (m + 1) := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hlm 1)⟩
    have hsnoc : (scaleSeqCpStep p hε (m + 1)).1 j.castSucc = (scaleSeqCpStep p hε m).1 j :=
      snocNat_castSucc (scaleSeqCpStep p hε m).1 _ j
    exact hsnoc.trans (ih i)

/-- **Section 5.4 scale-sequence constructor**: for any prime $p$ and $\varepsilon > 0$, there is a
strictly increasing sequence $0 = n_0 < n_1 < n_2 < \dots$ with
$p \cdot 3(l + 1) \le 2^{n_{l+1} - n_l}$, $l + 1 \le n_{l+1}$, and
$|C_p(0, n_1; 3) + \dots + C_p(n_{l-1}, n_l; 3l)| / |G_p^{(n_l)}| > (1 - \varepsilon) / p$ for
every $l \ge 1$. -/
theorem exists_scaleSeq_Cp (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ → ℕ,
      n 0 = 0 ∧
      StrictMono n ∧
      (∀ l, p * (3 * (l + 1)) ≤ 2 ^ (n (l + 1) - n l)) ∧
      (∀ l, l + 1 ≤ n (l + 1)) ∧
      ∀ l, 1 ≤ l →
        (1 - ε) / (p : ℝ) <
          ((sumIterCp p n (fun i ↦ 3 * i) l).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n l)) := by
  let n : ℕ → ℕ := fun l ↦ (scaleSeqCpStep p hε l).1 (Fin.last l)
  have hn_eq : ∀ {l j : ℕ} (hjl : j ≤ l),
      n j = (scaleSeqCpStep p hε l).1 ⟨j, Nat.lt_succ_of_le hjl⟩ := fun hjl ↦
    (scaleSeqCpStep_agree p hε hjl (Fin.last _)).symm
  have hn0 : n 0 = 0 := (scaleSeqCpStep p hε 0).2.1
  have hstep : ∀ l, n l < n (l + 1) ∧ p * (3 * (l + 1)) ≤ 2 ^ (n (l + 1) - n l) ∧
      l + 1 ≤ n (l + 1) := by
    intro l
    have hs := (scaleSeqCpStep p hε (l + 1)).2.2.1 (Fin.last l)
    have h1 : (scaleSeqCpStep p hε (l + 1)).1 (Fin.last l).castSucc = n l :=
      (hn_eq (Nat.le_succ l)).symm
    have h2 : (scaleSeqCpStep p hε (l + 1)).1 (Fin.last l).succ = n (l + 1) := rfl
    rw [h1, h2] at hs
    exact hs
  have hstrict : StrictMono n := strictMono_nat_of_lt_succ fun l ↦ (hstep l).1
  refine ⟨n, hn0, hstrict, fun l ↦ (hstep l).2.1, fun l ↦ (hstep l).2.2, fun l hl ↦ ?_⟩
  have hdens := (scaleSeqCpStep p hε l).2.2.2 (Fin.last l) hl
  simp only [Fin.val_last] at hdens
  have hsum_eq :
      sumIterCp p
        (fun j ↦ if h : j ≤ l then (scaleSeqCpStep p hε l).1 ⟨j, Nat.lt_succ_of_le h⟩ else 0)
        (fun j ↦ 3 * j) l = sumIterCp p n (fun j ↦ 3 * j) l := by
    have haux : ∀ r ≤ l,
        sumIterCp p
          (fun j ↦ if h : j ≤ l then (scaleSeqCpStep p hε l).1 ⟨j, Nat.lt_succ_of_le h⟩ else 0)
          (fun j ↦ 3 * j) r = sumIterCp p n (fun j ↦ 3 * j) r := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        rw [sumIterCp_succ, sumIterCp_succ, ih (Nat.le_of_succ_le hr)]
        simp only [Nat.le_of_succ_le hr, hr, ↓reduceDIte]
        rw [← hn_eq (Nat.le_of_succ_le hr), ← hn_eq hr]
    exact haux l le_rfl
  rw [hsum_eq] at hdens
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h1 : (1 - ε) / (p : ℝ) < (1 - ε * (1 - 1 / (2 : ℝ) ^ l)) / (p : ℝ) := by
    refine div_lt_div_of_pos_right ?_ hp_pos
    have hpow : (0 : ℝ) < 1 / (2 : ℝ) ^ l := by positivity
    nlinarith
  exact h1.trans hdens

/-- **Section 4.3 scale-sequence constructor ($p = 2$)**: for any $\varepsilon > 0$, there is a
strictly increasing sequence $0 = n_0 < n_1 < n_2 < \dots$ with
$2 \cdot 3(l + 1) \le 2^{n_{l+1} - n_l}$, $l + 1 \le n_{l+1}$, and
$|C(0, n_1; 3) + \dots + C(n_{l-1}, n_l; 3l)| / |G_2^{(n_l)}| > 1 / 2 - \varepsilon$ for every
$l \ge 1$. -/
theorem exists_scaleSeq_C2 {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ → ℕ,
      n 0 = 0 ∧
      StrictMono n ∧
      (∀ l, 2 * (3 * (l + 1)) ≤ 2 ^ (n (l + 1) - n l)) ∧
      (∀ l, l + 1 ≤ n (l + 1)) ∧
      ∀ l, 1 ≤ l →
        (1 / 2 : ℝ) - ε <
          ((sumIterC2 n (fun i ↦ 3 * i) l).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n l)) := by
  obtain ⟨n, hn0, hstrict, hmargin, hge, hdens⟩ :=
    exists_scaleSeq_Cp 2 (ε := 2 * ε) (by linarith)
  have hsum_eq : ∀ l, sumIterC2 n (fun i ↦ 3 * i) l = sumIterCp 2 n (fun i ↦ 3 * i) l := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [sumIterC2_succ, sumIterCp_succ, ih]
      congr 1
      ext g; simp [mem_iterC2_iff, mem_iterCp_iff, baseCp_two_eq_baseC2]
  refine ⟨n, hn0, hstrict, hmargin, hge, fun l hl ↦ ?_⟩
  rw [hsum_eq l]
  have hd := hdens l hl
  norm_num at hd ⊢
  linarith

end Papers.arxiv_1608_01014
