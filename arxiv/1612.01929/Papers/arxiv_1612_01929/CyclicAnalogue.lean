module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jordan S. Ellenberg, "Sumsets as Unions of Sumsets of
Subsets", arXiv:1612.01929 (submitted 2016-12-06, updated 2017-09-07; published
in Discrete Analysis 2017:14 on 2017-09-06, DOI 10.19086/da.2103),
https://arxiv.org/abs/1612.01929. Original paper copyright (c) 2016 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_1612_01929.Corollaries

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.FinCases

/-!
# Cyclic Group Sumset-Cover Analogue: Behrend Lower Bound and Fox–Sawin Upper Bound

This module formalizes Question 8 of Jordan S. Ellenberg (`arXiv:1612.01929`,
*Discrete Analysis* 2017:14), concerning the smallest integer `g(N)` such that for all subsets
`S, T ⊆ ZMod N`, there exist `S' ⊆ S` and `T' ⊆ T` satisfying `S'.card + T'.card ≤ g(N)` and
`(S' + T) ∪ (S + T') = S + T`:

1. **Cyclic sumset-cover number (`cyclicSumsetCoverNumber`)**: defined via `sInf` for `N ≥ 1`
   (with totalized value `0` at `N = 0`, where `ZMod 0` is infinite), together with its universal
   covering property (`cyclicSumsetCoverNumber_spec`), minimality (`cyclicSumsetCoverNumber_le`),
   and trivial upper bound `cyclicSumsetCoverNumber N ≤ N`.
2. **Behrend lower bound**: every `ThreeAPFree` subset of `ZMod N` has cardinality at most
   `cyclicSumsetCoverNumber N` (`card_le_cyclicSumsetCoverNumber_of_threeAPFree`), whence
   `rothNumberNat ((N + 1) / 2) ≤ cyclicSumsetCoverNumber N`, giving
   `(N : ℝ) / 2 * Real.exp (-4 * √(Real.log N)) ≤ cyclicSumsetCoverNumber N` and
   `(N : ℝ) ^ (1 - ε) ≤ cyclicSumsetCoverNumber N` for all sufficiently large `N`.
3. **Arithmetic triangle removal and Fox–Sawin `o(N)` upper bound**: deriving arithmetic
   triangle removal in any finite abelian group (`addCommGroup_triangle_removal`) via
   Král'–Serra–Vena's tripartite graph from `SimpleGraph.triangle_removal`, greedy high-degree
   covering yields `cyclicSumsetCoverNumber N = o(N)` (`tendsto_cyclicSumsetCoverNumber_div_atTop`,
   `cyclicSumsetCoverNumber_isLittleO_id`).

## Main declarations

* `cyclicSumsetCoverNumber`, `cyclicSumsetCoverNumber_spec`, `cyclicSumsetCoverNumber_le`,
  `cyclicSumsetCoverNumber_le_self`: definition and basic properties of `g(N)`.
* `card_le_cyclicSumsetCoverNumber_of_threeAPFree`, `rothNumberNat_le_cyclicSumsetCoverNumber`,
  `behrend_lower_bound_cyclicSumsetCoverNumber`, `eventually_rpow_le_cyclicSumsetCoverNumber`:
  Behrend-type lower bounds showing `N ^ (1 - ε) ≤ g(N)` eventually for all `ε > 0`.
* `addCommGroup_triangle_removal`: arithmetic triangle removal lemma in finite abelian groups.
* `exists_addCommGroup_sumset_union_cover_bound`, `eventually_cyclicSumsetCoverNumber_lt_mul`,
  `tendsto_cyclicSumsetCoverNumber_div_atTop`, `cyclicSumsetCoverNumber_isLittleO_id`: Fox–Sawin
  `o(N)` upper bound for `g(N)`.
* `cyclicSumsetCoverNumber_three_witness`: concrete non-vacuity check on `ZMod 3`.

## Source correspondence

Corresponds to `ellenberg2017.tex` (`arXiv:1612.01929`, *Discrete Analysis* 2017:14):

* Question 8 (line 341, definition of `g(N)`): `cyclicSumsetCoverNumber`,
  `cyclicSumsetCoverNumber_spec`, `cyclicSumsetCoverNumber_le`, `cyclicSumsetCoverNumber_le_self`.
* Question 8 (line 341, Behrend lower bound `g(N) ≥ N ^ (1 - ε)`):
  `card_le_cyclicSumsetCoverNumber_of_threeAPFree`, `rothNumberNat_le_cyclicSumsetCoverNumber`,
  `behrend_lower_bound_cyclicSumsetCoverNumber`, `eventually_rpow_le_cyclicSumsetCoverNumber`.
* Question 8 (line 341, Fox–Sawin `g(N) = o(N)` via arithmetic triangle removal):
  `addCommGroup_triangle_removal`, `exists_addCommGroup_sumset_union_cover_bound`,
  `eventually_cyclicSumsetCoverNumber_lt_mul`, `tendsto_cyclicSumsetCoverNumber_div_atTop`,
  `cyclicSumsetCoverNumber_isLittleO_id`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_01929

open Filter Finset
open scoped Pointwise Topology

/-! ### 1. Cyclic Group Sumset-Cover Number `g(N)` -/

private lemma exists_cyclic_sumset_cover_le (N : ℕ) [NeZero N] :
    ∃ k : ℕ, k ≤ N ∧ ∀ S T : Finset (ZMod N), ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ k ∧ (S' + T) ∪ (S + T') = S + T := by
  refine ⟨N, le_rfl, fun S T ↦ ⟨S, Subset.rfl, ∅, empty_subset T, ?_, ?_⟩⟩
  · calc S.card + (∅ : Finset (ZMod N)).card
        = S.card := by simp
      _ ≤ Fintype.card (ZMod N) := Finset.card_le_univ S
      _ = N := ZMod.card N
  · ext x
    simp only [Finset.mem_union, Finset.mem_add, Finset.notMem_empty, false_and, and_false,
      exists_false, or_false]

/-- For `N ≥ 1`, `cyclicSumsetCoverNumber N` is the least natural number `k` such that every pair
of subsets `S, T : Finset (ZMod N)` admits subsets `S' ⊆ S` and `T' ⊆ T` with
`S'.card + T'.card ≤ k` and `(S' + T) ∪ (S + T') = S + T` (defaulting to `0` at `N = 0`, where
`ZMod 0` is infinite). -/
noncomputable def cyclicSumsetCoverNumber (N : ℕ) : ℕ :=
  if h : 0 < N then
    let _ : NeZero N := ⟨Nat.pos_iff_ne_zero.mp h⟩
    sInf {k : ℕ | ∀ S T : Finset (ZMod N), ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ k ∧ (S' + T) ∪ (S + T') = S + T}
  else 0

/-- Unfolds `cyclicSumsetCoverNumber N` for `[NeZero N]`. -/
theorem cyclicSumsetCoverNumber_def (N : ℕ) [NeZero N] :
    cyclicSumsetCoverNumber N =
      sInf {k : ℕ | ∀ S T : Finset (ZMod N), ∃ S' ⊆ S, ∃ T' ⊆ T,
        S'.card + T'.card ≤ k ∧ (S' + T) ∪ (S + T') = S + T} := by
  simp only [cyclicSumsetCoverNumber, Nat.pos_of_ne_zero (NeZero.ne N), ↓reduceDIte]

/-- Universal covering property of `cyclicSumsetCoverNumber N` for `[NeZero N]`. -/
theorem cyclicSumsetCoverNumber_spec (N : ℕ) [NeZero N] (S T : Finset (ZMod N)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ cyclicSumsetCoverNumber N ∧ (S' + T) ∪ (S + T') = S + T := by
  classical
  have hne : ({k : ℕ | ∀ S T : Finset (ZMod N), ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ k ∧ (S' + T) ∪ (S + T') = S + T}).Nonempty := by
    obtain ⟨k, _, hk⟩ := exists_cyclic_sumset_cover_le N
    exact ⟨k, hk⟩
  have hmem := Nat.sInf_mem hne
  rw [← cyclicSumsetCoverNumber_def N] at hmem
  exact hmem S T

/-- Minimality of `cyclicSumsetCoverNumber N`: any universal bound `k` bounds
`cyclicSumsetCoverNumber N ≤ k`. -/
theorem cyclicSumsetCoverNumber_le {N k : ℕ} [NeZero N]
    (hk : ∀ S T : Finset (ZMod N), ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ k ∧ (S' + T) ∪ (S + T') = S + T) :
    cyclicSumsetCoverNumber N ≤ k := by
  rw [cyclicSumsetCoverNumber_def N]
  exact Nat.sInf_le hk

/-- Trivial linear upper bound `cyclicSumsetCoverNumber N ≤ N`. -/
theorem cyclicSumsetCoverNumber_le_self (N : ℕ) [NeZero N] :
    cyclicSumsetCoverNumber N ≤ N := by
  obtain ⟨k, hk_le, hk⟩ := exists_cyclic_sumset_cover_le N
  exact (cyclicSumsetCoverNumber_le hk).trans hk_le

/-! ### 2. Behrend Lower Bound via 3-AP-Free Subsets -/

/-- Any `ThreeAPFree` subset `S : Finset (ZMod N)` has cardinality at most
`cyclicSumsetCoverNumber N`. -/
theorem card_le_cyclicSumsetCoverNumber_of_threeAPFree {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : ThreeAPFree (S : Set (ZMod N))) : S.card ≤ cyclicSumsetCoverNumber N := by
  obtain ⟨S₁, hS₁, S₂, hS₂, hcard, hunion⟩ := cyclicSumsetCoverNumber_spec N S S
  let S' : Finset (ZMod N) := S₁ ∪ S₂
  have hS'sub : S' ⊆ S := Finset.union_subset hS₁ hS₂
  have hS'card : S'.card ≤ cyclicSumsetCoverNumber N := (Finset.card_union_le S₁ S₂).trans hcard
  have hS'eq : S' + S = S + S := by
    refine Finset.Subset.antisymm (Finset.add_subset_add hS'sub Subset.rfl) ?_
    rw [← hunion]
    refine Finset.union_subset (Finset.add_subset_add Finset.subset_union_left Subset.rfl) ?_
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [add_comm a b]
    exact Finset.add_mem_add (Finset.mem_union_right S₁ hb) ha
  by_cases hEq : S' = S
  · exact hEq ▸ hS'card
  · exfalso
    have hssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, hEq⟩
    obtain ⟨_, _, _, hadd_ssub⟩ := ssubset_add_self_of_threeAPFree hS hssub
    exact hadd_ssub.ne hS'eq

/-- Embedding a `ThreeAPFree` subset of `Finset.range ((N + 1) / 2)` into `ZMod N` yields
`rothNumberNat ((N + 1) / 2) ≤ cyclicSumsetCoverNumber N`. -/
theorem rothNumberNat_le_cyclicSumsetCoverNumber (N : ℕ) [NeZero N] :
    rothNumberNat ((N + 1) / 2) ≤ cyclicSumsetCoverNumber N := by
  obtain ⟨t, ht_sub, ht_card, ht_AP⟩ := rothNumberNat_spec ((N + 1) / 2)
  have ht_lt : ∀ x ∈ t, x < (N + 1) / 2 := fun x hx ↦ Finset.mem_range.mp (ht_sub hx)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hltN : ∀ x ∈ t, x < N := fun x hx ↦ by
    have := ht_lt x hx
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod N) (t : Set ℕ) := by
    intro a ha b hb hab
    have haN := hltN a (Finset.mem_coe.mp ha)
    have hbN := hltN b (Finset.mem_coe.mp hb)
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hbN] at hval
  let S : Finset (ZMod N) := t.image (Nat.cast : ℕ → ZMod N)
  have hScard : S.card = rothNumberNat ((N + 1) / 2) := by
    rw [Finset.card_image_of_injOn hinj, ht_card]
  have hSAP : ThreeAPFree (S : Set (ZMod N)) := by
    rintro _ hx _ hy _ hz hsum
    rw [Finset.mem_coe, Finset.mem_image] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    have ha' := ht_lt a ha
    have hb' := ht_lt b hb
    have hc' := ht_lt c hc
    have hac_lt : a + c < N := by omega
    have hbb_lt : b + b < N := by omega
    have hmod : (((a + c : ℕ) : ZMod N)) = ((b + b : ℕ) : ZMod N) := by
      push_cast
      exact hsum
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt hac_lt, ZMod.val_natCast_of_lt hbb_lt] at hval
    have hab : a = b := ht_AP ha hb hc hval
    rw [hab]
  rw [← hScard]
  exact card_le_cyclicSumsetCoverNumber_of_threeAPFree S hSAP

/-- Explicit Behrend-type lower bound on `cyclicSumsetCoverNumber N` for `[NeZero N]`:
`(N : ℝ) / 2 * Real.exp (-4 * √(Real.log N)) ≤ cyclicSumsetCoverNumber N`. -/
theorem behrend_lower_bound_cyclicSumsetCoverNumber (N : ℕ) [NeZero N] :
    (N : ℝ) / 2 * Real.exp (-4 * √(Real.log N)) ≤ cyclicSumsetCoverNumber N := by
  let M : ℕ := (N + 1) / 2
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hM_pos : 0 < M := by omega
  have hM_le_N : M ≤ N := by omega
  have hhalf_le_M : (N : ℝ) / 2 ≤ (M : ℝ) := by
    have hle : N ≤ 2 * M := by omega
    have hleR : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hle
    linarith
  have hlog_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hM_pos) (by exact_mod_cast hM_le_N)
  have hsqrt_le : √(Real.log (M : ℝ)) ≤ √(Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlog_le
  have hexp_le : Real.exp (-4 * √(Real.log (N : ℝ))) ≤ Real.exp (-4 * √(Real.log (M : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbeh : (M : ℝ) * Real.exp (-4 * √(Real.log M)) ≤ (rothNumberNat M : ℝ) :=
    Behrend.roth_lower_bound
  have hroth : (rothNumberNat M : ℝ) ≤ (cyclicSumsetCoverNumber N : ℝ) := by
    exact_mod_cast rothNumberNat_le_cyclicSumsetCoverNumber N
  calc (N : ℝ) / 2 * Real.exp (-4 * √(Real.log N))
      ≤ (M : ℝ) * Real.exp (-4 * √(Real.log N)) :=
        mul_le_mul_of_nonneg_right hhalf_le_M (Real.exp_pos _).le
    _ ≤ (M : ℝ) * Real.exp (-4 * √(Real.log M)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ (rothNumberNat M : ℝ) := hbeh
    _ ≤ (cyclicSumsetCoverNumber N : ℝ) := hroth

/-- For every `ε > 0`, `N ^ (1 - ε) ≤ cyclicSumsetCoverNumber N` holds for all sufficiently large
`N : ℕ`. -/
theorem eventually_rpow_le_cyclicSumsetCoverNumber {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ cyclicSumsetCoverNumber N := by
  let C : ℝ := max 1 ((4 + Real.log 2) / ε)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCε : (4 + Real.log 2) / ε ≤ C := le_max_right _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (C ^ 2))
  refine eventually_atTop.mpr ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN₀' : N₀ ≤ N := (le_max_right 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNe : NeZero N := ⟨by omega⟩
  have hexp_lt : Real.exp (C ^ 2) < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN₀')
  have hC2_le_log : C ^ 2 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hN_pos).mpr hexp_lt.le
  let u : ℝ := √(Real.log (N : ℝ))
  have hC_le_u : C ≤ u := Real.le_sqrt_of_sq_le hC2_le_log
  have hu1 : 1 ≤ u := hC1.trans hC_le_u
  have huε : 4 + Real.log 2 ≤ ε * u := by
    have hmul := mul_le_mul_of_nonneg_left (hCε.trans hC_le_u) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_u : Real.log 2 ≤ Real.log 2 * u := by nlinarith
  have hquad : Real.log 2 + 4 * u ≤ ε * Real.log (N : ℝ) := by
    have hu2 : u ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by positivity)
    calc Real.log 2 + 4 * u
        ≤ Real.log 2 * u + 4 * u := by linarith
      _ = (4 + Real.log 2) * u := by ring
      _ ≤ (ε * u) * u := mul_le_mul_of_nonneg_right huε (by linarith)
      _ = ε * u ^ 2 := by ring
      _ = ε * Real.log (N : ℝ) := by rw [hu2]
  have hexp_bound : 2 * Real.exp (4 * u) ≤ (N : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) ε]
    calc 2 * Real.exp (4 * u)
        = Real.exp (Real.log 2) * Real.exp (4 * u) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + 4 * u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (ε * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hquad
  have hsplit : (N : ℝ) ^ (1 - ε) = (N : ℝ) / (N : ℝ) ^ ε := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one]
  have hpow_le : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) / 2 * Real.exp (-4 * u) := by
    rw [hsplit, div_mul_eq_mul_div, show (-4 * u : ℝ) = -(4 * u) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_div, mul_comm (Real.exp (4 * u)) 2]
    exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hexp_bound
  exact hpow_le.trans (behrend_lower_bound_cyclicSumsetCoverNumber N)

/-! ### 3. Arithmetic Triangle Removal and Fox–Sawin `o(N)` Upper Bound -/

private def sumZeroAdj {G : Type*} [AddCommGroup G] (A B C : Finset G)
    (u v : Fin 3 × G) : Prop :=
  (u.1 = 0 ∧ v.1 = 1 ∧ v.2 - u.2 ∈ A) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ u.2 - v.2 ∈ A) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ v.2 - u.2 ∈ B) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ u.2 - v.2 ∈ B) ∨
    (u.1 = 2 ∧ v.1 = 0 ∧ v.2 - u.2 ∈ C) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ u.2 - v.2 ∈ C)

private def sumZeroGraph {G : Type*} [AddCommGroup G] (A B C : Finset G) :
    SimpleGraph (Fin 3 × G) where
  Adj := sumZeroAdj A B C
  symm := ⟨fun _ _ h ↦ by unfold sumZeroAdj at h ⊢; tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

private instance instDecidableRelSumZeroGraph {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) : DecidableRel (sumZeroGraph A B C).Adj := fun _ _ ↦ by
  unfold sumZeroGraph sumZeroAdj
  infer_instance

private lemma finset_triple_perm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} ∧
    ({b, a, c} : Finset α) = {a, b, c} ∧
    ({b, c, a} : Finset α) = {a, b, c} ∧
    ({c, a, b} : Finset α) = {a, b, c} ∧
    ({c, b, a} : Finset α) = {a, b, c} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma sumZeroGraph_is3Clique_ordered {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) {u v w : Fin 3 × G} (huv : sumZeroAdj A B C u v)
    (huw : sumZeroAdj A B C u w) (hvw : sumZeroAdj A B C v w) :
    ∃ x y z : G, ({u, v, w} : Finset (Fin 3 × G)) = {(0, x), (1, y), (2, z)} ∧
      y - x ∈ A ∧ z - y ∈ B ∧ x - z ∈ C := by
  unfold sumZeroAdj at huv huw hvw
  rcases huv with ⟨hu0, hv1, hA⟩ | ⟨hu1, hv0, hA⟩ | ⟨hu1, hv2, hB⟩ |
      ⟨hu2, hv1, hB⟩ | ⟨hu2, hv0, hC⟩ | ⟨hu0, hv2, hC⟩
  · simp only [hu0, hv1, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw1, _⟩ | ⟨hw2, hC⟩ <;> rcases hvw with ⟨hw0, _⟩ | ⟨hw2', hB⟩
    · exact absurd (hw1.symm.trans hw0) (by decide)
    · exact absurd (hw1.symm.trans hw2') (by decide)
    · exact absurd (hw2.symm.trans hw0) (by decide)
    · refine ⟨u.2, v.2, w.2, ?_, hA, hB, hC⟩
      rw [show u = (0, u.2) from Prod.ext hu0 rfl,
        show v = (1, v.2) from Prod.ext hv1 rfl, show w = (2, w.2) from Prod.ext hw2 rfl]
  · simp only [hu1, hv0, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw0, _⟩ | ⟨hw2, hB⟩ <;> rcases hvw with ⟨hw1, _⟩ | ⟨hw2', hC⟩
    · exact absurd (hw0.symm.trans hw1) (by decide)
    · exact absurd (hw0.symm.trans hw2') (by decide)
    · exact absurd (hw2.symm.trans hw1) (by decide)
    · refine ⟨v.2, u.2, w.2, ?_, hA, hB, hC⟩
      rw [show u = (1, u.2) from Prod.ext hu1 rfl,
        show v = (0, v.2) from Prod.ext hv0 rfl, show w = (2, w.2) from Prod.ext hw2 rfl]
      exact (finset_triple_perm _ _ _).2.1
  · simp only [hu1, hv2, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw0, hA⟩ | ⟨hw2, _⟩ <;> rcases hvw with ⟨hw1, _⟩ | ⟨hw0', hC⟩
    · exact absurd (hw0.symm.trans hw1) (by decide)
    · refine ⟨w.2, u.2, v.2, ?_, hA, hB, hC⟩
      rw [show u = (1, u.2) from Prod.ext hu1 rfl,
        show v = (2, v.2) from Prod.ext hv2 rfl, show w = (0, w.2) from Prod.ext hw0 rfl]
      exact (finset_triple_perm _ _ _).2.2.1
    · exact absurd (hw2.symm.trans hw1) (by decide)
    · exact absurd (hw2.symm.trans hw0') (by decide)
  · simp only [hu2, hv1, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw1, _⟩ | ⟨hw0, hC⟩ <;> rcases hvw with ⟨hw0', hA⟩ | ⟨hw2, _⟩
    · exact absurd (hw1.symm.trans hw0') (by decide)
    · exact absurd (hw1.symm.trans hw2) (by decide)
    · refine ⟨w.2, v.2, u.2, ?_, hA, hB, hC⟩
      rw [show u = (2, u.2) from Prod.ext hu2 rfl,
        show v = (1, v.2) from Prod.ext hv1 rfl, show w = (0, w.2) from Prod.ext hw0 rfl]
      exact (finset_triple_perm _ _ _).2.2.2.2
    · exact absurd (hw0.symm.trans hw2) (by decide)
  · simp only [hu2, hv0, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw1, hB⟩ | ⟨hw0, _⟩ <;> rcases hvw with ⟨hw1', hA⟩ | ⟨hw2, _⟩
    · refine ⟨v.2, w.2, u.2, ?_, hA, hB, hC⟩
      rw [show u = (2, u.2) from Prod.ext hu2 rfl,
        show v = (0, v.2) from Prod.ext hv0 rfl, show w = (1, w.2) from Prod.ext hw1 rfl]
      exact (finset_triple_perm _ _ _).2.2.2.1
    · exact absurd (hw1.symm.trans hw2) (by decide)
    · exact absurd (hw0.symm.trans hw1') (by decide)
    · exact absurd (hw0.symm.trans hw2) (by decide)
  · simp only [hu0, hv2, Fin.reduceEq, false_and, true_and, or_false, false_or] at huw hvw
    rcases huw with ⟨hw1, hA⟩ | ⟨hw2, _⟩ <;> rcases hvw with ⟨hw1', hB⟩ | ⟨hw0, _⟩
    · refine ⟨u.2, w.2, v.2, ?_, hA, hB, hC⟩
      rw [show u = (0, u.2) from Prod.ext hu0 rfl,
        show v = (2, v.2) from Prod.ext hv2 rfl, show w = (1, w.2) from Prod.ext hw1 rfl]
      exact (finset_triple_perm _ _ _).1
    · exact absurd (hw1.symm.trans hw0) (by decide)
    · exact absurd (hw2.symm.trans hw1') (by decide)
    · exact absurd (hw2.symm.trans hw0) (by decide)

private lemma sumZeroGraph_cliqueFinset_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B C : Finset G) :
    ((sumZeroGraph A B C).cliqueFinset 3).card ≤
      Fintype.card G * ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card := by
  let sols : Finset (G × G × G) := (A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0
  let mkTri : G × (G × G × G) → Finset (Fin 3 × G) :=
    fun q ↦ {(0, q.1), (1, q.1 + q.2.1), (2, q.1 + q.2.1 + q.2.2.1)}
  have hsub : (sumZeroGraph A B C).cliqueFinset 3 ⊆ (Finset.univ ×ˢ sols).image mkTri := by
    intro t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨x, y, z, htri, hA, hB, hC⟩ := sumZeroGraph_is3Clique_ordered A B C huv huw hvw
    refine Finset.mem_image.mpr ⟨(x, y - x, z - y, x - z), ?_, ?_⟩
    · simp only [sols, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨⟨hA, hB, hC⟩, by abel⟩
    · rw [htri]
      dsimp only [mkTri]
      rw [add_sub_cancel, add_sub_cancel]
  calc ((sumZeroGraph A B C).cliqueFinset 3).card
      ≤ ((Finset.univ ×ˢ sols).image mkTri).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ ×ˢ sols).card := Finset.card_image_le
    _ = Fintype.card G * sols.card := by rw [Finset.card_product, Finset.card_univ]

/-- **Arithmetic Triangle Removal Lemma** for finite abelian groups (Král'–Serra–Vena proof from
`SimpleGraph.triangle_removal`): for every `ε > 0`, there exists `δ > 0` such that if
`A, B, C : Finset G` in a finite abelian group `G` have fewer than `δ * (Fintype.card G) ^ 2`
solutions to `a + b + c = 0`, then one can remove sets `A' ⊆ A`, `B' ⊆ B`, `C' ⊆ C` of total
size `< ε * Fintype.card G` so that `(A \ A') × (B \ B') × (C \ C')` contains no solutions to
`a + b + c = 0`. -/
theorem addCommGroup_triangle_removal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A B C : Finset G),
        (((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) <
            δ * (Fintype.card G : ℝ) ^ 2 →
          ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C,
            (A'.card + B'.card + C'.card : ℝ) < ε * Fintype.card G ∧
            ∀ a ∈ A \ A', ∀ b ∈ B \ B', ∀ c ∈ C \ C', a + b + c ≠ 0 := by
  let η' : ℝ := ε / 27
  have hη' : 0 < η' := by positivity
  let δ : ℝ := 27 * SimpleGraph.triangleRemovalBound η'
  have hδ : 0 < δ := mul_pos (by norm_num) (SimpleGraph.triangleRemovalBound_pos hη')
  refine ⟨δ, hδ, fun {G} _ _ _ A B C hsol ↦ ?_⟩
  let N : ℕ := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  let H := sumZeroGraph A B C
  have htri_lt : ((H.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound η' * (Fintype.card (Fin 3 × G) ^ 2 : ℕ) *
        Fintype.card (Fin 3 × G) := by
    have hcard_tri : ((H.cliqueFinset 3).card : ℝ) ≤
        N * (((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) := by
      exact_mod_cast sumZeroGraph_cliqueFinset_card_le A B C
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hcard3 : (Fintype.card (Fin 3 × G) : ℝ) = 3 * N := by
      simp [N]
    calc ((H.cliqueFinset 3).card : ℝ)
        ≤ N * (((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) := hcard_tri
      _ < N * (δ * (N : ℝ) ^ 2) := mul_lt_mul_of_pos_left hsol hNR
      _ = SimpleGraph.triangleRemovalBound η' * (Fintype.card (Fin 3 × G) ^ 2 : ℕ) *
            Fintype.card (Fin 3 × G) := by
          push_cast [hcard3]
          dsimp only [δ]
          ring
  have htri_lt' : ((H.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound η' * Fintype.card (Fin 3 × G) ^ 3 := by
    calc ((H.cliqueFinset 3).card : ℝ)
        < SimpleGraph.triangleRemovalBound η' * (Fintype.card (Fin 3 × G) ^ 2 : ℕ) *
            Fintype.card (Fin 3 × G) := htri_lt
      _ = SimpleGraph.triangleRemovalBound η' * Fintype.card (Fin 3 × G) ^ 3 := by
          push_cast
          ring
  obtain ⟨H', hH'le, _, hEdel_lt, hH'free⟩ := SimpleGraph.triangle_removal htri_lt'
  let E_del : Finset (Sym2 (Fin 3 × G)) := H.edgeFinset \ H'.edgeFinset
  have hEdel_card : (E_del.card : ℝ) < η' * ((3 * N : ℝ) ^ 2) := by
    have hsub_edge : H'.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono hH'le
    rw [Finset.card_sdiff_of_subset hsub_edge, Nat.cast_sub (Finset.card_le_card hsub_edge)]
    have hcard3 : (Fintype.card (Fin 3 × G) : ℕ) = 3 * N := by simp [N]
    simpa [E_del, hcard3] using hEdel_lt
  let badA : G → Finset G := fun a ↦ Finset.univ.filter fun x : G ↦ s((0, x), (1, x + a)) ∈ E_del
  let badB : G → Finset G := fun b ↦ Finset.univ.filter fun y : G ↦ s((1, y), (2, y + b)) ∈ E_del
  let badC : G → Finset G := fun c ↦ Finset.univ.filter fun z : G ↦ s((2, z), (0, z + c)) ∈ E_del
  let A' : Finset G := A.filter fun a ↦ N ≤ 3 * (badA a).card
  let B' : Finset G := B.filter fun b ↦ N ≤ 3 * (badB b).card
  let C' : Finset G := C.filter fun c ↦ N ≤ 3 * (badC c).card
  have hA'sub : A' ⊆ A := Finset.filter_subset _ A
  have hB'sub : B' ⊆ B := Finset.filter_subset _ B
  have hC'sub : C' ⊆ C := Finset.filter_subset _ C
  have hcard_lt : (A'.card + B'.card + C'.card : ℝ) < ε * N := by
    let Dom := (Σ a : A', badA a.1) ⊕ (Σ b : B', badB b.1) ⊕ (Σ c : C', badC c.1)
    let φ : Dom → {e : Sym2 (Fin 3 × G) // e ∈ E_del}
      | .inl ⟨⟨a, _⟩, ⟨x, hx⟩⟩ => ⟨s((0, x), (1, x + a)), (Finset.mem_filter.mp hx).2⟩
      | .inr (.inl ⟨⟨b, _⟩, ⟨y, hy⟩⟩) => ⟨s((1, y), (2, y + b)), (Finset.mem_filter.mp hy).2⟩
      | .inr (.inr ⟨⟨c, _⟩, ⟨z, hz⟩⟩) => ⟨s((2, z), (0, z + c)), (Finset.mem_filter.mp hz).2⟩
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      have hsym : (φ p).1 = (φ q).1 := congrArg Subtype.val hpq
      rcases p with ⟨⟨a₁, ha₁⟩, ⟨x₁, hx₁⟩⟩ | ⟨⟨b₁, hb₁⟩, ⟨y₁, hy₁⟩⟩ | ⟨⟨c₁, hc₁⟩, ⟨z₁, hz₁⟩⟩ <;>
        rcases q with ⟨⟨a₂, ha₂⟩, ⟨x₂, hx₂⟩⟩ | ⟨⟨b₂, hb₂⟩, ⟨y₂, hy₂⟩⟩ | ⟨⟨c₂, hc₂⟩, ⟨z₂, hz₂⟩⟩ <;>
        dsimp only [φ] at hsym <;>
        rw [Sym2.eq_iff] at hsym <;>
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have hf1 := congrArg Prod.fst h1 <;>
        have hf2 := congrArg Prod.fst h2 <;>
        dsimp only at hf1 hf2 <;>
        first
        | exact absurd hf1 (by decide)
        | exact absurd hf2 (by decide)
        | (have hx : x₁ = x₂ := congrArg Prod.snd h1
           have ha : x₁ + a₁ = x₂ + a₂ := congrArg Prod.snd h2
           subst hx
           have ha' : a₁ = a₂ := add_left_cancel ha
           subst ha'
           rfl)
        | (have hy : y₁ = y₂ := congrArg Prod.snd h1
           have hb : y₁ + b₁ = y₂ + b₂ := congrArg Prod.snd h2
           subst hy
           have hb' : b₁ = b₂ := add_left_cancel hb
           subst hb'
           rfl)
        | (have hz : z₁ = z₂ := congrArg Prod.snd h1
           have hc : z₁ + c₁ = z₂ + c₂ := congrArg Prod.snd h2
           subst hz
           have hc' : c₁ = c₂ := add_left_cancel hc
           subst hc'
           rfl)
    have hDom_le : Fintype.card Dom ≤ E_del.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
    have hDom_eq : Fintype.card Dom =
        (∑ a : A', (badA a.1).card) + (∑ b : B', (badB b.1).card) +
          (∑ c : C', (badC c.1).card) := by
      simp [Dom, Fintype.card_sigma, add_assoc]
    have hsumA : A'.card * N ≤ 3 * ∑ a : A', (badA a.1).card := by
      calc A'.card * N
          = ∑ _a : A', N := by simp
        _ ≤ ∑ a : A', 3 * (badA a.1).card :=
            Finset.sum_le_sum fun a _ ↦ (Finset.mem_filter.mp a.2).2
        _ = 3 * ∑ a : A', (badA a.1).card := (Finset.mul_sum _ _ _).symm
    have hsumB : B'.card * N ≤ 3 * ∑ b : B', (badB b.1).card := by
      calc B'.card * N
          = ∑ _b : B', N := by simp
        _ ≤ ∑ b : B', 3 * (badB b.1).card :=
            Finset.sum_le_sum fun b _ ↦ (Finset.mem_filter.mp b.2).2
        _ = 3 * ∑ b : B', (badB b.1).card := (Finset.mul_sum _ _ _).symm
    have hsumC : C'.card * N ≤ 3 * ∑ c : C', (badC c.1).card := by
      calc C'.card * N
          = ∑ _c : C', N := by simp
        _ ≤ ∑ c : C', 3 * (badC c.1).card :=
            Finset.sum_le_sum fun c _ ↦ (Finset.mem_filter.mp c.2).2
        _ = 3 * ∑ c : C', (badC c.1).card := (Finset.mul_sum _ _ _).symm
    have hmul_le : (A'.card + B'.card + C'.card) * N ≤ 3 * E_del.card := by
      calc (A'.card + B'.card + C'.card) * N
          = A'.card * N + B'.card * N + C'.card * N := by ring
        _ ≤ 3 * (∑ a : A', (badA a.1).card) + 3 * (∑ b : B', (badB b.1).card) +
              3 * (∑ c : C', (badC c.1).card) := by omega
        _ = 3 * Fintype.card Dom := by rw [hDom_eq]; ring
        _ ≤ 3 * E_del.card := Nat.mul_le_mul_left 3 hDom_le
    have hmulR : (A'.card + B'.card + C'.card : ℝ) * N ≤ 3 * (E_del.card : ℝ) := by
      exact_mod_cast hmul_le
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hprod_lt : (A'.card + B'.card + C'.card : ℝ) * N < (ε * N) * N := by
      calc (A'.card + B'.card + C'.card : ℝ) * N
          ≤ 3 * (E_del.card : ℝ) := hmulR
        _ < 3 * (η' * ((3 * N : ℝ) ^ 2)) := mul_lt_mul_of_pos_left hEdel_card (by norm_num)
        _ = (ε * N) * N := by dsimp only [η']; ring
    exact lt_of_mul_lt_mul_right hprod_lt hNR.le
  refine ⟨A', hA'sub, B', hB'sub, C', hC'sub, hcard_lt, fun a ha b hb c hc hsum ↦ ?_⟩
  obtain ⟨haA, haA'⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbB, hbB'⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hcC, hcC'⟩ := Finset.mem_sdiff.mp hc
  have hbadA_lt : 3 * (badA a).card < N := by
    by_contra hge
    exact haA' (Finset.mem_filter.mpr ⟨haA, Nat.le_of_not_lt hge⟩)
  have hbadB_lt : 3 * (badB b).card < N := by
    by_contra hge
    exact hbB' (Finset.mem_filter.mpr ⟨hbB, Nat.le_of_not_lt hge⟩)
  have hbadC_lt : 3 * (badC c).card < N := by
    by_contra hge
    exact hcC' (Finset.mem_filter.mpr ⟨hcC, Nat.le_of_not_lt hge⟩)
  let S₁ : Finset G := badA a
  let S₂ : Finset G := Finset.univ.filter fun x : G ↦ s((1, x + a), (2, x + a + b)) ∈ E_del
  let S₃ : Finset G := Finset.univ.filter fun x : G ↦ s((2, x + a + b), (0, x)) ∈ E_del
  have hS₂_card : S₂.card = (badB b).card := by
    refine Finset.card_bij (fun x _ ↦ x + a) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [add_assoc] using (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      refine ⟨y - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y a⟩
      simpa only [sub_add_cancel, add_assoc] using (Finset.mem_filter.mp hy).2
  have hS₃_card : S₃.card = (badC c).card := by
    refine Finset.card_bij (fun x _ ↦ x + a + b) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hx' := (Finset.mem_filter.mp hx).2
      have hxc : x + a + b + c = x := by
        calc x + a + b + c = x + (a + b + c) := by abel
          _ = x := by rw [hsum, add_zero]
      rwa [hxc]
    · intro x₁ _ x₂ _ h
      exact add_right_cancel (add_right_cancel h)
    · intro z hz
      refine ⟨z - a - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      have hz' := (Finset.mem_filter.mp hz).2
      have hzc : z - a - b + a + b = z := by abel
      have hzx : z - a - b = z + c := by
        calc z - a - b = z - (a + b) := by abel
          _ = z + c := by
              have hc_eq : c = -(a + b) := eq_neg_of_add_eq_zero_right hsum
              rw [hc_eq, sub_eq_add_neg]
      rwa [hzc, hzx]
  have hunion_lt : (S₁ ∪ S₂ ∪ S₃).card < (Finset.univ : Finset G).card := by
    have hle : (S₁ ∪ S₂ ∪ S₃).card ≤ S₁.card + S₂.card + S₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    rw [Finset.card_univ]
    have h3 : 3 * (S₁ ∪ S₂ ∪ S₃).card < 3 * N := by
      calc 3 * (S₁ ∪ S₂ ∪ S₃).card
          ≤ 3 * (S₁.card + S₂.card + S₃.card) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (badA a).card + 3 * (badB b).card + 3 * (badC c).card := by
            rw [hS₂_card, hS₃_card]; ring
        _ < N + N + N := by omega
        _ = 3 * N := by ring
    omega
  obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hx₁ : s((0, x), (1, x + a)) ∉ E_del :=
    fun h ↦ hx_not (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)))
  have hx₂ : s((1, x + a), (2, x + a + b)) ∉ E_del :=
    fun h ↦ hx_not (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)))
  have hx₃ : s((2, x + a + b), (0, x)) ∉ E_del :=
    fun h ↦ hx_not (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
  have hH01 : H.Adj (0, x) (1, x + a) := by
    change sumZeroAdj A B C (0, x) (1, x + a)
    exact Or.inl ⟨rfl, rfl, by simpa only [add_sub_cancel_left] using haA⟩
  have hH12 : H.Adj (1, x + a) (2, x + a + b) := by
    change sumZeroAdj A B C (1, x + a) (2, x + a + b)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa only [add_sub_cancel_left] using hbB⟩))
  have hH20 : H.Adj (2, x + a + b) (0, x) := by
    change sumZeroAdj A B C (2, x + a + b) (0, x)
    have hdiff : x - (x + a + b) = c := by
      have hc_eq : c = -(a + b) := eq_neg_of_add_eq_zero_right hsum
      rw [hc_eq]
      abel
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hdiff.symm ▸ hcC⟩))))
  have h01' : H'.Adj (0, x) (1, x + a) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
    have hmem : s((0, x), (1, x + a)) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hH01
    by_contra hnot
    exact hx₁ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
  have h12' : H'.Adj (1, x + a) (2, x + a + b) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
    have hmem : s((1, x + a), (2, x + a + b)) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hH12
    by_contra hnot
    exact hx₂ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
  have h20' : H'.Adj (2, x + a + b) (0, x) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
    have hmem : s((2, x + a + b), (0, x)) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hH20
    by_contra hnot
    exact hx₃ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
  exact hH'free {(0, x), (1, x + a), (2, x + a + b)}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨h01', h20'.symm, h12'⟩)

/-- **Fox–Sawin Abelian Sumset-Cover Bound**: for every `ε > 0`, there exists `N₀ : ℕ` such that
in every finite abelian group `G` of order `N₀ ≤ Fintype.card G`, any subsets `S, T : Finset G`
admit subsets `S' ⊆ S` and `T' ⊆ T` with `(S'.card + T'.card : ℝ) < ε * Fintype.card G` and
`(S' + T) ∪ (S + T') = S + T`. -/
theorem exists_addCommGroup_sumset_union_cover_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
      N₀ ≤ Fintype.card G → ∀ S T : Finset G,
        ∃ S' ⊆ S, ∃ T' ⊆ T,
          (S'.card + T'.card : ℝ) < ε * Fintype.card G ∧ (S' + T) ∪ (S + T') = S + T := by
  obtain ⟨δ, hδ, hrem⟩ := addCommGroup_triangle_removal (by positivity : 0 < ε / 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 / δ) / (ε / 2))
  refine ⟨max 1 N₀, fun {G} _ _ _ hG S T ↦ ?_⟩
  let N : ℕ := Fintype.card G
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos (α := G)
  let r : ℝ := (δ / 2) * N
  have hr_pos : 0 < r := by positivity
  let ℱ : Finset (Finset G) :=
    S.powerset.filter fun X ↦ (X.card : ℝ) * r ≤ ((X + T).card : ℝ)
  have hℱ_ne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩⟩
  obtain ⟨S₁, hS₁mem, hS₁max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  obtain ⟨hS₁pow, hS₁inv⟩ := Finset.mem_filter.mp hS₁mem
  have hS₁sub : S₁ ⊆ S := Finset.mem_powerset.mp hS₁pow
  have hS₁card : (S₁.card : ℝ) ≤ 2 / δ := by
    have hle_N : ((S₁ + T).card : ℝ) ≤ N := by exact_mod_cast Finset.card_le_univ (S₁ + T)
    have hmul : (S₁.card : ℝ) * ((δ / 2) * N) ≤ N := hS₁inv.trans hle_N
    have hmul' : ((S₁.card : ℝ) * (δ / 2)) * N ≤ 1 * N := by linarith
    have hmul'' : (S₁.card : ℝ) * (δ / 2) ≤ 1 := le_of_mul_le_mul_right hmul' hN_pos
    rw [le_div_iff₀ hδ]
    linarith
  let U : Finset G := (S + T) \ (S₁ + T)
  have hU_deg : ∀ s ∈ S, ((({s} + T) ∩ U).card : ℝ) < r := by
    intro s hsS
    by_cases hs₁ : s ∈ S₁
    · have hempty : ({s} + T) ∩ U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_sdiff, U, Finset.mem_add,
          Finset.mem_singleton] at hx
        rcases hx with ⟨⟨a, rfl, t, ht, rfl⟩, -, hnot⟩
        exact hnot ⟨a, hs₁, t, ht, rfl⟩
      simpa [hempty] using hr_pos
    · by_contra hge
      push Not at hge
      let X' : Finset G := insert s S₁
      have hX'_sub : X' ⊆ S := Finset.insert_subset_iff.mpr ⟨hsS, hS₁sub⟩
      have hX'_card : X'.card = S₁.card + 1 := Finset.card_insert_of_notMem hs₁
      have hadd_eq : X' + T = ({s} + T) ∪ (S₁ + T) := by
        ext x
        simp only [X', Finset.mem_union, Finset.mem_add, Finset.mem_insert,
          Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      have hdisj : ({s} + T) \ (S₁ + T) = ({s} + T) ∩ U := by
        ext x
        simp only [U, Finset.mem_sdiff, Finset.mem_inter]
        refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_, hnot⟩, fun ⟨hx, _, hnot⟩ ↦ ⟨hx, hnot⟩⟩
        obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp hx
        obtain rfl := Finset.mem_singleton.mp ha
        exact Finset.add_mem_add hsS ht
      have hcard_union : (X' + T).card = (S₁ + T).card + (({s} + T) ∩ U).card := by
        rw [hadd_eq, Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
          Finset.card_union_of_disjoint disjoint_sdiff_self_right, hdisj]
      have hX'_mem : X' ∈ ℱ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX'_sub, ?_⟩
        rw [hX'_card, hcard_union]
        push_cast
        linarith
      have hmax := hS₁max X' hX'_mem
      omega
  let negU : Finset G := U.image Neg.neg
  have hsol_lt :
      (((S ×ˢ T ×ˢ negU).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) <
        δ * (N : ℝ) ^ 2 := by
    let pairs := (S ×ˢ T).filter fun p : G × G ↦ p.1 + p.2 ∈ U
    have hinj : Set.InjOn (fun p : G × G × G ↦ (p.1, p.2.1))
        ((S ×ˢ T ×ˢ negU).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0) := by
      rintro ⟨s₁, t₁, c₁⟩ h₁ ⟨s₂, t₂, c₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hc : c₁ = c₂ := add_left_cancel (h₁.2.trans h₂.2.symm)
      subst hc
      rfl
    have hmap : Set.MapsTo (fun p : G × G × G ↦ (p.1, p.2.1))
        ((S ×ˢ T ×ˢ negU).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0) pairs := by
      rintro ⟨s, t, c⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, negU,
        Finset.mem_image] at hmem
      rcases hmem with ⟨⟨hs, ht, u, hu, huc⟩, hsum⟩
      have hst_u : s + t = u := by
        have hneg : s + t + (-u) = 0 := by rwa [huc]
        calc s + t = (s + t + -u) + u := by abel
          _ = u := by rw [hneg, zero_add]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hst_u ▸ hu⟩)
    have hsol_le_pairs :
        ((S ×ˢ T ×ˢ negU).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card ≤ pairs.card :=
      Finset.card_le_card_of_injOn _ hmap hinj
    have hpairs_le : (pairs.card : ℝ) ≤ S.card * r := by
      have hpairs_eq : pairs = S.biUnion fun s ↦ (T.filter fun t ↦ s + t ∈ U).map
          ⟨fun t ↦ (s, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨s, t⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hs, ht⟩, hst⟩
          exact ⟨s, hs, t, ⟨ht, hst⟩, rfl⟩
        · rintro ⟨s', hs', t', ht', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hs', ht'.1⟩, ht'.2⟩
      have hfiber_le : ∀ s ∈ S, ((T.filter fun t ↦ s + t ∈ U).card : ℝ) ≤ r := by
        intro s hs
        have hfib : (T.filter fun t ↦ s + t ∈ U).card ≤ (({s} + T) ∩ U).card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ s + t) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter] at ht
            exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
              ⟨Finset.add_mem_add (Finset.mem_singleton_self s) ht.1, ht.2⟩)
          · intro t₁ _ t₂ _ ht
            exact add_left_cancel ht
        exact (Nat.cast_le.mpr hfib).trans (hU_deg s hs).le
      calc (pairs.card : ℝ)
          ≤ (∑ s ∈ S, (T.filter fun t ↦ s + t ∈ U).card : ℕ) := by
            exact_mod_cast (by
              rw [hpairs_eq]
              refine Finset.card_biUnion_le.trans ?_
              exact Finset.sum_le_sum fun s _ ↦ by simp)
        _ = ∑ s ∈ S, ((T.filter fun t ↦ s + t ∈ U).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _s ∈ S, r := Finset.sum_le_sum hfiber_le
        _ = (S.card : ℝ) * r := by simp
    have hS_le_N : (S.card : ℝ) ≤ N := by exact_mod_cast Finset.card_le_univ S
    calc (((S ×ˢ T ×ˢ negU).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ)
        ≤ (pairs.card : ℝ) := by exact_mod_cast hsol_le_pairs
      _ ≤ (S.card : ℝ) * r := hpairs_le
      _ ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right hS_le_N hr_pos.le
      _ = (δ / 2) * (N : ℝ) ^ 2 := by dsimp only [r]; ring
      _ < δ * (N : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hN_pos]
  obtain ⟨S₂, hS₂sub, T₂, hT₂sub, C₂, hC₂sub, hsum2_lt, hfree2⟩ := hrem S T negU hsol_lt
  let U₂ : Finset G := U.filter fun u ↦ -u ∈ C₂
  have hU₂_sub : U₂ ⊆ U := Finset.filter_subset _ U
  have hU₂_card : U₂.card ≤ C₂.card := by
    refine Finset.card_le_card_of_injOn Neg.neg ?_ ?_
    · intro u hu
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    · intro _ _ _ _ h
      exact neg_inj.mp h
  have hU₂_mem : ∀ u : {u : G // u ∈ U₂}, ∃ s ∈ S, ∃ t ∈ T, s + t = u.1 :=
    fun u ↦ Finset.mem_add.mp (Finset.mem_sdiff.mp (hU₂_sub u.2)).1
  choose sU hsU tU htU hstU using hU₂_mem
  let S₃ : Finset G := Finset.univ.image sU
  have hS₃sub : S₃ ⊆ S := by
    intro s hs
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs
    exact hsU u
  have hS₃card : S₃.card ≤ U₂.card := by
    calc S₃.card
        ≤ (Finset.univ : Finset {u : G // u ∈ U₂}).card := Finset.card_image_le
      _ = U₂.card := by simp
  let S' : Finset G := S₁ ∪ S₂ ∪ S₃
  have hS'sub : S' ⊆ S := Finset.union_subset (Finset.union_subset hS₁sub hS₂sub) hS₃sub
  have hcov : (S' + T) ∪ (S + T₂) = S + T := by
    refine Finset.Subset.antisymm
      (Finset.union_subset (Finset.add_subset_add hS'sub Subset.rfl)
        (Finset.add_subset_add Subset.rfl hT₂sub)) ?_
    intro w hw
    by_cases hw₁ : w ∈ S₁ + T
    · exact Finset.mem_union_left _
        ((Finset.add_subset_add (Finset.subset_union_left.trans Finset.subset_union_left)
          Subset.rfl) hw₁)
    · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨hw, hw₁⟩
      by_cases hw₂ : w ∈ U₂
      · let u : {u : G // u ∈ U₂} := ⟨w, hw₂⟩
        have hs' : sU u ∈ S' :=
          Finset.subset_union_right (Finset.mem_image_of_mem sU (Finset.mem_univ u))
        have hw_eq : sU u + tU u = w := hstU u
        exact Finset.mem_union_left _ (hw_eq ▸ Finset.add_mem_add hs' (htU u))
      · have hneg_not : -w ∉ C₂ := fun h ↦ hw₂ (Finset.mem_filter.mpr ⟨hwU, h⟩)
        have hneg_mem : -w ∈ negU := Finset.mem_image_of_mem Neg.neg hwU
        obtain ⟨s, hsS, t, htT, hst⟩ := Finset.mem_add.mp hw
        by_cases hs₂ : s ∈ S₂
        · exact Finset.mem_union_left _ (hst ▸ Finset.add_mem_add
            (Finset.subset_union_left (Finset.subset_union_right hs₂)) htT)
        · by_cases ht₂ : t ∈ T₂
          · exact Finset.mem_union_right _ (hst ▸ Finset.add_mem_add hsS ht₂)
          · exfalso
            refine hfree2 s (Finset.mem_sdiff.mpr ⟨hsS, hs₂⟩) t (Finset.mem_sdiff.mpr ⟨htT, ht₂⟩)
              (-w) (Finset.mem_sdiff.mpr ⟨hneg_mem, hneg_not⟩) ?_
            rw [hst, add_neg_cancel]
  have hS₁_lt : (S₁.card : ℝ) < (ε / 2) * N := by
    have hN₀_le : N₀ ≤ N := (le_max_right 1 N₀).trans hG
    have hN₀_lt : (2 / δ) / (ε / 2) < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN₀_le)
    have hlt : 2 / δ < (ε / 2) * N := by
      rw [div_lt_iff₀ (by positivity : 0 < ε / 2)] at hN₀_lt
      linarith
    exact hS₁card.trans_lt hlt
  have hcard_lt : (S'.card + T₂.card : ℝ) < ε * N := by
    have hS'card : S'.card ≤ S₁.card + S₂.card + S₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hcomb : (S'.card + T₂.card : ℝ) ≤
        (S₁.card : ℝ) + ((S₂.card + T₂.card + C₂.card : ℕ) : ℝ) := by
      have hnat : S'.card + T₂.card ≤ S₁.card + (S₂.card + T₂.card + C₂.card) := by omega
      exact_mod_cast hnat
    have hsum2_lt' : ((S₂.card + T₂.card + C₂.card : ℕ) : ℝ) < (ε / 2) * N := by
      push_cast
      linarith
    calc (S'.card + T₂.card : ℝ)
        ≤ (S₁.card : ℝ) + ((S₂.card + T₂.card + C₂.card : ℕ) : ℝ) := hcomb
      _ < (ε / 2) * N + (ε / 2) * N := add_lt_add hS₁_lt hsum2_lt'
      _ = ε * N := by ring
  exact ⟨S', hS'sub, T₂, hT₂sub, hcard_lt, hcov⟩

/-- For every `ε > 0`, `(cyclicSumsetCoverNumber N : ℝ) < ε * N` for all sufficiently large
`N : ℕ`. -/
theorem eventually_cyclicSumsetCoverNumber_lt_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (cyclicSumsetCoverNumber N : ℝ) < ε * N := by
  obtain ⟨N₀, hbound⟩ := exists_addCommGroup_sumset_union_cover_bound hε
  refine eventually_atTop.mpr ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN₀' : N₀ ≤ N := (le_max_right 1 N₀).trans hN
  have hNe : NeZero N := ⟨by omega⟩
  have hcardZ : N₀ ≤ Fintype.card (ZMod N) := by rwa [ZMod.card N]
  let k : ℕ := Nat.floor (ε * N)
  by_cases hk_eq : (k : ℝ) = ε * N
  · have hpos_k : 0 < k := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hk_pos : (0 : ℝ) < k := by linarith [mul_pos hε hN_pos]
      exact_mod_cast hk_pos
    have hcov_k : cyclicSumsetCoverNumber N ≤ k - 1 := by
      refine cyclicSumsetCoverNumber_le fun S T ↦ ?_
      obtain ⟨S', hS', T', hT', hcard, hunion⟩ := hbound (G := ZMod N) hcardZ S T
      rw [ZMod.card N] at hcard
      have hlt_k : S'.card + T'.card < k := by exact_mod_cast (hcard.trans_eq hk_eq.symm)
      exact ⟨S', hS', T', hT', Nat.le_sub_one_of_lt hlt_k, hunion⟩
    have hlt : (cyclicSumsetCoverNumber N : ℝ) < (k : ℝ) := by
      have : cyclicSumsetCoverNumber N < k := hcov_k.trans_lt (Nat.sub_lt hpos_k Nat.one_pos)
      exact_mod_cast this
    rwa [hk_eq] at hlt
  · have hk_lt : (k : ℝ) < ε * N :=
      lt_of_le_of_ne (Nat.floor_le (by positivity)) hk_eq
    have hcov_k : cyclicSumsetCoverNumber N ≤ k := by
      refine cyclicSumsetCoverNumber_le fun S T ↦ ?_
      obtain ⟨S', hS', T', hT', hcard, hunion⟩ := hbound (G := ZMod N) hcardZ S T
      rw [ZMod.card N] at hcard
      exact ⟨S', hS', T', hT', Nat.le_floor (by exact_mod_cast hcard.le), hunion⟩
    exact (Nat.cast_le.mpr hcov_k).trans_lt hk_lt

/-- **Fox–Sawin Upper Bound (`g(N) = o(N)`)**: `(cyclicSumsetCoverNumber N : ℝ) / N → 0` as
`N → ∞`. -/
theorem tendsto_cyclicSumsetCoverNumber_div_atTop :
    Tendsto (fun N : ℕ ↦ (cyclicSumsetCoverNumber N : ℝ) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_cyclicSumsetCoverNumber_lt_mul hε)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hN_pos).mpr hlt

/-- **Fox–Sawin Upper Bound (Asymptotic `IsLittleO` Form)**: `cyclicSumsetCoverNumber =o(id)`. -/
theorem cyclicSumsetCoverNumber_isLittleO_id :
    Asymptotics.IsLittleO atTop
      (fun N : ℕ ↦ (cyclicSumsetCoverNumber N : ℝ)) (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_cyclicSumsetCoverNumber_lt_mul hc] with N hN
  simpa only [Real.norm_natCast] using hN.le

/-! ### 4. Small Intended-Domain Witness -/

/-- On `ZMod 3`, `{0, 1}` is `ThreeAPFree`, yielding `2 ≤ cyclicSumsetCoverNumber 3 ≤ 3`. -/
theorem cyclicSumsetCoverNumber_three_witness :
    let S : Finset (ZMod 3) := {0, 1}
    ThreeAPFree (S : Set (ZMod 3)) ∧
      2 ≤ cyclicSumsetCoverNumber 3 ∧
      cyclicSumsetCoverNumber 3 ≤ 3 := by
  intro S
  have hAP : ThreeAPFree (S : Set (ZMod 3)) := by
    intro a ha b hb c hc hsum
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | rfl | exact absurd hsum (by decide)
  have hcard : S.card = 2 := by dsimp only [S]; decide
  have hle : 2 ≤ cyclicSumsetCoverNumber 3 :=
    hcard ▸ card_le_cyclicSumsetCoverNumber_of_threeAPFree S hAP
  exact ⟨hAP, hle, cyclicSumsetCoverNumber_le_self 3⟩

end Papers.arxiv_1612_01929
