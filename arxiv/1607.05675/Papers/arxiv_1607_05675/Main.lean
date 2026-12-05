module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Set Reconstruction on the
   Hypercube", arXiv:1607.05675 (v2), https://arxiv.org/abs/1607.05675 (DOI:
   https://doi.org/10.19086/da.2108; Discrete Analysis 2017:17, 10 pp.). Original paper copyright
   (c) 2016-2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1607_05675.Arithmetic
public import Papers.arxiv_1607_05675.Defs
public import Papers.arxiv_1607_05675.Fourier
public import Papers.arxiv_1607_05675.LowerBound
public import Papers.arxiv_1607_05675.Structure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Set Reconstruction on the Hypercube: Main Theorem

This module completes the formalization of Luke Pebody's paper
*Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, Discrete Analysis 2017:17), proving
the upper bound (Corollary 15) and assembling the exact formula for `r(ℤ₂ⁿ)` (Corollary 16).

## Main declarations

- `Papers.arxiv_1607_05675.exists_surjective_linearMap_multisetDistinguishingNumber_eq`:
  for `k ≥ 2`, if `f, g : Hypercube n → ℕ` have distinguishing number `k`, there exists a
  surjective `ZMod 2`-linear map `θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)` preserving
  distinguishing number `k` (with `k - 1 ≤ n` and every fiber of cardinality `2^(n + 1 - k)`).
- `Papers.arxiv_1607_05675.le_two_pow_of_le_hypercubeReconNumber` and
  `Papers.arxiv_1607_05675.le_two_zpow_of_le_hypercubeReconNumber`:
  upper bound `k ≤ 2^(n + 1 - k)` whenever `1 ≤ n`, `1 ≤ k`, and `k ≤ hypercubeReconNumber n`.
- `Papers.arxiv_1607_05675.isGreatest_le_hypercubeReconNumber`:
  characterization of `hypercubeReconNumber n` (`1 ≤ n`) as the greatest positive integer `k`
  satisfying `k ≤ 2^(n + 1 - k)`.
- `Papers.arxiv_1607_05675.hypercubeReconNumber_eq_hypercubeReconNat` and
  `Papers.arxiv_1607_05675.hypercubeReconNumber_eq_floor_sub_logb`:
  the main theorem `r(ℤ₂ⁿ) = ⌊n + 1 - log₂(n + 1 - log₂(n))⌋` for every positive integer `n`.
- `Papers.arxiv_1607_05675.hypercubeReconNumber_three`,
  `Papers.arxiv_1607_05675.hypercubeReconNumber_four`,
  `Papers.arxiv_1607_05675.hypercubeReconNumber_six`, and
  `Papers.arxiv_1607_05675.exists_nondegenerate_standardMultiset_in_standardPosition`:
  concrete non-degenerate evaluations and joint intended-domain witnesses.

## Source correspondence

- Corollary 15 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 700–721):
  `le_two_pow_of_le_hypercubeReconNumber`, `le_two_zpow_of_le_hypercubeReconNumber`.
- Corollary 16 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 726–737):
  `hypercubeReconNumber_eq_hypercubeReconNat`, `hypercubeReconNumber_eq_floor_sub_logb`.
-/

public section

namespace Papers.arxiv_1607_05675

open scoped BigOperators

/-! ### Private `ZMod 2` and linear-algebra helpers -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma prod_multisetFourier_finset_eq_of_lt {n k : ℕ} {ι : Type*}
    {f g : Hypercube n → ℕ}
    (hlt : ∀ i < k, ∀ x : Fin i → Hypercube n, ∑ j : Fin i, x j = 0 →
      (∏ j : Fin i, multisetFourier f (x j)) = ∏ j : Fin i, multisetFourier g (x j))
    (A : Finset ι) (y : ι → Hypercube n) (hcard : A.card < k) (hsum : ∑ j ∈ A, y j = 0) :
    (∏ j ∈ A, multisetFourier f (y j)) = ∏ j ∈ A, multisetFourier g (y j) := by
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hsum_eA : ∑ r : Fin A.card, y (eA r).1 = 0 :=
    (Fintype.sum_equiv eA _ _ fun _ ↦ rfl).trans ((Finset.sum_coe_sort A y).trans hsum)
  have hprod_eA := hlt A.card hcard (fun r ↦ y (eA r).1) hsum_eA
  have hrew : ∀ φ : Hypercube n → ℕ,
      (∏ r : Fin A.card, multisetFourier φ (y (eA r).1)) = ∏ j ∈ A, multisetFourier φ (y j) :=
    fun φ ↦ (Fintype.prod_equiv eA _ _ fun _ ↦ rfl).trans
      (Finset.prod_coe_sort A (fun j ↦ multisetFourier φ (y j)))
  rwa [hrew f, hrew g] at hprod_eA

private lemma surjective_of_injective_dualMap {n m : ℕ}
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube m) (hinj : Function.Injective (dualMap θ)) :
    Function.Surjective θ := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hne_top : LinearMap.range θ ≠ ⊤ := hne
  have hex_not : ∃ w : Hypercube m, w ∉ LinearMap.range θ := by
    by_contra hall
    push Not at hall
    apply hne_top
    rw [eq_top_iff]
    intro w _
    exact hall w
  rcases hex_not with ⟨w₀, hw₀⟩
  have hcard_R : Fintype.card (LinearMap.range θ) < Fintype.card (Hypercube m) :=
    Fintype.card_lt_of_injective_of_notMem (Subtype.val : LinearMap.range θ → Hypercube m)
      Subtype.coe_injective (b := w₀) (by rintro ⟨u, hu⟩; exact hw₀ (hu ▸ u.2))
  let d : ℕ := Module.finrank (ZMod 2) (LinearMap.range θ)
  let b : Module.Basis (Fin d) (ZMod 2) (LinearMap.range θ) :=
    Module.finBasis (ZMod 2) (LinearMap.range θ)
  let Φ : Hypercube m →ₗ[ZMod 2] Hypercube d :=
    { toFun := fun y j ↦ dotProduct (b j).1 y
      map_add' := fun y₁ y₂ ↦ by
        ext j
        exact dotProduct_add _ y₁ y₂
      map_smul' := fun c y ↦ by
        ext j
        simp [dotProduct_smul] }
  have hcard : Fintype.card (Hypercube d) < Fintype.card (Hypercube m) := by
    have hcd : Fintype.card (Hypercube d) = Fintype.card (LinearMap.range θ) :=
      Fintype.card_congr b.equivFun.symm.toEquiv
    exact hcd.symm ▸ hcard_R
  have hnot_inj : ¬ Function.Injective Φ := fun hΦ ↦ by
    have hle := Fintype.card_le_of_injective Φ hΦ
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨y, hy0, hyne⟩
  have hdot_range : ∀ u ∈ LinearMap.range θ, dotProduct u y = 0 := by
    intro u hu
    have hu_eq : u = ∑ j : Fin d, (b.repr ⟨u, hu⟩ j) • (b j).1 := by
      have hsum_repr : ∑ j : Fin d, (b.repr ⟨u, hu⟩ j) • (b j) = ⟨u, hu⟩ :=
        b.sum_repr ⟨u, hu⟩
      have hval := congrArg Subtype.val hsum_repr
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      exact hval.symm
    rw [hu_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    have hj : dotProduct (b j).1 y = 0 := congrFun hy0 j
    rw [hj, mul_zero]
  have hdual0 : dualMap θ y = 0 := by
    ext i
    rw [dualMap_apply]
    exact hdot_range (θ (Pi.single i (1 : ZMod 2))) ⟨Pi.single i (1 : ZMod 2), rfl⟩
  have hy_eq : y = 0 := hinj (hdual0.trans (map_zero (dualMap θ)).symm)
  exact hyne hy_eq

private lemma card_fiber_of_surjective {n m : ℕ}
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube m) (hsurj : Function.Surjective θ) (y : Hypercube m) :
    Fintype.card {z : Hypercube n // θ z = y} = 2 ^ (n - m) ∧ m ≤ n := by
  classical
  have hcard_le : Fintype.card (Hypercube m) ≤ Fintype.card (Hypercube n) :=
    Fintype.card_le_of_surjective θ hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_le
  have hmn : m ≤ n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  have hfiber_ker : ∀ w : Hypercube m,
      Fintype.card {z : Hypercube n // θ z = w} = Fintype.card (LinearMap.ker θ) := by
    intro w
    obtain ⟨z₀, hz₀⟩ := hsurj w
    refine Fintype.card_congr ?_
    refine
      { toFun := fun z ↦ ⟨z.1 - z₀, by
          rw [LinearMap.mem_ker, map_sub, z.2, hz₀, sub_self]⟩
        invFun := fun u ↦ ⟨u.1 + z₀, by
          rw [map_add, LinearMap.mem_ker.mp u.2, zero_add, hz₀]⟩
        left_inv := fun z ↦ Subtype.ext (sub_add_cancel z.1 z₀)
        right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 z₀) }
  have htot : Fintype.card (Hypercube n) =
      Fintype.card (Hypercube m) * Fintype.card (LinearMap.ker θ) := by
    calc
      Fintype.card (Hypercube n)
          = Fintype.card (Σ w : Hypercube m, {z : Hypercube n // θ z = w}) :=
            (Fintype.card_congr (Equiv.sigmaFiberEquiv θ)).symm
      _ = ∑ w : Hypercube m, Fintype.card {z : Hypercube n // θ z = w} := Fintype.card_sigma
      _ = ∑ _w : Hypercube m, Fintype.card (LinearMap.ker θ) :=
            Finset.sum_congr rfl fun w _ ↦ hfiber_ker w
      _ = Fintype.card (Hypercube m) * Fintype.card (LinearMap.ker θ) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpow_tot : 2 ^ n = 2 ^ m * Fintype.card (LinearMap.ker θ) := by
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using htot
  have hpow_split : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hker : Fintype.card (LinearMap.ker θ) = 2 ^ (n - m) :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) (hpow_tot.symm.trans hpow_split)
  exact ⟨(hfiber_ker y).trans hker, hmn⟩

/-! ### Surjective dimension reduction for distinguishing number `k` -/

/-- If `k ≥ 2` and `f, g : Hypercube n → ℕ` have distinguishing number `k`, then there exists a
**surjective** linear map `θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)` such that `θ f` and
`θ g` also have distinguishing number `k`. -/
theorem exists_surjective_linearMap_multisetDistinguishingNumber_eq {n k : ℕ} (hk : 2 ≤ k)
    {f g : Hypercube n → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube n) f g = (k : ℕ∞)) :
    ∃ θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1),
      Function.Surjective θ ∧
      multisetDistinguishingNumber (Hypercube (k - 1))
        (pushforwardMultiset θ f) (pushforwardMultiset θ g) = (k : ℕ∞) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨⟨x, hsum, hne⟩, hlt⟩ :=
    (multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier f g).mp hdist
  have hind : IsMultisetIndistinguishable (Hypercube n) (k - 1) f g :=
    ((multisetDistinguishingNumber_eq_coe_iff_of_pos hk1 f g).mp hdist).2
  let ψ : Hypercube (k - 1) →ₗ[ZMod 2] Hypercube n :=
    { toFun := fun z ↦ ∑ m : Fin (k - 1), z m • x ⟨m.1, by omega⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Pi.add_apply, add_smul]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hψ_single : ∀ m : Fin (k - 1), ψ (Pi.single m (1 : ZMod 2)) = x ⟨m.1, by omega⟩ := by
    intro m
    change (∑ r : Fin (k - 1),
      (Pi.single m (1 : ZMod 2) : Hypercube (k - 1)) r • x ⟨r.1, by omega⟩) = x ⟨m.1, by omega⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro r _ hrm; rw [Pi.single_eq_of_ne hrm, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ m)).elim
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    have hex : ∃ m : Fin (k - 1), z m = 1 := by
      have hex0 : ∃ m : Fin (k - 1), z m ≠ 0 := by
        by_contra hall; push Not at hall; exact hz0 (funext hall)
      rcases hex0 with ⟨m, hm⟩
      exact ⟨m, (zmod2_eq_zero_or_one (z m)).resolve_left hm⟩
    let I : Finset (Fin (k - 1)) := Finset.univ.filter (fun m ↦ z m = 1)
    let emb : Fin (k - 1) ↪ Fin k := ⟨fun m ↦ ⟨m.1, by omega⟩, fun a b hab ↦
      Fin.ext (Fin.mk.inj hab)⟩
    let S : Finset (Fin k) := I.map emb
    have hS_pos : 1 ≤ S.card := by
      rcases hex with ⟨m, hm⟩
      exact Finset.card_pos.mpr
        ⟨emb m, Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩⟩
    have hlast_not : ⟨k - 1, by omega⟩ ∉ S := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨m, _, hm⟩
      have hval := congrArg Fin.val hm
      change m.1 = k - 1 at hval
      omega
    have hS_lt : S.card < k := by
      have hlt' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun hEq ↦ hlast_not (hEq ▸ Finset.mem_univ _)⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt'
      exact hlt'
    have hcompl_lt : Sᶜ.card < k := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hsumS : ∑ j ∈ S, x j = 0 := by
      calc
        (∑ j ∈ S, x j) = ∑ m ∈ I, x (emb m) := Finset.sum_map _ _ _
        _ = ∑ m : Fin (k - 1), z m • x ⟨m.1, by omega⟩ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rcases zmod2_eq_zero_or_one (z m) with h0 | h1
              · simp [h0]
              · simp [h1]; rfl
        _ = ψ z := rfl
        _ = 0 := hz
    have hsumC : ∑ j ∈ Sᶜ, x j = 0 := by
      have hadd := Finset.sum_add_sum_compl S x
      rwa [hsumS, zero_add, hsum] at hadd
    apply hne
    rw [← Finset.prod_mul_prod_compl S (fun j ↦ multisetFourier f (x j)),
      ← Finset.prod_mul_prod_compl S (fun j ↦ multisetFourier g (x j)),
      prod_multisetFourier_finset_eq_of_lt hlt S x hS_lt hsumS,
      prod_multisetFourier_finset_eq_of_lt hlt Sᶜ x hcompl_lt hsumC]
  let θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1) := dualMap ψ
  have hdual : dualMap θ = ψ := dualMap_dualMap ψ
  have hsurj : Function.Surjective θ := surjective_of_injective_dualMap θ (by rwa [hdual])
  let y : Fin k → Hypercube (k - 1) := fun j ↦
    if hj : j.1 < k - 1 then
      Pi.single ⟨j.1, hj⟩ (1 : ZMod 2)
    else
      ∑ m : Fin (k - 1), Pi.single m (1 : ZMod 2)
  have hdual_y : ∀ j : Fin k, dualMap θ (y j) = x j := by
    intro j
    rw [hdual]
    dsimp only [y]
    split_ifs with hj
    · exact hψ_single ⟨j.1, hj⟩
    · have hj_lt : j.1 < k := j.2
      have hj_last : j = ⟨k - 1, by omega⟩ := Fin.ext (show j.1 = k - 1 by omega)
      rw [map_sum]
      have hterm : (∑ m : Fin (k - 1), ψ (Pi.single m (1 : ZMod 2))) =
          ∑ m : Fin (k - 1), x ⟨m.1, by omega⟩ :=
        Finset.sum_congr rfl fun m _ ↦ hψ_single m
      rw [hterm]
      have hsucc : k = (k - 1) + 1 := by omega
      have hsplit : (∑ r : Fin k, x r) =
          (∑ m : Fin (k - 1), x ⟨m.1, by omega⟩) + x ⟨k - 1, by omega⟩ := by
        have heq : (∑ r : Fin k, x r) = ∑ r : Fin ((k - 1) + 1), x ⟨r.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hsucc) _ _ fun _ ↦ rfl
        rw [heq, Fin.sum_univ_castSucc]
        rfl
      rw [hsum] at hsplit
      have hxeq : (∑ m : Fin (k - 1), x ⟨m.1, by omega⟩) = x ⟨k - 1, by omega⟩ := by
        have h2 : (∑ m : Fin (k - 1), x ⟨m.1, by omega⟩) + x ⟨k - 1, by omega⟩ = 0 := hsplit.symm
        calc
          (∑ m : Fin (k - 1), x ⟨m.1, by omega⟩)
              = ((∑ m : Fin (k - 1), x ⟨m.1, by omega⟩) + x ⟨k - 1, by omega⟩) +
                  x ⟨k - 1, by omega⟩ := by
                rw [add_assoc, show x ⟨k - 1, by omega⟩ + x ⟨k - 1, by omega⟩ =
                  ((1 : ZMod 2) + 1) • x ⟨k - 1, by omega⟩ by rw [add_smul, one_smul],
                  show (1 : ZMod 2) + 1 = 0 by rfl, zero_smul, add_zero]
          _ = x ⟨k - 1, by omega⟩ := by rw [h2, zero_add]
      exact hxeq.trans (congrArg x hj_last.symm)
  have hysum : ∑ j : Fin k, y j = 0 := by
    have hsucc : k = (k - 1) + 1 := by omega
    have heq : (∑ j : Fin k, y j) = ∑ r : Fin ((k - 1) + 1), y ⟨r.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hsucc) _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_castSucc]
    have hfront : (∑ m : Fin (k - 1), y ⟨(m.castSucc : Fin ((k - 1) + 1)).1, by omega⟩) =
        ∑ m : Fin (k - 1), Pi.single m (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [y]
      rw [dite_eq_left (by simp)]
      rfl
    have hback : y ⟨(Fin.last (k - 1)).1, by omega⟩ =
        ∑ m : Fin (k - 1), Pi.single m (1 : ZMod 2) := by
      dsimp only [y]
      rw [dite_eq_right (by simp)]
    rw [hfront, hback]
    have h2 : ((1 : ZMod 2) + 1) • (∑ m : Fin (k - 1), Pi.single m (1 : ZMod 2)) = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 by rfl, zero_smul]
    simpa [add_smul] using h2
  have hdk : IsMultisetDistinguishable (Hypercube (k - 1)) k
      (pushforwardMultiset θ f) (pushforwardMultiset θ g) := by
    rw [isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne]
    refine ⟨k, le_rfl, y, hysum, ?_⟩
    simp_rw [multisetFourier_pushforwardMultiset, hdual_y]
    exact hne
  refine ⟨θ, hsurj, (multisetDistinguishingNumber_eq_coe_iff_of_pos hk1 _ _).mpr ⟨hdk, ?_⟩⟩
  exact isMultisetIndistinguishable_pushforwardMultiset_hypercube hind θ

/-! ### Upper bound (Corollary 15) -/

/-- If `1 ≤ k` and `k ≤ hypercubeReconNumber n`, then `k ≤ 2^(n + 1 - k)`. -/
theorem le_two_pow_of_le_hypercubeReconNumber {n k : ℕ} (hk : 1 ≤ k)
    (h : k ≤ hypercubeReconNumber n) :
    k ≤ 2 ^ (n + 1 - k) := by
  classical
  set t : ℕ := hypercubeReconNumber n
  have htk : k ≤ t := h
  have ht1 : 1 ≤ t := hk.trans htk
  have hpow_mono : 2 ^ (n + 1 - t) ≤ 2 ^ (n + 1 - k) :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
  suffices hmain : t ≤ 2 ^ (n + 1 - t) by exact htk.trans (hmain.trans hpow_mono)
  by_cases ht2 : t < 2
  · have ht_eq1 : t = 1 := by omega
    rw [ht_eq1, Nat.add_sub_cancel]
    exact Nat.one_le_two_pow
  have ht_ge2 : 2 ≤ t := by omega
  have hrecon_eq : reconNumber (Hypercube n) (Hypercube n) = t := by
    rw [← addGroupReconNumber_def (Hypercube n), ← hypercubeReconNumber_def n]
  obtain ⟨S₁, S₂, hdist_t, hind_pred⟩ :=
    exists_setDistinguishingNumber_eq_of_reconNumber_eq hrecon_eq ht1
  let f₁ : Hypercube n → ℕ := setIndicator S₁
  let f₂ : Hypercube n → ℕ := setIndicator S₂
  have hf_dist_num : multisetDistinguishingNumber (Hypercube n) f₁ f₂ = (t : ℕ∞) := by
    rw [multisetDistinguishingNumber_eq_coe_iff_of_pos ht1]
    exact ⟨(isSetDistinguishable_iff_isMultisetDistinguishable_setIndicator t S₁ S₂).mp hdist_t,
      (isSetIndistinguishable_iff_isMultisetIndistinguishable_setIndicator (t - 1) S₁ S₂).mp
        hind_pred⟩
  obtain ⟨θ, hsurj, hθ_dist⟩ :=
    exists_surjective_linearMap_multisetDistinguishingNumber_eq ht_ge2 hf_dist_num
  obtain ⟨y, hy⟩ := exists_ge_of_multisetDistinguishingNumber_eq ht_ge2 hθ_dist
  obtain ⟨hfiber, htn⟩ := card_fiber_of_surjective θ hsurj y
  have hbound : ∀ S : Set (Hypercube n),
      pushforwardMultiset θ (setIndicator S) y ≤ 2 ^ (n + 1 - t) := by
    intro S
    rw [pushforwardMultiset_apply]
    calc
      ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = y), setIndicator S z
          ≤ ∑ _z ∈ Finset.univ.filter (fun z ↦ θ z = y), 1 :=
            Finset.sum_le_sum fun z _ ↦ setIndicator_le_one S z
      _ = (Finset.univ.filter (fun z ↦ θ z = y)).card := by simp
      _ = Fintype.card {z : Hypercube n // θ z = y} := (Fintype.card_subtype _).symm
      _ = 2 ^ (n - (t - 1)) := hfiber
      _ = 2 ^ (n + 1 - t) := by rw [show n - (t - 1) = n + 1 - t by omega]
  rcases hy with h1 | h2
  · exact h1.trans (hbound S₁)
  · exact h2.trans (hbound S₂)

/-- Real integer-power form of `le_two_pow_of_le_hypercubeReconNumber`. -/
theorem le_two_zpow_of_le_hypercubeReconNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : k ≤ hypercubeReconNumber n) :
    (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) :=
  (le_two_zpow_iff_le_two_pow hn hk).mpr (le_two_pow_of_le_hypercubeReconNumber hk h)

/-! ### Exact formula for `hypercubeReconNumber` (Corollary 16) -/

/-- For every positive integer `n`, `hypercubeReconNumber n` is the greatest positive integer `k`
satisfying `k ≤ 2^(n + 1 - k)`. -/
theorem isGreatest_le_hypercubeReconNumber {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ (n + 1 - k)} (hypercubeReconNumber n) := by
  have h1 : 1 ≤ hypercubeReconNumber n := one_le_hypercubeReconNumber n
  refine ⟨⟨h1, le_two_pow_of_le_hypercubeReconNumber h1 le_rfl⟩, ?_⟩
  rintro k ⟨hk1, hkle⟩
  exact le_hypercubeReconNumber_of_le_two_pow hn hk1 hkle

/-- Main theorem: for every positive integer `n`, the reconstruction number of the binary hypercube
`ℤ₂ⁿ` equals `⌊n + 1 - log₂(n + 1 - log₂(n))⌋₊`. -/
theorem hypercubeReconNumber_eq_hypercubeReconNat {n : ℕ} (hn : 1 ≤ n) :
    hypercubeReconNumber n = hypercubeReconNat n := by
  apply le_antisymm
  · exact (le_hypercubeReconNat_iff_le_two_pow hn).mpr
      (le_two_pow_of_le_hypercubeReconNumber (one_le_hypercubeReconNumber n) le_rfl)
  · exact le_hypercubeReconNumber_of_le_two_pow hn (one_le_hypercubeReconNat hn)
      ((le_hypercubeReconNat_iff_le_two_pow hn).mp le_rfl)

/-- Integer-floor form of the main theorem: for every positive integer `n`,
`(hypercubeReconNumber n : ℤ) = ⌊n + 1 - log₂(n + 1 - log₂(n))⌋`. -/
theorem hypercubeReconNumber_eq_floor_sub_logb {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeReconNumber n : ℤ) =
      ⌊(n : ℝ) + 1 - Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ))⌋ := by
  rw [hypercubeReconNumber_eq_hypercubeReconNat hn,
    ← hypercubeReconFloor_eq_natCast_hypercubeReconNat hn, hypercubeReconFloor_def,
    hypercubeReconReal_def]

/-! ### Intended-domain concrete evaluations and non-vacuity checks -/

/-- Concrete evaluation at `n = 3`: `r(ℤ₂³) = 2`. -/
theorem hypercubeReconNumber_three : hypercubeReconNumber 3 = 2 := by
  rw [hypercubeReconNumber_eq_hypercubeReconNat (by omega),
    hypercubeReconNat_eq_of_two_pow_add_le_lt (t := 1) (by norm_num) (by norm_num)]

/-- Concrete evaluation at `n = 4`: `r(ℤ₂⁴) = 3`. -/
theorem hypercubeReconNumber_four : hypercubeReconNumber 4 = 3 := by
  rw [hypercubeReconNumber_eq_hypercubeReconNat (by omega),
    hypercubeReconNat_eq_of_two_pow_add_le_lt (t := 1) (by norm_num) (by norm_num)]

/-- Concrete evaluation at `n = 6`: `r(ℤ₂⁶) = 4`. -/
theorem hypercubeReconNumber_six : hypercubeReconNumber 6 = 4 := by
  rw [hypercubeReconNumber_eq_hypercubeReconNat (by omega),
    hypercubeReconNat_eq_of_two_pow_add_le_lt (t := 2) (by norm_num) (by norm_num)]

/-- Joint intended-domain witness in dimension `n = 4` (`k = 3`): the standard-form twin pair
`standardMultiset 0 1 (fun _ ↦ 1)` and `standardMultiset 1 0 (fun _ ↦ 1)` on `Hypercube 2`
simultaneously has distinguishing number `3`, satisfies `IsInStandardPosition`, attains
multiplicity `≥ 3` at `allOnes 2`, and `3 = hypercubeReconNumber 4` satisfies
`3 ≤ 2^(4 + 1 - 3)`. -/
theorem exists_nondegenerate_standardMultiset_in_standardPosition :
    ∃ (f₁ f₂ : Hypercube 2 → ℕ),
      multisetDistinguishingNumber (Hypercube 2) f₁ f₂ = (3 : ℕ∞) ∧
      IsInStandardPosition f₁ f₂ ∧
      (∃ x : Hypercube 2, 3 ≤ f₁ x ∨ 3 ≤ f₂ x) ∧
      hypercubeReconNumber 4 = 3 := by
  let w : Fin 2 → ℕ := fun _ ↦ 1
  let f₁ := standardMultiset 0 1 w
  let f₂ := standardMultiset 1 0 w
  have hdist : multisetDistinguishingNumber (Hypercube 2) f₁ f₂ = (3 : ℕ∞) :=
    multisetDistinguishingNumber_standardMultiset (k := 3) (by omega)
      (by decide : (0 : ℕ) ≠ 1) (fun _ ↦ by norm_num)
  have hstd : IsInStandardPosition f₁ f₂ := by
    rw [isInStandardPosition_def]
    have hs : ∀ a b : ℕ, ∀ i : Fin 2,
        multisetFourier (standardMultiset a b w) (Pi.single i (1 : ZMod 2)) = -2 := by
      intro a b i
      rw [multisetFourier_standardMultiset_single (by omega : 2 ≤ 2)]
      norm_num [w]
    have ha1 : multisetFourier f₁ (allOnes 2) = -2 := by
      rw [multisetFourier_standardMultiset_allOnes (by omega : 2 ≤ 2)]
      norm_num
    have ha2 : multisetFourier f₂ (allOnes 2) = 2 := by
      rw [multisetFourier_standardMultiset_allOnes (by omega : 2 ≤ 2)]
      norm_num
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hs 0 1 0, hs 0 1 1, hs 1 0 0, hs 1 0 1, ha1, ha2]
    decide
  refine ⟨f₁, f₂, hdist, hstd, ?_, hypercubeReconNumber_four⟩
  exact exists_ge_of_multisetDistinguishingNumber_eq (k := 3) (by omega) hdist

end Papers.arxiv_1607_05675

end
