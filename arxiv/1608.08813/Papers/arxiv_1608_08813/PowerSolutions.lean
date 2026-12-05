module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Andreev, "A translation of
   \"Verallgemeinerung des Sylow'schen Satzes\" by F. G. Frobenius", arXiv:1608.08813 (v1),
   https://arxiv.org/abs/1608.08813, DOI: https://doi.org/10.3931/e-rara-18880. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Coprime Order Decompositions and Frobenius's Power-Solution Divisibility Theorem

This module formalizes the Introduction and Section 2, Theorems I–II of F. G. Frobenius's 1895
paper *Verallgemeinerung des Sylow'schen Satzes* (in R. Andreev's English translation,
`arXiv:1608.08813v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 2, Theorem I (`\label{t:2-1}`)**:
  - `Papers.arxiv_1608_08813.existsUnique_mul_of_orderOf_eq_mul`
  - `Papers.arxiv_1608_08813.mem_zpowers_of_mul_of_orderOf_eq_mul`
  - `Papers.arxiv_1608_08813.mem_subgroup_of_mul_of_orderOf_eq_mul`
  - `Papers.arxiv_1608_08813.existsUnique_mul_of_orderOf_dvd_mul`
- **Introduction & Section 2, Theorem II (`\label{t:2-2}`)**:
  - `Papers.arxiv_1608_08813.pow_pred_dvd_natCard_diff_powSolSet`
  - `Papers.arxiv_1608_08813.coprime_part_dvd_natCard_diff_powSolSet`
  - `Papers.arxiv_1608_08813.dvd_natCard_powSolSet`
  - `Papers.arxiv_1608_08813.gcd_natCard_dvd_natCard_powSolSet`
  - `Papers.arxiv_1608_08813.exists_pos_mul_eq_natCard_powSolSet`

## Source correspondence

* Section 2, Theorem I (`\label{t:2-1}`, `main.tex:544-601`, `730-748`, `1123-1129`):
  `existsUnique_mul_of_orderOf_eq_mul`, `mem_zpowers_of_mul_of_orderOf_eq_mul`,
  `mem_subgroup_of_mul_of_orderOf_eq_mul`, `existsUnique_mul_of_orderOf_dvd_mul`.
* Section 2, Theorem II (`\label{t:2-2}`, `main.tex:604-956`):
  `pow_pred_dvd_natCard_diff_powSolSet`, `coprime_part_dvd_natCard_diff_powSolSet`,
  `dvd_natCard_powSolSet`, `exists_pos_mul_eq_natCard_powSolSet`.
* Introduction Theorem (`main.tex:183-190`): `gcd_natCard_dvd_natCard_powSolSet`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1608_08813

/-! ### 1. Section 2, Theorem I: Coprime Product Decomposition -/

private lemma coprime_natAbs_gcdB_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime a (Nat.gcdB a b).natAbs := by
  refine Nat.coprime_of_dvd fun p hp hpa hpy ↦ ?_
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := (Nat.gcd_eq_gcd_ab a b).symm
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hpa' : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd.mpr hpa
  have hpy' : (p : ℤ) ∣ Nat.gcdB a b := Int.natCast_dvd.mpr hpy
  have hp1 : (p : ℤ) ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_left hpa' _) (dvd_mul_of_dvd_right hpy' _)
  exact hp.not_dvd_one (Int.natCast_dvd.mp hp1)

private lemma coprime_natAbs_gcdA_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime b (Nat.gcdA a b).natAbs := by
  refine Nat.coprime_of_dvd fun p hp hpb hpx ↦ ?_
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := (Nat.gcd_eq_gcd_ab a b).symm
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hpb' : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd.mpr hpb
  have hpx' : (p : ℤ) ∣ Nat.gcdA a b := Int.natCast_dvd.mpr hpx
  have hp1 : (p : ℤ) ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hpx' _) (dvd_mul_of_dvd_left hpb' _)
  exact hp.not_dvd_one (Int.natCast_dvd.mp hp1)

/-- **Section 2, Theorem I** (`\label{t:2-1}`): If $a$ and $b$ are coprime, every element $c$ of
order $a b$ in a group $H$ can be written uniquely as $c = x y$ with $x, y$ commuting,
$\mathrm{ord}(x) = a$, and $\mathrm{ord}(y) = b$. -/
theorem existsUnique_mul_of_orderOf_eq_mul {H : Type*} [Group H] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c : H} (hc : orderOf c = a * b) :
    ∃! p : H × H, c = p.1 * p.2 ∧ Commute p.1 p.2 ∧ orderOf p.1 = a ∧ orderOf p.2 = b := by
  let x : ℤ := Nat.gcdA a b
  let y : ℤ := Nat.gcdB a b
  let α : ℤ := (b : ℤ) * y
  let β : ℤ := (a : ℤ) * x
  have hbez : β + α = 1 := by
    dsimp [α, β, x, y]
    have h := (Nat.gcd_eq_gcd_ab a b).symm
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hmul : c = c ^ α * c ^ β := by
    rw [← zpow_add, add_comm, hbez, zpow_one]
  have hcomm : Commute (c ^ α) (c ^ β) := Commute.zpow_zpow rfl α β
  have hord_a : orderOf (c ^ α) = a := by
    apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one ?_
      rw [← zpow_natCast, ← zpow_mul, show α * (a : ℤ) = ((a * b : ℕ) : ℤ) * y by
        dsimp [α]; ring, zpow_mul, zpow_natCast, ← hc, pow_orderOf_eq_one, one_zpow]
    · rcases eq_or_ne b 0 with rfl | hb0
      · have ha1 : a = 1 := by simpa using hcop
        rw [ha1]; exact one_dvd _
      · have hpow1 : c ^ (α * (orderOf (c ^ α) : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one]
        have hpow2 : a * b ∣ (α * (orderOf (c ^ α) : ℤ)).natAbs := by
          have hd := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
          rw [hc] at hd
          exact Int.ofNat_dvd_left.mp hd
        have habs : (α * (orderOf (c ^ α) : ℤ)).natAbs = b * (y.natAbs * orderOf (c ^ α)) := by
          dsimp [α]
          rw [mul_assoc, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.mul_comm a b, habs] at hpow2
        have hdvd1 : a ∣ y.natAbs * orderOf (c ^ α) :=
          (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hb0)).mp hpow2
        exact (coprime_natAbs_gcdB_of_coprime hcop).dvd_of_dvd_mul_left hdvd1
  have hord_b : orderOf (c ^ β) = b := by
    apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one ?_
      rw [← zpow_natCast, ← zpow_mul, show β * (b : ℤ) = ((a * b : ℕ) : ℤ) * x by
        dsimp [β]; ring, zpow_mul, zpow_natCast, ← hc, pow_orderOf_eq_one, one_zpow]
    · rcases eq_or_ne a 0 with rfl | ha0
      · have hb1 : b = 1 := by simpa using hcop
        rw [hb1]; exact one_dvd _
      · have hpow1 : c ^ (β * (orderOf (c ^ β) : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one]
        have hpow2 : a * b ∣ (β * (orderOf (c ^ β) : ℤ)).natAbs := by
          have hd := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
          rw [hc] at hd
          exact Int.ofNat_dvd_left.mp hd
        have habs : (β * (orderOf (c ^ β) : ℤ)).natAbs = a * (x.natAbs * orderOf (c ^ β)) := by
          dsimp [β]
          rw [mul_assoc, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
        rw [habs] at hpow2
        have hdvd1 : b ∣ x.natAbs * orderOf (c ^ β) :=
          (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero ha0)).mp hpow2
        exact (coprime_natAbs_gcdA_of_coprime hcop).dvd_of_dvd_mul_left hdvd1
  refine ⟨(c ^ α, c ^ β), ⟨hmul, hcomm, hord_a, hord_b⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨hcAB, hAB, hordA, hordB⟩
  have hBα : B ^ α = 1 := by
    dsimp [α]
    rw [zpow_mul, zpow_natCast, ← hordB, pow_orderOf_eq_one, one_zpow]
  have hAβ : A ^ β = 1 := by
    dsimp [β]
    rw [zpow_mul, zpow_natCast, ← hordA, pow_orderOf_eq_one, one_zpow]
  have hA : c ^ α = A := by
    rw [hcAB, hAB.mul_zpow, hBα, mul_one, show α = 1 - β by omega, zpow_sub, zpow_one, hAβ,
      inv_one, mul_one]
  have hB : c ^ β = B := by
    rw [hcAB, hAB.mul_zpow, hAβ, one_mul, show β = 1 - α by omega, zpow_sub, zpow_one, hBα,
      inv_one, mul_one]
  exact Prod.ext hA.symm hB.symm

/-- In the coprime product decomposition $c = x y$ of **Section 2, Theorem I**, both factors $x$
and $y$ are powers of $c$ and therefore lie in `Subgroup.zpowers c`. -/
theorem mem_zpowers_of_mul_of_orderOf_eq_mul {H : Type*} [Group H] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c x y : H} (hc : c = x * y) (hcomm : Commute x y)
    (hx : orderOf x = a) (hy : orderOf y = b) :
    x ∈ Subgroup.zpowers c ∧ y ∈ Subgroup.zpowers c := by
  have hordc : orderOf c = a * b := by
    rw [hc, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (hx ▸ hy ▸ hcop), hx, hy]
  obtain ⟨p, ⟨hp_eq, hp_comm, hp_a, hp_b⟩, huniq⟩ := existsUnique_mul_of_orderOf_eq_mul hcop hordc
  have hxy_p : (x, y) = p := huniq (x, y) ⟨hc, hcomm, hx, hy⟩
  let α : ℤ := (b : ℤ) * Nat.gcdB a b
  let β : ℤ := (a : ℤ) * Nat.gcdA a b
  have hbez : β + α = 1 := by
    dsimp [α, β]
    have h := (Nat.gcd_eq_gcd_ab a b).symm
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hBα : p.2 ^ α = 1 := by
    dsimp [α]; rw [zpow_mul, zpow_natCast, ← hp_b, pow_orderOf_eq_one, one_zpow]
  have hAβ : p.1 ^ β = 1 := by
    dsimp [β]; rw [zpow_mul, zpow_natCast, ← hp_a, pow_orderOf_eq_one, one_zpow]
  have hp1 : c ^ α = p.1 := by
    rw [hp_eq, hp_comm.mul_zpow, hBα, mul_one, show α = 1 - β by omega, zpow_sub, zpow_one, hAβ,
      inv_one, mul_one]
  have hp2 : c ^ β = p.2 := by
    rw [hp_eq, hp_comm.mul_zpow, hAβ, one_mul, show β = 1 - α by omega, zpow_sub, zpow_one, hBα,
      inv_one, mul_one]
  rw [Prod.mk.injEq] at hxy_p
  exact ⟨hxy_p.1 ▸ hp1 ▸ Subgroup.mem_zpowers_iff.mpr ⟨α, rfl⟩,
    hxy_p.2 ▸ hp2 ▸ Subgroup.mem_zpowers_iff.mpr ⟨β, rfl⟩⟩

/-- Being powers of $c$, the coprime commuting factors $x$ and $y$ of $c = x y$ belong to every
subgroup $K \le H$ containing $c$. -/
theorem mem_subgroup_of_mul_of_orderOf_eq_mul {H : Type*} [Group H] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c x y : H} (hc : c = x * y) (hcomm : Commute x y)
    (hx : orderOf x = a) (hy : orderOf y = b) {K : Subgroup H} (hcK : c ∈ K) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨hx_c, hy_c⟩ := mem_zpowers_of_mul_of_orderOf_eq_mul hcop hc hcomm hx hy
  exact ⟨Subgroup.zpowers_le.mpr hcK hx_c, Subgroup.zpowers_le.mpr hcK hy_c⟩

/-- Divisibility form of **Section 2, Theorem I** (`main.tex:730-748`, `1123-1129`): if
$\gcd(a, b) = 1$, every element $c \in \{x \in H : x^{a b} = 1\}$ decomposes uniquely as
$c = x y$ with $x, y$ commuting, $x^a = 1$, and $y^b = 1$. -/
theorem existsUnique_mul_of_orderOf_dvd_mul {H : Type*} [Group H] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c : H} (hc : c ∈ ({x : H | x ^ (a * b) = 1} : Set H)) :
    ∃! p : H × H, c = p.1 * p.2 ∧ Commute p.1 p.2 ∧
      p.1 ∈ ({x : H | x ^ a = 1} : Set H) ∧ p.2 ∈ ({x : H | x ^ b = 1} : Set H) := by
  change c ^ (a * b) = 1 at hc
  let x : ℤ := Nat.gcdA a b
  let y : ℤ := Nat.gcdB a b
  let α : ℤ := (b : ℤ) * y
  let β : ℤ := (a : ℤ) * x
  have hbez : β + α = 1 := by
    dsimp [α, β, x, y]
    have h := (Nat.gcd_eq_gcd_ab a b).symm
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hxa : c ^ α ∈ ({z : H | z ^ a = 1} : Set H) := by
    change (c ^ α) ^ a = 1
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : α * (a : ℤ) = ((a * b : ℕ) : ℤ) * y := by dsimp [α]; ring
    rw [h1, zpow_mul, zpow_natCast, hc, one_zpow]
  have hyb : c ^ β ∈ ({z : H | z ^ b = 1} : Set H) := by
    change (c ^ β) ^ b = 1
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : β * (b : ℤ) = ((a * b : ℕ) : ℤ) * x := by dsimp [β]; ring
    rw [h1, zpow_mul, zpow_natCast, hc, one_zpow]
  refine ⟨(c ^ α, c ^ β),
    ⟨by rw [← zpow_add, add_comm, hbez, zpow_one], Commute.zpow_zpow rfl α β, hxa, hyb⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨hcAB, hAB, hAa, hBb⟩
  change A ^ a = 1 at hAa
  change B ^ b = 1 at hBb
  have hBα : B ^ α = 1 := by
    dsimp [α]; rw [zpow_mul, zpow_natCast, hBb, one_zpow]
  have hAβ : A ^ β = 1 := by
    dsimp [β]; rw [zpow_mul, zpow_natCast, hAa, one_zpow]
  have hA : c ^ α = A := by
    rw [hcAB, hAB.mul_zpow, hBα, mul_one, show α = 1 - β by omega, zpow_sub, zpow_one, hAβ,
      inv_one, mul_one]
  have hB : c ^ β = B := by
    rw [hcAB, hAB.mul_zpow, hAβ, one_mul, show β = 1 - α by omega, zpow_sub, zpow_one, hBα,
      inv_one, mul_one]
  exact Prod.ext hA.symm hB.symm

/-! ### 2. Introduction & Section 2, Theorem II: Frobenius's Divisibility Theorem -/

private lemma natCard_powSolSet_mulEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) :
    Nat.card {x : M₁ | x ^ n = 1} = Nat.card {y : M₂ | y ^ n = 1} := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by change e x.1 ^ n = 1; rw [← map_pow, x.2, map_one]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by change e.symm y.1 ^ n = 1; rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

private lemma card_orderSlice_cyclic (H : Type*) [Group H] [IsCyclic H] [Finite H]
    {d : ℕ} (hd : d ∣ Nat.card H) :
    Nat.card {x : H | orderOf x = d} = d.totient := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hd ⊢
  rw [← Set.toFinset_card {x : H | orderOf x = d}]
  have heq : ({x : H | orderOf x = d} : Set H).toFinset =
      Finset.univ.filter fun x : H ↦ orderOf x = d := by
    ext; simp
  rw [heq]
  exact IsCyclic.card_orderOf_eq_totient hd

private lemma eq_zpowers_iff_of_orderOf_eq {G : Type*} [Group G] {H : Subgroup G} [Finite H]
    {d : ℕ} (hd : Nat.card H = d) {x : G} :
    (Subgroup.zpowers x = H ∧ orderOf x = d) ↔ x ∈ H ∧ orderOf x = d := by
  refine ⟨fun ⟨hH, hx⟩ ↦ ⟨hH ▸ Subgroup.mem_zpowers x, hx⟩, fun ⟨hxH, hx⟩ ↦ ⟨?_, hx⟩⟩
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_
  rw [Nat.card_zpowers, hx, hd]

private lemma totient_dvd_natCard_orderSlice_of_finite {G : Type*} [Group G] [Finite G] (d : ℕ) :
    d.totient ∣ Nat.card {x : G | orderOf x = d} := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : ({x : G | orderOf x = 0} : Set G) = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (orderOf_pos x).ne'
    rw [Nat.totient_zero, hemp, Nat.card_coe_set_eq, Set.ncard_empty]
  · have hfin : ({x : G | orderOf x = d} : Set G).Finite := Set.toFinite _
    let s : Finset G := hfin.toFinset
    have hcard : Nat.card {x : G | orderOf x = d} = s.card := by
      let _ : Fintype {x : G | orderOf x = d} := hfin.fintype
      rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
    have hpart : s = (s.image fun x ↦ Subgroup.zpowers x).biUnion
        (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Subgroup.zpowers x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hdisj : (s.image fun x ↦ Subgroup.zpowers x : Set (Subgroup G)).PairwiseDisjoint
        (fun H ↦ s.filter fun x ↦ Subgroup.zpowers x = H) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hcard, hpart, Finset.card_biUnion hdisj]
    refine Finset.dvd_sum fun H hH ↦ ?_
    obtain ⟨x₀, hx₀s, rfl⟩ := Finset.mem_image.mp hH
    have hx₀ : orderOf x₀ = d := hfin.mem_toFinset.mp hx₀s
    have hfinH : Finite (Subgroup.zpowers x₀) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hx₀]; exact hd.ne')
    have hcardH : Nat.card (Subgroup.zpowers x₀) = d := by rw [Nat.card_zpowers, hx₀]
    have hfib : (s.filter fun x ↦ Subgroup.zpowers x = Subgroup.zpowers x₀).card =
        Nat.card {y : Subgroup.zpowers x₀ | orderOf y = d} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun y ↦
            have hy_ord : orderOf y.1 = d := hfin.mem_toFinset.mp (Finset.mem_filter.mp y.2).1
            ⟨⟨y.1, ((eq_zpowers_iff_of_orderOf_eq hcardH).mp
              ⟨(Finset.mem_filter.mp y.2).2, hy_ord⟩).1⟩,
              by change orderOf _ = d; rw [← Subgroup.orderOf_coe]; exact hy_ord⟩
          invFun := fun z ↦
            have hz_ord : orderOf z.1.1 = d := by rw [Subgroup.orderOf_coe]; exact z.2
            ⟨z.1.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hz_ord,
              ((eq_zpowers_iff_of_orderOf_eq hcardH).mpr ⟨z.1.2, hz_ord⟩).1⟩⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
    rw [hfib, card_orderSlice_cyclic (Subgroup.zpowers x₀) hcardH.symm.dvd]

private lemma natCard_powSolSet_quotient_of_le_center_of_coprime {G : Type*} [Group G]
    (P : Subgroup G) [P.Normal] (hP : P ≤ Subgroup.center G)
    {m : ℕ} (hcop : Nat.Coprime (Nat.card P) m) :
    Nat.card {x : G | x ^ m = 1} = Nat.card {q : G ⧸ P | q ^ m = 1} := by
  have hbij : Set.BijOn (QuotientGroup.mk' P) {x : G | x ^ m = 1} {q : G ⧸ P | q ^ m = 1} := by
    refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hq ↦ ?_, fun q hq ↦ ?_⟩
    · change (QuotientGroup.mk' P s) ^ m = 1
      rw [← map_pow, hs, map_one]
    · have hz : s₁⁻¹ * s₂ ∈ P := by
        rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hq
      have hz_card : (s₁⁻¹ * s₂) ^ Nat.card P = 1 := by
        have hzP : (⟨s₁⁻¹ * s₂, hz⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hzP
      have hcomm : Commute s₁ (s₁⁻¹ * s₂) := Subgroup.mem_center_iff.mp (hP hz) s₁
      have hz_m : (s₁⁻¹ * s₂) ^ m = 1 := by
        have hmul : (s₁ * (s₁⁻¹ * s₂)) ^ m = 1 := by
          rw [mul_inv_cancel_left]; exact hs₂
        rwa [hcomm.mul_pow, show s₁ ^ m = 1 from hs₁, one_mul] at hmul
      have hdvd : orderOf (s₁⁻¹ * s₂) ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_card) (orderOf_dvd_of_pow_eq_one hz_m)
      exact inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P q
      have hxm : x ^ m ∈ P := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
        exact hq
      have hx_card : x ^ (m * Nat.card P) = 1 := by
        rw [pow_mul]
        have hP_pow : (⟨x ^ m, hxm⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hP_pow
      let k : ℕ := Nat.card P
      let s : G := x ^ ((k : ℤ) * Nat.gcdA k m)
      have hbez : (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m = 1 := by
        have h := (Nat.gcd_eq_gcd_ab k m).symm
        rwa [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at h
      refine ⟨s, ?_, ?_⟩
      · change s ^ m = 1
        rw [← zpow_natCast]
        dsimp only [s]
        rw [← zpow_mul, show (k : ℤ) * Nat.gcdA k m * m = ((m * k : ℕ) : ℤ) * Nat.gcdA k m by
          push_cast; ring, zpow_mul, zpow_natCast, hx_card, one_zpow]
      · have hxs : x = s * (x ^ m) ^ Nat.gcdB k m := by
          dsimp only [s]; rw [← zpow_natCast x m, ← zpow_mul, ← zpow_add, hbez, zpow_one]
        conv_rhs => rw [hxs]
        rw [map_mul, QuotientGroup.mk'_apply P ((x ^ m) ^ _),
          (QuotientGroup.eq_one_iff _).mpr (zpow_mem hxm _), mul_one]
  exact Nat.card_congr hbij.equiv

private lemma natCard_diff_powSolSet_eq_sum_divisors {H : Type*} [Group H] [Finite H]
    {p n : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) =
      ∑ d ∈ (p * n).divisors.filter (fun d ↦ ¬ d ∣ n), Nat.card {x : H | orderOf x = d} := by
  classical
  let _ := Fintype.ofFinite H
  have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  have hcard : Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) =
      Finset.card (((p * n).divisors.filter (fun d ↦ ¬ d ∣ n)).biUnion
        (fun d ↦ Finset.univ.filter fun x : H ↦ orderOf x = d)) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1
    ext x
    simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_ofPred_eq,
      ← orderOf_dvd_iff_pow_eq_one, Finset.mem_biUnion, Finset.mem_filter,
      Nat.mem_divisors, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨orderOf x, ⟨⟨hx1, hpn0⟩, hx2⟩, rfl⟩,
      fun ⟨d, ⟨⟨hd1, _⟩, hd2⟩, hxd⟩ ↦ ⟨hxd ▸ hd1, hxd ▸ hd2⟩⟩
  rw [hcard, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext; simp
  · intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- **Section 2, Theorem II (first partition divisibility)** (`main.tex:652-716`): Let $p$ be
prime and write $p n = p^\lambda r$ with $p \nmid r$ and $\lambda \ge 1$. Partitioning
$K = \{x \in H : x^{p n} = 1\} \setminus \{x \in H : x^n = 1\}$ into cyclic generator classes of
size $\varphi(m)$ with $p^\lambda \mid m$ shows that $p^{\lambda - 1}$ divides $|K|$. -/
theorem pow_pred_dvd_natCard_diff_powSolSet {H : Type*} [Group H] [Finite H]
    {p n lam r : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam) (hnp : p * n = p ^ lam * r) (hpr : ¬ p ∣ r) :
    p ^ (lam - 1) ∣
      Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [natCard_diff_powSolSet_eq_sum_divisors hn hp]
  refine Finset.dvd_sum fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd_pn, hpn0⟩, hd_n⟩ := hd
  have hr0 : r ≠ 0 := fun h ↦ hpr ⟨0, h⟩
  have hn_eq : n = p ^ (lam - 1) * r := by
    have h1 : p * n = p * (p ^ (lam - 1) * r) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hlam, hnp]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hfac_pn : (p * n).factorization p = lam := by
    rw [hnp, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr0,
      Finsupp.add_apply, hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
    simp
  have hfac_n : n.factorization p = lam - 1 := by
    rw [hn_eq, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr0,
      Finsupp.add_apply, hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
    simp
  have hfac_d : d.factorization p = lam := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_pn (Nat.pos_of_ne_zero hpn0)
    have hle : d.factorization p ≤ lam := by
      rw [← hfac_pn]
      exact (Nat.factorization_le_iff_dvd hd_pos.ne' hpn0).mpr hd_pn p
    by_contra hne
    have hlt : d.factorization p ≤ lam - 1 := by omega
    have hdvd : d ∣ n := by
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hn]
      intro q
      rcases eq_or_ne q p with rfl | hqp
      · rw [hfac_n]; exact hlt
      · have hq1 := (Nat.factorization_le_iff_dvd hd_pos.ne' hpn0).mpr hd_pn q
        rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply,
          hp.factorization, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hqp h.symm)), zero_add] at hq1
        exact hq1
    exact hd_n hdvd
  have hplam_dvd : p ^ lam ∣ d := by
    rw [← hfac_d]
    exact Nat.ordProj_dvd d p
  have htot1 : p ^ (lam - 1) ∣ (p ^ lam).totient := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < lam)]
    exact dvd_mul_right _ _
  exact (htot1.trans (Nat.totient_dvd_of_dvd hplam_dvd)).trans
    (totient_dvd_natCard_orderSlice_of_finite d)

section FrobeniusDoubleInduction

universe u

private lemma natCard_powSolSet_centralizer_eq_mul_gcd_of_ih {H : Type u} [Group H] [Finite H]
    (ih : ∀ {K : Type u} [Group K] [Finite K], Nat.card K < Nat.card H →
      ∀ d : ℕ, d ∣ Nat.card K → d ∣ Nat.card {x : K | x ^ d = 1})
    {p lam r : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam) (hpr : ¬ p ∣ r)
    (P : H) (hP : orderOf P = p ^ lam) :
    ∃ u : ℕ,
      Nat.card {x : Subgroup.centralizer ({P} : Set H) | x ^ r = 1} =
        Nat.gcd (Nat.card (Subgroup.centralizer ({P} : Set H))) r * u := by
  let C := Subgroup.centralizer ({P} : Set H)
  let q := Nat.card C
  let t := Nat.gcd q r
  have hpow_eq : ({x : C | x ^ r = 1} : Set C) = {x : C | x ^ t = 1} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun hy ↦ Nat.dvd_gcd (orderOf_dvd_natCard y) hy,
      fun hy ↦ hy.trans (Nat.gcd_dvd_right q r)⟩
  have hP_mem : P ∈ C := Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
  let P₀ : C := ⟨P, hP_mem⟩
  let P_grp : Subgroup C := Subgroup.zpowers P₀
  have hP_cent : P_grp ≤ Subgroup.center C := by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    intro y
    ext
    exact (Subgroup.mem_centralizer_iff.mp y.2 P rfl).symm
  let _ : P_grp.Normal := Subgroup.normal_of_le_center hP_cent
  have hP_card : Nat.card P_grp = p ^ lam := by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hP]
  have hnot_pt : ¬ p ∣ t := fun hpt ↦ hpr (hpt.trans (Nat.gcd_dvd_right q r))
  have hcop_Pt : Nat.Coprime (Nat.card P_grp) t := by
    rw [hP_card]
    exact ((hp.coprime_iff_not_dvd).mpr hnot_pt).pow_left lam
  have ht_dvd_quot : t ∣ Nat.card (C ⧸ P_grp) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup P_grp
    have htq : t ∣ Nat.card (C ⧸ P_grp) * Nat.card P_grp := by
      rw [← hmul]; exact Nat.gcd_dvd_left q r
    exact hcop_Pt.symm.dvd_of_dvd_mul_right htq
  have hquot_lt : Nat.card (C ⧸ P_grp) < Nat.card H := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup P_grp
    have hC_le_H : Nat.card C ≤ Nat.card H :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card C)
    have hP_gt : 1 < Nat.card P_grp := by
      rw [hP_card]
      exact one_lt_pow₀ hp.one_lt (by omega)
    have hq_pos : 0 < Nat.card (C ⧸ P_grp) := Nat.card_pos
    nlinarith
  obtain ⟨u, hu⟩ := ih hquot_lt t ht_dvd_quot
  refine ⟨u, ?_⟩
  rw [hpow_eq, natCard_powSolSet_quotient_of_le_center_of_coprime P_grp hP_cent hcop_Pt, hu]

private lemma sigma_heq_mk {H : Type*} [Group H] {d r : ℕ}
    {P₁ P₂ : ({x : H | orderOf x = d} : Set H)}
    {Q₁ : ({x : Subgroup.centralizer ({(P₁ : H)} : Set H) | x ^ r = 1} : Set _)}
    {Q₂ : ({x : Subgroup.centralizer ({(P₂ : H)} : Set H) | x ^ r = 1} : Set _)}
    (hP : (P₁ : H) = (P₂ : H)) (hQ : (Q₁.1 : H) = (Q₂.1 : H)) :
    (⟨P₁, Q₁⟩ : Σ P : ({x : H | orderOf x = d} : Set H),
      ({x : Subgroup.centralizer ({(P : H)} : Set H) | x ^ r = 1} : Set _)) = ⟨P₂, Q₂⟩ := by
  have hP' : P₁ = P₂ := Subtype.ext hP
  subst hP'
  exact congrArg (Sigma.mk P₁) (Subtype.ext (Subtype.ext hQ))

private noncomputable def diffPowSolSetSigmaEquiv {H : Type*} [Group H] {p n lam r : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hlam : 1 ≤ lam) (hnp : p * n = p ^ lam * r) (hpr : ¬ p ∣ r) :
    ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) ≃
      Σ P : ({x : H | orderOf x = p ^ lam} : Set H),
        ({x : Subgroup.centralizer ({(P : H)} : Set H) | x ^ r = 1} : Set _) := by
  have hr0 : r ≠ 0 := fun h ↦ hpr ⟨0, h⟩
  have hn_eq : n = p ^ (lam - 1) * r := by
    have h1 : p * n = p * (p ^ (lam - 1) * r) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hlam, hnp]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hfac_pn : (p * n).factorization p = lam := by
    rw [hnp, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr0,
      Finsupp.add_apply, hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
    simp
  have hcompl_pn : ordCompl[p] (p * n) = r := by
    rw [hnp, Nat.ordCompl_mul, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.div_self (pow_pos hp.pos lam), one_mul,
      Nat.factorization_eq_zero_of_not_dvd hpr, pow_zero, Nat.div_one]
  have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  refine
    { toFun := fun x ↦
        have hdvd_pn : orderOf x.1 ∣ p * n := orderOf_dvd_of_pow_eq_one x.2.1
        have hndvd_n : ¬ orderOf x.1 ∣ n := by
          rw [orderOf_dvd_iff_pow_eq_one]; exact x.2.2
        have hcompl_x : ordCompl[p] (orderOf x.1) ∣ r := by
          rw [← hcompl_pn]
          exact Nat.ordCompl_dvd_ordCompl_of_dvd hdvd_pn p
        have hP_ord : orderOf (TauCeti.pPart p x.1) = p ^ lam := by
          rw [TauCeti.orderOf_pPart]
          have hle : (orderOf x.1).factorization p ≤ lam := by
            have h1 := Nat.ordProj_dvd_ordProj_of_dvd hpn0 hdvd_pn p
            rw [hfac_pn] at h1
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
          have hnot_le : ¬ (orderOf x.1).factorization p ≤ lam - 1 := by
            intro hle'
            apply hndvd_n
            have hn_dvd : p ^ (orderOf x.1).factorization p * ordCompl[p] (orderOf x.1) ∣
                p ^ (lam - 1) * r := mul_dvd_mul (Nat.pow_dvd_pow p hle') hcompl_x
            have hord_x := Nat.ordProj_mul_ordCompl_eq_self (orderOf x.1) p
            rw [hord_x] at hn_dvd
            exact hn_dvd.trans (dvd_of_eq hn_eq.symm)
          have heq : (orderOf x.1).factorization p = lam := by omega
          rw [heq]
        have hQ_mem : TauCeti.pFreePart p x.1 ∈ Subgroup.centralizer {TauCeti.pPart p x.1} := by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact (TauCeti.commute_pFreePart_pPart p x.1).symm.eq
        have hQ_pow : (⟨TauCeti.pFreePart p x.1, hQ_mem⟩ :
            Subgroup.centralizer {TauCeti.pPart p x.1}) ^ r = 1 := by
          ext
          simp only [Subgroup.coe_pow, OneMemClass.coe_one, ← orderOf_dvd_iff_pow_eq_one,
            TauCeti.orderOf_pFreePart]
          exact hcompl_x
        ⟨⟨TauCeti.pPart p x.1, hP_ord⟩, ⟨⟨TauCeti.pFreePart p x.1, hQ_mem⟩, hQ_pow⟩⟩
      invFun := fun PQ ↦
        have hcomm : Commute (PQ.2.1 : H) (PQ.1 : H) :=
          (Subgroup.mem_centralizer_iff.mp PQ.2.1.2 PQ.1 rfl).symm
        have hQ_pow : (PQ.2.1 : H) ^ r = 1 := by
          simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val PQ.2.2
        have hQ_dvd : orderOf (PQ.2.1 : H) ∣ r := orderOf_dvd_of_pow_eq_one hQ_pow
        have hQ_not_p : ¬ p ∣ orderOf (PQ.2.1 : H) := fun h ↦ hpr (h.trans hQ_dvd)
        have hcop_QP : Nat.Coprime (orderOf (PQ.2.1 : H)) (orderOf (PQ.1 : H)) := by
          rw [PQ.1.2]
          exact (hp.coprime_iff_not_dvd.mpr hQ_not_p).symm.pow_right lam
        have hord_mul : orderOf ((PQ.2.1 : H) * (PQ.1 : H)) = orderOf (PQ.2.1 : H) * p ^ lam := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_QP, PQ.1.2]
        have hmem_pn : ((PQ.2.1 : H) * (PQ.1 : H)) ^ (p * n) = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, hord_mul, hnp, mul_comm (p ^ lam) r]
          exact mul_dvd_mul_right hQ_dvd _
        have hnot_n : ¬ ((PQ.2.1 : H) * (PQ.1 : H)) ^ n = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, hord_mul, hn_eq]
          intro hdvd
          have hp_dvd : p ^ lam ∣ p ^ (lam - 1) * r := (dvd_mul_left _ _).trans hdvd
          have hcop_pr : Nat.Coprime (p ^ lam) r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left lam
          have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hcop_pr.dvd_of_dvd_mul_right hp_dvd)
          have hle' := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
          omega
        ⟨(PQ.2.1 : H) * (PQ.1 : H), ⟨hmem_pn, hnot_n⟩⟩
      left_inv := fun x ↦ Subtype.ext (TauCeti.pFreePart_mul_pPart p x.1)
      right_inv := fun PQ ↦ by
        have hcomm : Commute (PQ.2.1 : H) (PQ.1 : H) :=
          (Subgroup.mem_centralizer_iff.mp PQ.2.1.2 PQ.1 rfl).symm
        have hQ_pow : (PQ.2.1 : H) ^ r = 1 := by
          simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val PQ.2.2
        have hQ_not_p : ¬ p ∣ orderOf (PQ.2.1 : H) :=
          fun h ↦ hpr (h.trans (orderOf_dvd_of_pow_eq_one hQ_pow))
        have hP_eq : (PQ.1 : H) = TauCeti.pPart p ((PQ.2.1 : H) * (PQ.1 : H)) :=
          TauCeti.eq_pPart hp hcomm rfl hQ_not_p PQ.1.2
        have hQ_eq : (PQ.2.1 : H) = TauCeti.pFreePart p ((PQ.2.1 : H) * (PQ.1 : H)) :=
          TauCeti.eq_pFreePart hp hcomm rfl hQ_not_p PQ.1.2
        exact sigma_heq_mk hP_eq.symm hQ_eq.symm }

private lemma natCard_orbit_conjAct_elem {H : Type*} [Group H] (P : H) :
    Nat.card (MulAction.orbit (ConjAct H) P) = (Subgroup.centralizer ({P} : Set H)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) P) = Subgroup.centralizer ({P} : Set H) := by
    ext g
    change ConjAct.toConjAct g • P = P ↔ ∀ y ∈ ({P} : Set H), y * g = g * y
    rw [ConjAct.toConjAct_smul]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ (mul_inv_eq_iff_eq_mul.mp h).symm, fun h ↦ mul_inv_eq_iff_eq_mul.mpr h.symm⟩
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) P)).index =
      (MulAction.stabilizer (ConjAct H) P).index :=
    Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) P)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct H) P)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

private lemma coprime_part_dvd_natCard_diff_powSolSet_of_ih {H : Type u} [Group H] [Finite H]
    (ih : ∀ {K : Type u} [Group K] [Finite K], Nat.card K < Nat.card H →
      ∀ d : ℕ, d ∣ Nat.card K → d ∣ Nat.card {x : K | x ^ d = 1})
    {p n lam r : ℕ} (hp : p.Prime) (hpn_dvd : p * n ∣ Nat.card H)
    (hlam : 1 ≤ lam) (hnp : p * n = p ^ lam * r) (hpr : ¬ p ∣ r) :
    r ∣ Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) := by
  classical
  let _ := Fintype.ofFinite H
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let Ω : Finset H := Finset.univ.filter fun P : H ↦ orderOf P = p ^ lam
  have hsum : Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) =
      ∑ P ∈ Ω, Nat.card {x : Subgroup.centralizer ({P} : Set H) | x ^ r = 1} := by
    rw [Nat.card_congr (diffPowSolSetSigmaEquiv hp hn hlam hnp hpr),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    refine Finset.sum_bij (fun (P : ({x : H | orderOf x = p ^ lam} : Set H)) _ ↦ (P : H))
      (fun P _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun P hP ↦ ⟨⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  let Q_orb := MulAction.orbitRel.Quotient (ConjAct H) H
  let orbSet : Finset Q_orb := Ω.image (Quotient.mk (MulAction.orbitRel (ConjAct H) H))
  have hmaps : ∀ P ∈ Ω, Quotient.mk (MulAction.orbitRel (ConjAct H) H) P ∈ orbSet :=
    fun P hP ↦ Finset.mem_image_of_mem _ hP
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨P, hPΩ, rfl⟩ := Finset.mem_image.mp hω
  have hP_ord : orderOf P = p ^ lam := (Finset.mem_filter.mp hPΩ).2
  let fib := Ω.filter fun P₁ ↦
    Quotient.mk (MulAction.orbitRel (ConjAct H) H) P₁ =
      Quotient.mk (MulAction.orbitRel (ConjAct H) H) P
  have hmem_fib : ∀ P₁, P₁ ∈ fib ↔ P₁ ∈ MulAction.orbit (ConjAct H) P := fun P₁ ↦ by
    simp only [fib, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    refine ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨g, hg⟩⟩⟩
    dsimp only at hg
    rw [← hg, ConjAct.smul_def]
    exact ((MulAut.conj (ConjAct.ofConjAct g)).orderOf_eq P).trans hP_ord
  have hconst : ∀ P₁ ∈ fib,
      Nat.card {x : Subgroup.centralizer ({P₁} : Set H) | x ^ r = 1} =
        Nat.card {x : Subgroup.centralizer ({P} : Set H) | x ^ r = 1} := fun P₁ hP₁ ↦ by
    obtain ⟨g, rfl⟩ := (hmem_fib P₁).mp hP₁
    have hcent : Subgroup.centralizer ({g • P} : Set H) =
        g • Subgroup.centralizer ({P} : Set H) := by
      ext x
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, inv_inv]
      let h := ConjAct.ofConjAct g
      change (h * P * h⁻¹) * x = x * (h * P * h⁻¹) ↔ P * (h⁻¹ * x * h) = (h⁻¹ * x * h) * P
      constructor
      · intro hx; calc P * (h⁻¹ * x * h) = h⁻¹ * ((h * P * h⁻¹) * x) * h := by group
          _ = h⁻¹ * (x * (h * P * h⁻¹)) * h := by rw [hx]
          _ = (h⁻¹ * x * h) * P := by group
      · intro hx; calc (h * P * h⁻¹) * x = h * (P * (h⁻¹ * x * h)) * h⁻¹ := by group
          _ = h * ((h⁻¹ * x * h) * P) * h⁻¹ := by rw [hx]
          _ = x * (h * P * h⁻¹) := by group
    rw [hcent]
    exact (natCard_powSolSet_mulEquiv (Subgroup.equivSMul g (Subgroup.centralizer ({P} : Set H)))
      r).symm
  have hcard_fib : fib.card = (Subgroup.centralizer ({P} : Set H)).index := by
    rw [← natCard_orbit_conjAct_elem P, ← Fintype.card_coe fib, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_fib]
  obtain ⟨u, hu⟩ := natCard_powSolSet_centralizer_eq_mul_gcd_of_ih ih hp hlam hpr P hP_ord
  rw [hu, ← mul_assoc]
  refine dvd_mul_of_dvd_left ?_ u
  let q := Nat.card (Subgroup.centralizer ({P} : Set H))
  let t := Nat.gcd q r
  have hq_pos : 0 < q := Nat.card_pos
  have hr_dvd_H : r ∣ Nat.card H := (dvd_mul_of_dvd_right (dvd_refl r) (p ^ lam)).trans
    (hnp ▸ hpn_dvd)
  have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left r hq_pos
  have hcop_qt_rt : Nat.Coprime (q / t) (r / t) := Nat.coprime_div_gcd_div_gcd ht_pos
  have hr_split : (r / t) * t = r := Nat.div_mul_cancel (Nat.gcd_dvd_right q r)
  have hq_split : (q / t) * t = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q r)
  have hdvd1 : (r / t) * t ∣ (Subgroup.centralizer ({P} : Set H)).index * ((q / t) * t) := by
    rw [hr_split, hq_split, Subgroup.index_mul_card]
    exact hr_dvd_H
  have hdvd2 : (r / t) ∣ (Subgroup.centralizer ({P} : Set H)).index * (q / t) := by
    rw [← mul_assoc] at hdvd1
    exact (Nat.mul_dvd_mul_iff_right ht_pos).mp hdvd1
  have hdvd3 : (r / t) ∣ (Subgroup.centralizer ({P} : Set H)).index :=
    hcop_qt_rt.symm.dvd_of_dvd_mul_right hdvd2
  calc r = (r / t) * t := hr_split.symm
    _ ∣ (Subgroup.centralizer ({P} : Set H)).index * t := mul_dvd_mul_right hdvd3 t

private lemma frobenius_dvd_natCard_powSolSet_aux :
    ∀ h : ℕ, ∀ {H : Type u} [Group H] [Finite H], Nat.card H = h →
      ∀ n : ℕ, n ∣ Nat.card H → n ∣ Nat.card {x : H | x ^ n = 1} := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih_outer =>
    intro H _ _ hH
    have ih_H : ∀ {K : Type u} [Group K] [Finite K], Nat.card K < Nat.card H →
        ∀ d : ℕ, d ∣ Nat.card K → d ∣ Nat.card {x : K | x ^ d = 1} :=
      fun hK d hd ↦ ih_outer (Nat.card _) (hH ▸ hK) rfl d hd
    have hH_pos : 0 < Nat.card H := Nat.card_pos
    suffices hq_ind : ∀ q n : ℕ, n ∣ Nat.card H → Nat.card H / n = q →
        n ∣ Nat.card {x : H | x ^ n = 1} by
      intro n hn; exact hq_ind (Nat.card H / n) n hn rfl
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih_inner =>
      intro n hn hq_eq
      have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hH_pos.ne' hn
      have hq_pos : 0 < q := hq_eq ▸ Nat.div_pos (Nat.le_of_dvd hH_pos hn) hn0.bot_lt
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq_pos.ne') with hq1 | hq_gt
      · have hn_eq : n = Nat.card H := by
          have hmul := Nat.div_mul_cancel hn
          rwa [hq_eq, ← hq1, one_mul] at hmul
        subst hn_eq
        have huniv : ({x : H | x ^ Nat.card H = 1} : Set H) = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact pow_card_eq_one'
        rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ]
      · obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_gt.ne'
        have hpn_dvd : p * n ∣ Nat.card H := by
          have hmul := Nat.div_mul_cancel hn
          rw [hq_eq] at hmul
          obtain ⟨k, hk⟩ := hp_dvd_q
          exact ⟨k, by rw [← hmul, hk]; ring⟩
        have hq_div_lt : Nat.card H / (p * n) < q := by
          rw [mul_comm p n, ← Nat.div_div_eq_div_mul, hq_eq]
          exact Nat.div_lt_self hq_pos hp.one_lt
        have hn_dvd_pn : n ∣ Nat.card {x : H | x ^ (p * n) = 1} :=
          (dvd_mul_left n p).trans (ih_inner _ hq_div_lt (p * n) hpn_dvd rfl)
        have hsub : ({x : H | x ^ n = 1} : Set H) ⊆ {x : H | x ^ (p * n) = 1} := fun x hx ↦ by
          change x ^ n = 1 at hx
          change x ^ (p * n) = 1
          rw [mul_comm, pow_mul, hx, one_pow]
        have hcard_add : Nat.card {x : H | x ^ (p * n) = 1} =
            Nat.card {x : H | x ^ n = 1} +
              Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
            ← Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _), add_comm]
        suffices hdiff :
            n ∣ Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) by
          exact (Nat.dvd_add_iff_left hdiff).mpr (hcard_add ▸ hn_dvd_pn)
        let lam := (p * n).factorization p
        let r := ordCompl[p] (p * n)
        have hpn0 : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn0
        have hlam : 1 ≤ lam := by
          have hp_dvd_pn : p ∣ p * n := dvd_mul_right p n
          exact (hp.dvd_iff_one_le_factorization hpn0).mp hp_dvd_pn
        have hnp : p * n = p ^ lam * r := (Nat.ordProj_mul_ordCompl_eq_self (p * n) p).symm
        have hpr : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hpn0
        have hpow_dvd := pow_pred_dvd_natCard_diff_powSolSet (H := H) hp hlam hnp hpr
        have hr_dvd := coprime_part_dvd_natCard_diff_powSolSet_of_ih ih_H hp hpn_dvd hlam hnp hpr
        have hn_eq : n = p ^ (lam - 1) * r := by
          have h1 : p * n = p * (p ^ (lam - 1) * r) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hlam, hnp]
          exact Nat.eq_of_mul_eq_mul_left hp.pos h1
        have hcop : Nat.Coprime (p ^ (lam - 1)) r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left _
        conv_lhs => rw [hn_eq]
        exact hcop.mul_dvd_of_dvd_of_dvd hpow_dvd hr_dvd

/-- **Section 2, Theorem II** (`\label{t:2-2}`): If $n$ divides the order of a finite group $H$,
then $n$ divides the number of elements $x \in H$ satisfying $x^n = 1$. -/
theorem dvd_natCard_powSolSet {H : Type u} [Group H] [Finite H] {n : ℕ} (hn : n ∣ Nat.card H) :
    n ∣ Nat.card {x : H | x ^ n = 1} :=
  frobenius_dvd_natCard_powSolSet_aux (Nat.card H) rfl n hn

/-- **Section 2, Theorem II (second partition divisibility)** (`main.tex:719-946`): Under the
assumptions of `pow_pred_dvd_natCard_diff_powSolSet` with $p n \mid |H|$, partitioning
$K = \{x \in H : x^{p n} = 1\} \setminus \{x \in H : x^n = 1\}$ via $K' = \{P_1 Q_1\}$ over
conjugacy classes of elements of order $p^\lambda$ yields systems of size $(|H| / q) t u$
divisible by $r$, so $r \mid |K|$. -/
theorem coprime_part_dvd_natCard_diff_powSolSet {H : Type u} [Group H] [Finite H]
    {p n lam r : ℕ} (hp : p.Prime) (hpn_dvd : p * n ∣ Nat.card H)
    (hlam : 1 ≤ lam) (hnp : p * n = p ^ lam * r) (hpr : ¬ p ∣ r) :
    r ∣ Nat.card ↥(({x : H | x ^ (p * n) = 1} : Set H) \ {x : H | x ^ n = 1}) :=
  coprime_part_dvd_natCard_diff_powSolSet_of_ih
    (fun {_ _ _} _ {_} hd ↦ dvd_natCard_powSolSet hd) hp hpn_dvd hlam hnp hpr

end FrobeniusDoubleInduction

/-- **Introduction Theorem** (`main.tex:183-190`): In any finite group $H$, $\gcd(g, |H|)$
divides the number of elements of $H$ whose order divides $g$. -/
theorem gcd_natCard_dvd_natCard_powSolSet {H : Type*} [Group H] [Finite H] (g : ℕ) :
    Nat.gcd g (Nat.card H) ∣ Nat.card {x : H | x ^ g = 1} := by
  have hpow : ({x : H | x ^ g = 1} : Set H) = {x : H | x ^ Nat.gcd g (Nat.card H) = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun hx ↦ Nat.dvd_gcd hx (orderOf_dvd_natCard x),
      fun hx ↦ hx.trans (Nat.gcd_dvd_left g (Nat.card H))⟩
  rw [hpow]
  exact dvd_natCard_powSolSet (Nat.gcd_dvd_right g (Nat.card H))

/-- **Positive multiplicity form of Theorem II** (`main.tex:950-956`): When $n \mid |H|$, the
number of solutions to $x^n = 1$ in $H$ equals $m n$ for a strictly positive integer $m > 0$
(since $x = 1$ always satisfies $x^n = 1$). -/
theorem exists_pos_mul_eq_natCard_powSolSet {H : Type*} [Group H] [Finite H]
    {n : ℕ} (hn : n ∣ Nat.card H) :
    ∃ m : ℕ, 0 < m ∧ Nat.card {x : H | x ^ n = 1} = m * n := by
  obtain ⟨m, hm⟩ := dvd_natCard_powSolSet hn
  have hpos : 0 < Nat.card {x : H | x ^ n = 1} := by
    have : Nonempty ({x : H | x ^ n = 1} : Set H) := ⟨⟨1, by simp⟩⟩
    exact Nat.card_pos
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [hm, mul_zero] at hpos; omega
    · exact hm0
  exact ⟨m, hm_pos, hm.trans (mul_comm n m)⟩

end Papers.arxiv_1608_08813
