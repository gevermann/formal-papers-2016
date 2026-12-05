module

public import PaperLib.GroupTheory.PGroup.SpecialAutomorphism
public import PaperLib.GroupTheory.SemidirectProduct.Amalgamated

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import TauCeti.GroupTheory.PGroup

/-!
# Preliminaries for Caranti's Method and Special Miller p-Groups

Foundational group-theoretic infrastructure for formalizing R. D. Kitture and M. K. Yadav,
*Note on Caranti's Method of Construction of Miller groups* (`arXiv:1607.02247v1`, released under
CC0 1.0 public-domain dedication, `main.tex`).

All declarations live in `namespace Papers.arxiv_1607_02247`. This module develops:
1. Class-2 nilpotency characterization (`nilpotencyClass_le_two_iff_commutator_le_center`)
   and helper lemmas for non-abelian special $p$-groups, central automorphisms, and quotient
   centers (`not_isMulCommutative_of_quotient_isMillerGroup`,
   `natCard_agemo_eq_natCard_quotient_of_injective`, `natCard_eq_pow_rank_add_choose_two`,
   `pow_prime_eq_one_of_mem_centralAutSubgroup`, `center_quotient_eq_map_center`).
2. Caranti's §1 / §3 admissibility conditions (`HasInjectivePowerMap`,
   `IsAdmissibleAmalgamSubgroup`, `IsMethodOneBase`, `IsMethodTwoBase`) together with `_def`,
   `_iff`, and structural projection APIs.
3. Compatibility helpers for constructing external amalgamated semidirect products
   (`amalgamated_hM_inv_of_fix`, `amalgamated_compat₁_of_central`, `amalgamated_compat₂_of_comm`,
   `normal_of_isInternalAmalgamatedSemidirect_of_commute`).
4. Coordinate, power, commutator, special-$p$-group, and `liftOfPi` APIs in
   `ClassTwoExt` for `Group.ClassTwoZModExtension`.

## Main declarations

* `nilpotencyClass_le_two_iff_commutator_le_center`,
  `isNilpotent_and_nilpotencyClass_le_two_iff_commutator_le_center`
* `mulAut_congr_mem_centralAutSubgroup_iff`, `mulAut_congr_mem_innerAut_iff`,
  `not_isMulCommutative_of_quotient_isMillerGroup`,
  `natCard_agemo_eq_natCard_quotient_of_injective`, `natCard_eq_pow_rank_add_choose_two`,
  `centralAutSubgroup_le_stabilitySubgroup`, `pow_prime_eq_one_of_mem_centralAutSubgroup`,
  `isMillerGroup_of_centralAutSubgroup_eq_top`, `center_quotient_eq_map_center`
* `HasInjectivePowerMap`, `IsAdmissibleAmalgamSubgroup`, `IsMethodOneBase`, `IsMethodTwoBase`
* `amalgamated_hM_inv_of_fix`, `amalgamated_compat₁_of_central`, `amalgamated_compat₂_of_comm`,
  `normal_of_isInternalAmalgamatedSemidirect_of_commute`
* `centerAddHomOfZModPi`, `ClassTwoExt.vHom`, `ClassTwoExt.commutatorElement_eq`,
  `ClassTwoExt.pow_prime_eq_of_odd`, `ClassTwoExt.commutator_eq_ker_vHom_of_forall_single`,
  `ClassTwoExt.center_eq_ker_vHom_of_nondegenerate`,
  `ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom`,
  `ClassTwoExt.isAdmissibleAmalgamSubgroup_zpowers_zero_mk`, `ClassTwoExt.liftOfPi`

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0):
  * Section 1 (`lines 118–131`) & Section 2 (`lines 134–273`): `HasInjectivePowerMap`,
    `IsAdmissibleAmalgamSubgroup`, `IsMethodOneBase`, `IsMethodTwoBase`, `amalgamated_*`.
-/

public section

namespace Papers.arxiv_1607_02247

open scoped commutatorElement IsMulCommutative

/-! ### 1. Class-2 Nilpotency and Special $p$-Group Helpers -/

section ClassTwoAndSpecialPGroup

/-- A nilpotent group `G` has nilpotency class at most `2` if and only if
`commutator G ≤ Subgroup.center G`. -/
theorem nilpotencyClass_le_two_iff_commutator_le_center (G : Type*) [Group G]
    [Group.IsNilpotent G] :
    Group.nilpotencyClass G ≤ 2 ↔ commutator G ≤ Subgroup.center G := by
  refine ⟨fun h ↦ ?_, Group.nilpotencyClass_le_two_of_commutator_le_center⟩
  have htop : Subgroup.upperCentralSeries G 2 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro x _ y _
  have hx := Subgroup.mem_upperCentralSeries_succ_iff.mp (htop.symm ▸ Subgroup.mem_top x)
  rw [Subgroup.upperCentralSeries_one] at hx
  exact hx y

/-- Without a standing nilpotency assumption, `commutator G ≤ Subgroup.center G` is equivalent to
`Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 2`. -/
theorem isNilpotent_and_nilpotencyClass_le_two_iff_commutator_le_center (G : Type*) [Group G] :
    (Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 2) ↔ commutator G ≤ Subgroup.center G :=
  ⟨fun ⟨hN, h2⟩ ↦
    let _ := hN; (nilpotencyClass_le_two_iff_commutator_le_center G).mp h2,
    fun hc ↦ ⟨Group.isNilpotent_of_commutator_le_center hc,
      Group.nilpotencyClass_le_two_of_commutator_le_center hc⟩⟩

/-- Automorphism conjugation along `e : G₁ ≃* G₂` preserves membership in
`MulAut.centralAutSubgroup`. -/
theorem mulAut_congr_mem_centralAutSubgroup_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (φ : MulAut G₁) :
    MulAut.congr e φ ∈ MulAut.centralAutSubgroup G₂ ↔ φ ∈ MulAut.centralAutSubgroup G₁ := by
  simp only [MulAut.mem_centralAutSubgroup_iff, MulAut.congr_apply, Subgroup.mem_center_iff]
  refine ⟨fun h g x ↦ e.injective ?_, fun h g x ↦ ?_⟩
  · simpa [map_mul, map_inv] using h (e g) (e x)
  · obtain ⟨g₀, rfl⟩ := e.surjective g
    obtain ⟨x₀, rfl⟩ := e.surjective x
    simpa [map_mul, map_inv] using congrArg e (h g₀ x₀)

/-- Automorphism conjugation along `e : G₁ ≃* G₂` preserves membership in `MulAut.innerAut`. -/
theorem mulAut_congr_mem_innerAut_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (φ : MulAut G₁) :
    MulAut.congr e φ ∈ MulAut.innerAut G₂ ↔ φ ∈ MulAut.innerAut G₁ := by
  rw [← MulAut.OutAut.map_congr_innerAut e, Subgroup.mem_map]
  exact ⟨fun ⟨ψ, hψ, heq⟩ ↦ (MulAut.congr e).injective heq ▸ hψ,
    fun hφ ↦ ⟨φ, hφ, rfl⟩⟩

/-- If a quotient `H ⧸ M` is a Miller group, then `H` is not commutative. -/
theorem not_isMulCommutative_of_quotient_isMillerGroup {H : Type*} [Group H] {M : Subgroup H}
    [M.Normal] (hQ : Group.IsMillerGroup (H ⧸ M)) : ¬ IsMulCommutative H :=
  fun _ ↦ hQ.not_isMulCommutative inferInstance

/-- If `hH.powPrimeQuotientHom hp2` is injective, then `|℧₁(p, H)| = |H / [H, H]|`. -/
theorem natCard_agemo_eq_natCard_quotient_of_injective {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2)
    (hinj : Function.Injective (hH.powPrimeQuotientHom hp2)) :
    Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card (H ⧸ commutator H) :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hH.powPrimeQuotientHom_surjective hp2⟩)).symm

/-- For a finite special $p$-group `H` ($p$ prime) with a free commutator basis,
`|H| = p ^ (Group.rank H + (Group.rank H).choose 2)`. -/
theorem natCard_eq_pow_rank_add_choose_two {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (hH : IsSpecialPGroup p H) (hfree : IsSpecialPGroup.HasFreeCommutatorBasis p H) :
    Nat.card H = p ^ (Group.rank H + (Group.rank H).choose 2) := by
  have hcomm_card : Nat.card ↥(commutator H) = p ^ (Group.rank H).choose 2 :=
    (hH.hasFreeCommutatorBasis_iff_natCard_commutator_eq).mp hfree
  by_cases hcomm : IsMulCommutative H
  · have hbot : commutator H = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id H))
    have hpow0 : p ^ (Group.rank H).choose 2 = 1 := by
      rw [← hcomm_card, hbot, Subgroup.card_bot]
    have hch0 : (Group.rank H).choose 2 = 0 := by
      by_contra hne
      have hp : p.Prime := Fact.out
      have hgt : 1 < p ^ (Group.rank H).choose 2 := one_lt_pow₀ hp.one_lt hne
      omega
    have hfrat : frattini H = ⊥ := (isSpecialPGroup_iff.mp hH).1.frattini_eq_bot_iff.mpr
      ⟨hcomm, fun g ↦ hH.center_pow_prime_eq_one
        (Subgroup.center_eq_top (G := H) ▸ Subgroup.mem_top g)⟩
    have hcard_H : Nat.card H = Nat.card (H ⧸ frattini H) :=
      Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfrat).trans
        QuotientGroup.quotientBot).symm.toEquiv
    rw [hcard_H, (isSpecialPGroup_iff.mp hH).1.natCard_quotient_frattini_eq_pow_rank, hch0,
      add_zero]
  · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H),
      hH.natCard_quotient_center_eq_pow_rank hcomm,
      ← hH.commutator_eq_center_of_not_isMulCommutative hcomm, hcomm_card, ← pow_add]

/-- In a non-abelian special $p$-group `H`, every central automorphism lies in
`MulAut.stabilitySubgroup (Subgroup.center H)`. -/
theorem centralAutSubgroup_le_stabilitySubgroup {p : ℕ} {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) :
    MulAut.centralAutSubgroup H ≤ MulAut.stabilitySubgroup (Subgroup.center H) := by
  intro φ hφ
  rw [MulAut.mem_stabilitySubgroup_iff]
  refine ⟨fun z hz ↦ MulAut.centralAutSubgroup_eqOn_commutator hφ
    ((hH.commutator_eq_center_of_not_isMulCommutative hnc).symm ▸ hz),
    fun g ↦ MulAut.mem_centralAutSubgroup_iff.mp hφ g⟩

/-- In a non-abelian special $p$-group `H` ($p$ prime), every central automorphism `γ` satisfies
`γ ^ p = 1`. -/
theorem pow_prime_eq_one_of_mem_centralAutSubgroup {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) {γ : MulAut H}
    (hγ : γ ∈ MulAut.centralAutSubgroup H) : γ ^ p = 1 :=
  MulAut.pow_eq_one_of_mem_stabilitySubgroup
    (centralAutSubgroup_le_stabilitySubgroup hH hnc hγ) fun z ↦
      Subtype.ext (Subtype.ext (by simpa [Subgroup.coe_pow] using hH.center_pow_prime_eq_one z.1.2))

/-- If every automorphism of a non-abelian special $p$-group `H` is central
(`MulAut.centralAutSubgroup H = ⊤`), then `H` is a Miller group. -/
theorem isMillerGroup_of_centralAutSubgroup_eq_top {p : ℕ} {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (hcent : MulAut.centralAutSubgroup H = ⊤) : Group.IsMillerGroup H := by
  refine ⟨hnc, ⟨⟨fun φ ψ ↦ ?_⟩⟩⟩
  have hstab := MulAut.isMulCommutative_stabilitySubgroup (Subgroup.center H)
  have hle := centralAutSubgroup_le_stabilitySubgroup hH hnc
  have hφ : φ ∈ MulAut.stabilitySubgroup (Subgroup.center H) := hle (hcent ▸ Subgroup.mem_top φ)
  have hψ : ψ ∈ MulAut.stabilitySubgroup (Subgroup.center H) := hle (hcent ▸ Subgroup.mem_top ψ)
  exact congrArg Subtype.val (@mul_comm' _ _ hstab ⟨φ, hφ⟩ ⟨ψ, hψ⟩)

/-- If `H` and `H ⧸ M` are non-abelian special $p$-groups, then `Z(H ⧸ M)` is the image of `Z(H)`.
-/
theorem center_quotient_eq_map_center {p : ℕ} {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) {M : Subgroup H} [M.Normal]
    (hQ : IsSpecialPGroup p (H ⧸ M)) (hQnc : ¬ IsMulCommutative (H ⧸ M)) :
    Subgroup.center (H ⧸ M) = (Subgroup.center H).map (QuotientGroup.mk' M) := by
  rw [← hQ.commutator_eq_center_of_not_isMulCommutative hQnc,
    ← hH.commutator_eq_center_of_not_isMulCommutative hnc,
    _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]

end ClassTwoAndSpecialPGroup

/-! ### 2. Caranti's Conditions and Base Predicates -/

section Conditions

/-- Caranti's condition (I): the $p$-th power map induces an injection from `H / [H, H]` into `H`
(equivalently into `℧₁(p, H)` when `H` is a special $p$-group for odd prime `p`), formulated
elementarily as `∀ x y : H, x ^ p = y ^ p → x⁻¹ * y ∈ commutator H`. -/
@[expose] def HasInjectivePowerMap (p : ℕ) (H : Type*) [Group H] : Prop :=
  ∀ x y : H, x ^ p = y ^ p → x⁻¹ * y ∈ commutator H

/-- Definitional unfolding of `HasInjectivePowerMap`. -/
theorem hasInjectivePowerMap_def (p : ℕ) (H : Type*) [Group H] :
    HasInjectivePowerMap p H = (∀ x y : H, x ^ p = y ^ p → x⁻¹ * y ∈ commutator H) := rfl

/-- Characterization of `HasInjectivePowerMap`. -/
@[simp, grind =]
theorem hasInjectivePowerMap_iff {p : ℕ} {H : Type*} [Group H] :
    HasInjectivePowerMap p H ↔ ∀ x y : H, x ^ p = y ^ p → x⁻¹ * y ∈ commutator H := Iff.rfl

/-- Quotient coset form of `HasInjectivePowerMap`. -/
theorem hasInjectivePowerMap_iff_mk_eq {p : ℕ} {H : Type*} [Group H] :
    HasInjectivePowerMap p H ↔
      ∀ x y : H, x ^ p = y ^ p → (x : H ⧸ commutator H) = y := by
  simp only [hasInjectivePowerMap_iff, QuotientGroup.eq]

/-- In a special $p$-group for an odd prime `p`, `HasInjectivePowerMap p H` is equivalent
to injectivity of `hH.powPrimeQuotientHom hp2`. -/
theorem hasInjectivePowerMap_iff_injective_powPrimeQuotientHom {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    HasInjectivePowerMap p H ↔ Function.Injective (hH.powPrimeQuotientHom hp2) := by
  rw [hasInjectivePowerMap_iff_mk_eq]
  constructor
  · intro hinj q₁ q₂ hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact hinj x y <| by
      have hsub := congrArg (fun z : ↥((⊤ : Subgroup H).agemo p 1) ↦ (z : H)) hq
      simpa [IsSpecialPGroup.powPrimeQuotientHom_apply] using hsub
  · intro hinj x y hxy
    apply hinj; apply Subtype.ext
    simpa [IsSpecialPGroup.powPrimeQuotientHom_apply] using hxy

/-- In a special $p$-group for an odd prime `p`, `HasInjectivePowerMap p H` is equivalent
to `∀ x : H, x ^ p = 1 → x ∈ commutator H`. -/
theorem hasInjectivePowerMap_iff_forall_pow_eq_one_mem_commutator {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    HasInjectivePowerMap p H ↔ ∀ x : H, x ^ p = 1 → x ∈ commutator H := by
  rw [hasInjectivePowerMap_iff_injective_powPrimeQuotientHom hH hp2, injective_iff_map_eq_one]
  constructor
  · intro h x hx
    rw [← QuotientGroup.eq_one_iff]
    exact h _ (Subtype.ext (by simpa [IsSpecialPGroup.powPrimeQuotientHom_apply] using hx))
  · intro h q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    apply h x
    have hsub := congrArg (fun z : ↥((⊤ : Subgroup H).agemo p 1) ↦ (z : H)) hq
    simpa [IsSpecialPGroup.powPrimeQuotientHom_apply] using hsub

/-- In a finite special $p$-group for an odd prime `p`, `HasInjectivePowerMap p H` is
equivalent to `Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card (H ⧸ commutator H)`. -/
theorem hasInjectivePowerMap_iff_natCard_agemo_eq {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] [Finite H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    HasInjectivePowerMap p H ↔
      Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card (H ⧸ commutator H) := by
  rw [hasInjectivePowerMap_iff_injective_powPrimeQuotientHom hH hp2]
  exact ⟨natCard_agemo_eq_natCard_quotient_of_injective hH hp2, fun hcard ↦
    ((Nat.bijective_iff_surjective_and_card (hH.powPrimeQuotientHom hp2)).mpr
      ⟨hH.powPrimeQuotientHom_surjective hp2, hcard.symm⟩).1⟩

/-- A subgroup `M ≤ H` is an *admissible amalgam subgroup* for `p`
(`IsAdmissibleAmalgamSubgroup`) if `|M| = p`, `M ≤ [H, H]`, and `M ≰ ℧₁(p, H)`. -/
@[expose] def IsAdmissibleAmalgamSubgroup (p : ℕ) {H : Type*} [Group H] (M : Subgroup H) : Prop :=
  Nat.card M = p ∧ M ≤ commutator H ∧ ¬ M ≤ (⊤ : Subgroup H).agemo p 1

/-- Definitional unfolding of `IsAdmissibleAmalgamSubgroup`. -/
theorem isAdmissibleAmalgamSubgroup_def (p : ℕ) {H : Type*} [Group H] (M : Subgroup H) :
    IsAdmissibleAmalgamSubgroup p M =
      (Nat.card M = p ∧ M ≤ commutator H ∧ ¬ M ≤ (⊤ : Subgroup H).agemo p 1) := rfl

/-- Characterization of `IsAdmissibleAmalgamSubgroup`. -/
@[simp, grind =]
theorem isAdmissibleAmalgamSubgroup_iff {p : ℕ} {H : Type*} [Group H] {M : Subgroup H} :
    IsAdmissibleAmalgamSubgroup p M ↔
      Nat.card M = p ∧ M ≤ commutator H ∧ ¬ M ≤ (⊤ : Subgroup H).agemo p 1 := Iff.rfl

namespace IsAdmissibleAmalgamSubgroup
variable {p : ℕ} {H : Type*} [Group H] {M : Subgroup H}
theorem natCard_eq (hM : IsAdmissibleAmalgamSubgroup p M) : Nat.card M = p := hM.1
theorem le_commutator (hM : IsAdmissibleAmalgamSubgroup p M) : M ≤ commutator H := hM.2.1
theorem not_le_agemo (hM : IsAdmissibleAmalgamSubgroup p M) :
    ¬ M ≤ (⊤ : Subgroup H).agemo p 1 := hM.2.2
/-- When `p` is prime, an admissible amalgam subgroup meets `℧₁(p, H)` trivially. -/
theorem disjoint_agemo [Fact p.Prime] (hM : IsAdmissibleAmalgamSubgroup p M) :
    Disjoint M ((⊤ : Subgroup H).agemo p 1) := by
  rw [disjoint_iff_inf_le]
  have hdvd : Nat.card ↥(M ⊓ (⊤ : Subgroup H).agemo p 1) ∣ p :=
    hM.1 ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exact (Subgroup.eq_bot_of_card_eq _ h1).le
  · exfalso
    have hfin : Finite M := Nat.finite_of_card_ne_zero (hM.1.symm ▸ (Fact.out : p.Prime).ne_zero)
    have hle : M ≤ (⊤ : Subgroup H).agemo p 1 :=
      (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hM.1, hp])) ▸ inf_le_right
    exact hM.2.2 hle
/-- In a special $p$-group `H`, an admissible amalgam subgroup lies in `Subgroup.center H`. -/
theorem le_center_of_isSpecialPGroup (hM : IsAdmissibleAmalgamSubgroup p M)
    (hH : IsSpecialPGroup p H) : M ≤ Subgroup.center H :=
  hM.le_commutator.trans hH.commutator_le_center
/-- In a special $p$-group `H`, an admissible amalgam subgroup is normal in `H`. -/
theorem normal_of_isSpecialPGroup (hM : IsAdmissibleAmalgamSubgroup p M)
    (hH : IsSpecialPGroup p H) : M.Normal :=
  Subgroup.normal_of_le_center (hM.le_center_of_isSpecialPGroup hH)
end IsAdmissibleAmalgamSubgroup

/-- Caranti's Method 1 base hypotheses on `H`: `H` is a special Miller $p$-group satisfying
condition (I) (`HasInjectivePowerMap p H`) and condition (II) (`℧₁(p, H) < [H, H]`). -/
@[expose] def IsMethodOneBase (p : ℕ) (H : Type*) [Group H] : Prop :=
  IsSpecialPGroup p H ∧ Group.IsMillerGroup H ∧ HasInjectivePowerMap p H ∧
    (⊤ : Subgroup H).agemo p 1 < commutator H
/-- Definitional unfolding of `IsMethodOneBase`. -/
theorem isMethodOneBase_def (p : ℕ) (H : Type*) [Group H] :
    IsMethodOneBase p H = (IsSpecialPGroup p H ∧ Group.IsMillerGroup H ∧
      HasInjectivePowerMap p H ∧ (⊤ : Subgroup H).agemo p 1 < commutator H) := rfl
/-- Characterization of `IsMethodOneBase`. -/
@[simp, grind =] theorem isMethodOneBase_iff {p : ℕ} {H : Type*} [Group H] :
    IsMethodOneBase p H ↔ IsSpecialPGroup p H ∧ Group.IsMillerGroup H ∧
      HasInjectivePowerMap p H ∧ (⊤ : Subgroup H).agemo p 1 < commutator H := Iff.rfl

namespace IsMethodOneBase
variable {p : ℕ} {H : Type*} [Group H]
theorem isSpecialPGroup (h : IsMethodOneBase p H) : IsSpecialPGroup p H := h.1
theorem isMillerGroup (h : IsMethodOneBase p H) : Group.IsMillerGroup H := h.2.1
theorem hasInjectivePowerMap (h : IsMethodOneBase p H) : HasInjectivePowerMap p H := h.2.2.1
theorem agemo_lt_commutator (h : IsMethodOneBase p H) :
    (⊤ : Subgroup H).agemo p 1 < commutator H := h.2.2.2
theorem not_isMulCommutative (h : IsMethodOneBase p H) : ¬ IsMulCommutative H :=
  h.isMillerGroup.not_isMulCommutative
theorem natCard_agemo_eq [Fact p.Prime] [Finite H] (h : IsMethodOneBase p H) (hp2 : p ≠ 2) :
    Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card (H ⧸ commutator H) :=
  (hasInjectivePowerMap_iff_natCard_agemo_eq h.isSpecialPGroup hp2).mp h.hasInjectivePowerMap
theorem natCard_agemo_eq_pow_rank [Fact p.Prime] [Finite H] (h : IsMethodOneBase p H)
    (hp2 : p ≠ 2) : Nat.card ↥((⊤ : Subgroup H).agemo p 1) = p ^ Group.rank H := by
  rw [h.natCard_agemo_eq hp2, h.isSpecialPGroup.commutator_eq_center_of_not_isMulCommutative
    h.not_isMulCommutative, h.isSpecialPGroup.natCard_quotient_center_eq_pow_rank
    h.not_isMulCommutative]
end IsMethodOneBase

/-- Caranti's Method 2 base hypotheses on `H`: Method 1 base hypotheses together with condition
(III) (`IsSpecialPGroup.HasFreeCommutatorBasis p H`). -/
@[expose] def IsMethodTwoBase (p : ℕ) (H : Type*) [Group H] : Prop :=
  IsMethodOneBase p H ∧ IsSpecialPGroup.HasFreeCommutatorBasis p H
/-- Definitional unfolding of `IsMethodTwoBase`. -/
theorem isMethodTwoBase_def (p : ℕ) (H : Type*) [Group H] :
    IsMethodTwoBase p H = (IsMethodOneBase p H ∧ IsSpecialPGroup.HasFreeCommutatorBasis p H) := rfl
/-- Characterization of `IsMethodTwoBase`. -/
@[simp, grind =] theorem isMethodTwoBase_iff {p : ℕ} {H : Type*} [Group H] :
    IsMethodTwoBase p H ↔ IsMethodOneBase p H ∧ IsSpecialPGroup.HasFreeCommutatorBasis p H :=
  Iff.rfl

namespace IsMethodTwoBase
variable {p : ℕ} {H : Type*} [Group H]
theorem toMethodOneBase (h : IsMethodTwoBase p H) : IsMethodOneBase p H := h.1
theorem hasFreeCommutatorBasis (h : IsMethodTwoBase p H) :
    IsSpecialPGroup.HasFreeCommutatorBasis p H := h.2
theorem natCard_commutator_eq [Fact p.Prime] [Finite H] (h : IsMethodTwoBase p H) :
    Nat.card ↥(commutator H) = p ^ (Group.rank H).choose 2 :=
  (h.toMethodOneBase.isSpecialPGroup.hasFreeCommutatorBasis_iff_natCard_commutator_eq).mp
    h.hasFreeCommutatorBasis
theorem natCard_eq [Fact p.Prime] [Finite H] (h : IsMethodTwoBase p H) :
    Nat.card H = p ^ (Group.rank H + (Group.rank H).choose 2) :=
  natCard_eq_pow_rank_add_choose_two h.toMethodOneBase.isSpecialPGroup h.hasFreeCommutatorBasis
end IsMethodTwoBase
end Conditions

/-! ### 3. External Amalgamated Semidirect Compatibility Helpers -/

section AmalgamatedCompat

/-- If every `ψ k` fixes `M` pointwise, then `M` is `ψ`-invariant. -/
theorem amalgamated_hM_inv_of_fix {H K : Type*} [Group H] [Group K] {M : Subgroup H}
    (ψ : K →* MulAut H) (hfix : ∀ (k : K) (m : M), ψ k (m : H) = m) :
    ∀ k : K, M.map (ψ k).toMonoidHom ≤ M := by
  rintro k _ ⟨m, hm, rfl⟩
  change ψ k ((⟨m, hm⟩ : M) : H) ∈ M
  rw [hfix k ⟨m, hm⟩]
  exact hm

/-- If `M ≤ Subgroup.center H` and `ψ (θ m) = 1` for all `m : M`, then the first compatibility
condition for `Group.AmalgamatedSemidirect ψ θ` holds. -/
theorem amalgamated_compat₁_of_central {H K : Type*} [Group H] [Group K] {M : Subgroup H}
    (hM : M ≤ Subgroup.center H) (ψ : K →* MulAut H) (θ : M →* K)
    (hψθ : ∀ m : M, ψ (θ m) = 1) (m : M) (h : H) :
    ψ (θ m) h = (m : H) * h * (m : H)⁻¹ := by
  rw [hψθ m, MulAut.one_apply, ← Subgroup.mem_center_iff.mp (hM m.2) h, mul_inv_cancel_right]

/-- If `K` is commutative and `ψ k` fixes `M` pointwise, then the second compatibility condition
for `Group.AmalgamatedSemidirect ψ θ` holds. -/
theorem amalgamated_compat₂_of_comm {H K : Type*} [Group H] [Group K] [IsMulCommutative K]
    {M : Subgroup H} (ψ : K →* MulAut H) (θ : M →* K)
    (hfix : ∀ (k : K) (m : M), ψ k (m : H) = m)
    (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M) (k : K) (m : M) :
    θ ⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ = k * θ m * k⁻¹ := by
  have hm_eq : (⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ : M) = m := Subtype.ext (hfix k m)
  rw [hm_eq, mul_comm' k (θ m), mul_inv_cancel_right]

/-- In an internal central product `G = H ×_M K`, `M` is normal in `G`. -/
theorem normal_of_isInternalAmalgamatedSemidirect_of_commute {G : Type*} [Group G]
    {H K M : Subgroup G} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : M.Normal :=
  Subgroup.normal_of_le_center
    (Subgroup.isInternalCentralProductOver_iff.mpr
      ⟨hcomm, h_int.sup_eq_top, h_int.inf_eq⟩).inf_le_center

end AmalgamatedCompat

/-! ### 4. ClassTwoZModExtension Coordinate, Power, Commutator, and Lifting API -/

section CenterAddHom

variable {p : ℕ} [Fact p.Prime] {ι K : Type*} [Fintype ι] [Group K]
  (z : ι → K) (hzZ : ∀ i, z i ∈ Subgroup.center K) (hzp : ∀ i, z i ^ p = 1)

/-- Canonical additive homomorphism `(ι → ZMod p) →+ Additive (Subgroup.center K)` sending
each standard basis vector `Pi.single i 1` to `z i`, given `z i ∈ center K` and `z i ^ p = 1`. -/
@[expose] def centerAddHomOfZModPi : (ι → ZMod p) →+ Additive ↥(Subgroup.center K) where
  toFun w := Additive.ofMul (∏ i : ι, (⟨z i, hzZ i⟩ : Subgroup.center K) ^ (w i).val)
  map_zero' := Additive.toMul.injective <| by simp
  map_add' u v := Additive.toMul.injective <| by
    simp only [toMul_add, toMul_ofMul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ Subtype.ext ?_
    simp only [Subgroup.coe_pow, Pi.add_apply, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((u i).val + (v i).val) p, pow_add, pow_mul, hzp i,
      one_pow, one_mul]

/-- Definitional unfolding of `centerAddHomOfZModPi`. -/
theorem centerAddHomOfZModPi_def (w : ι → ZMod p) :
    centerAddHomOfZModPi z hzZ hzp w =
      Additive.ofMul (∏ i : ι, (⟨z i, hzZ i⟩ : Subgroup.center K) ^ (w i).val) := rfl

/-- Underlying group element of `centerAddHomOfZModPi`. -/
@[simp, grind =]
theorem coe_centerAddHomOfZModPi_apply (w : ι → ZMod p) :
    ((Additive.toMul (centerAddHomOfZModPi z hzZ hzp w) : Subgroup.center K) : K) =
      ((∏ i : ι, (⟨z i, hzZ i⟩ : Subgroup.center K) ^ (w i).val : Subgroup.center K) : K) := rfl

/-- Evaluation of `centerAddHomOfZModPi` on a basis vector `Pi.single i 1`. -/
@[grind =]
theorem coe_centerAddHomOfZModPi_single [DecidableEq ι] (i : ι) :
    ((Additive.toMul (centerAddHomOfZModPi z hzZ hzp (Pi.single i 1)) : Subgroup.center K) : K) =
      z i := by
  rw [coe_centerAddHomOfZModPi_apply,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Pi.single_eq_same, ZMod.val_one p, pow_one]

end CenterAddHom

namespace ClassTwoExt

open Group
open Group.ClassTwoZModExtension

section Helpers
variable {p n : ℕ} {W : Type*} {q : Fin n → W} {c : Fin n → Fin n → W}
  [Fact p.Prime] [AddCommGroup W] [Module (ZMod p) W]

/-- Canonical projection `ClassTwoZModExtension p n W q c →* Multiplicative (Fin n → ZMod p)`. -/
@[expose] def vHom (q : Fin n → W) (c : Fin n → Fin n → W) :
    ClassTwoZModExtension p n W q c →* Multiplicative (Fin n → ZMod p) where
  toFun a := Multiplicative.ofAdd a.v
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ClassTwoExt.vHom`. -/
theorem vHom_def (q : Fin n → W) (c : Fin n → Fin n → W) (a : ClassTwoZModExtension p n W q c) :
    vHom (p := p) q c a = Multiplicative.ofAdd a.v := rfl

/-- Pointwise evaluation of `ClassTwoExt.vHom`. -/
@[simp, grind =] theorem vHom_apply (q : Fin n → W) (c : Fin n → Fin n → W)
    (a : ClassTwoZModExtension p n W q c) :
    vHom (p := p) q c a = Multiplicative.ofAdd a.v := rfl

/-- `ClassTwoExt.vHom` is surjective. -/
theorem vHom_surjective (q : Fin n → W) (c : Fin n → Fin n → W) :
    Function.Surjective (vHom (p := p) q c) := fun u ↦ ⟨⟨u.toAdd, 0⟩, rfl⟩

/-- Membership in `(vHom q c).ker` is equivalent to `a.v = 0`. -/
@[grind =] theorem mem_ker_vHom_iff {a : ClassTwoZModExtension p n W q c} :
    a ∈ (vHom (p := p) q c).ker ↔ a.v = 0 := by
  rw [MonoidHom.mem_ker, vHom_apply]; exact Multiplicative.ofAdd.injective.eq_iff

/-- `(vHom q c).ker` is contained in the center of `ClassTwoZModExtension p n W q c`. -/
theorem ker_vHom_le_center (q : Fin n → W) (c : Fin n → Fin n → W) :
    (vHom (p := p) q c).ker ≤ Subgroup.center (ClassTwoZModExtension p n W q c) := by
  intro a ha
  rw [show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun (mem_ker_vHom_iff.mp ha) i; rfl]]
  exact zero_mk_mem_center a.w

/-- Every commutator lies in `(vHom q c).ker`. -/
theorem commutator_le_ker_vHom (q : Fin n → W) (c : Fin n → Fin n → W) :
    commutator (ClassTwoZModExtension p n W q c) ≤ (vHom (p := p) q c).ker :=
  Group.Abelianization.commutator_le_ker (vHom (p := p) q c)

/-- Every `p`-th power lies in `(vHom q c).ker`, so `℧₁(p, ⊤) ≤ (vHom q c).ker`. -/
theorem top_agemo_one_le_ker_vHom (q : Fin n → W) (c : Fin n → Fin n → W) :
    (⊤ : Subgroup (ClassTwoZModExtension p n W q c)).agemo p 1 ≤ (vHom (p := p) q c).ker := by
  rw [Subgroup.agemo_le_iff]; intro a _
  rw [pow_one, MonoidHom.mem_ker, map_pow, vHom_apply, ← ofAdd_nsmul,
    ZModModule.char_nsmul_eq_zero p, ofAdd_zero]

/-- Coordinate `.v` of `a ^ k` for `k : ℕ`. -/
@[scoped simp, scoped grind =] theorem pow_v (a : ClassTwoZModExtension p n W q c) (k : ℕ) :
    (a ^ k).v = k • a.v := by
  change (vHom (p := p) q c (a ^ k)).toAdd = k • a.v
  rw [map_pow, vHom_apply, toAdd_pow, toAdd_ofAdd]

/-- Coordinate `.v` of `a ^ k` for `k : ℤ`. -/
@[scoped simp, scoped grind =] theorem zpow_v (a : ClassTwoZModExtension p n W q c) (k : ℤ) :
    (a ^ k).v = k • a.v := by
  change (vHom (p := p) q c (a ^ k)).toAdd = k • a.v
  rw [map_zpow, vHom_apply, toAdd_zpow, toAdd_ofAdd]

/-- Coordinate `.v` of `a ^ p` vanishes. -/
theorem pow_prime_v (a : ClassTwoZModExtension p n W q c) : (a ^ p).v = 0 := by
  rw [pow_v, ZModModule.char_nsmul_eq_zero p]

/-- Right multiplication by a central element `⟨0, w⟩`. -/
@[scoped simp, scoped grind =]
theorem mul_zero_mk (a : ClassTwoZModExtension p n W q c) (w : W) :
    a * ⟨0, w⟩ = ⟨a.v, a.w + w⟩ := by ext i <;> simp [Nat.div_eq_of_lt (ZMod.val_lt _)]

/-- Left multiplication by a central element `⟨0, w⟩`. -/
@[scoped simp, scoped grind =]
theorem zero_mk_mul (w : W) (a : ClassTwoZModExtension p n W q c) :
    ⟨0, w⟩ * a = ⟨a.v, w + a.w⟩ := by ext i <;> simp [Nat.div_eq_of_lt (ZMod.val_lt _)]

/-- Natural powers of `⟨0, w⟩`. -/
@[scoped simp, scoped grind =] theorem zero_mk_pow (w : W) (k : ℕ) :
    (⟨0, w⟩ : ClassTwoZModExtension p n W q c) ^ k = ⟨0, k • w⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [pow_succ, ih, mul_zero_mk, add_nsmul, one_nsmul]

/-- `p`-th power of `⟨0, w⟩` is `1`. -/
theorem zero_mk_pow_prime (w : W) :
    (⟨0, w⟩ : ClassTwoZModExtension p n W q c) ^ p = 1 := by
  rw [zero_mk_pow, ZModModule.char_nsmul_eq_zero p]; rfl

/-- Ordered product of generator powers equals `⟨v, 0⟩`. -/
theorem list_prod_gen_eq (v : Fin n → ZMod p) :
    ((List.finRange n).map fun i ↦ gen (p := p) q c i ^ (v i).val).prod = ⟨v, 0⟩ := by
  have hnf := (normalForm_eq (⟨v, 0⟩ : ClassTwoZModExtension p n W q c)).symm
  rwa [map_zero, toMul_zero, OneMemClass.coe_one, mul_one] at hnf

/-- Exact commutator formula in `ClassTwoZModExtension p n W q c`. -/
theorem commutatorElement_eq (a b : ClassTwoZModExtension p n W q c) :
    ⁅a, b⁆ = ⟨0, ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v j * b.v i - a.v i * b.v j) • c j i⟩ := by
  set w₀ : W := ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v j * b.v i - a.v i * b.v j) • c j i
  apply mul_right_cancel (b := b * a)
  rw [show ⁅a, b⁆ * (b * a) = a * b by rw [commutatorElement_def]; group, zero_mk_mul]
  ext i
  · simp [add_comm]
  · simp only [mul_w, w₀, sub_smul, Finset.sum_sub_distrib]
    have hcarry : (∑ i : Fin n, (((b.v i).val + (a.v i).val) / p : ℕ) • q i) =
        ∑ i : Fin n, (((a.v i).val + (b.v i).val) / p : ℕ) • q i :=
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (b.v j).val]
    have hba : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (b.v i * a.v j) • c j i) =
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v j * b.v i) • c j i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    rw [hcarry, hba]
    abel

/-- Odd-prime power distributivity `(a * b) ^ p = a ^ p * b ^ p` in `ClassTwoZModExtension`. -/
theorem mul_pow_prime_of_odd (hp2 : p ≠ 2) (a b : ClassTwoZModExtension p n W q c) :
    (a * b) ^ p = a ^ p * b ^ p := by
  have hcb : ⁅b, a⁆ ∈ Subgroup.center (ClassTwoZModExtension p n W q c) :=
    commutator_le_center (_root_.commutator_def (ClassTwoZModExtension p n W q c) ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hca : Commute a ⁅b, a⁆ := Subgroup.mem_center_iff.mp hcb a
  have hcb' : Commute b ⁅b, a⁆ := Subgroup.mem_center_iff.mp hcb b
  rw [hca.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcb' p]
  have hdvd : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc _
      (Nat.Odd.sub_odd ((Fact.out : p.Prime).odd_of_ne_two hp2) odd_one).two_dvd]
    exact dvd_mul_right p _
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, commutatorElement_eq, zero_mk_pow_prime, one_pow, mul_one]

/-- Exact $p$-th power formula in `ClassTwoZModExtension p n W q c` for an odd prime `p`. -/
theorem pow_prime_eq_of_odd (hp2 : p ≠ 2) (a : ClassTwoZModExtension p n W q c) :
    a ^ p = ⟨0, ∑ i : Fin n, a.v i • q i⟩ := by
  have hprod : ∀ L : List (ClassTwoZModExtension p n W q c),
      L.prod ^ p = (L.map (· ^ p)).prod := fun L ↦ by
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.prod_cons, List.map_cons, mul_pow_prime_of_odd hp2, ih]
  have hlist : ((List.finRange n).map fun i ↦
      (⟨0, (a.v i).val • q i⟩ : ClassTwoZModExtension p n W q c)).prod =
      ⟨0, ∑ i : Fin n, a.v i • q i⟩ := by
    have hsum : ∀ L : List (Fin n),
        (L.map fun i ↦ (⟨0, (a.v i).val • q i⟩ : ClassTwoZModExtension p n W q c)).prod =
          ⟨0, (L.map fun i ↦ a.v i • q i).sum⟩ := fun L ↦ by
      induction L with
      | nil => rfl
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, zero_mk_mul,
          ← Nat.cast_smul_eq_nsmul (ZMod p) (a.v i).val (q i), ZMod.natCast_zmod_val]
    rw [hsum, ← Fin.sum_univ_def]
  conv_lhs => rw [normalForm_eq a]
  rw [mul_pow_prime_of_odd hp2, coe_ofW_apply, zero_mk_pow_prime, mul_one, hprod, List.map_map]
  simp only [Function.comp_def, pow_right_comm _ _ p, gen_pow_prime, coe_ofW_apply, zero_mk_pow]
  exact hlist

/-- Membership in `℧₁(p, ⊤)` of `ClassTwoZModExtension p n W q c` for odd prime `p`. -/
theorem mem_top_agemo_one_iff_of_odd (hp2 : p ≠ 2) (x : ClassTwoZModExtension p n W q c) :
    x ∈ (⊤ : Subgroup (ClassTwoZModExtension p n W q c)).agemo p 1 ↔
      ∃ v : Fin n → ZMod p, x = ⟨0, ∑ i : Fin n, v i • q i⟩ := by
  let S : Subgroup (ClassTwoZModExtension p n W q c) :=
    { carrier := {x | ∃ v : Fin n → ZMod p, x = ⟨0, ∑ i : Fin n, v i • q i⟩}
      one_mem' := ⟨0, by simp; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by rw [zero_mk_mul]; congr 1
                         simp [add_smul, Finset.sum_add_distrib]⟩
      inv_mem' := by
        rintro _ ⟨v, rfl⟩
        refine ⟨-v, ?_⟩
        apply mul_left_cancel
          (a := (⟨0, ∑ i : Fin n, v i • q i⟩ : ClassTwoZModExtension p n W q c))
        rw [mul_inv_cancel, zero_mk_mul]
        ext i <;> simp [neg_smul, Finset.sum_neg_distrib] }
  have hS : (⊤ : Subgroup (ClassTwoZModExtension p n W q c)).agemo p 1 = S := by
    refine le_antisymm (Subgroup.agemo_le_iff.mpr fun a _ ↦ ?_) fun _ ⟨v, hv⟩ ↦ ?_
    · rw [pow_one, pow_prime_eq_of_odd hp2]; exact ⟨a.v, rfl⟩
    · rw [hv, ← pow_prime_eq_of_odd hp2 (⟨v, 0⟩ : ClassTwoZModExtension p n W q c)]
      simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1)
        (Subgroup.mem_top (⟨v, 0⟩ : ClassTwoZModExtension p n W q c))
  exact SetLike.ext_iff.mp hS x

/-- Structural specialization for `ClassTwoZModExtension` when `[G, G] = Z(G) = (vHom q c).ker`. -/
theorem isSpecialPGroup_of_commutator_eq_ker_vHom [Finite W]
    (hcomm : commutator (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker)
    (hZ : Subgroup.center (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker) :
    IsSpecialPGroup p (ClassTwoZModExtension p n W q c) ∧
      frattini (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker ∧
      Group.rank (ClassTwoZModExtension p n W q c) = n := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p (ClassTwoZModExtension p n W q c) := isPGroup
  have hfrat : frattini (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker := by
    rw [hP.frattini_eq_top_agemo_sup_commutator, hcomm]
    exact sup_eq_right.mpr (top_agemo_one_le_ker_vHom q c)
  have hsp : IsSpecialPGroup p (ClassTwoZModExtension p n W q c) :=
    isSpecialPGroup_iff.mpr ⟨hP, Or.inr ⟨hfrat.trans hcomm.symm, hcomm.trans hZ.symm⟩⟩
  have hrank : Group.rank (ClassTwoZModExtension p n W q c) = n := by
    let eQ := QuotientGroup.quotientKerEquivOfSurjective (vHom (p := p) q c)
      (vHom_surjective q c)
    have hcard_Q : Nat.card (ClassTwoZModExtension p n W q c ⧸
        frattini (ClassTwoZModExtension p n W q c)) = p ^ n := by
      rw [hfrat, Nat.card_congr eQ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hP.natCard_quotient_frattini_eq_pow_rank] at hcard_Q
    exact Nat.pow_right_injective hp.two_le hcard_Q
  exact ⟨hsp, hfrat, hrank⟩

/-- Characterization of `HasInjectivePowerMap` on `ClassTwoZModExtension` when
`[G, G] = (vHom q c).ker` and `p` is odd. -/
theorem hasInjectivePowerMap_iff_of_commutator_eq_ker_vHom (hp2 : p ≠ 2)
    (hH : IsSpecialPGroup p (ClassTwoZModExtension p n W q c))
    (hcomm : commutator (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker) :
    HasInjectivePowerMap p (ClassTwoZModExtension p n W q c) ↔
      ∀ v : Fin n → ZMod p, (∑ i : Fin n, v i • q i) = 0 → v = 0 := by
  rw [hasInjectivePowerMap_iff_forall_pow_eq_one_mem_commutator hH hp2, hcomm]
  constructor
  · intro h v hv
    have hv1 : (⟨v, 0⟩ : ClassTwoZModExtension p n W q c) ^ p = 1 := by
      rw [pow_prime_eq_of_odd hp2]; ext <;> simp [hv]
    exact mem_ker_vHom_iff.mp (h ⟨v, 0⟩ hv1)
  · intro h a ha
    rw [pow_prime_eq_of_odd hp2] at ha
    exact mem_ker_vHom_iff.mpr (h a.v (congrArg ClassTwoZModExtension.w ha))

/-- Characterization of `HasFreeCommutatorBasis` on `ClassTwoZModExtension` when
`[G, G] = Z(G) = (vHom q c).ker`. -/
theorem hasFreeCommutatorBasis_iff_of_commutator_eq_ker_vHom [Finite W]
    (hcomm : commutator (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker)
    (hZ : Subgroup.center (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker) :
    IsSpecialPGroup.HasFreeCommutatorBasis p (ClassTwoZModExtension p n W q c) ↔
      Nat.card W = p ^ n.choose 2 := by
  obtain ⟨hsp, _, hrank⟩ := isSpecialPGroup_of_commutator_eq_ker_vHom hcomm hZ
  rw [hsp.hasFreeCommutatorBasis_iff_natCard_commutator_eq, hcomm, hrank]
  have heq : ↥(vHom (p := p) q c).ker ≃ W :=
    { toFun := fun a ↦ a.1.w
      invFun := fun w ↦ ⟨⟨0, w⟩, mem_ker_vHom_iff.mpr rfl⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext
        (by ext i <;> [exact (congrFun (mem_ker_vHom_iff.mp ha) i).symm; rfl])
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]

/-- When every basis vector `Pi.single k 1` appears among `c i j` (`i < j`), the commutator
subgroup of `ClassTwoZModExtension p n (ι → ZMod p) q c` equals `(vHom q c).ker`. -/
theorem commutator_eq_ker_vHom_of_forall_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {q : Fin n → (ι → ZMod p)} {c : Fin n → Fin n → (ι → ZMod p)}
    (hgen : ∀ k : ι, ∃ i j : Fin n, i < j ∧ c i j = Pi.single k 1) :
    commutator (ClassTwoZModExtension p n (ι → ZMod p) q c) = (vHom (p := p) q c).ker := by
  classical
  let _ := Fintype.ofFinite ι
  refine le_antisymm (commutator_le_ker_vHom q c) fun a ha ↦ ?_
  have ha0 : a = ⟨0, a.w⟩ := by
    ext i <;> [exact congrFun (mem_ker_vHom_iff.mp ha) i; rfl]
  have hsingle : ∀ k : ι, (⟨0, Pi.single k 1⟩ :
      ClassTwoZModExtension p n (ι → ZMod p) q c) ∈
      commutator (ClassTwoZModExtension p n (ι → ZMod p) q c) := fun k ↦ by
    obtain ⟨i, j, hij, hcij⟩ := hgen k
    have hcomm : ⁅gen (p := p) q c i, gen (p := p) q c j⁆ ∈
        commutator (ClassTwoZModExtension p n (ι → ZMod p) q c) :=
      _root_.commutator_def (ClassTwoZModExtension p n (ι → ZMod p) q c) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rwa [commutatorElement_gen_gen (p := p) (q := q) (c := c) hij, coe_ofW_apply, hcij] at hcomm
  have hmem_sum : ∀ s : Finset ι,
      (⟨0, ∑ k ∈ s, (a.w k).val • Pi.single k (1 : ZMod p)⟩ :
        ClassTwoZModExtension p n (ι → ZMod p) q c) ∈
        commutator (ClassTwoZModExtension p n (ι → ZMod p) q c) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact one_mem _
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks]
      have hmul : (⟨0, (a.w k).val • Pi.single k (1 : ZMod p) +
          ∑ x ∈ s, (a.w x).val • Pi.single x (1 : ZMod p)⟩ :
          ClassTwoZModExtension p n (ι → ZMod p) q c) =
          (⟨0, Pi.single k 1⟩ : ClassTwoZModExtension p n (ι → ZMod p) q c) ^ (a.w k).val *
            ⟨0, ∑ x ∈ s, (a.w x).val • Pi.single x (1 : ZMod p)⟩ := by simp
      rw [hmul]; exact mul_mem (pow_mem (hsingle k) _) ih
  have hw_eq : (∑ k : ι, (a.w k).val • Pi.single k (1 : ZMod p)) = a.w := by
    ext k
    simp [Finset.sum_apply, ← Nat.cast_smul_eq_nsmul (ZMod p), Pi.single_apply]
  rw [ha0, ← hw_eq]
  exact hmem_sum Finset.univ

/-- When no nonzero `v : Fin n → ZMod p` commutes with all generators `gen q c j`, the center
of `ClassTwoZModExtension p n W q c` equals `(vHom q c).ker`. -/
theorem center_eq_ker_vHom_of_nondegenerate {q : Fin n → W} {c : Fin n → Fin n → W}
    (hnd : ∀ v : Fin n → ZMod p,
      (∀ j : Fin n, ⁅(⟨v, 0⟩ : ClassTwoZModExtension p n W q c), gen (p := p) q c j⁆ = 1) →
        v = 0) :
    Subgroup.center (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker := by
  refine le_antisymm (fun a ha ↦ mem_ker_vHom_iff.mpr (hnd a.v fun j ↦ ?_))
    (ker_vHom_le_center q c)
  have ha0 : a = ⟨a.v, 0⟩ * ⟨0, a.w⟩ := by ext i <;> simp
  have hc : ⁅a, gen (p := p) q c j⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp ha (gen (p := p) q c j)).symm
  rwa [ha0, ← mul_one (gen (p := p) q c j), TauCeti.commutatorElement_mul_mul_of_mem_center
    (zero_mk_mem_center a.w) (one_mem _)] at hc

/-- An element `⟨0, w₀⟩` (`w₀ ≠ 0`) outside the span of `q` generates an admissible amalgam
subgroup `Subgroup.zpowers ⟨0, w₀⟩` when `[G, G] = (vHom q c).ker` and `p` is odd. -/
theorem isAdmissibleAmalgamSubgroup_zpowers_zero_mk {w₀ : W} (hp2 : p ≠ 2) (hw0 : w₀ ≠ 0)
    (hcomm : commutator (ClassTwoZModExtension p n W q c) = (vHom (p := p) q c).ker)
    (hnot : ∀ v : Fin n → ZMod p, (∑ i : Fin n, v i • q i) ≠ w₀) :
    IsAdmissibleAmalgamSubgroup p
      (Subgroup.zpowers (⟨0, w₀⟩ : ClassTwoZModExtension p n W q c)) := by
  let z₀ : ClassTwoZModExtension p n W q c := ⟨0, w₀⟩
  have hz0_ne : z₀ ≠ 1 := fun h ↦ hw0 (congrArg ClassTwoZModExtension.w h)
  have hord : orderOf z₀ = p := orderOf_eq_prime (zero_mk_pow_prime w₀) hz0_ne
  refine ⟨by rw [Nat.card_zpowers, hord], Subgroup.zpowers_le.mpr (hcomm ▸
    mem_ker_vHom_iff.mpr rfl), fun hle ↦ ?_⟩
  obtain ⟨v, hv⟩ := (mem_top_agemo_one_iff_of_odd hp2 z₀).mp (hle (Subgroup.mem_zpowers z₀))
  exact hnot v (congrArg ClassTwoZModExtension.w hv).symm

end Helpers

section LiftOfPi
variable {p n : ℕ} [Fact p.Prime] {ι K : Type*} [Fintype ι] [Group K]
  (hKc : commutator K ≤ Subgroup.center K) {q : Fin n → (ι → ZMod p)}
  {c : Fin n → Fin n → (ι → ZMod p)} (y : Fin n → K) (z : ι → K)
  (hzZ : ∀ k, z k ∈ Subgroup.center K) (hzp : ∀ k, z k ^ p = 1)
  (hq : ∀ i, y i ^ p =
    ((∏ k : ι, (⟨z k, hzZ k⟩ : Subgroup.center K) ^ (q i k).val : Subgroup.center K) : K))
  (hc : ∀ i j, i < j → ⁅y i, y j⁆ =
    ((∏ k : ι, (⟨z k, hzZ k⟩ : Subgroup.center K) ^ (c i j k).val : Subgroup.center K) : K))

/-- Universal homomorphism out of `ClassTwoZModExtension p n (ι → ZMod p) q c` specified by
generator images `y : Fin n → K` and central commutator images `z : ι → K`. -/
@[expose] def liftOfPi : ClassTwoZModExtension p n (ι → ZMod p) q c →* K :=
  lift hKc y (centerAddHomOfZModPi z hzZ hzp) hq hc

/-- Definitional unfolding of `ClassTwoExt.liftOfPi`. -/
theorem liftOfPi_def (a : ClassTwoZModExtension p n (ι → ZMod p) q c) :
    liftOfPi hKc y z hzZ hzp hq hc a =
      ((List.finRange n).map fun i ↦ y i ^ (a.v i).val).prod *
        ((∏ k : ι, (⟨z k, hzZ k⟩ : Subgroup.center K) ^ (a.w k).val : Subgroup.center K) : K) :=
  lift_def hKc y (centerAddHomOfZModPi z hzZ hzp) hq hc a

/-- Evaluating `ClassTwoExt.liftOfPi` on `gen q c i`. -/
@[simp, grind =] theorem liftOfPi_gen (i : Fin n) :
    liftOfPi hKc y z hzZ hzp hq hc (gen q c i) = y i :=
  lift_gen hKc y (centerAddHomOfZModPi z hzZ hzp) hq hc i

/-- Evaluating `ClassTwoExt.liftOfPi` on `⟨0, w⟩`. -/
@[simp, grind =] theorem liftOfPi_zero_mk (w : ι → ZMod p) :
    liftOfPi hKc y z hzZ hzp hq hc ⟨0, w⟩ =
      ((∏ k : ι, (⟨z k, hzZ k⟩ : Subgroup.center K) ^ (w k).val : Subgroup.center K) : K) :=
  lift_zero_mk hKc y (centerAddHomOfZModPi z hzZ hzp) hq hc w

/-- Evaluating `ClassTwoExt.liftOfPi` on `⟨0, Pi.single k 1⟩`. -/
@[grind =] theorem liftOfPi_zero_mk_single [DecidableEq ι] (k : ι) :
    liftOfPi hKc y z hzZ hzp hq hc ⟨0, Pi.single k 1⟩ = z k := by
  rw [liftOfPi_zero_mk]; exact coe_centerAddHomOfZModPi_single z hzZ hzp k

end LiftOfPi
end ClassTwoExt

end Papers.arxiv_1607_02247
end
