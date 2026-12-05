module

public import Papers.arxiv_1607_02247.CounterexampleTheorems
public import Papers.arxiv_1607_02247.MinimumOrderGroups
public import Papers.arxiv_1607_02247.MinimumOrderH2

import PaperLib.GroupTheory.PGroup.SpecialNonCapable

/-!
# Section 5 Remarks, Subgroup Counts, Open Question, and Proof-Step Discrepancy Witness

Formalization of the remaining Section 5 results and proof-step verification for R. D. Kitture and
M. K. Yadav, *Note on Caranti's Method of Construction of Miller groups* (`arXiv:1607.02247v1`,
CC0 1.0, `main.tex`). All declarations live in
`namespace Papers.arxiv_1607_02247`.

1. **Order bounds (`SectionFiveNotes`, §5 remark)**: for any finite odd-prime
   `IsMethodOneBase p H`, `p ^ 4 ≤ Nat.card (H ⧸ commutator H)` and
   `p ^ 5 ≤ Nat.card ↥(commutator H)`; under `IsMethodTwoBase p H`,
   `p ^ 6 ≤ Nat.card ↥(commutator H)`.
2. **Admissible amalgam subgroup count & Table Column 3**: exact formula
   `(p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} +
     Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card ↥(commutator H)`, closed forms `p ^ 4` for
   `MinimumOrderH1 p` and `p ^ 4 * (p + 1)` for `MinimumOrderH2 p` and
   `CounterexampleH p`, and the concrete table counts at `p = 3, 5, 7` (`81, 625, 2401` and
   `324, 3750, 19208`).
3. **Section 5 Question**: open predicates `MethodOneQuotientQuestion.{u}` and
   `MethodTwoQuotientQuestion.{u}`, equivalence with `IsMethodOneBase` / `IsMethodTwoBase`,
   implication `to_methodTwo`, conditional constructions of non-special Miller $p$-groups from any
   Method 1 or Method 2 base, and unconditional quotient witnesses on `MinimumOrderH1 p`,
   `MinimumOrderH2 p`, and `CounterexampleH p`.
4. **Proof-step discrepancy witness**: `theoremD_proof_line520_counterexample` exhibiting
   at `p = 3`, `m = 2` on `CounterexampleH 3` that the Section 4 proof line expression
   `w ^ (p ^ (m - 2))` fails to lie in `Subgroup.center G₂`, whereas `w ^ (p ^ (m - 1))` does.

## Main declarations

* `IsMethodOneBase.pow_four_le_natCard_quotient_commutator`,
  `IsMethodOneBase.pow_five_le_natCard_commutator`,
  `IsMethodTwoBase.pow_six_le_natCard_commutator`
* `card_admissibleAmalgamSubgroup_mul_sub_one`,
  `card_admissibleAmalgamSubgroup_mul_sub_one_eq_sub`,
  `IsMethodOneBase.card_admissibleAmalgamSubgroup_mul_sub_one`,
  `natCard_admissibleAmalgamSubgroup_minimumOrderH1`,
  `natCard_admissibleAmalgamSubgroup_minimumOrderH2`,
  `natCard_admissibleAmalgamSubgroup_counterexampleH`,
  `natCard_admissibleAmalgamSubgroup_minimumOrderH1_three_five_seven`,
  `natCard_admissibleAmalgamSubgroup_minimumOrderH2_three_five_seven`
* `MethodOneQuotientQuestion`, `MethodTwoQuotientQuestion`,
  `methodOneQuotientQuestion_iff_isMethodOneBase`,
  `methodTwoQuotientQuestion_iff_isMethodTwoBase`,
  `MethodOneQuotientQuestion.to_methodTwo`,
  `MethodOneQuotientQuestion.exists_nonSpecial_isMillerGroup`,
  `MethodTwoQuotientQuestion.exists_nonSpecial_isMillerGroup`,
  `exists_quotient_isMillerGroup_minimumOrderH1`,
  `exists_quotient_isMillerGroup_minimumOrderH2`,
  `exists_quotient_isMillerGroup_counterexampleH`
* `theoremD_proof_line520_counterexample`

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0):
  * Section 4, Proof of Theorem D (`line 520`): `theoremD_proof_line520_counterexample`.
  * Section 5 remark (`lines 537–539`): `IsMethodOneBase.pow_four_le_natCard_*`,
    `IsMethodOneBase.pow_five_le_natCard_*`, `IsMethodTwoBase.pow_six_le_natCard_*`.
  * Section 5 Table Column 3 (`lines 766–778`): `card_admissibleAmalgamSubgroup_*`,
    `natCard_admissibleAmalgamSubgroup_*`.
  * Section 5 Question (`lines 783–792`): `MethodOneQuotientQuestion`,
    `MethodTwoQuotientQuestion`, `MethodOneQuotientQuestion.to_methodTwo`,
    `MethodOneQuotientQuestion.exists_nonSpecial_isMillerGroup`,
    `MethodTwoQuotientQuestion.exists_nonSpecial_isMillerGroup`,
    `exists_quotient_isMillerGroup_*`.

## Formalization notes

* Section 4, Proof of Theorem D (`main.tex:520`, `arXiv:1607.02247v1`): the proof writes
  $Z(G_1) = \langle Z(H), z \rangle = \langle Z(H), w^{p^{m-2}} \rangle \le \langle Z(H),
  w^p \rangle = Z(G_2)$ while $z = w^{p^{m-1}}$ (`main.tex:490`); at $m = 2$, $w^{p^{m-2}} = w
  \notin Z(G_2)$ (`theoremD_proof_line520_counterexample`). The theorem itself holds
  with the intended $z = w^{p^{m-1}}$ (`theoremD`).
-/

public section

namespace Papers.arxiv_1607_02247

open scoped ClassTwoExt commutatorElement IsMulCommutative

/-! ### 1. Section 5 Order Lower Bounds -/

section OrderRemarks

/-- For any finite odd-prime Method 1 base group `H`, `p ^ 4 ≤ Nat.card (H ⧸ commutator H)`. -/
theorem IsMethodOneBase.pow_four_le_natCard_quotient_commutator {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {H : Type*} [Group H] [Finite H] (h : IsMethodOneBase p H) :
    p ^ 4 ≤ Nat.card (H ⧸ commutator H) := by
  rw [h.isSpecialPGroup.commutator_eq_center_of_not_isMulCommutative h.not_isMulCommutative,
    h.isSpecialPGroup.natCard_quotient_center_eq_pow_rank h.not_isMulCommutative]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (h.four_le_rank hp2)

/-- For any finite odd-prime Method 1 base group `H`, `p ^ 5 ≤ Nat.card ↥(commutator H)`. -/
theorem IsMethodOneBase.pow_five_le_natCard_commutator {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {H : Type*} [Group H] [Finite H] (h : IsMethodOneBase p H) :
    p ^ 5 ≤ Nat.card ↥(commutator H) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp
    ((isSpecialPGroup_iff.mp h.isSpecialPGroup).1.to_subgroup (commutator H))
  have hlt : Nat.card ↥((⊤ : Subgroup H).agemo p 1) < Nat.card ↥(commutator H) :=
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.agemo_lt_commutator.le))
      fun heq ↦ h.agemo_lt_commutator.ne
        (Subgroup.eq_of_le_of_card_ge h.agemo_lt_commutator.le heq.ge)
  rw [h.natCard_agemo_eq_pow_rank hp2, hm] at hlt
  have hrank : Group.rank H < m := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  have h4 : 4 ≤ Group.rank H := h.four_le_rank hp2
  rw [hm]
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- For any finite odd-prime Method 2 base group `H`, `p ^ 6 ≤ Nat.card ↥(commutator H)`. -/
theorem IsMethodTwoBase.pow_six_le_natCard_commutator {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {H : Type*} [Group H] [Finite H] (h : IsMethodTwoBase p H) :
    p ^ 6 ≤ Nat.card ↥(commutator H) := by
  have h4 := h.toMethodOneBase.four_le_rank hp2
  have h6 : 6 ≤ (Group.rank H).choose 2 := by
    simpa [show (4 : ℕ).choose 2 = 6 by decide] using Nat.choose_le_choose 2 h4
  rw [h.natCard_commutator_eq]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos h6

end OrderRemarks

/-! ### 2. Counting Admissible Amalgam Subgroups and Table Column 3 -/

section AmalgamCounting

/-- In any finite non-abelian special $p$-group `H`, the subgroups `M` of order `p` inside `[H, H]`
and outside `℧₁(p, H)` satisfy
`(p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} +
  Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card ↥(commutator H)`. -/
theorem card_admissibleAmalgamSubgroup_mul_sub_one {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [Finite H] (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) :
    (p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} +
      Nat.card ↥((⊤ : Subgroup H).agemo p 1) = Nat.card ↥(commutator H) := by
  classical
  have hp : p.Prime := Fact.out
  let S := {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M}
  let X := {x : H // x ∈ commutator H ∧ x ∉ (⊤ : Subgroup H).agemo p 1}
  let Y := Σ M : S, {y : M.1 // y ≠ 1}
  have hfiniteSub : Finite (Subgroup H) :=
    Finite.of_injective (fun M : Subgroup H ↦ (M : Set H)) SetLike.coe_injective
  let _ : Fintype S := Fintype.ofFinite S
  let _ : ∀ M : S, Fintype M.1 := fun M ↦ Fintype.ofFinite M.1
  let eXY : X ≃ Y :=
    { toFun := fun ⟨x, hxC, hxA⟩ ↦
        let hx_ne : x ≠ 1 := fun h1 ↦ hxA (h1 ▸ Subgroup.one_mem _)
        let hord : orderOf x = p :=
          orderOf_eq_prime (hH.center_pow_prime_eq_one (hH.commutator_le_center hxC)) hx_ne
        let hM : IsAdmissibleAmalgamSubgroup p (Subgroup.zpowers x) :=
          isAdmissibleAmalgamSubgroup_iff.mpr
            ⟨(Nat.card_zpowers x).trans hord, Subgroup.zpowers_le.mpr hxC,
              fun hle ↦ hxA (hle (Subgroup.mem_zpowers x))⟩
        ⟨⟨Subgroup.zpowers x, hM⟩,
          ⟨⟨x, Subgroup.mem_zpowers x⟩, fun h ↦ hx_ne (congrArg Subtype.val h)⟩⟩
      invFun := fun ⟨⟨M, hM⟩, ⟨y, hy_ne⟩⟩ ↦
        ⟨(y : H), hM.le_commutator y.2, fun hyA ↦ by
          have hbot : (y : H) ∈ (⊥ : Subgroup H) :=
            hM.disjoint_agemo.eq_bot ▸ ⟨y.2, hyA⟩
          exact hy_ne (Subtype.ext hbot)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨M, hM⟩, ⟨⟨y, hyM⟩, hy_ne⟩⟩ ↦ by
        have hMfin : Finite M := Nat.finite_of_card_ne_zero (hM.natCard_eq.trans_ne hp.ne_zero)
        have hy_ord : orderOf y = p := orderOf_eq_prime
          (hH.center_pow_prime_eq_one (hH.commutator_le_center (hM.le_commutator hyM)))
          fun h1 ↦ hy_ne (Subtype.ext h1)
        have hsub : Subgroup.zpowers y = M := Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr hyM)
          (by rw [Nat.card_zpowers, hy_ord, hM.natCard_eq])
        have hpair : ∀ {M₁ M₂ : S}, M₁ = M₂ →
            ∀ {a : {z : M₁.1 // z ≠ 1}} {b : {z : M₂.1 // z ≠ 1}},
            (a.1 : H) = (b.1 : H) → (⟨M₁, a⟩ : Y) = ⟨M₂, b⟩ := by
          rintro M₁ M₂ rfl ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
          have : a = b := hab
          subst this
          rfl
        exact hpair (Subtype.ext hsub) rfl }
  have hcardY : Nat.card Y =
      (p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ M : S, Fintype.card {y : M.1 // y ≠ 1} = p - 1 := fun M ↦ by
      rw [Fintype.card_subtype_compl (fun y : M.1 ↦ y = 1), Fintype.card_subtype_eq (1 : M.1),
        ← Nat.card_eq_fintype_card, M.2.natCard_eq]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    exact mul_comm _ _
  let A := ((⊤ : Subgroup H).agemo p 1).subgroupOf (commutator H)
  let _ : Fintype ↥(commutator H) := Fintype.ofFinite ↥(commutator H)
  have hX_eq : Nat.card X = Fintype.card {z : commutator H // z ∉ A} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨x, hxC, hxA⟩ ↦ ⟨⟨x, hxC⟩, fun hx ↦ hxA hx⟩
        invFun := fun ⟨⟨x, hxC⟩, hxA⟩ ↦ ⟨x, hxC, fun hx ↦ hxA hx⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hA_eq : Fintype.card A = Nat.card ↥((⊤ : Subgroup H).agemo p 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hH.top_agemo_one_le_commutator hnc)).toEquiv
  have hsum : Fintype.card {z : commutator H // z ∉ A} + Fintype.card A =
      Fintype.card ↥(commutator H) := by
    have h1 := Fintype.card_subtype_compl (fun z : commutator H ↦ z ∈ A)
    have hle := Fintype.card_subtype_le (fun z : commutator H ↦ z ∈ A)
    have h2 : Fintype.card {z : commutator H // z ∈ A} = Fintype.card A :=
      Fintype.card_congr (Equiv.refl _)
    have h3 : Fintype.card {z : commutator H // ¬ z ∈ A} =
        Fintype.card {z : commutator H // z ∉ A} :=
      Fintype.card_congr (Equiv.refl _)
    rw [← h3, h1, h2, Nat.sub_add_cancel (h2 ▸ hle)]
  rw [← hcardY, ← Nat.card_congr eXY, hX_eq, ← hA_eq, Nat.card_eq_fintype_card]
  exact hsum

/-- Subtraction form of `card_admissibleAmalgamSubgroup_mul_sub_one` for a finite
non-abelian special $p$-group `H`. -/
theorem card_admissibleAmalgamSubgroup_mul_sub_one_eq_sub {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) :
    (p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} =
      Nat.card ↥(commutator H) - Nat.card ↥((⊤ : Subgroup H).agemo p 1) := by
  have h := card_admissibleAmalgamSubgroup_mul_sub_one hH hnc
  omega

/-- For any finite odd-prime Method 1 base group `H`,
`(p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} =
  Nat.card ↥(commutator H) - p ^ Group.rank H` (with `p ^ Group.rank H < Nat.card ↥(commutator H)`).
-/
theorem IsMethodOneBase.card_admissibleAmalgamSubgroup_mul_sub_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {H : Type*} [Group H] [Finite H] (h : IsMethodOneBase p H) :
    (p - 1) * Nat.card {M : Subgroup H // IsAdmissibleAmalgamSubgroup p M} =
      Nat.card ↥(commutator H) - p ^ Group.rank H := by
  rw [← h.natCard_agemo_eq_pow_rank hp2]
  exact card_admissibleAmalgamSubgroup_mul_sub_one_eq_sub h.isSpecialPGroup h.not_isMulCommutative

private lemma natCard_ker_vHom {p n m : ℕ} [Fact p.Prime] (q : Fin n → (Fin m → ZMod p))
    (c : Fin n → Fin n → (Fin m → ZMod p)) :
    Nat.card ↥(ClassTwoExt.vHom (p := p) q c).ker = p ^ m := by
  have heq : ↥(ClassTwoExt.vHom (p := p) q c).ker ≃ (Fin m → ZMod p) :=
    { toFun := fun a ↦ a.1.w
      invFun := fun w ↦ ⟨⟨0, w⟩, ClassTwoExt.mem_ker_vHom_iff.mpr rfl⟩
      left_inv := fun ⟨_, ha⟩ ↦ Subtype.ext
        (by ext i <;> [exact (congrFun (ClassTwoExt.mem_ker_vHom_iff.mp ha) i).symm;
          rfl])
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every odd prime `p`, the number of admissible amalgam subgroups of
`MinimumOrderH1 p` is `p ^ 4`. -/
theorem natCard_admissibleAmalgamSubgroup_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card {M : Subgroup (MinimumOrderH1 p) // IsAdmissibleAmalgamSubgroup p M} = p ^ 4 := by
  have hp : p.Prime := Fact.out
  have hm := (isMethodOneBase_minimumOrderH1 hp2).card_admissibleAmalgamSubgroup_mul_sub_one hp2
  have hcomm : Nat.card ↥(commutator (MinimumOrderH1 p)) = p ^ 5 := by
    rw [commutator_minimumOrderH1_eq p, natCard_ker_vHom]
  rw [hcomm, rank_minimumOrderH1 p] at hm
  have hrhs : p ^ 5 - p ^ 4 = (p - 1) * p ^ 4 := by
    have hpow5 : p ^ 5 = (p - 1) * p ^ 4 + p ^ 4 := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      calc p ^ 5 = ((p - 1) + 1) * p ^ 4 := by rw [Nat.sub_add_cancel hp1]; ring
        _ = (p - 1) * p ^ 4 + p ^ 4 := by ring
    omega
  rw [hrhs] at hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hm

private lemma mul_sub_one_eq_pow_six_sub_pow_four (p : ℕ) (hp : p.Prime) :
    p ^ 6 - p ^ 4 = (p - 1) * (p ^ 4 * (p + 1)) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow6 : p ^ 6 = (p - 1) * (p ^ 4 * (p + 1)) + p ^ 4 := by
    calc p ^ 6 = p ^ 4 * p ^ 2 := by ring
      _ = p ^ 4 * (((p - 1) + 1) ^ 2) := by rw [Nat.sub_add_cancel hp1]
      _ = (p - 1) * (p ^ 4 * ((p - 1) + 2)) + p ^ 4 := by ring
      _ = (p - 1) * (p ^ 4 * (p + 1)) + p ^ 4 := by
          rw [show (p - 1) + 2 = p + 1 by omega]
  omega

/-- For every odd prime `p`, the number of admissible amalgam subgroups of
`MinimumOrderH2 p` is `p ^ 4 * (p + 1)`. -/
theorem natCard_admissibleAmalgamSubgroup_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card {M : Subgroup (MinimumOrderH2 p) // IsAdmissibleAmalgamSubgroup p M} =
      p ^ 4 * (p + 1) := by
  have hp : p.Prime := Fact.out
  have hm := (isMethodOneBase_minimumOrderH2 hp2).card_admissibleAmalgamSubgroup_mul_sub_one hp2
  have hcomm : Nat.card ↥(commutator (MinimumOrderH2 p)) = p ^ 6 := by
    rw [commutator_minimumOrderH2_eq p, natCard_ker_vHom]
  rw [hcomm, rank_minimumOrderH2 p, mul_sub_one_eq_pow_six_sub_pow_four p hp] at hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hm

/-- For every odd prime `p`, the number of admissible amalgam subgroups of
`CounterexampleH p` is `p ^ 4 * (p + 1)`. -/
theorem natCard_admissibleAmalgamSubgroup_counterexampleH {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card {M : Subgroup (CounterexampleH p) // IsAdmissibleAmalgamSubgroup p M} =
      p ^ 4 * (p + 1) := by
  have hp : p.Prime := Fact.out
  have hm := (isMethodOneBase_counterexampleH hp2).card_admissibleAmalgamSubgroup_mul_sub_one hp2
  have hcomm : Nat.card ↥(commutator (CounterexampleH p)) = p ^ 6 := by
    rw [commutator_counterexampleH_eq p, natCard_ker_vHom]
  rw [hcomm, rank_counterexampleH p, mul_sub_one_eq_pow_six_sub_pow_four p hp] at hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hm

/-- Table Column 3 entries for `MinimumOrderH1` at `p = 3, 5, 7`: `81`, `625`, `2401`. -/
theorem natCard_admissibleAmalgamSubgroup_minimumOrderH1_three_five_seven :
    (let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH1 3) // IsAdmissibleAmalgamSubgroup 3 M} = 81) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH1 5) // IsAdmissibleAmalgamSubgroup 5 M} = 625) ∧
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH1 7) // IsAdmissibleAmalgamSubgroup 7 M} = 2401) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH1 3 ⟨by decide⟩ (by decide)).trans
      (by decide)
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH1 5 ⟨by decide⟩ (by decide)).trans
      (by decide)
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH1 7 ⟨by decide⟩ (by decide)).trans
      (by decide)

/-- Table Column 3 entries for `MinimumOrderH2` at `p = 3, 5, 7`: `324`, `3750`, `19208`.
-/
theorem natCard_admissibleAmalgamSubgroup_minimumOrderH2_three_five_seven :
    (let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH2 3) // IsAdmissibleAmalgamSubgroup 3 M} = 324) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH2 5) // IsAdmissibleAmalgamSubgroup 5 M} = 3750) ∧
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
     Nat.card {M : Subgroup (MinimumOrderH2 7) // IsAdmissibleAmalgamSubgroup 7 M} = 19208) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH2 3 ⟨by decide⟩ (by decide)).trans
      (by decide)
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH2 5 ⟨by decide⟩ (by decide)).trans
      (by decide)
  · dsimp only
    exact (@natCard_admissibleAmalgamSubgroup_minimumOrderH2 7 ⟨by decide⟩ (by decide)).trans
      (by decide)

end AmalgamCounting

/-! ### 3. Section 5 Open Question and Conditional / Unconditional Constructions -/

section OpenQuestion

/-- Open question from Section 5 (Method 1 hypotheses): for an odd prime `p`, does every finite
special Miller $p$-group `H` satisfying `|H / [H, H]| = |℧₁(p, H)|` and `℧₁(p, H) < [H, H]` admit
a subgroup `M ≤ [H, H]` of order `p` not contained in `℧₁(p, H)` such that `H ⧸ M` is a special
Miller $p$-group? -/
@[expose] def MethodOneQuotientQuestion.{u} (p : ℕ) : Prop :=
  p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
    Group.IsMillerGroup H →
    Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
    (⊤ : Subgroup H).agemo p 1 < commutator H →
    ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
      let _ := hM.normal_of_isSpecialPGroup hH
      IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)

/-- Definitional unfolding of `MethodOneQuotientQuestion`. -/
theorem methodOneQuotientQuestion_def.{u} (p : ℕ) :
    MethodOneQuotientQuestion.{u} p =
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
        Group.IsMillerGroup H →
        Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
        (⊤ : Subgroup H).agemo p 1 < commutator H →
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup hH
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := rfl

/-- Characterization of `MethodOneQuotientQuestion`. -/
@[simp, grind =] theorem methodOneQuotientQuestion_iff.{u} {p : ℕ} :
    MethodOneQuotientQuestion.{u} p ↔
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
        Group.IsMillerGroup H →
        Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
        (⊤ : Subgroup H).agemo p 1 < commutator H →
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup hH
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := Iff.rfl

/-- Equivalence between `MethodOneQuotientQuestion` and quantification over
`IsMethodOneBase p H`. -/
theorem methodOneQuotientQuestion_iff_isMethodOneBase.{u} (p : ℕ) :
    MethodOneQuotientQuestion.{u} p ↔
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (h : IsMethodOneBase p H),
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup h.isSpecialPGroup
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := by
  rw [methodOneQuotientQuestion_iff]
  refine ⟨fun hQ hp hp2 H _ _ h ↦ ?_, fun hQ hp hp2 H _ _ hH hMcard heq hag ↦ ?_⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    have hcard := (hasInjectivePowerMap_iff_natCard_agemo_eq h.isSpecialPGroup hp2).mp
      h.hasInjectivePowerMap
    exact hQ hp hp2 H h.isSpecialPGroup h.isMillerGroup hcard.symm h.agemo_lt_commutator
  · let _ : Fact p.Prime := ⟨hp⟩
    have hinj := (hasInjectivePowerMap_iff_natCard_agemo_eq hH hp2).mpr heq.symm
    exact hQ hp hp2 H ⟨hH, hMcard, hinj, hag⟩

/-- Open question from Section 5 (Method 2 hypotheses): under the additional condition `(III)`
(`IsSpecialPGroup.HasFreeCommutatorBasis p H`), does every such `H` admit an admissible subgroup
`M` whose quotient `H ⧸ M` is a special Miller $p$-group? -/
@[expose] def MethodTwoQuotientQuestion.{u} (p : ℕ) : Prop :=
  p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
    Group.IsMillerGroup H →
    Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
    (⊤ : Subgroup H).agemo p 1 < commutator H →
    IsSpecialPGroup.HasFreeCommutatorBasis p H →
    ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
      let _ := hM.normal_of_isSpecialPGroup hH
      IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)

/-- Definitional unfolding of `MethodTwoQuotientQuestion`. -/
theorem methodTwoQuotientQuestion_def.{u} (p : ℕ) :
    MethodTwoQuotientQuestion.{u} p =
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
        Group.IsMillerGroup H →
        Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
        (⊤ : Subgroup H).agemo p 1 < commutator H →
        IsSpecialPGroup.HasFreeCommutatorBasis p H →
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup hH
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := rfl

/-- Characterization of `MethodTwoQuotientQuestion`. -/
@[simp, grind =] theorem methodTwoQuotientQuestion_iff.{u} {p : ℕ} :
    MethodTwoQuotientQuestion.{u} p ↔
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (hH : IsSpecialPGroup p H),
        Group.IsMillerGroup H →
        Nat.card (H ⧸ commutator H) = Nat.card ↥((⊤ : Subgroup H).agemo p 1) →
        (⊤ : Subgroup H).agemo p 1 < commutator H →
        IsSpecialPGroup.HasFreeCommutatorBasis p H →
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup hH
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := Iff.rfl

/-- Equivalence between `MethodTwoQuotientQuestion` and quantification over
`IsMethodTwoBase p H`. -/
theorem methodTwoQuotientQuestion_iff_isMethodTwoBase.{u} (p : ℕ) :
    MethodTwoQuotientQuestion.{u} p ↔
      (p.Prime → p ≠ 2 → ∀ (H : Type u) [Group H] [Finite H] (h : IsMethodTwoBase p H),
        ∃ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M),
          let _ := hM.normal_of_isSpecialPGroup h.toMethodOneBase.isSpecialPGroup
          IsSpecialPGroup p (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) := by
  rw [methodTwoQuotientQuestion_iff]
  refine ⟨fun hQ hp hp2 H _ _ h ↦ ?_, fun hQ hp hp2 H _ _ hH hMcard heq hag hfree ↦ ?_⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    have hcard := (hasInjectivePowerMap_iff_natCard_agemo_eq
      h.toMethodOneBase.isSpecialPGroup hp2).mp h.toMethodOneBase.hasInjectivePowerMap
    exact hQ hp hp2 H h.toMethodOneBase.isSpecialPGroup h.toMethodOneBase.isMillerGroup hcard.symm
      h.toMethodOneBase.agemo_lt_commutator h.hasFreeCommutatorBasis
  · let _ : Fact p.Prime := ⟨hp⟩
    have hinj := (hasInjectivePowerMap_iff_natCard_agemo_eq hH hp2).mpr heq.symm
    exact hQ hp hp2 H ⟨⟨hH, hMcard, hinj, hag⟩, hfree⟩

/-- An affirmative answer to the Method 1 quotient question yields an affirmative answer to the
Method 2 quotient question. -/
theorem MethodOneQuotientQuestion.to_methodTwo.{u} {p : ℕ}
    (h : MethodOneQuotientQuestion.{u} p) : MethodTwoQuotientQuestion.{u} p :=
  fun hp hp2 H _ _ hH hMcard heq hag _ ↦ h hp hp2 H hH hMcard heq hag

private lemma exists_inj_zmodPow_of_card_eq_prime {M : Type*} [Group M] {p : ℕ} [Fact p.Prime]
    (hMcard : Nat.card M = p) (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : M →* Multiplicative (ZMod (p ^ n)), Function.Injective θ := by
  have hp : p.Prime := Fact.out
  have hMfin : Finite M := Nat.finite_of_card_ne_zero (hMcard ▸ hp.ne_zero)
  have hMcyc : IsCyclic M := isCyclic_of_prime_card hMcard
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := M)
  have hord : orderOf x = p := (orderOf_eq_card_of_forall_mem_zpowers hx).trans hMcard
  have hxp : x ^ p = 1 := hord ▸ pow_orderOf_eq_one x
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : Multiplicative (ZMod p) →* M :=
    { toFun := fun a ↦ x ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add]
        conv_rhs => rw [← pow_add, ← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) p,
          pow_add, pow_mul, hxp, one_pow, mul_one] }
  let e : Multiplicative (ZMod p) ≃* M := MulEquiv.ofBijective f ⟨fun a b hab ↦ by
    have hmod := pow_eq_pow_iff_modEq.mp hab
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)]
      at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod), fun y ↦ by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx y)
    refine ⟨Multiplicative.ofAdd (j : ZMod p), ?_⟩
    have hxp' : x ^ (p : ℤ) = 1 := by rw [zpow_natCast, hxp]
    change x ^ (j : ZMod p).val = x ^ j
    rw [← zpow_natCast, ZMod.val_intCast]
    conv_rhs => rw [← Int.mul_ediv_add_emod j (p : ℤ), zpow_add, zpow_mul, hxp', one_zpow, one_mul]⟩
  have hpn : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  let g : Multiplicative (ZMod p) →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((p ^ (n - 1) * a.toAdd.val : ℕ) : ZMod (p ^ n))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul, ZMod.val_add]
        simpa [ZMod.natCast_self] using show ((p ^ (n - 1) * ((a.toAdd.val + b.toAdd.val) % p) :
            ℕ) : ZMod (p ^ n)) + ((p ^ n * ((a.toAdd.val + b.toAdd.val) / p) : ℕ) : ZMod (p ^ n)) =
            ((p ^ (n - 1) * a.toAdd.val : ℕ) : ZMod (p ^ n)) +
              ((p ^ (n - 1) * b.toAdd.val : ℕ) : ZMod (p ^ n)) by
          rw [← Nat.cast_add, ← Nat.cast_add, hpn, mul_assoc, ← mul_add,
            Nat.mod_add_div (a.toAdd.val + b.toAdd.val) p, mul_add] }
  refine ⟨g.comp e.symm.toMonoidHom, fun y₁ y₂ heq ↦ e.symm.injective ?_⟩
  have h0 := congrArg (fun z : Multiplicative (ZMod (p ^ n)) ↦ z.toAdd.val) heq
  change ((p ^ (n - 1) * (e.symm y₁).toAdd.val : ℕ) : ZMod (p ^ n)).val =
    ((p ^ (n - 1) * (e.symm y₂).toAdd.val : ℕ) : ZMod (p ^ n)).val at h0
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hpn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos _)),
    Nat.mod_eq_of_lt (hpn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos _))] at h0
  exact Multiplicative.toAdd.injective
    (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (n - 1)) h0))

/-- Conditional Method 1 construction from `MethodOneQuotientQuestion`: given an affirmative
answer `hQ`, every finite odd-prime `IsMethodOneBase p H` produces a non-special Miller $p$-group
`G₁` of order `p * Nat.card H`. -/
theorem MethodOneQuotientQuestion.exists_nonSpecial_isMillerGroup.{u} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hQ : MethodOneQuotientQuestion.{u} p)
    {H : Type u} [Group H] [Finite H] (hH : IsMethodOneBase p H) :
    ∃ (M : Subgroup H) (_ : IsAdmissibleAmalgamSubgroup p M)
      (θ : M →* Multiplicative (ZMod (p ^ 2))),
      Function.Injective θ ∧
        let G₁ := Group.AmalgamatedSemidirect (1 : Multiplicative (ZMod (p ^ 2)) →* MulAut H) θ
        IsPGroup p G₁ ∧ ¬ IsSpecialPGroup p G₁ ∧ Nat.card G₁ = p * Nat.card H ∧
          Group.IsMillerGroup G₁ := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM, hQsp, hQmil⟩ := (methodOneQuotientQuestion_iff_isMethodOneBase p).mp hQ hp hp2 H hH
  obtain ⟨θ, hθ⟩ := exists_inj_zmodPow_of_card_eq_prime hM.natCard_eq 2 (by decide)
  let K := Multiplicative (ZMod (p ^ 2))
  let ψ : K →* MulAut H := 1
  have hKcard : Nat.card K = p ^ 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ 2))
  have hKp : IsPGroup p K := IsPGroup.of_card hKcard
  have hfix : ∀ (k : K) (m : M), ψ k (m : H) = m := fun _ _ ↦ rfl
  have hM_inv := amalgamated_hM_inv_of_fix ψ hfix
  have h_compat₁ := amalgamated_compat₁_of_central
    (hM.le_center_of_isSpecialPGroup hH.isSpecialPGroup) ψ θ (fun _ ↦ rfl)
  have h_compat₂ := amalgamated_compat₂_of_comm ψ θ hfix hM_inv
  have hcard : Nat.card (Group.AmalgamatedSemidirect ψ θ) = p * Nat.card H := by
    have hmul := Group.AmalgamatedSemidirect.natCard_mul_natCard ψ θ hM_inv h_compat₁ h_compat₂
    rw [hM.natCard_eq, hKcard] at hmul
    exact mul_right_cancel₀ hp.ne_zero (hmul.trans (by ring))
  obtain ⟨hnsp, hmil⟩ := theoremC_external hp2 hH hKcard hM θ hθ hQsp hQmil
  exact ⟨M, hM, θ, hθ, Group.AmalgamatedSemidirect.isPGroup ψ θ
    (isSpecialPGroup_iff.mp hH.isSpecialPGroup).1 hKp, hnsp, hcard, hmil⟩

/-- Conditional Method 2 construction from `MethodTwoQuotientQuestion`: given an affirmative
answer `hQ`, every finite odd-prime `IsMethodTwoBase p H` and integer `m ≥ 2` produce a non-special
Miller $p$-group `G₂` of order `p ^ m * Nat.card H`. -/
theorem MethodTwoQuotientQuestion.exists_nonSpecial_isMillerGroup.{u} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hQ : MethodTwoQuotientQuestion.{u} p)
    {H : Type u} [Group H] [Finite H] (hH : IsMethodTwoBase p H) {m : ℕ} (hm : 2 ≤ m) :
    let K := Multiplicative (ZMod (p ^ (m + 1)))
    ∃ (M : Subgroup H) (_ : IsAdmissibleAmalgamSubgroup p M)
      (ψ : K →* MulAut H) (θ : M →* K),
      Function.Injective θ ∧
        ψ (Multiplicative.ofAdd 1) ∈ MulAut.centralAutSubgroup H ∧
        ψ (Multiplicative.ofAdd 1) ∉ MulAut.innerAut H ∧
        let G₂ := Group.AmalgamatedSemidirect ψ θ
        IsPGroup p G₂ ∧ ¬ IsSpecialPGroup p G₂ ∧ Nat.card G₂ = p ^ m * Nat.card H ∧
          Group.IsMillerGroup G₂ := by
  have hp : p.Prime := Fact.out
  have hHsp := hH.toMethodOneBase.isSpecialPGroup
  have hHp : IsPGroup p H := (isSpecialPGroup_iff.mp hHsp).1
  obtain ⟨M, hM, hQsp, hQmil⟩ := (methodTwoQuotientQuestion_iff_isMethodTwoBase p).mp hQ hp hp2 H hH
  obtain ⟨γ, hγ_cent, hγ_ninn⟩ :=
    hH.toMethodOneBase.isMillerGroup.exists_centralAutSubgroup_notMem_innerAut hp2 hHp
  have hγ_p : γ ^ p = 1 := pow_prime_eq_one_of_mem_centralAutSubgroup hHsp
    hH.toMethodOneBase.not_isMulCommutative hγ_cent
  have hγ_pm : γ ^ (p ^ (m + 1)) = 1 := by
    rw [pow_succ', pow_mul, hγ_p, one_pow]
  let K := Multiplicative (ZMod (p ^ (m + 1)))
  have hKcard : Nat.card K = p ^ (m + 1) :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ (m + 1)))
  have hKp : IsPGroup p K := IsPGroup.of_card hKcard
  let ψ : K →* MulAut H :=
    { toFun := fun k ↦ γ ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add]
        conv_rhs => rw [← pow_add, ← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) (p ^ (m + 1)),
          pow_add, pow_mul, hγ_pm, one_pow, mul_one] }
  have hψ1 : ψ (Multiplicative.ofAdd 1) = γ := by
    change γ ^ (1 : ZMod (p ^ (m + 1))).val = γ
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega)), pow_one]
  obtain ⟨θ, hθ⟩ := exists_inj_zmodPow_of_card_eq_prime hM.natCard_eq (m + 1) (by omega)
  let w₀ : K := Multiplicative.ofAdd 1
  have hwgen : Subgroup.zpowers w₀ = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro k
    have hk : k = w₀ ^ k.toAdd.val := Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    exact hk ▸ pow_mem (Subgroup.mem_zpowers w₀) _
  have hfix : ∀ (k : K) (x : M), ψ k (x : H) = x := fun k x ↦ by
    have hgx : γ (x : H) = x :=
      MulAut.centralAutSubgroup_eqOn_commutator hγ_cent (hM.le_commutator x.2)
    change (γ ^ k.toAdd.val) (x : H) = x
    induction k.toAdd.val with
    | zero => simp | succ n ihn => rw [pow_succ', MulAut.mul_apply, ihn, hgx]
  have hψθ : ∀ x : M, ψ (θ x) = 1 := fun x ↦ by
    have hMfin : Finite M := Nat.finite_of_card_ne_zero (hM.natCard_eq ▸ hp.ne_zero)
    have hxp : (θ x) ^ p = 1 := by
      rw [← map_pow, show x ^ p = 1 from by rw [← hM.natCard_eq]; exact pow_card_eq_one', map_one]
    have h0 := congrArg Multiplicative.toAdd hxp
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (θ x).toAdd,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp
      (dvd_trans (dvd_of_eq (pow_succ' p m).symm) h0)
    change γ ^ (θ x).toAdd.val = 1
    rw [ht, show m = (m - 1) + 1 by omega, pow_succ', mul_assoc, pow_mul, hγ_p, one_pow]
  have hM_inv := amalgamated_hM_inv_of_fix ψ hfix
  have h_compat₁ := amalgamated_compat₁_of_central
    (hM.le_center_of_isSpecialPGroup hHsp) ψ θ hψθ
  have h_compat₂ := amalgamated_compat₂_of_comm ψ θ hfix hM_inv
  have hcard : Nat.card (Group.AmalgamatedSemidirect ψ θ) = p ^ m * Nat.card H := by
    have hmul := Group.AmalgamatedSemidirect.natCard_mul_natCard ψ θ hM_inv h_compat₁ h_compat₂
    rw [hM.natCard_eq, hKcard] at hmul
    exact mul_right_cancel₀ hp.ne_zero (hmul.trans (by rw [pow_succ]; ring))
  have hK_gt : p ^ 2 < Nat.card K := by
    rw [hKcard]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨hnsp, hmil⟩ := theoremD_external hp2 hH hKp hK_gt hM ψ θ hθ w₀ hwgen
    (hψ1 ▸ hγ_cent) (hψ1 ▸ hγ_ninn) hQsp hQmil
  exact ⟨M, hM, ψ, θ, hθ, hψ1 ▸ hγ_cent, hψ1 ▸ hγ_ninn,
    Group.AmalgamatedSemidirect.isPGroup ψ θ hHp hKp, hnsp, hcard, hmil⟩

/-- Unconditional affirmative quotient witness on `MinimumOrderH1 p` (odd prime `p`). -/
theorem exists_quotient_isMillerGroup_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (M : Subgroup (MinimumOrderH1 p)) (hM : IsAdmissibleAmalgamSubgroup p M),
      let _ := hM.normal_of_isSpecialPGroup (isSpecialPGroup_minimumOrderH1 p)
      IsSpecialPGroup p (MinimumOrderH1 p ⧸ M) ∧ Group.IsMillerGroup (MinimumOrderH1 p ⧸ M) :=
  ⟨h1CommABSubgroup p, isAdmissibleAmalgamSubgroup_h1CommABSubgroup hp2,
    isSpecialPGroup_quotient_h1CommABSubgroup p, isMillerGroup_quotient_h1CommABSubgroup hp2⟩

/-- Unconditional affirmative quotient witness on `MinimumOrderH2 p` (odd prime `p`). -/
theorem exists_quotient_isMillerGroup_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (M : Subgroup (MinimumOrderH2 p)) (hM : IsAdmissibleAmalgamSubgroup p M),
      let _ := hM.normal_of_isSpecialPGroup (isSpecialPGroup_minimumOrderH2 p)
      IsSpecialPGroup p (MinimumOrderH2 p ⧸ M) ∧ Group.IsMillerGroup (MinimumOrderH2 p ⧸ M) :=
  ⟨h2CommABSubgroup p, isAdmissibleAmalgamSubgroup_h2CommABSubgroup hp2,
    isSpecialPGroup_quotient_h2CommABSubgroup p, isMillerGroup_quotient_h2CommABSubgroup hp2⟩

/-- Unconditional affirmative quotient witness on `CounterexampleH p` (odd prime `p`). -/
theorem exists_quotient_isMillerGroup_counterexampleH {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (M : Subgroup (CounterexampleH p)) (hM : IsAdmissibleAmalgamSubgroup p M),
      let _ := hM.normal_of_isSpecialPGroup (isSpecialPGroup_counterexampleH p)
      IsSpecialPGroup p (CounterexampleH p ⧸ M) ∧ Group.IsMillerGroup (CounterexampleH p ⧸ M) :=
  ⟨commABSubgroup p, isAdmissibleAmalgamSubgroup_commABSubgroup hp2,
    isSpecialPGroup_counterexampleHAB p, isMillerGroup_counterexampleHAB hp2⟩

end OpenQuestion

/-! ### 4. Proof-Step Witness for Section 4 Theorem D Proof -/

section TheoremDErratum

/-- Counterexample witnessing the exponent typo `w ^ (p ^ (m - 2))` in the Section 4 proof of
Theorem D (`main.tex:520`, `arXiv:1607.02247v1`): at `p = 3`, `m = 2`, on `CounterexampleH 3`
amalgamated with `Multiplicative (ZMod 27)` over `commABSubgroup 3` under `counterexamplePsi 3`,
all hypotheses of Theorem D hold, yet `w ^ (3 ^ (2 - 2)) ∉ Subgroup.center G₂` (and
`⟨Z(H₂), w ^ (3 ^ (2 - 2))⟩ ≰ Subgroup.center G₂`), while the intended `w ^ (3 ^ (2 - 1))`
lies in `Subgroup.center G₂` and generates a subgroup whose join with `Z(H₂)` lies in
`Subgroup.center G₂`. -/
theorem theoremD_proof_line520_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let H := CounterexampleH 3
    let K := Multiplicative (ZMod (3 ^ 3))
    let ψ := counterexamplePsi 3
    let M := commABSubgroup 3
    ∃ (θ : M →* K), Function.Injective θ ∧
      let G₂ := Group.AmalgamatedSemidirect ψ θ
      let H₂ := (Group.AmalgamatedSemidirect.inl ψ θ).range
      let K₂ := (Group.AmalgamatedSemidirect.inr ψ θ).range
      let M₂ := M.map (Group.AmalgamatedSemidirect.inl ψ θ)
      let w : G₂ := Group.AmalgamatedSemidirect.inr ψ θ (Multiplicative.ofAdd 1)
      Subgroup.IsInternalAmalgamatedSemidirect H₂ K₂ M₂ ∧
        IsMethodTwoBase 3 H₂ ∧ IsPGroup 3 K₂ ∧ IsCyclic K₂ ∧
        3 ^ 2 < Nat.card K₂ ∧ Nat.card K₂ = 3 ^ (2 + 1) ∧
        IsAdmissibleAmalgamSubgroup 3 (M₂.subgroupOf H₂) ∧
        Subgroup.zpowers w = K₂ ∧
        (∃ (hwK : w ∈ K₂) (h_int : Subgroup.IsInternalAmalgamatedSemidirect H₂ K₂ M₂),
          h_int.conjAutHom ⟨w, hwK⟩ ∈ MulAut.centralAutSubgroup H₂ ∧
          h_int.conjAutHom ⟨w, hwK⟩ ∉ MulAut.innerAut H₂) ∧
        (let _ := (isAdmissibleAmalgamSubgroup_commABSubgroup (p := 3)
            (by decide)).normal_of_isSpecialPGroup (isSpecialPGroup_counterexampleH 3);
          IsSpecialPGroup 3 (H ⧸ M) ∧ Group.IsMillerGroup (H ⧸ M)) ∧
        w ^ (3 ^ (2 - 2)) ∉ Subgroup.center G₂ ∧
        ¬ ((Subgroup.center H₂).map H₂.subtype ⊔ Subgroup.zpowers (w ^ (3 ^ (2 - 2))) ≤
            Subgroup.center G₂) ∧
        w ^ (3 ^ (2 - 1)) ∈ Subgroup.center G₂ ∧
        ((Subgroup.center H₂).map H₂.subtype ⊔ Subgroup.zpowers (w ^ (3 ^ (2 - 1))) ≤
            Subgroup.center G₂) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let H := CounterexampleH 3
  let K := Multiplicative (ZMod (3 ^ 3))
  let ψ := counterexamplePsi 3
  let M := commABSubgroup 3
  have hM : IsAdmissibleAmalgamSubgroup 3 M :=
    isAdmissibleAmalgamSubgroup_commABSubgroup (by decide)
  have hHsp : IsSpecialPGroup 3 H := isSpecialPGroup_counterexampleH 3
  have hH2 : IsMethodTwoBase 3 H := isMethodTwoBase_counterexampleH (by decide)
  obtain ⟨θ, hθ⟩ := exists_inj_zmodPow_of_card_eq_prime hM.natCard_eq 3 (by decide)
  have hgp : counterexampleGamma 3 ^ 3 = 1 :=
    pow_prime_eq_one_of_mem_centralAutSubgroup hHsp (not_isMulCommutative_counterexampleH 3)
      (counterexampleGamma_mem_centralAutSubgroup 3)
  have hfix : ∀ (k : K) (x : M), ψ k (x : H) = x := fun k x ↦ by
    have hgam : counterexampleGamma 3 (x : H) = x :=
      MulAut.centralAutSubgroup_eqOn_commutator (counterexampleGamma_mem_centralAutSubgroup 3)
        (hM.le_commutator x.2)
    rw [counterexamplePsi_apply]
    induction k.toAdd.val with
    | zero => simp | succ n ihn => rw [pow_succ', MulAut.mul_apply, ihn, hgam]
  have hψθ : ∀ x : M, ψ (θ x) = 1 := fun x ↦ by
    have hMfin : Finite M := Nat.finite_of_card_ne_zero (by rw [hM.natCard_eq]; decide)
    have hxp : (θ x) ^ 3 = 1 := by
      have hx3 : x ^ Nat.card M = 1 := pow_card_eq_one'
      rw [hM.natCard_eq] at hx3
      rw [← map_pow, hx3, map_one]
    have h0 := congrArg Multiplicative.toAdd hxp
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (θ x).toAdd,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      (dvd_trans (dvd_of_eq (by decide : 3 * 3 ^ 2 = 3 ^ 3)) h0)
    rw [counterexamplePsi_apply, ht, sq, mul_assoc, pow_mul, hgp, one_pow]
  have hM_inv := amalgamated_hM_inv_of_fix ψ hfix
  have h_compat₁ := amalgamated_compat₁_of_central (hM.le_center_of_isSpecialPGroup hHsp) ψ θ hψθ
  have h_compat₂ := amalgamated_compat₂_of_comm ψ θ hfix hM_inv
  have h_int := Group.AmalgamatedSemidirect.isInternalAmalgamatedSemidirect ψ θ
    hM_inv h_compat₁ h_compat₂
  have hinl := Group.AmalgamatedSemidirect.inl_injective ψ θ hM_inv h_compat₁ h_compat₂ hθ
  have hinr := Group.AmalgamatedSemidirect.inr_injective ψ θ hM_inv h_compat₁ h_compat₂
  let H₂ := (Group.AmalgamatedSemidirect.inl ψ θ).range
  let K₂ := (Group.AmalgamatedSemidirect.inr ψ θ).range
  let M₂ := M.map (Group.AmalgamatedSemidirect.inl ψ θ)
  let eL : H ≃* H₂ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inl ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinl (congrArg Subtype.val hab), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let eR : K ≃* K₂ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inr ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinr (congrArg Subtype.val hab), fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hH2' : IsMethodTwoBase 3 H₂ := isMethodTwoBase_of_mulEquiv hH2 eL
  have hKcard : Nat.card K = 3 ^ (2 + 1) :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (3 ^ 3))
  have hK₂card : Nat.card K₂ = 3 ^ (2 + 1) := (Nat.card_congr eR.toEquiv).symm.trans hKcard
  have hK₂_gt : 3 ^ 2 < Nat.card ↥K₂ := by rw [hK₂card]; decide
  have hK₂p : IsPGroup 3 K₂ := IsPGroup.of_card hK₂card
  have hK₂cyc : IsCyclic K₂ := eR.isCyclic.mp inferInstance
  have hM_map_eq : M.map eL.toMonoidHom = M₂.subgroupOf H₂ := by
    ext ⟨z, hz⟩
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, M₂, eL]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, congrArg Subtype.val heq⟩,
      fun ⟨x, hx, hz'⟩ ↦ ⟨x, hx, Subtype.ext hz'⟩⟩
  have hM₂ : IsAdmissibleAmalgamSubgroup 3 (M₂.subgroupOf H₂) :=
    hM_map_eq ▸ isAdmissibleAmalgamSubgroup_map_mulEquiv hM eL
  let w₀ : K := Multiplicative.ofAdd 1
  let w : Group.AmalgamatedSemidirect ψ θ := Group.AmalgamatedSemidirect.inr ψ θ w₀
  have hwK : w ∈ K₂ := ⟨w₀, rfl⟩
  have hwgen : Subgroup.zpowers w = K₂ := by
    refine le_antisymm (Subgroup.zpowers_le.mpr hwK) ?_
    rintro _ ⟨k, rfl⟩
    have hk : k = w₀ ^ k.toAdd.val := Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    rw [hk, map_pow]; exact pow_mem (Subgroup.mem_zpowers w) _
  have hψw₀ : ψ w₀ = counterexampleGamma 3 := by
    rw [counterexamplePsi_apply, toAdd_ofAdd, ← Nat.cast_one, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by decide : 1 < 3 ^ 3), pow_one]
  have hconj : h_int.conjAutHom ⟨w, hwK⟩ = MulAut.congr eL (counterexampleGamma 3) := by
    apply MulEquiv.ext; intro y; obtain ⟨x, rfl⟩ := eL.surjective y; apply Subtype.ext
    rw [h_int.coe_conjAutHom_apply, MulAut.congr_apply, MulEquiv.trans_apply,
      MulEquiv.trans_apply, eL.symm_apply_apply]
    change w * Group.AmalgamatedSemidirect.inl ψ θ x * w⁻¹ =
      Group.AmalgamatedSemidirect.inl ψ θ (counterexampleGamma 3 x)
    rw [Group.AmalgamatedSemidirect.conj_inr_inl, hψw₀]
  have hw_cent : h_int.conjAutHom ⟨w, hwK⟩ ∈ MulAut.centralAutSubgroup H₂ := by
    rw [hconj, mulAut_congr_mem_centralAutSubgroup_iff]
    exact counterexampleGamma_mem_centralAutSubgroup 3
  have hw_ninn : h_int.conjAutHom ⟨w, hwK⟩ ∉ MulAut.innerAut H₂ := by
    rw [hconj, mulAut_congr_mem_innerAut_iff]; exact counterexampleGamma_notMem_innerAut 3
  have hw_not_Z : w ^ (3 ^ (2 - 2)) ∉ Subgroup.center (Group.AmalgamatedSemidirect ψ θ) := by
    rw [show 3 ^ (2 - 2) = 1 by decide, pow_one]
    intro hwZ
    have hc : w * Group.AmalgamatedSemidirect.inl ψ θ (genA 3) * w⁻¹ =
        Group.AmalgamatedSemidirect.inl ψ θ (genA 3) := by
      rw [← Subgroup.mem_center_iff.mp hwZ _, mul_inv_cancel_right]
    rw [Group.AmalgamatedSemidirect.conj_inr_inl, hψw₀, counterexampleGamma_genA, map_mul] at hc
    have hdp : genD 3 ^ 3 = 1 := hinl <| by
      rw [map_one]
      exact mul_left_cancel (hc.trans (mul_one _).symm)
    have hw4 := congrFun (congrArg Group.ClassTwoZModExtension.w hdp) 4
    rw [genD_pow_prime_eq, commutatorElement_genB_genD] at hw4
    simp at hw4
  have hstr := by
    have : Finite H₂ := Finite.of_equiv H eL.toEquiv
    have hM₂_sub := (isAdmissibleAmalgamSubgroup_subgroupOf_iff h_int.le_left).mp hM₂
    exact methodTwo_structure h_int hH2'.toMethodOneBase.isSpecialPGroup
      hH2'.toMethodOneBase.not_isMulCommutative hK₂p hK₂_gt hM₂_sub.1 hM₂_sub.2.1
      ⟨w, hwK⟩ hwgen hw_cent hw_ninn
  have hw_p_Z : w ^ (3 ^ (2 - 1)) ∈ Subgroup.center (Group.AmalgamatedSemidirect ψ θ) := by
    simpa [show 3 ^ (2 - 1) = 3 by decide] using hstr.2.2.2.2.1
  have hZ_join : (Subgroup.center H₂).map H₂.subtype ⊔ Subgroup.zpowers (w ^ (3 ^ (2 - 1))) ≤
      Subgroup.center (Group.AmalgamatedSemidirect ψ θ) := by
    rw [show (3 ^ (2 - 1) : ℕ) = 3 by decide]
    exact hstr.2.2.2.2.2.2.2.1.symm.le
  refine ⟨θ, hθ, h_int, hH2', hK₂p, hK₂cyc, hK₂_gt, hK₂card, hM₂, hwgen,
    ⟨hwK, h_int, hw_cent, hw_ninn⟩,
    ⟨isSpecialPGroup_counterexampleHAB 3, isMillerGroup_counterexampleHAB (by decide)⟩,
    hw_not_Z, fun hle ↦ hw_not_Z (hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))),
    hw_p_Z, hZ_join⟩

end TheoremDErratum

end Papers.arxiv_1607_02247

end
