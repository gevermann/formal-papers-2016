module

public import Papers.arxiv_1607_02247.CounterexampleGroup

import PaperLib.GroupTheory.PGroup.SpecialNonCapable

/-!
# The Order-$p^{10}$ Minimum Special Miller $p$-Group $H_2$ for Method 2

Formalization of the rank-4, order-$p^{10}$ special Miller $p$-group $H_2$ ($R_2$) from Section 5
of R. D. Kitture and M. K. Yadav, *Note on Caranti's Method of Construction of Miller groups*
(`arXiv:1607.02247v1`, CC0 1.0, `main.tex`).

All declarations live in `namespace Papers.arxiv_1607_02247`. This module develops:
1. **Construction of `MinimumOrderH2`**: class-2 extension of rank $4$ and order $p^{10}$ with
   power cocycle `minimumH2Q` ($a^p = [a, c]$, $b^p = [a, c d]$, $c^p = [b, c d]$, $d^p = [b, d]$)
   and free commutator basis `counterexampleC`.
2. **Structural invariants and Miller property**: `MinimumOrderH2 p` is a special $p$-group of
   order $p^{10}$ and rank $4$ satisfying conditions `(I)`–`(III)`, and for odd prime $p$ every
   automorphism is central, so `MinimumOrderH2 p` is a Miller group and a Method 2 base
   (`isMillerGroup_minimumOrderH2`, `isMethodTwoBase_minimumOrderH2`).
3. **Admissible quotient `H₂ / ⟨[a, b]⟩`**: `h2CommABSubgroup p` is an admissible amalgam subgroup
   of order $p$ outside `℧₁(p, H₂)` whose quotient is a special Miller $p$-group of order $p^9$
   (`isSpecialPGroup_quotient_h2CommABSubgroup`, `isMillerGroup_quotient_h2CommABSubgroup`).

## Main declarations

* `minimumH2Q`, `MinimumOrderH2`, `h2GenA`, `h2GenB`, `h2GenC`, `h2GenD`
* `natCard_minimumOrderH2`, `commutator_minimumOrderH2_eq`, `center_minimumOrderH2_eq`,
  `isSpecialPGroup_minimumOrderH2`, `not_isMulCommutative_minimumOrderH2`, `rank_minimumOrderH2`,
  `hasInjectivePowerMap_minimumOrderH2`, `hasFreeCommutatorBasis_minimumOrderH2`,
  `agemo_lt_commutator_minimumOrderH2`
* `isMillerGroup_minimumOrderH2`, `isMethodOneBase_minimumOrderH2`,
  `isMethodTwoBase_minimumOrderH2`
* `h2CommABSubgroup`, `isAdmissibleAmalgamSubgroup_h2CommABSubgroup`,
  `isSpecialPGroup_quotient_h2CommABSubgroup`, `isMillerGroup_quotient_h2CommABSubgroup`

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0), Section 5
  (`lines 756–778`, group $H_2$ with relations $R_2$).
-/

public section

namespace Papers.arxiv_1607_02247

open scoped ClassTwoExt commutatorElement IsMulCommutative

/-! ### 1. Definition and Basic Invariants of `MinimumOrderH2` -/

section MinimumOrderH2Group

/-- Power cocycle for `MinimumOrderH2` (`0..5 ↔ [a,b], [a,c], [a,d], [b,c], [b,d], [c,d]`),
encoding $a^p = [a, c]$, $b^p = [a, c d]$, $c^p = [b, c d]$, $d^p = [b, d]$. -/
@[expose] def minimumH2Q (p : ℕ) : Fin 4 → (Fin 6 → ZMod p)
  | ⟨0, _⟩ => Pi.single 1 1
  | ⟨1, _⟩ => Pi.single 1 1 + Pi.single 2 1
  | ⟨2, _⟩ => Pi.single 3 1 + Pi.single 4 1
  | ⟨3, _⟩ => Pi.single 4 1

/-- Definitional unfolding of `minimumH2Q`. -/
theorem minimumH2Q_def (p : ℕ) : minimumH2Q p = fun i ↦ match i with
    | ⟨0, _⟩ => Pi.single 1 1 | ⟨1, _⟩ => Pi.single 1 1 + Pi.single 2 1
    | ⟨2, _⟩ => Pi.single 3 1 + Pi.single 4 1 | ⟨3, _⟩ => Pi.single 4 1 := rfl

@[simp, grind =] theorem minimumH2Q_zero (p : ℕ) : minimumH2Q p 0 = Pi.single 1 1 := rfl
@[simp, grind =] theorem minimumH2Q_one (p : ℕ) :
    minimumH2Q p 1 = Pi.single 1 1 + Pi.single 2 1 := rfl
@[simp, grind =] theorem minimumH2Q_two (p : ℕ) :
    minimumH2Q p 2 = Pi.single 3 1 + Pi.single 4 1 := rfl
@[simp, grind =] theorem minimumH2Q_three (p : ℕ) : minimumH2Q p 3 = Pi.single 4 1 := rfl

/-- The order-$p^{10}$ special Miller $p$-group $H_2$ satisfying Method 2 base hypotheses
`(I)`–`(III)`. -/
abbrev MinimumOrderH2 (p : ℕ) : Type :=
  Group.ClassTwoZModExtension p 4 (Fin 6 → ZMod p) (minimumH2Q p) (counterexampleC p)

/-- Generator $a$ of `MinimumOrderH2 p`. -/
@[expose] def h2GenA (p : ℕ) [Fact p.Prime] : MinimumOrderH2 p :=
  Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 0
/-- Generator $b$ of `MinimumOrderH2 p`. -/
@[expose] def h2GenB (p : ℕ) [Fact p.Prime] : MinimumOrderH2 p :=
  Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 1
/-- Generator $c$ of `MinimumOrderH2 p`. -/
@[expose] def h2GenC (p : ℕ) [Fact p.Prime] : MinimumOrderH2 p :=
  Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 2
/-- Generator $d$ of `MinimumOrderH2 p`. -/
@[expose] def h2GenD (p : ℕ) [Fact p.Prime] : MinimumOrderH2 p :=
  Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 3

theorem h2GenA_def (p : ℕ) [Fact p.Prime] :
    h2GenA p = Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 0 := rfl
theorem h2GenB_def (p : ℕ) [Fact p.Prime] :
    h2GenB p = Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 1 := rfl
theorem h2GenC_def (p : ℕ) [Fact p.Prime] :
    h2GenC p = Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 2 := rfl
theorem h2GenD_def (p : ℕ) [Fact p.Prime] :
    h2GenD p = Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) 3 := rfl

@[scoped simp, scoped grind =] theorem h2GenA_v (p : ℕ) [Fact p.Prime] :
    (h2GenA p).v = Pi.single 0 1 := by
  rw [h2GenA_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h2GenB_v (p : ℕ) [Fact p.Prime] :
    (h2GenB p).v = Pi.single 1 1 := by
  rw [h2GenB_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h2GenC_v (p : ℕ) [Fact p.Prime] :
    (h2GenC p).v = Pi.single 2 1 := by
  rw [h2GenC_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h2GenD_v (p : ℕ) [Fact p.Prime] :
    (h2GenD p).v = Pi.single 3 1 := by
  rw [h2GenD_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h2GenA_w (p : ℕ) [Fact p.Prime] :
    (h2GenA p).w = 0 := by
  rw [h2GenA_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h2GenB_w (p : ℕ) [Fact p.Prime] :
    (h2GenB p).w = 0 := by
  rw [h2GenB_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h2GenC_w (p : ℕ) [Fact p.Prime] :
    (h2GenC p).w = 0 := by
  rw [h2GenC_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h2GenD_w (p : ℕ) [Fact p.Prime] :
    (h2GenD p).w = 0 := by
  rw [h2GenD_def, Group.ClassTwoZModExtension.gen_w]

private lemma comm_v_eq_zero' {p n : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {q : Fin n → W} {c : Fin n → Fin n → W}
    (a b : Group.ClassTwoZModExtension p n W q c) : ⁅a, b⁆.v = 0 :=
  ClassTwoExt.mem_ker_vHom_iff.mp
    (ClassTwoExt.commutator_le_ker_vHom _ _
      (_root_.commutator_def (Group.ClassTwoZModExtension p n W q c) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))

private lemma commutatorElement_six_w {p : ℕ} [Fact p.Prime] {q : Fin 4 → (Fin 6 → ZMod p)}
    (a b : Group.ClassTwoZModExtension p 4 (Fin 6 → ZMod p) q (counterexampleC p)) :
    ⁅a, b⁆.w 0 = a.v 0 * b.v 1 - a.v 1 * b.v 0 ∧
    ⁅a, b⁆.w 1 = a.v 0 * b.v 2 - a.v 2 * b.v 0 ∧
    ⁅a, b⁆.w 2 = a.v 0 * b.v 3 - a.v 3 * b.v 0 ∧
    ⁅a, b⁆.w 3 = a.v 1 * b.v 2 - a.v 2 * b.v 1 ∧
    ⁅a, b⁆.w 4 = a.v 1 * b.v 3 - a.v 3 * b.v 1 ∧
    ⁅a, b⁆.w 5 = a.v 2 * b.v 3 - a.v 3 * b.v 2 := by
  rw [ClassTwoExt.commutatorElement_eq, Fin.sum_univ_four]
  have hsum : (∑ j ∈ Finset.Iio (0 : Fin 4), (a.v j * b.v 0 - a.v 0 * b.v j) •
        counterexampleC p j 0) +
      (∑ j ∈ Finset.Iio (1 : Fin 4), (a.v j * b.v 1 - a.v 1 * b.v j) • counterexampleC p j 1) +
      (∑ j ∈ Finset.Iio (2 : Fin 4), (a.v j * b.v 2 - a.v 2 * b.v j) • counterexampleC p j 2) +
      (∑ j ∈ Finset.Iio (3 : Fin 4), (a.v j * b.v 3 - a.v 3 * b.v j) • counterexampleC p j 3) =
      (a.v 0 * b.v 1 - a.v 1 * b.v 0) • Pi.single 0 1 +
      (a.v 0 * b.v 2 - a.v 2 * b.v 0) • Pi.single 1 1 +
      (a.v 1 * b.v 2 - a.v 2 * b.v 1) • Pi.single 3 1 +
      (a.v 0 * b.v 3 - a.v 3 * b.v 0) • Pi.single 2 1 +
      (a.v 1 * b.v 3 - a.v 3 * b.v 1) • Pi.single 4 1 +
      (a.v 2 * b.v 3 - a.v 3 * b.v 2) • Pi.single 5 1 := by
    simp only [show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by
        decide, show Finset.Iio (2 : Fin 4) = {0, 1} by decide, show Finset.Iio (3 : Fin 4) =
        {0, 1, 2} by decide, Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert
        (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))), Finset.sum_insert (by decide :
        (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))), Finset.sum_insert (by decide : (1 : Fin 4) ∉
        ({2} : Finset (Fin 4))), counterexampleC_zero_one, counterexampleC_zero_two,
      counterexampleC_zero_three, counterexampleC_one_two, counterexampleC_one_three,
      counterexampleC_two_three, zero_add, add_assoc]
  rw [hsum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma commutatorElement_h2GenA_h2GenB (p : ℕ) [Fact p.Prime] :
    ⁅h2GenA p, h2GenB p⁆ = ⟨0, Pi.single 0 1⟩ := by
  rw [h2GenA_def, h2GenB_def,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 1)]; simp

private lemma h2GenA_pow_prime_eq (p : ℕ) [Fact p.Prime] : h2GenA p ^ p = ⁅h2GenA p, h2GenC p⁆ := by
  rw [h2GenA_def, h2GenC_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 2)]; simp

private lemma h2GenB_pow_prime_eq (p : ℕ) [Fact p.Prime] :
    h2GenB p ^ p = ⁅h2GenA p, h2GenC p * h2GenD p⁆ := by
  have hc := Group.ClassTwoZModExtension.commutator_le_center
    (p := p) (n := 4) (W := Fin 6 → ZMod p) (q := minimumH2Q p) (c := counterexampleC p)
  rw [commutatorElement_mul_right_of_commutator_le_center hc,
    h2GenA_def, h2GenB_def, h2GenC_def, h2GenD_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 2),
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 3)]
  simp

private lemma h2GenC_pow_prime_eq (p : ℕ) [Fact p.Prime] :
    h2GenC p ^ p = ⁅h2GenB p, h2GenC p * h2GenD p⁆ := by
  have hc := Group.ClassTwoZModExtension.commutator_le_center
    (p := p) (n := 4) (W := Fin 6 → ZMod p) (q := minimumH2Q p) (c := counterexampleC p)
  rw [commutatorElement_mul_right_of_commutator_le_center hc,
    h2GenB_def, h2GenC_def, h2GenD_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 2),
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 3)]
  simp

private lemma h2GenD_pow_prime_eq (p : ℕ) [Fact p.Prime] : h2GenD p ^ p = ⁅h2GenB p, h2GenD p⁆ := by
  rw [h2GenB_def, h2GenD_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 3)]; simp

/-- `MinimumOrderH2 p` has order `p ^ 10`. -/
theorem natCard_minimumOrderH2 (p : ℕ) : Nat.card (MinimumOrderH2 p) = p ^ 10 := by
  rw [Group.natCard_classTwoZModExtension, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]; ring

/-- The commutator subgroup of `MinimumOrderH2 p` equals `(vHom _ _).ker`. -/
theorem commutator_minimumOrderH2_eq (p : ℕ) [Fact p.Prime] :
    commutator (MinimumOrderH2 p) =
      (ClassTwoExt.vHom (minimumH2Q p) (counterexampleC p)).ker := by
  refine ClassTwoExt.commutator_eq_ker_vHom_of_forall_single fun k ↦ ?_
  fin_cases k <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩;
    exact ⟨0, 3, by decide, rfl⟩; exact ⟨1, 2, by decide, rfl⟩;
    exact ⟨1, 3, by decide, rfl⟩; exact ⟨2, 3, by decide, rfl⟩]

/-- The center of `MinimumOrderH2 p` equals `(vHom _ _).ker`. -/
theorem center_minimumOrderH2_eq (p : ℕ) [Fact p.Prime] :
    Subgroup.center (MinimumOrderH2 p) =
      (ClassTwoExt.vHom (minimumH2Q p) (counterexampleC p)).ker := by
  refine ClassTwoExt.center_eq_ker_vHom_of_nondegenerate fun v hv ↦ ?_
  have h0 := commutatorElement_six_w ⟨v, 0⟩ (h2GenA p)
  have h1 := commutatorElement_six_w ⟨v, 0⟩ (h2GenB p)
  have hv0 : ⁅(⟨v, 0⟩ : MinimumOrderH2 p), h2GenA p⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 0)
  have hv1 : ⁅(⟨v, 0⟩ : MinimumOrderH2 p), h2GenB p⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 1)
  have hw1 : v 1 = 0 := by have := h0.1; rw [hv0] at this; simpa using this
  have hw2 : v 2 = 0 := by have := h0.2.1; rw [hv0] at this; simpa using this
  have hw3 : v 3 = 0 := by have := h0.2.2.1; rw [hv0] at this; simpa using this
  have hw0 : v 0 = 0 := by have := h1.1; rw [hv1] at this; simpa using this.symm
  ext i; fin_cases i <;> assumption

/-- `MinimumOrderH2 p` is a special $p$-group. -/
theorem isSpecialPGroup_minimumOrderH2 (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup p (MinimumOrderH2 p) :=
  (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH2_eq p) (center_minimumOrderH2_eq p)).1

/-- `MinimumOrderH2 p` is non-abelian. -/
theorem not_isMulCommutative_minimumOrderH2 (p : ℕ) [Fact p.Prime] :
    ¬ IsMulCommutative (MinimumOrderH2 p) := fun _ ↦ by
  have heq : ⁅h2GenA p, h2GenB p⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  rw [commutatorElement_h2GenA_h2GenB] at heq
  have h0 := congrFun (congrArg Group.ClassTwoZModExtension.w heq) 0; simp at h0

/-- `MinimumOrderH2 p` has rank `4`. -/
theorem rank_minimumOrderH2 (p : ℕ) [Fact p.Prime] : Group.rank (MinimumOrderH2 p) = 4 :=
  (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH2_eq p) (center_minimumOrderH2_eq p)).2.2

/-- For odd prime `p`, `MinimumOrderH2 p` satisfies Caranti's condition `(I)`. -/
theorem hasInjectivePowerMap_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HasInjectivePowerMap p (MinimumOrderH2 p) := by
  rw [ClassTwoExt.hasInjectivePowerMap_iff_of_commutator_eq_ker_vHom
    hp2 (isSpecialPGroup_minimumOrderH2 p) (commutator_minimumOrderH2_eq p)]
  intro v hv
  have h1 := congrFun hv 1; have h2 := congrFun hv 2
  have h3 := congrFun hv 3; have h4 := congrFun hv 4
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    minimumH2Q_zero, minimumH2Q_one, minimumH2Q_two, minimumH2Q_three,
    Pi.add_apply, Pi.single_apply] at h1 h2 h3 h4
  have hv1 : v 1 = 0 := by simpa using h2
  have hv0 : v 0 = 0 := by
    have h01 : v 0 + v 1 = 0 := by simpa using h1
    rwa [hv1, add_zero] at h01
  have hv2 : v 2 = 0 := by simpa using h3
  have hv3 : v 3 = 0 := by
    have h23 : v 2 + v 3 = 0 := by simpa using h4
    rwa [hv2, zero_add] at h23
  ext i; fin_cases i <;> assumption

/-- `MinimumOrderH2 p` has a free commutator basis (condition `(III)`). -/
theorem hasFreeCommutatorBasis_minimumOrderH2 (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup.HasFreeCommutatorBasis p (MinimumOrderH2 p) := by
  rw [ClassTwoExt.hasFreeCommutatorBasis_iff_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH2_eq p) (center_minimumOrderH2_eq p),
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    show (4 : ℕ).choose 2 = 6 by decide]

/-- The subgroup `⟨[a, b]⟩` of order `p` in `MinimumOrderH2 p`. -/
@[expose] def h2CommABSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (MinimumOrderH2 p) :=
  Subgroup.zpowers ⁅h2GenA p, h2GenB p⁆

/-- Definitional unfolding of `h2CommABSubgroup`. -/
theorem h2CommABSubgroup_def (p : ℕ) [Fact p.Prime] :
    h2CommABSubgroup p = Subgroup.zpowers ⁅h2GenA p, h2GenB p⁆ := rfl

/-- For odd prime `p`, `h2CommABSubgroup p` is an admissible amalgam subgroup of
`MinimumOrderH2 p`. -/
theorem isAdmissibleAmalgamSubgroup_h2CommABSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsAdmissibleAmalgamSubgroup p (h2CommABSubgroup p) := by
  rw [h2CommABSubgroup_def, commutatorElement_h2GenA_h2GenB]
  refine ClassTwoExt.isAdmissibleAmalgamSubgroup_zpowers_zero_mk hp2
    (fun h ↦ by have := congrFun h 0; simp at this) (commutator_minimumOrderH2_eq p) fun v hv ↦ ?_
  have h0 := congrFun hv 0
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    minimumH2Q_zero, minimumH2Q_one, minimumH2Q_two, minimumH2Q_three, Pi.single_apply] at h0
  simp at h0

/-- For odd prime `p`, `℧₁(p, H₂) < [H₂, H₂]` in `MinimumOrderH2 p` (condition `(II)`). -/
theorem agemo_lt_commutator_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1 < commutator (MinimumOrderH2 p) :=
  lt_of_le_of_ne ((isSpecialPGroup_minimumOrderH2 p).top_agemo_one_le_commutator
    (not_isMulCommutative_minimumOrderH2 p)) fun heq ↦
    (isAdmissibleAmalgamSubgroup_h2CommABSubgroup hp2).not_le_agemo
      (heq ▸ (isAdmissibleAmalgamSubgroup_h2CommABSubgroup hp2).le_commutator)

end MinimumOrderH2Group

/-! ### 2. `MinimumOrderH2 p` is a Miller Group -/

section MinimumOrderH2Miller

private lemma mem_top_agemo_one_h2_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : MinimumOrderH2 p) :
    x ∈ (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1 ↔ x.v = 0 ∧ x.w 0 = 0 ∧ x.w 5 = 0 := by
  rw [ClassTwoExt.mem_top_agemo_one_iff_of_odd hp2]
  constructor
  · rintro ⟨v, rfl⟩; refine ⟨rfl, ?_, ?_⟩ <;> simp [Fin.sum_univ_four]
  · rintro ⟨hv0, hw0, hw5⟩
    refine ⟨![x.w 1 - x.w 2, x.w 2, x.w 3, x.w 4 - x.w 3], ?_⟩
    ext m <;> [exact congrFun hv0 m; fin_cases m <;> simp [Fin.sum_univ_four, hw0, hw5]]

private def h2BarHom (p : ℕ) [Fact p.Prime] (x : MinimumOrderH2 p) :
    MinimumOrderH2 p →* Multiplicative (ZMod p × ZMod p) where
  toFun g := Multiplicative.ofAdd
    (x.v 0 * g.v 1 - x.v 1 * g.v 0, x.v 2 * g.v 3 - x.v 3 * g.v 2)
  map_one' := Multiplicative.toAdd.injective <| Prod.ext (by simp) (by simp)
  map_mul' _ _ := Multiplicative.toAdd.injective <| Prod.ext (by simp; ring) (by simp; ring)

private lemma mem_ker_h2BarHom_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x g : MinimumOrderH2 p) :
    g ∈ (h2BarHom p x).ker ↔ ⁅x, g⁆ ∈ (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1 := by
  rw [mem_top_agemo_one_h2_iff hp2, MonoidHom.mem_ker]
  have hcw := commutatorElement_six_w x g
  have hcv : ⁅x, g⁆.v = 0 := comm_v_eq_zero' x g
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, Prod.ext_iff]
  simp only [h2BarHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Prod.fst_zero,
    Prod.snd_zero, hcv, true_and, hcw.1, hcw.2.2.2.2.2]

private lemma exists_linear_comb_eq' {p : ℕ} [Fact p.Prime] {u v a : ZMod p}
    (ha : u = 0 ∧ v = 0 → a = 0) : ∃ s t : ZMod p, u * s - v * t = a := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact ⟨0, 0, by simp [hu, hv, (ha ⟨hu, hv⟩).symm]⟩
    · exact ⟨0, -v⁻¹ * a, by calc u * 0 - v * (-v⁻¹ * a) = (v * v⁻¹) * a := by ring
        _ = a := by rw [mul_inv_cancel₀ hv, one_mul]⟩
  · exact ⟨u⁻¹ * a, 0, by calc u * (u⁻¹ * a) - v * 0 = (u * u⁻¹) * a := by ring
      _ = a := by rw [mul_inv_cancel₀ hu, one_mul]⟩

private lemma natCard_imp_zero' {p : ℕ} [Fact p.Prime] (P : Prop) [Decidable P] :
    Nat.card {a : ZMod p // P → a = 0} = if P then 1 else p := by
  split_ifs with h
  · have : Unique {a : ZMod p // P → a = 0} :=
      ⟨⟨⟨0, fun _ ↦ rfl⟩⟩, fun ⟨a, ha⟩ ↦ Subtype.ext (ha h)⟩
    exact Nat.card_unique
  · exact (Nat.card_congr ⟨fun a ↦ a.1, fun a ↦ ⟨a, fun h' ↦ absurd h' h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_zmod p)

private lemma natCard_h2BarHom_range {p : ℕ} [Fact p.Prime] (x : MinimumOrderH2 p) :
    Nat.card ↥(h2BarHom p x).range =
      (if x.v 0 = 0 ∧ x.v 1 = 0 then 1 else p) *
        (if x.v 2 = 0 ∧ x.v 3 = 0 then 1 else p) := by
  classical
  let S₁ := {a : ZMod p // x.v 0 = 0 ∧ x.v 1 = 0 → a = 0}
  let S₂ := {b : ZMod p // x.v 2 = 0 ∧ x.v 3 = 0 → b = 0}
  have e : ↥(h2BarHom p x).range ≃ S₁ × S₂ :=
    { toFun := fun y ↦
        (⟨y.1.toAdd.1, fun ⟨h0, h1⟩ ↦ by
          obtain ⟨g, hg⟩ := y.2; have hy := congrArg Multiplicative.toAdd hg.symm
          simp only [h2BarHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hy
          rw [hy]; simp [h0, h1]⟩,
         ⟨y.1.toAdd.2, fun ⟨h2, h3⟩ ↦ by
          obtain ⟨g, hg⟩ := y.2; have hy := congrArg Multiplicative.toAdd hg.symm
          simp only [h2BarHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hy
          rw [hy]; simp [h2, h3]⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        have ht1 := exists_linear_comb_eq' (u := x.v 0) (v := x.v 1) (a := a) ha
        have ht2 := exists_linear_comb_eq' (u := x.v 2) (v := x.v 3) (a := b) hb
        let s1 := ht1.choose; let t0 := ht1.choose_spec.choose
        let t3 := ht2.choose; let t2 := ht2.choose_spec.choose
        refine ⟨Multiplicative.ofAdd (a, b), ⟨![t0, s1, t2, t3], 0⟩, ?_⟩
        apply Multiplicative.toAdd.injective
        simp only [h2BarHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact ht1.choose_spec.choose_spec
        · exact ht2.choose_spec.choose_spec
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [Nat.card_congr e, Nat.card_prod, natCard_imp_zero', natCard_imp_zero']

private def h2SubA (p : ℕ) [Fact p.Prime] : Subgroup (MinimumOrderH2 p) where
  carrier := {x | x.v 2 = 0 ∧ x.v 3 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' := fun ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩

private def h2SubB (p : ℕ) [Fact p.Prime] : Subgroup (MinimumOrderH2 p) where
  carrier := {x | x.v 0 = 0 ∧ x.v 1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' := fun ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma mem_h2SubA_iff {p : ℕ} [Fact p.Prime] {x : MinimumOrderH2 p} :
    x ∈ h2SubA p ↔ x.v 2 = 0 ∧ x.v 3 = 0 := Iff.rfl

private lemma mem_h2SubB_iff {p : ℕ} [Fact p.Prime] {x : MinimumOrderH2 p} :
    x ∈ h2SubB p ↔ x.v 0 = 0 ∧ x.v 1 = 0 := Iff.rfl

private lemma natCard_h2SubA (p : ℕ) [Fact p.Prime] : Nat.card ↥(h2SubA p) = p ^ 8 := by
  have heq : ↥(h2SubA p) ≃ (ZMod p × ZMod p) × (Fin 6 → ZMod p) :=
    { toFun := fun x ↦ ((x.1.v 0, x.1.v 1), x.1.w)
      invFun := fun y ↦ ⟨⟨![y.1.1, y.1.2, 0, 0], y.2⟩, rfl, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by ext i <;> [fin_cases i <;> simp [hx.1, hx.2]; rfl])
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]; ring

private lemma natCard_h2SubB (p : ℕ) [Fact p.Prime] : Nat.card ↥(h2SubB p) = p ^ 8 := by
  have heq : ↥(h2SubB p) ≃ (ZMod p × ZMod p) × (Fin 6 → ZMod p) :=
    { toFun := fun x ↦ ((x.1.v 2, x.1.v 3), x.1.w)
      invFun := fun y ↦ ⟨⟨![0, 0, y.1.1, y.1.2], y.2⟩, rfl, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by ext i <;> [fin_cases i <;> simp [hx.1, hx.2]; rfl])
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]; ring

private lemma natCard_commImageSubgroup_h2_quotient_agemo_eq_prime_iff {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (x : MinimumOrderH2 p) :
    Nat.card ↥(commImageSubgroup
        (x : MinimumOrderH2 p ⧸ (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1)) = p ↔
      (x ∈ h2SubA p ∧ (x.v 0 ≠ 0 ∨ x.v 1 ≠ 0)) ∨
        (x ∈ h2SubB p ∧ (x.v 2 ≠ 0 ∨ x.v 3 ≠ 0)) := by
  let N := (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1
  have hHbarc := commutator_le_center_quotient
    (Group.ClassTwoZModExtension.commutator_le_center
      (p := p) (n := 4) (W := Fin 6 → ZMod p) (q := minimumH2Q p) (c := counterexampleC p)) N
  let ψ : MinimumOrderH2 p →* MinimumOrderH2 p ⧸ N :=
    (commHom hHbarc (x : MinimumOrderH2 p ⧸ N)).comp (QuotientGroup.mk' N)
  have hrange : ψ.range = commImageSubgroup (x : MinimumOrderH2 p ⧸ N) := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N),
      Subgroup.map_top, commHom_range_eq_commImageSubgroup]
  have hker : ψ.ker = (h2BarHom p x).ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, commHom_apply,
      ← QuotientGroup.mk'_apply N x, ← QuotientGroup.mk'_apply N g, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← mem_ker_h2BarHom_iff hp2 x g]
  have heq : ↥(commImageSubgroup (x : MinimumOrderH2 p ⧸ N)) ≃ ↥(h2BarHom p x).range :=
    (MulEquiv.subgroupCongr hrange.symm).toEquiv.trans <|
      (QuotientGroup.quotientKerEquivRange ψ).symm.toEquiv.trans <|
        (QuotientGroup.quotientMulEquivOfEq hker).toEquiv.trans
          (QuotientGroup.quotientKerEquivRange (h2BarHom p x)).toEquiv
  rw [Nat.card_congr heq, natCard_h2BarHom_range]
  have hp : p.Prime := Fact.out; have hp1 : 1 < p := hp.one_lt
  by_cases hP : x.v 0 = 0 ∧ x.v 1 = 0 <;> by_cases hQ : x.v 2 = 0 ∧ x.v 3 = 0
  · simp [hP, hQ, hp1.ne, mem_h2SubA_iff, mem_h2SubB_iff]
  · simp only [eq_true hP, eq_false hQ, ↓reduceIte, one_mul]
    exact ⟨fun _ ↦ Or.inr ⟨mem_h2SubB_iff.mpr hP, not_and_or.mp hQ⟩, fun _ ↦ trivial⟩
  · simp only [eq_false hP, eq_true hQ, ↓reduceIte, mul_one]
    exact ⟨fun _ ↦ Or.inl ⟨mem_h2SubA_iff.mpr hQ, not_and_or.mp hP⟩, fun _ ↦ trivial⟩
  · have hpp : p * p ≠ p := fun h ↦ hp1.ne' (mul_left_cancel₀ hp.ne_zero (h.trans (mul_one p).symm))
    simp only [eq_false hP, eq_false hQ, ↓reduceIte, hpp, false_iff, not_or,
      mem_h2SubA_iff, mem_h2SubB_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ h.1⟩

private lemma h2_map_le_or_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (MinimumOrderH2 p))
    (S : Subgroup (MinimumOrderH2 p)) (hSA : S ≤ h2SubA p ∨ S ≤ h2SubB p) :
    S.map φ.toMonoidHom ≤ h2SubA p ∨ S.map φ.toMonoidHom ≤ h2SubB p := by
  let N := (⊤ : Subgroup (MinimumOrderH2 p)).agemo p 1
  let φbar := MulAut.mapQuotient N φ
  have hinv : ∀ x, (x ∈ h2SubA p ∨ x ∈ h2SubB p) → (φ x ∈ h2SubA p ∨ φ x ∈ h2SubB p) := by
    intro x hx
    by_cases h01 : x.v 0 = 0 ∧ x.v 1 = 0
    · by_cases h23 : x.v 2 = 0 ∧ x.v 3 = 0
      · have hxZ : x ∈ Subgroup.center (MinimumOrderH2 p) := by
          rw [center_minimumOrderH2_eq, ClassTwoExt.mem_ker_vHom_iff]
          ext m; fin_cases m <;> simp [h01.1, h01.2, h23.1, h23.2]
        have hφZ : φ x ∈ Subgroup.center (MinimumOrderH2 p) :=
          (Subgroup.characteristic_iff_map_le.mp inferInstance) φ (Subgroup.mem_map_of_mem _ hxZ)
        rw [center_minimumOrderH2_eq, ClassTwoExt.mem_ker_vHom_iff] at hφZ
        exact Or.inl ⟨congrFun hφZ 2, congrFun hφZ 3⟩
      · have hprime := (natCard_commImageSubgroup_h2_quotient_agemo_eq_prime_iff hp2 x).mpr
          (Or.inr ⟨h01, not_and_or.mp h23⟩)
        rw [← natCard_commImageSubgroup_mulAut φbar, MulAut.mapQuotient_mk,
          natCard_commImageSubgroup_h2_quotient_agemo_eq_prime_iff hp2] at hprime
        exact hprime.imp (fun h ↦ h.1) (fun h ↦ h.1)
    · rcases hx with hxA | hxB
      · have hprime := (natCard_commImageSubgroup_h2_quotient_agemo_eq_prime_iff hp2 x).mpr
          (Or.inl ⟨hxA, not_and_or.mp h01⟩)
        rw [← natCard_commImageSubgroup_mulAut φbar, MulAut.mapQuotient_mk,
          natCard_commImageSubgroup_h2_quotient_agemo_eq_prime_iff hp2] at hprime
        exact hprime.imp (fun h ↦ h.1) (fun h ↦ h.1)
      · exact absurd hxB h01
  by_contra h; push Not at h; rcases h with ⟨hnotA, hnotB⟩
  rw [Subgroup.map_le_iff_le_comap] at hnotA hnotB
  obtain ⟨x, hxS, hxA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotA
  obtain ⟨y, hyS, hyB⟩ := IsConcreteLE.not_le_iff_exists.mp hnotB
  have hmem : ∀ z ∈ S, z ∈ h2SubA p ∨ z ∈ h2SubB p := fun z hz ↦
    hSA.imp (fun h' ↦ h' hz) (fun h' ↦ h' hz)
  have hφxB : φ x ∈ h2SubB p := (hinv x (hmem x hxS)).resolve_left hxA
  have hφyA : φ y ∈ h2SubA p := (hinv y (hmem y hyS)).resolve_right hyB
  rcases hinv (x * y) (hmem (x * y) (S.mul_mem hxS hyS)) with hxyA | hxyB
  · exact hxA (show φ x ∈ h2SubA p from by
      rw [← mul_inv_cancel_right (φ x) (φ y), ← map_mul]
      exact (h2SubA p).mul_mem hxyA ((h2SubA p).inv_mem hφyA))
  · exact hyB (show φ y ∈ h2SubB p from by
      rw [← inv_mul_cancel_left (φ x) (φ y), ← map_mul]
      exact (h2SubB p).mul_mem ((h2SubB p).inv_mem hφxB) hxyB)

private lemma exists_comm_w_eq_of_mem_commImage_h2 {p : ℕ} [Fact p.Prime] {x : MinimumOrderH2 p}
    {w : Fin 6 → ZMod p} (h : (⟨0, w⟩ : MinimumOrderH2 p) ∈ commImageSubgroup x) :
    ∃ t : Fin 4 → ZMod p, ⁅x, (⟨t, 0⟩ : MinimumOrderH2 p)⁆.w = w := by
  obtain ⟨t, ht⟩ := (ClassTwoExt.mem_commImageSubgroup_iff x w).mp h
  refine ⟨t, ?_⟩; rw [← ht]
  exact congrArg Group.ClassTwoZModExtension.w
    (ClassTwoExt.commutatorElement_eq_sum_commVec x (⟨t, 0⟩ : MinimumOrderH2 p))

private lemma agemo_h2SubA_le_commImageSubgroup_genA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (h2SubA p).agemo p 1 ≤ commImageSubgroup (h2GenA p) := by
  rw [Subgroup.agemo_le_iff]; intro x hx
  rw [pow_one, ClassTwoExt.pow_prime_eq_of_odd hp2, ClassTwoExt.mem_commImageSubgroup_iff]
  let t : Fin 4 → ZMod p := ![0, 0, x.v 0 + x.v 1, x.v 1]; refine ⟨t, ?_⟩
  rw [show (∑ j : Fin 4, t j • ClassTwoExt.commVec (minimumH2Q p)
      (counterexampleC p) (h2GenA p).v j) = ⁅h2GenA p, (⟨t, 0⟩ : MinimumOrderH2 p)⁆.w from
    (congrArg Group.ClassTwoZModExtension.w
      (ClassTwoExt.commutatorElement_eq_sum_commVec (h2GenA p)
        (⟨t, 0⟩ : MinimumOrderH2 p))).symm]
  have hcw := commutatorElement_six_w (h2GenA p) (⟨t, 0⟩ : MinimumOrderH2 p)
  rw [Fin.sum_univ_four, hx.1, hx.2, zero_smul, zero_smul, add_zero, add_zero]
  ext k; fin_cases k <;> simp [hcw.1, hcw.2.1, hcw.2.2.1, hcw.2.2.2.1, hcw.2.2.2.2.1,
    hcw.2.2.2.2.2, t]

private lemma not_agemo_h2SubB_le_commImageSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {y : MinimumOrderH2 p} (hy : y ∈ h2SubB p) :
    ¬ (h2SubB p).agemo p 1 ≤ commImageSubgroup y := by
  intro hle
  have hcp := hle (Subgroup.pow_mem_agemo (p := p) (k := 1)
    (mem_h2SubB_iff.mpr (by simp) : h2GenC p ∈ h2SubB p))
  have hdp := hle (Subgroup.pow_mem_agemo (p := p) (k := 1)
    (mem_h2SubB_iff.mpr (by simp) : h2GenD p ∈ h2SubB p))
  rw [pow_one, ClassTwoExt.pow_prime_eq_of_odd hp2] at hcp hdp
  obtain ⟨tc, htc⟩ := exists_comm_w_eq_of_mem_commImage_h2 hcp
  obtain ⟨td, htd⟩ := exists_comm_w_eq_of_mem_commImage_h2 hdp
  have hcw_c := commutatorElement_six_w y (⟨tc, 0⟩ : MinimumOrderH2 p)
  have hcw_d := commutatorElement_six_w y (⟨td, 0⟩ : MinimumOrderH2 p)
  have hc3 : -y.v 2 * tc 1 = 1 := by
    simpa [hcw_c.2.2.2.1, hy.2, Fin.sum_univ_four] using congrFun htc 3
  have hc4 : -y.v 3 * tc 1 = 1 := by
    simpa [hcw_c.2.2.2.2.1, hy.2, Fin.sum_univ_four] using congrFun htc 4
  have hd3 : -y.v 2 * td 1 = 0 := by
    simpa [hcw_d.2.2.2.1, hy.2, Fin.sum_univ_four] using congrFun htd 3
  have hd4 : -y.v 3 * td 1 = 1 := by
    simpa [hcw_d.2.2.2.2.1, hy.2, Fin.sum_univ_four] using congrFun htd 4
  have h23 : y.v 2 = y.v 3 := neg_injective <| mul_right_cancel₀
    (fun h0 ↦ by rw [h0, mul_zero] at hc3; exact zero_ne_one hc3) (hc3.trans hc4.symm)
  have htd1 : td 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd4; exact zero_ne_one hd4
  have hy2 : y.v 2 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hd3).resolve_right htd1)
  rw [hy2] at hc3; rw [← h23, hy2] at hc4; simp at hc3

private lemma h2SubA_map_eq_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : MulAut (MinimumOrderH2 p)) :
    (h2SubA p).map φ.toMonoidHom = h2SubA p ∧ (h2SubB p).map φ.toMonoidHom = h2SubB p := by
  have hAB_ne : h2SubA p ≠ h2SubB p := fun h ↦ by
    have h0 : h2GenA p ∈ h2SubB p := h ▸ (by simp [mem_h2SubA_iff] : h2GenA p ∈ h2SubA p)
    have hv0 := h0.1; simp at hv0
  have hmap_eq : ∀ S T : Subgroup (MinimumOrderH2 p), Nat.card ↥S = Nat.card ↥T →
      S.map φ.toMonoidHom ≤ T → S.map φ.toMonoidHom = T := fun S T hST hle ↦
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ φ.injective).symm.toEquiv, hST])
  have hinj_map : ∀ S T : Subgroup (MinimumOrderH2 p),
      S.map φ.toMonoidHom = T.map φ.toMonoidHom → S = T := fun S T hST ↦ Subgroup.ext fun x ↦ by
    simpa [Subgroup.mem_map, φ.injective.eq_iff] using SetLike.ext_iff.mp hST (φ x)
  have hcard : Nat.card ↥(h2SubA p) = Nat.card ↥(h2SubB p) :=
    (natCard_h2SubA p).trans (natCard_h2SubB p).symm
  rcases h2_map_le_or_le hp2 φ (h2SubA p) (Or.inl le_rfl) with hAA | hAB
  · have hAA' := hmap_eq (h2SubA p) (h2SubA p) rfl hAA
    rcases h2_map_le_or_le hp2 φ (h2SubB p) (Or.inr le_rfl) with hBA | hBB
    · exact absurd (hinj_map (h2SubB p) (h2SubA p)
        ((hmap_eq _ _ hcard.symm hBA).trans hAA'.symm)) hAB_ne.symm
    · exact ⟨hAA', hmap_eq (h2SubB p) (h2SubB p) rfl hBB⟩
  · exfalso
    have hAB' := hmap_eq (h2SubA p) (h2SubB p) hcard hAB
    have hle : (h2SubB p).agemo p 1 ≤ commImageSubgroup (φ (h2GenA p)) := by
      rw [← hAB', ← Subgroup.map_agemo, MulEquiv.toMonoidHom_eq_coe,
        ← commImageSubgroup_map_mulAut]
      exact Subgroup.map_mono (agemo_h2SubA_le_commImageSubgroup_genA hp2)
    exact not_agemo_h2SubB_le_commImageSubgroup hp2
      (hAB' ▸ Subgroup.mem_map_of_mem _ (mem_h2SubA_iff.mpr (by simp))) hle

private lemma h2_phi_v_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (MinimumOrderH2 p)) :
    (φ (h2GenA p)).v = ![1, 0, 0, 0] ∧ (φ (h2GenB p)).v = ![0, 1, 0, 0] ∧
    (φ (h2GenC p)).v = ![0, 0, 1, 0] ∧ (φ (h2GenD p)).v = ![0, 0, 0, 1] := by
  obtain ⟨hAA, hBB⟩ := h2SubA_map_eq_self hp2 φ
  have hmemA : φ (h2GenA p) ∈ h2SubA p := hAA ▸ Subgroup.mem_map_of_mem _ (by simp [h2SubA])
  have hmemB : φ (h2GenB p) ∈ h2SubA p := hAA ▸ Subgroup.mem_map_of_mem _ (by simp [h2SubA])
  have hmemC : φ (h2GenC p) ∈ h2SubB p := hBB ▸ Subgroup.mem_map_of_mem _ (by simp [h2SubB])
  have hmemD : φ (h2GenD p) ∈ h2SubB p := hBB ▸ Subgroup.mem_map_of_mem _ (by simp [h2SubB])
  have hleA : (h2SubA p).agemo p 1 ≤ commImageSubgroup (φ (h2GenA p)) := by
    have hmap := Subgroup.map_mono (f := (φ : MinimumOrderH2 p →* MinimumOrderH2 p))
      (agemo_h2SubA_le_commImageSubgroup_genA hp2)
    rw [Subgroup.map_agemo, commImageSubgroup_map_mulAut,
      ← MulEquiv.toMonoidHom_eq_coe, hAA] at hmap
    exact hmap
  have ha1 : (φ (h2GenA p)).v 1 = 0 ∧ (φ (h2GenA p)).v 0 ≠ 0 := by
    have hap_mem : h2GenA p ^ p ∈ (h2SubA p).agemo p 1 := by
      simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1)
        (mem_h2SubA_iff.mpr (by simp) : h2GenA p ∈ h2SubA p)
    rw [h2GenA_def, Group.ClassTwoZModExtension.gen_pow_prime,
      Group.ClassTwoZModExtension.coe_ofW_apply] at hap_mem
    obtain ⟨t, ht⟩ := exists_comm_w_eq_of_mem_commImage_h2 (hleA hap_mem)
    have hcw := commutatorElement_six_w (φ (h2GenA p)) (⟨t, 0⟩ : MinimumOrderH2 p)
    have h1 : (φ (h2GenA p)).v 0 * t 2 = 1 := by
      simpa [hcw.2.1, hmemA.1] using congrFun ht 1
    have h3 : (φ (h2GenA p)).v 1 * t 2 = 0 := by
      simpa [hcw.2.2.2.1, hmemA.1] using congrFun ht 3
    have ht2 : t 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact ⟨(mul_eq_zero.mp h3).resolve_right ht2,
      fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1⟩
  set i : ZMod p := (φ (h2GenA p)).v 0
  have hφa : (φ (h2GenA p)).v = ![i, 0, 0, 0] := by
    ext m; fin_cases m <;> simp [i, ha1.1, hmemA.1, hmemA.2]
  have hc3 : (φ (h2GenC p)).v 3 = 0 := by
    have hap : φ (h2GenA p) ^ p = ⁅φ (h2GenA p), φ (h2GenC p)⁆ := by
      rw [← map_pow, ← map_commutatorElement, h2GenA_pow_prime_eq]
    have hw2 := congrFun (congrArg Group.ClassTwoZModExtension.w hap) 2
    rw [ClassTwoExt.pow_prime_eq_of_odd hp2,
      (commutatorElement_six_w (φ (h2GenA p)) (φ (h2GenC p))).2.2.1, hφa] at hw2
    have hmul : 0 = i * (φ (h2GenC p)).v 3 := by simpa [Fin.sum_univ_four] using hw2
    exact (mul_eq_zero.mp hmul.symm).resolve_left ha1.2
  set k : ZMod p := (φ (h2GenC p)).v 2
  have hφc_init : (φ (h2GenC p)).v = ![0, 0, k, 0] := by
    ext m; fin_cases m <;> simp [k, hmemC.1, hmemC.2, hc3]
  have hk1 : k = 1 := by
    have hap : φ (h2GenA p) ^ p = ⁅φ (h2GenA p), φ (h2GenC p)⁆ := by
      rw [← map_pow, ← map_commutatorElement, h2GenA_pow_prime_eq]
    have hw1 := congrFun (congrArg Group.ClassTwoZModExtension.w hap) 1
    rw [ClassTwoExt.pow_prime_eq_of_odd hp2,
      (commutatorElement_six_w (φ (h2GenA p)) (φ (h2GenC p))).2.1, hφa, hφc_init] at hw1
    exact mul_left_cancel₀ ha1.2 <|
      (by simpa [Fin.sum_univ_four] using hw1 : i = i * k).symm.trans (mul_one i).symm
  have hφc : (φ (h2GenC p)).v = ![0, 0, 1, 0] := by rw [hφc_init, hk1]
  set b₀ : ZMod p := (φ (h2GenB p)).v 0; set b₁ : ZMod p := (φ (h2GenB p)).v 1
  set d₂ : ZMod p := (φ (h2GenD p)).v 2; set d₃ : ZMod p := (φ (h2GenD p)).v 3
  have hφb_init : (φ (h2GenB p)).v = ![b₀, b₁, 0, 0] := by
    ext m; fin_cases m <;> simp [b₀, b₁, hmemB.1, hmemB.2]
  have hφd_init : (φ (h2GenD p)).v = ![0, 0, d₂, d₃] := by
    ext m; fin_cases m <;> simp [d₂, d₃, hmemD.1, hmemD.2]
  have hd_ne : d₂ ≠ 0 ∨ d₃ ≠ 0 := by
    by_contra hd0; push Not at hd0
    have hmemZ : φ (h2GenD p) ∈ Subgroup.center (MinimumOrderH2 p) := by
      rw [center_minimumOrderH2_eq, ClassTwoExt.mem_ker_vHom_iff, hφd_init,
        hd0.1, hd0.2]; ext m; fin_cases m <;> rfl
    have hdz : h2GenD p ∈ Subgroup.center (MinimumOrderH2 p) := by
      have hmap := (Subgroup.characteristic_iff_map_le.mp inferInstance) φ.symm
        (Subgroup.mem_map_of_mem _ hmemZ)
      simpa using hmap
    rw [center_minimumOrderH2_eq, ClassTwoExt.mem_ker_vHom_iff] at hdz
    have h3 := congrFun hdz 3; simp at h3
  have hwD : ((φ (h2GenD p)) ^ p).w = ⁅φ (h2GenB p), φ (h2GenD p)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, h2GenD_pow_prime_eq])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwD
  have hdw := commutatorElement_six_w (φ (h2GenB p)) (φ (h2GenD p))
  have hb0d2 : b₀ * d₂ = 0 := by
    have h1 := congrFun hwD 1; rw [hdw.2.1, hφb_init, hφd_init] at h1
    simpa [Fin.sum_univ_four] using h1.symm
  have hb0d3 : b₀ * d₃ = 0 := by
    have h2 := congrFun hwD 2; rw [hdw.2.2.1, hφb_init, hφd_init] at h2
    simpa [Fin.sum_univ_four] using h2.symm
  have hb0 : b₀ = 0 := by
    rcases hd_ne with h2 | h3
    · exact (mul_eq_zero.mp hb0d2).resolve_right h2
    · exact (mul_eq_zero.mp hb0d3).resolve_right h3
  have hb1d2 : d₂ = b₁ * d₂ := by
    have h3 := congrFun hwD 3; rw [hdw.2.2.2.1, hφb_init, hφd_init] at h3
    simpa [Fin.sum_univ_four] using h3
  have hb1d3 : d₂ + d₃ = b₁ * d₃ := by
    have h4 := congrFun hwD 4; rw [hdw.2.2.2.2.1, hφb_init, hφd_init] at h4
    simpa [Fin.sum_univ_four] using h4
  have hb1 : b₁ = 1 := by
    by_contra hb1_ne
    have hd2_0 : d₂ = 0 := by
      have hmul : (1 - b₁) * d₂ = 0 := by calc (1 - b₁) * d₂ = d₂ - b₁ * d₂ := by ring
        _ = 0 := sub_eq_zero.mpr hb1d2
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hb1_ne))
    have hd3_0 : d₃ = 0 := by
      have hmul : (1 - b₁) * d₃ = 0 := by
        calc (1 - b₁) * d₃ = d₃ - b₁ * d₃ := by ring
          _ = (d₂ + d₃) - b₁ * d₃ := by rw [hd2_0, zero_add]
          _ = 0 := sub_eq_zero.mpr hb1d3
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hb1_ne))
    exact hd_ne.elim (· hd2_0) (· hd3_0)
  have hd2 : d₂ = 0 := by
    have := hb1d3; rw [hb1, one_mul, add_eq_right] at this; exact this
  have hφb : (φ (h2GenB p)).v = ![0, 1, 0, 0] := by rw [hφb_init, hb0, hb1]
  have hφd_init2 : (φ (h2GenD p)).v = ![0, 0, 0, d₃] := by rw [hφd_init, hd2]
  have hcd_v : (φ (h2GenC p * h2GenD p)).v = ![0, 0, 1, d₃] := by
    rw [map_mul, Group.ClassTwoZModExtension.mul_v, hφc, hφd_init2]; ext m; fin_cases m <;> simp
  have hd3 : d₃ = 1 := by
    have hwC : ((φ (h2GenC p)) ^ p).w = ⁅φ (h2GenB p), φ (h2GenC p * h2GenD p)⁆.w :=
      congrArg Group.ClassTwoZModExtension.w
        (by rw [← map_pow, ← map_commutatorElement, h2GenC_pow_prime_eq])
    rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwC
    have h4 := congrFun hwC 4
    rw [(commutatorElement_six_w (φ (h2GenB p)) (φ (h2GenC p * h2GenD p))).2.2.2.2.1,
      hφc, hφb, hcd_v] at h4
    simpa [Fin.sum_univ_four] using h4.symm
  have hi1 : i = 1 := by
    have hwB : ((φ (h2GenB p)) ^ p).w = ⁅φ (h2GenA p), φ (h2GenC p * h2GenD p)⁆.w :=
      congrArg Group.ClassTwoZModExtension.w
        (by rw [← map_pow, ← map_commutatorElement, h2GenB_pow_prime_eq])
    rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwB
    have h1 := congrFun hwB 1
    rw [(commutatorElement_six_w (φ (h2GenA p)) (φ (h2GenC p * h2GenD p))).2.1,
      hφb, hφa, hcd_v] at h1
    simpa [Fin.sum_univ_four] using h1.symm
  exact ⟨by rw [hφa, hi1], hφb, hφc, by rw [hφd_init2, hd3]⟩

private lemma mem_centralAut_of_gen_v_eq_h2 {p : ℕ} [Fact p.Prime]
    (φ : MulAut (MinimumOrderH2 p))
    (hgen : ∀ i : Fin 4, (φ (Group.ClassTwoZModExtension.gen (minimumH2Q p)
      (counterexampleC p) i)).v =
      (Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) i).v) :
    φ ∈ MulAut.centralAutSubgroup (MinimumOrderH2 p) := by
  let F := (ClassTwoExt.vHom (minimumH2Q p) (counterexampleC p)).comp
    φ.toMonoidHom
  have hlist : ∀ (v : Fin 4 → ZMod p) (L : List (Fin 4)),
      F ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) i ^
        (v i).val).prod) =
        ClassTwoExt.vHom (minimumH2Q p) (counterexampleC p)
          ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) i ^
            (v i).val).prod) := by
    intro v L; induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]; congr 1; simp [F, hgen i]
  rw [MulAut.mem_centralAutSubgroup_iff]; intro a
  rw [center_minimumOrderH2_eq, ClassTwoExt.mem_ker_vHom_iff,
    Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.inv_v]
  have hzw : (φ (⟨0, a.w⟩ : MinimumOrderH2 p)).v = 0 :=
    ClassTwoExt.mem_ker_vHom_iff.mp <| (center_minimumOrderH2_eq p) ▸
      (Subgroup.characteristic_iff_map_le.mp inferInstance) φ
        (Subgroup.mem_map_of_mem φ.toMonoidHom (Group.ClassTwoZModExtension.zero_mk_mem_center a.w))
  have ha : (φ a).v = a.v := by
    have hnf := Group.ClassTwoZModExtension.normalForm_eq a
    have hvprod : (φ (((List.finRange 4).map fun i ↦
        Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) i ^
          (a.v i).val).prod)).v =
        (((List.finRange 4).map fun i ↦
          Group.ClassTwoZModExtension.gen (minimumH2Q p) (counterexampleC p) i ^
            (a.v i).val).prod).v :=
      Multiplicative.ofAdd.injective (hlist a.v (List.finRange 4))
    conv_lhs => rw [hnf, map_mul, Group.ClassTwoZModExtension.coe_ofW_apply,
      Group.ClassTwoZModExtension.mul_v, hvprod, hzw, add_zero]
    conv_rhs =>
      rw [hnf, Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.coe_ofW_apply]
    simp
  rw [ha, neg_add_cancel]

/-- For every odd prime `p`, `MinimumOrderH2 p` is a Miller group. -/
theorem isMillerGroup_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (MinimumOrderH2 p) := by
  refine isMillerGroup_of_centralAutSubgroup_eq_top
    (isSpecialPGroup_minimumOrderH2 p) (not_isMulCommutative_minimumOrderH2 p) ?_
  rw [Subgroup.eq_top_iff']; intro φ; obtain ⟨h0, h1, h2, h3⟩ := h2_phi_v_eq hp2 φ
  refine mem_centralAut_of_gen_v_eq_h2 φ fun j ↦ ?_
  fin_cases j <;> simp only [Group.ClassTwoZModExtension.gen_v]
  · change (φ (h2GenA p)).v = _; rw [h0]; ext m; fin_cases m <;> simp
  · change (φ (h2GenB p)).v = _; rw [h1]; ext m; fin_cases m <;> simp
  · change (φ (h2GenC p)).v = _; rw [h2]; ext m; fin_cases m <;> simp
  · change (φ (h2GenD p)).v = _; rw [h3]; ext m; fin_cases m <;> simp

/-- For every odd prime `p`, `MinimumOrderH2 p` satisfies Method 1 base hypotheses. -/
theorem isMethodOneBase_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsMethodOneBase p (MinimumOrderH2 p) :=
  ⟨isSpecialPGroup_minimumOrderH2 p, isMillerGroup_minimumOrderH2 hp2,
    hasInjectivePowerMap_minimumOrderH2 hp2, agemo_lt_commutator_minimumOrderH2 hp2⟩

/-- For every odd prime `p`, `MinimumOrderH2 p` satisfies Method 2 base hypotheses. -/
theorem isMethodTwoBase_minimumOrderH2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsMethodTwoBase p (MinimumOrderH2 p) :=
  ⟨isMethodOneBase_minimumOrderH2 hp2, hasFreeCommutatorBasis_minimumOrderH2 p⟩

end MinimumOrderH2Miller

/-! ### 3. The Quotient `MinimumOrderH2 p ⧸ h2CommABSubgroup p` is a Special Miller $p$-Group -/

section MinimumOrderH2Quotient

private def h2ABQ (p : ℕ) : Fin 4 → (Fin 5 → ZMod p) := fun i ↦ Fin.tail (minimumH2Q p i)
private def h2ABC (p : ℕ) : Fin 4 → Fin 4 → (Fin 5 → ZMod p) :=
  fun i j ↦ Fin.tail (counterexampleC p i j)
private abbrev H2ABQuot (p : ℕ) : Type :=
  Group.ClassTwoZModExtension p 4 (Fin 5 → ZMod p) (h2ABQ p) (h2ABC p)

private lemma commutatorElement_h2AB_w (p : ℕ) [Fact p.Prime] (a b : H2ABQuot p) :
    ⁅a, b⁆.w 0 = a.v 0 * b.v 2 - a.v 2 * b.v 0 ∧
    ⁅a, b⁆.w 1 = a.v 0 * b.v 3 - a.v 3 * b.v 0 ∧
    ⁅a, b⁆.w 2 = a.v 1 * b.v 2 - a.v 2 * b.v 1 ∧
    ⁅a, b⁆.w 3 = a.v 1 * b.v 3 - a.v 3 * b.v 1 ∧
    ⁅a, b⁆.w 4 = a.v 2 * b.v 3 - a.v 3 * b.v 2 := by
  rw [ClassTwoExt.commutatorElement_eq, Fin.sum_univ_four]
  have hc01 : h2ABC p 0 1 = 0 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  have hc02 : h2ABC p 0 2 = Pi.single 0 1 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  have hc03 : h2ABC p 0 3 = Pi.single 1 1 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  have hc12 : h2ABC p 1 2 = Pi.single 2 1 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  have hc13 : h2ABC p 1 3 = Pi.single 3 1 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  have hc23 : h2ABC p 2 3 = Pi.single 4 1 := by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]
  simp only [show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by decide,
    show Finset.Iio (2 : Fin 4) = {0, 1} by decide,
    show Finset.Iio (3 : Fin 4) = {0, 1, 2} by decide, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    hc01, hc02, hc03, hc12, hc13, hc23, smul_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma h2AB_commutator_eq (p : ℕ) [Fact p.Prime] :
    commutator (H2ABQuot p) = (ClassTwoExt.vHom (h2ABQ p) (h2ABC p)).ker := by
  refine ClassTwoExt.commutator_eq_ker_vHom_of_forall_single fun k ↦ ?_
  fin_cases k <;>
    [exact ⟨0, 2, by decide, by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]⟩;
     exact ⟨0, 3, by decide, by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]⟩;
     exact ⟨1, 2, by decide, by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]⟩;
     exact ⟨1, 3, by decide, by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]⟩;
     exact ⟨2, 3, by decide, by ext i; fin_cases i <;> simp [h2ABC, Fin.tail]⟩]

private lemma h2AB_center_eq (p : ℕ) [Fact p.Prime] :
    Subgroup.center (H2ABQuot p) = (ClassTwoExt.vHom (h2ABQ p) (h2ABC p)).ker := by
  refine ClassTwoExt.center_eq_ker_vHom_of_nondegenerate fun v hv ↦ ?_
  have ha := commutatorElement_h2AB_w p ⟨v, 0⟩
    (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0)
  have hc := commutatorElement_h2AB_w p ⟨v, 0⟩
    (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)
  have hd := commutatorElement_h2AB_w p ⟨v, 0⟩
    (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3)
  have hva : ⁅(⟨v, 0⟩ : H2ABQuot p),
      Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) 0⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 0)
  have hvc : ⁅(⟨v, 0⟩ : H2ABQuot p),
      Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) 2⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 2)
  have hvd : ⁅(⟨v, 0⟩ : H2ABQuot p),
      Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) 3⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 3)
  have hv2 : v 2 = 0 := by have := ha.1; rw [hva] at this; simpa using this
  have hv3 : v 3 = 0 := by have := ha.2.1; rw [hva] at this; simpa using this
  have hv0 : v 0 = 0 := by have := hc.1; rw [hvc] at this; simpa using this.symm
  have hv1 : v 1 = 0 := by have := hd.2.2.2.1; rw [hvd] at this; simpa using this.symm
  ext i; fin_cases i <;> assumption

private lemma h2AB_gen_pow_eq {p : ℕ} [Fact p.Prime] :
    let gA : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0
    let gB : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 1
    let gC : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2
    let gD : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3
    gA ^ p = ⁅gA, gC⁆ ∧ gB ^ p = ⁅gA, gC * gD⁆ ∧
      gC ^ p = ⁅gB, gC * gD⁆ ∧ gD ^ p = ⁅gB, gD⁆ := by
  intro gA gB gC gD
  have hmk : ∀ (x y : H2ABQuot p) (idx : Fin 4), (∀ m : Fin 5, ⁅x, y⁆.w m = h2ABQ p idx m) →
      Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) idx ^ p = ⁅x, y⁆ :=
    fun x y idx hw ↦ by
      rw [Group.ClassTwoZModExtension.gen_pow_prime, Group.ClassTwoZModExtension.coe_ofW_apply]
      ext m <;> [exact (congrFun (comm_v_eq_zero' x y) m).symm; exact (hw m).symm]
  refine ⟨hmk gA gC 0 ?_, hmk gA (gC * gD) 1 ?_, hmk gB (gC * gD) 2 ?_, hmk gB gD 3 ?_⟩ <;>
    intro m <;>
    [have h := commutatorElement_h2AB_w p gA gC;
     have h := commutatorElement_h2AB_w p gA (gC * gD);
     have h := commutatorElement_h2AB_w p gB (gC * gD);
     have h := commutatorElement_h2AB_w p gB gD] <;>
    fin_cases m <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
      gA, gB, gC, gD, h2ABQ, Fin.tail]

private lemma mem_top_agemo_one_h2AB_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : H2ABQuot p) :
    x ∈ (⊤ : Subgroup (H2ABQuot p)).agemo p 1 ↔ x.v = 0 ∧ x.w 4 = 0 := by
  rw [ClassTwoExt.mem_top_agemo_one_iff_of_odd hp2]
  constructor
  · rintro ⟨v, rfl⟩; refine ⟨rfl, ?_⟩; simp [Fin.sum_univ_four, h2ABQ, Fin.tail]
  · rintro ⟨hv0, hw4⟩; refine ⟨![x.w 0 - x.w 1, x.w 1, x.w 2, x.w 3 - x.w 2], ?_⟩
    ext m <;> [exact congrFun hv0 m;
      fin_cases m <;> simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hw4]]

private def h2ABSubA (p : ℕ) [Fact p.Prime] : Subgroup (H2ABQuot p) :=
  (Subgroup.center (H2ABQuot p ⧸ (⊤ : Subgroup (H2ABQuot p)).agemo p 1)).comap
    (QuotientGroup.mk' _)

private lemma mem_h2ABSubA_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : H2ABQuot p) :
    x ∈ h2ABSubA p ↔ x.v 2 = 0 ∧ x.v 3 = 0 := by
  let N := (⊤ : Subgroup (H2ABQuot p)).agemo p 1
  have hmk : ∀ g : H2ABQuot p,
      ⁅(x : H2ABQuot p ⧸ N), (g : H2ABQuot p ⧸ N)⁆ = 1 ↔ ⁅x, g⁆.w 4 = 0 := fun g ↦ by
    rw [← QuotientGroup.mk'_apply N x, ← QuotientGroup.mk'_apply N g, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_top_agemo_one_h2AB_iff hp2]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨comm_v_eq_zero' x g, h⟩⟩
  rw [h2ABSubA, Subgroup.mem_comap, QuotientGroup.mk'_apply, Subgroup.mem_center_iff]
  constructor
  · intro h
    have hc := (hmk (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)).mp
      (commutatorElement_eq_one_iff_mul_comm.mpr (h _).symm)
    have hd := (hmk (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3)).mp
      (commutatorElement_eq_one_iff_mul_comm.mpr (h _).symm)
    rw [(commutatorElement_h2AB_w p x _).2.2.2.2] at hc hd
    simp only [Group.ClassTwoZModExtension.gen_v, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, sub_zero, zero_sub] at hc hd
    exact ⟨hd, neg_eq_zero.mp hc⟩
  · rintro ⟨hx2, hx3⟩ q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine (commutatorElement_eq_one_iff_mul_comm.mp ((hmk g).mpr ?_)).symm
    rw [(commutatorElement_h2AB_w p x g).2.2.2.2, hx2, hx3]; simp

private lemma h2ABSubA_map_eq {p : ℕ} [Fact p.Prime] (φ : MulAut (H2ABQuot p)) :
    (h2ABSubA p).map φ.toMonoidHom = h2ABSubA p := by
  let N := (⊤ : Subgroup (H2ABQuot p)).agemo p 1
  have hle : ∀ ψ : MulAut (H2ABQuot p), (h2ABSubA p).map ψ.toMonoidHom ≤ h2ABSubA p := by
    rintro ψ _ ⟨x, hx, rfl⟩
    change (x : H2ABQuot p ⧸ N) ∈ Subgroup.center (H2ABQuot p ⧸ N) at hx
    change (ψ x : H2ABQuot p ⧸ N) ∈ Subgroup.center (H2ABQuot p ⧸ N)
    rw [← MulAut.mapQuotient_mk N ψ x]
    exact (Subgroup.characteristic_iff_map_le.mp inferInstance) (MulAut.mapQuotient N ψ)
      (Subgroup.mem_map_of_mem _ hx)
  refine le_antisymm (hle φ) fun x hx ↦ ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, by simp⟩

private def h2ABSubB1 (p : ℕ) [Fact p.Prime] : Subgroup (H2ABQuot p) where
  carrier := {x | x.v 1 = 0 ∧ x.v 2 = 0 ∧ x.v 3 = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  inv_mem' := fun ha ↦ ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩

private def h2ABSubA_agemoTarget (p : ℕ) [Fact p.Prime] : Subgroup (H2ABQuot p) where
  carrier := {y | y.v = 0 ∧ y.w 2 = 0 ∧ y.w 3 = 0 ∧ y.w 4 = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦ by
    change a.v = 0 ∧ a.w 2 = 0 ∧ a.w 3 = 0 ∧ a.w 4 = 0 at ha
    change b.v = 0 ∧ b.w 2 = 0 ∧ b.w 3 = 0 ∧ b.w 4 = 0 at hb
    rw [show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun ha.1 i; rfl],
      show b = ⟨0, b.w⟩ from by ext i <;> [exact congrFun hb.1 i; rfl],
      ClassTwoExt.zero_mk_mul]
    exact ⟨rfl, by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
      by simp [ha.2.2.2, hb.2.2.2]⟩
  inv_mem' := fun {a} ha ↦ by
    change a.v = 0 ∧ a.w 2 = 0 ∧ a.w 3 = 0 ∧ a.w 4 = 0 at ha
    have hinv : a⁻¹ = ⟨0, -a.w⟩ := by
      apply mul_left_cancel (a := a)
      rw [mul_inv_cancel, show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun ha.1 i; rfl],
        ClassTwoExt.zero_mk_mul, add_neg_cancel]; rfl
    rw [hinv]; exact ⟨rfl, by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩

private lemma h2ABSubA_agemo_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (h2ABSubA p).agemo p 1 = h2ABSubA_agemoTarget p := by
  refine le_antisymm (Subgroup.agemo_le_iff.mpr fun z hz ↦ ?_) fun y hy ↦ ?_
  · rw [pow_one, ClassTwoExt.pow_prime_eq_of_odd hp2]
    have hzA := (mem_h2ABSubA_iff hp2 z).mp hz
    exact ⟨rfl, by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hzA.1, hzA.2],
      by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hzA.1, hzA.2],
      by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hzA.1, hzA.2]⟩
  · let u : H2ABQuot p := ⟨![y.w 0 - y.w 1, y.w 1, 0, 0], 0⟩
    have hu : u ∈ h2ABSubA p := (mem_h2ABSubA_iff hp2 u).mpr ⟨rfl, rfl⟩
    have hup : u ^ p = y := by
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2]
      ext m <;> [exact (congrFun hy.1 m).symm;
        fin_cases m <;> simp [u, Fin.sum_univ_four, h2ABQ, Fin.tail, hy.2.1, hy.2.2.1, hy.2.2.2]]
    exact hup ▸ by simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hu

private lemma h2ABSubB1_mem_iff_comm_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : H2ABQuot p) :
    x ∈ h2ABSubB1 p ↔ commImageSubgroup x ≤ (h2ABSubA p).agemo p 1 := by
  rw [h2ABSubA_agemo_eq hp2]
  constructor
  · rintro ⟨hx1, hx2, hx3⟩
    rw [commImageSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    have hcw := commutatorElement_h2AB_w p x g
    exact ⟨comm_v_eq_zero' x g, by simp [hcw.2.2.1, hx1, hx2], by simp [hcw.2.2.2.1, hx1, hx3],
      by simp [hcw.2.2.2.2, hx2, hx3]⟩
  · intro hle
    have hc : ⁅x, Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2⁆ ∈
        h2ABSubA_agemoTarget p :=
      hle (commutatorElement_mem_commImageSubgroup x _)
    have hd : ⁅x, Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3⁆ ∈
        h2ABSubA_agemoTarget p :=
      hle (commutatorElement_mem_commImageSubgroup x _)
    have hwc := commutatorElement_h2AB_w p x
      (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)
    have hwd := commutatorElement_h2AB_w p x
      (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3)
    have hc2 : x.v 1 = 0 := by simpa [hwc.2.2.1] using hc.2.1
    have hc4 : x.v 3 = 0 := by
      have h0 : -x.v 3 = 0 := by simpa [hwc.2.2.2.2] using hc.2.2.2
      exact neg_eq_zero.mp h0
    have hd4 : x.v 2 = 0 := by simpa [hwd.2.2.2.2] using hd.2.2.2
    exact ⟨hc2, hd4, hc4⟩

private lemma h2ABSubB1_map_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (H2ABQuot p)) :
    (h2ABSubB1 p).map φ.toMonoidHom = h2ABSubB1 p := by
  have hle : ∀ ψ : MulAut (H2ABQuot p), (h2ABSubB1 p).map ψ.toMonoidHom ≤ h2ABSubB1 p := by
    rintro ψ _ ⟨x, hx, rfl⟩
    have hsub : commImageSubgroup ((ψ : H2ABQuot p →* H2ABQuot p) x) =
        (commImageSubgroup x).map (ψ : H2ABQuot p →* H2ABQuot p) :=
      (commImageSubgroup_map_mulAut ψ x).symm
    rw [h2ABSubB1_mem_iff_comm_le hp2, MulEquiv.toMonoidHom_eq_coe, hsub]
    calc (commImageSubgroup x).map (ψ : H2ABQuot p →* H2ABQuot p)
        ≤ ((h2ABSubA p).agemo p 1).map (ψ : H2ABQuot p →* H2ABQuot p) :=
          Subgroup.map_mono ((h2ABSubB1_mem_iff_comm_le hp2 x).mp hx)
      _ = (h2ABSubA p).agemo p 1 := by
          rw [Subgroup.map_agemo, ← MulEquiv.toMonoidHom_eq_coe, h2ABSubA_map_eq ψ]
  refine le_antisymm (hle φ) fun x hx ↦ ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, by simp⟩

private def h2ABSubC (p : ℕ) [Fact p.Prime] : Subgroup (H2ABQuot p) where
  carrier := {x | x.v 3 = 0}
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb ↦ by
    change a.v 3 = 0 at ha; change b.v 3 = 0 at hb
    change a.v 3 + b.v 3 = 0; rw [ha, hb, add_zero]
  inv_mem' := fun {a} ha ↦ by
    change a.v 3 = 0 at ha; change -a.v 3 = 0; rw [ha, neg_zero]

private def h2ABSubB1_agemoTarget (p : ℕ) [Fact p.Prime] : Subgroup (H2ABQuot p) where
  carrier := {y | y.v = 0 ∧ y.w 1 = 0 ∧ y.w 2 = 0 ∧ y.w 3 = 0 ∧ y.w 4 = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦ by
    change a.v = 0 ∧ a.w 1 = 0 ∧ a.w 2 = 0 ∧ a.w 3 = 0 ∧ a.w 4 = 0 at ha
    change b.v = 0 ∧ b.w 1 = 0 ∧ b.w 2 = 0 ∧ b.w 3 = 0 ∧ b.w 4 = 0 at hb
    rw [show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun ha.1 i; rfl],
      show b = ⟨0, b.w⟩ from by ext i <;> [exact congrFun hb.1 i; rfl],
      ClassTwoExt.zero_mk_mul]
    exact ⟨rfl, by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
      by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2, hb.2.2.2.2]⟩
  inv_mem' := fun {a} ha ↦ by
    change a.v = 0 ∧ a.w 1 = 0 ∧ a.w 2 = 0 ∧ a.w 3 = 0 ∧ a.w 4 = 0 at ha
    have hinv : a⁻¹ = ⟨0, -a.w⟩ := by
      apply mul_left_cancel (a := a)
      rw [mul_inv_cancel, show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun ha.1 i; rfl],
        ClassTwoExt.zero_mk_mul, add_neg_cancel]; rfl
    rw [hinv]
    exact ⟨rfl, by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2.1], by simp [ha.2.2.2.2]⟩

private lemma h2ABSubB1_agemo_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (h2ABSubB1 p).agemo p 1 = h2ABSubB1_agemoTarget p := by
  refine le_antisymm (Subgroup.agemo_le_iff.mpr fun z hz ↦ ?_) fun y hy ↦ ?_
  · rw [pow_one, ClassTwoExt.pow_prime_eq_of_odd hp2]
    exact ⟨rfl, by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hz.1, hz.2.1, hz.2.2],
      by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hz.1, hz.2.1, hz.2.2],
      by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hz.1, hz.2.1, hz.2.2],
      by simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hz.1, hz.2.1, hz.2.2]⟩
  · let u : H2ABQuot p := ⟨![y.w 0, 0, 0, 0], 0⟩
    have hu : u ∈ h2ABSubB1 p := ⟨rfl, rfl, rfl⟩
    have hup : u ^ p = y := by
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2]
      ext m <;> [exact (congrFun hy.1 m).symm;
        fin_cases m <;> simp [u, Fin.sum_univ_four, h2ABQ, Fin.tail,
          hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]]
    exact hup ▸ by simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hu

private instance instNormalH2ABSubB1AgemoTarget (p : ℕ) [Fact p.Prime] :
    (h2ABSubB1_agemoTarget p).Normal := Subgroup.normal_of_le_center fun y hy ↦ by
  rw [h2AB_center_eq, ClassTwoExt.mem_ker_vHom_iff]; exact hy.1

private lemma h2ABSubC_mem_iff_card_quotient_le {p : ℕ} [Fact p.Prime] (x : H2ABQuot p) :
    x ∈ h2ABSubC p ↔
      Nat.card ↥(commImageSubgroup (x : H2ABQuot p ⧸ h2ABSubB1_agemoTarget p)) ≤ p ^ 2 := by
  let N := h2ABSubB1_agemoTarget p
  have hN : ∀ y : H2ABQuot p, y ∈ N ↔
      y.v = 0 ∧ y.w 1 = 0 ∧ y.w 2 = 0 ∧ y.w 3 = 0 ∧ y.w 4 = 0 := fun _ ↦ Iff.rfl
  have hcQ : commutator (H2ABQuot p ⧸ N) ≤ Subgroup.center (H2ABQuot p ⧸ N) :=
    commutator_le_center_quotient Group.ClassTwoZModExtension.commutator_le_center N
  have hp : p.Prime := Fact.out
  constructor
  · intro hx3
    have hx3' : x.v 3 = 0 := hx3
    classical
    let f : ZMod p × ZMod p → (H2ABQuot p ⧸ N) := fun u ↦
      ((⟨0, ![0, x.v 0 * u.2, u.1, x.v 1 * u.2, x.v 2 * u.2]⟩ : H2ABQuot p) : H2ABQuot p ⧸ N)
    have hle : ∀ q ∈ commImageSubgroup (x : H2ABQuot p ⧸ N),
        ∃ u : ZMod p × ZMod p, q = f u := by
      intro q hq
      obtain ⟨gbar, rfl⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center hcQ).mp hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gbar
      refine ⟨(x.v 1 * g.v 2 - x.v 2 * g.v 1, g.v 3), ?_⟩
      rw [← QuotientGroup.mk'_apply N x, ← QuotientGroup.mk'_apply N g,
        ← map_commutatorElement, QuotientGroup.mk'_apply]
      apply QuotientGroup.eq.mpr
      have hcw := commutatorElement_h2AB_w p x g
      have hinv : (⁅x, g⁆ : H2ABQuot p)⁻¹ = ⟨0, -⁅x, g⁆.w⟩ := by
        apply mul_left_cancel (a := ⁅x, g⁆)
        rw [mul_inv_cancel, show ⁅x, g⁆ = ⟨0, ⁅x, g⁆.w⟩ from by
            ext i <;> [exact congrFun (comm_v_eq_zero' x g) i; rfl],
          ClassTwoExt.zero_mk_mul, add_neg_cancel]; rfl
      rw [hinv, ClassTwoExt.zero_mk_mul, hN]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp [hcw.2.1, hcw.2.2.1, hcw.2.2.2.1, hcw.2.2.2.2, hx3']
    have hinj : Function.Injective (fun q : ↥(commImageSubgroup (x : H2ABQuot p ⧸ N)) ↦
        Classical.choose (hle q.1 q.2)) := fun q₁ q₂ h ↦ Subtype.ext <|
      (Classical.choose_spec (hle q₁.1 q₁.2)).trans <|
        (congrArg f h).trans (Classical.choose_spec (hle q₂.1 q₂.2)).symm
    exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by rw [Nat.card_prod, Nat.card_zmod, sq])
  · intro hle; by_contra hx3
    let g : (Fin 3 → ZMod p) → H2ABQuot p := fun t ↦ ⟨![t 0, t 1, t 2, 0], 0⟩
    have hmem_g : ∀ t, ((⁅x, g t⁆ : H2ABQuot p) : H2ABQuot p ⧸ N) ∈
        commImageSubgroup (x : H2ABQuot p ⧸ N) := fun t ↦ by
      rw [← QuotientGroup.mk'_apply N (⁅x, g t⁆), map_commutatorElement]
      exact commutatorElement_mem_commImageSubgroup _ _
    have hinj : Function.Injective fun t ↦
        (⟨((⁅x, g t⁆ : H2ABQuot p) : H2ABQuot p ⧸ N), hmem_g t⟩ :
          ↥(commImageSubgroup (x : H2ABQuot p ⧸ N))) := fun t₁ t₂ ht ↦ by
      have heq := QuotientGroup.eq.mp (congrArg Subtype.val ht)
      rw [show ⁅x, g t₁⁆⁻¹ = ⟨0, -⁅x, g t₁⁆.w⟩ from by
        apply mul_left_cancel (a := ⁅x, g t₁⁆)
        rw [mul_inv_cancel, show ⁅x, g t₁⁆ = ⟨0, ⁅x, g t₁⁆.w⟩ from by
            ext i <;> [exact congrFun (comm_v_eq_zero' x (g t₁)) i; rfl],
          ClassTwoExt.zero_mk_mul, add_neg_cancel]; rfl,
        show ⁅x, g t₂⁆ = ⟨0, ⁅x, g t₂⁆.w⟩ from by
          ext i <;> [exact congrFun (comm_v_eq_zero' x (g t₂)) i; rfl],
        ClassTwoExt.zero_mk_mul, hN] at heq
      have hw1 := commutatorElement_h2AB_w p x (g t₁)
      have hw2 := commutatorElement_h2AB_w p x (g t₂)
      have ht0 : t₁ 0 = t₂ 0 := mul_left_cancel₀ hx3 <| by
        have h := heq.2.1; simp only [Pi.add_apply, Pi.neg_apply, hw1.2.1, hw2.2.1, g] at h
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)
      have ht1 : t₁ 1 = t₂ 1 := mul_left_cancel₀ hx3 <| by
        have h := heq.2.2.2.1; simp only [Pi.add_apply, Pi.neg_apply, hw1.2.2.2.1, hw2.2.2.2.1,
          g] at h
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)
      have ht2 : t₁ 2 = t₂ 2 := mul_left_cancel₀ hx3 <| by
        have h := heq.2.2.2.2; simp only [Pi.add_apply, Pi.neg_apply, hw1.2.2.2.2, hw2.2.2.2.2,
          g] at h
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)
      ext i; fin_cases i <;> assumption
    have h3 : p ^ 3 ≤ Nat.card ↥(commImageSubgroup (x : H2ABQuot p ⧸ N)) :=
      (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] :
        Nat.card (Fin 3 → ZMod p) = p ^ 3) ▸ Nat.card_le_card_of_injective _ hinj
    exact absurd (h3.trans hle) (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by decide)))

private lemma h2ABSubC_map_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (H2ABQuot p)) :
    (h2ABSubC p).map φ.toMonoidHom = h2ABSubC p := by
  let N := h2ABSubB1_agemoTarget p
  have hN_map : N.map φ.toMonoidHom = N := by
    dsimp only [N]
    rw [← h2ABSubB1_agemo_eq hp2, Subgroup.map_agemo, h2ABSubB1_map_eq hp2 φ]
  let φbar : (H2ABQuot p ⧸ N) ≃* (H2ABQuot p ⧸ N) :=
    QuotientGroup.congr N N φ hN_map
  have hle : ∀ x ∈ h2ABSubC p, φ x ∈ h2ABSubC p := fun x hx ↦ by
    rw [h2ABSubC_mem_iff_card_quotient_le] at hx ⊢
    rwa [show (φ x : H2ABQuot p ⧸ N) = φbar (x : H2ABQuot p ⧸ N) from rfl,
      natCard_commImageSubgroup_mulEquiv φbar]
  have hle' : (h2ABSubC p).map φ.toMonoidHom ≤ h2ABSubC p := by
    rintro _ ⟨x, hx, rfl⟩; exact hle x hx
  have hcard : Nat.card ↥((h2ABSubC p).map φ.toMonoidHom) = Nat.card ↥(h2ABSubC p) :=
    Nat.card_congr (Subgroup.equivMapOfInjective _ _ φ.injective).symm.toEquiv
  exact Subgroup.eq_of_le_of_card_ge hle' hcard.ge

private lemma h2AB_phi_v_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (H2ABQuot p)) :
    (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0)).v = ![1, 0, 0, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 1)).v = ![0, 1, 0, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)).v = ![0, 0, 1, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3)).v = ![0, 0, 0, 1] := by
  let gA : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0
  let gB : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 1
  let gC : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2
  let gD : H2ABQuot p := Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3
  obtain ⟨hrelA, hrelB, hrelC, hrelD⟩ := h2AB_gen_pow_eq (p := p)
  have hφaB1 : φ gA ∈ h2ABSubB1 p :=
    (h2ABSubB1_map_eq hp2 φ) ▸ Subgroup.mem_map_of_mem _ (by simp [h2ABSubB1, gA])
  have hφbA : φ gB ∈ h2ABSubA p :=
    (h2ABSubA_map_eq φ) ▸ Subgroup.mem_map_of_mem _ ((mem_h2ABSubA_iff hp2 gB).mpr (by simp [gB]))
  have hφcC : φ gC ∈ h2ABSubC p :=
    (h2ABSubC_map_eq hp2 φ) ▸ Subgroup.mem_map_of_mem _ (by simp [h2ABSubC, gC])
  set i : ZMod p := (φ gA).v 0
  have hi0 : i ≠ 0 := fun h0 ↦ by
    have hmemZ : φ gA ∈ Subgroup.center (H2ABQuot p) := by
      rw [h2AB_center_eq, ClassTwoExt.mem_ker_vHom_iff]
      ext m; fin_cases m <;> simp [i, h0, hφaB1.1, hφaB1.2.1, hφaB1.2.2]
    have hgZ : gA ∈ Subgroup.center (H2ABQuot p) := by
      have hmap := (Subgroup.characteristic_iff_map_le.mp inferInstance) φ.symm
        (Subgroup.mem_map_of_mem _ hmemZ)
      simpa using hmap
    rw [h2AB_center_eq, ClassTwoExt.mem_ker_vHom_iff] at hgZ
    have h0' := congrFun hgZ 0; simp [gA] at h0'
  have hφa : (φ gA).v = ![i, 0, 0, 0] := by
    ext m; fin_cases m <;> simp [i, hφaB1.1, hφaB1.2.1, hφaB1.2.2]
  set s : ZMod p := (φ gC).v 0; set t : ZMod p := (φ gC).v 1; set k : ZMod p := (φ gC).v 2
  have hc3 : (φ gC).v 3 = 0 := hφcC
  have hφc_init : (φ gC).v = ![s, t, k, 0] := by ext m; fin_cases m <;> simp [s, t, k, hc3]
  have hk1 : k = 1 := by
    have hwA : ((φ gA) ^ p).w = ⁅φ gA, φ gC⁆.w :=
      congrArg Group.ClassTwoZModExtension.w
        (by rw [← map_pow, ← map_commutatorElement, hrelA])
    rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwA
    have h0 := congrFun hwA 0
    rw [(commutatorElement_h2AB_w p (φ gA) (φ gC)).1, hφa, hφc_init] at h0
    exact mul_left_cancel₀ hi0 <|
      (by simpa [Fin.sum_univ_four, h2ABQ, Fin.tail] using h0 : i = i * k).symm.trans
        (mul_one i).symm
  have hφc1 : (φ gC).v = ![s, t, 1, 0] := by rw [hφc_init, hk1]
  set r : ZMod p := (φ gB).v 0; set j : ZMod p := (φ gB).v 1
  have hφb_init : (φ gB).v = ![r, j, 0, 0] := by
    ext m; fin_cases m <;> simp [r, j, (mem_h2ABSubA_iff hp2 _).mp hφbA]
  set u : ZMod p := (φ gD).v 0; set v : ZMod p := (φ gD).v 1
  set w : ZMod p := (φ gD).v 2; set l : ZMod p := (φ gD).v 3
  have hφd_init : (φ gD).v = ![u, v, w, l] := by ext m; fin_cases m <;> simp [u, v, w, l]
  have hcd_v : (φ (gC * gD)).v = ![s + u, t + v, 1 + w, l] := by
    rw [map_mul, Group.ClassTwoZModExtension.mul_v, hφc1, hφd_init]
    ext m; fin_cases m <;> simp
  have hwB : ((φ gB) ^ p).w = ⁅φ gA, φ (gC * gD)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, hrelB])
  have hwC : ((φ gC) ^ p).w = ⁅φ gB, φ (gC * gD)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, hrelC])
  have hwD : ((φ gD) ^ p).w = ⁅φ gB, φ gD⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, hrelD])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwB hwC hwD
  have hcwB := commutatorElement_h2AB_w p (φ gA) (φ (gC * gD))
  have hcwC := commutatorElement_h2AB_w p (φ gB) (φ (gC * gD))
  have hcwD := commutatorElement_h2AB_w p (φ gB) (φ gD)
  have hj_il : j = i * l := by
    have h1 := congrFun hwB 1; rw [hcwB.2.1, hφb_init, hφa, hcd_v] at h1
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail] using h1
  have hrj : r + j = i * (1 + w) := by
    have h0 := congrFun hwB 0; rw [hcwB.1, hφb_init, hφa, hcd_v] at h0
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail] using h0
  have hdw2 : w = j * w := by
    have h2 := congrFun hwD 2; rw [hcwD.2.2.1, hφd_init, hφb_init] at h2
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail] using h2
  have hdw3 : w + l = j * l := by
    have h3 := congrFun hwD 3; rw [hcwD.2.2.2.1, hφd_init, hφb_init] at h3
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail] using h3
  have hl0 : l ≠ 0 := fun hl ↦ by
    have hj0 : j = 0 := by rw [hj_il, hl, mul_zero]
    have h2 := congrFun hwC 2; rw [hcwC.2.2.1, hφc1, hφb_init, hcd_v] at h2
    simp [Fin.sum_univ_four, h2ABQ, Fin.tail, hj0] at h2
  have hj1 : j = 1 := by
    by_contra hj_ne
    have hw_0 : w = 0 := by
      have hmul : (1 - j) * w = 0 := by
        calc (1 - j) * w = w - j * w := by ring
          _ = 0 := sub_eq_zero.mpr hdw2
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hj_ne))
    have hl_0 : l = 0 := by
      have hmul : (1 - j) * l = 0 := by
        calc (1 - j) * l = (w + l) - j * l := by rw [hw_0, zero_add]; ring
          _ = 0 := sub_eq_zero.mpr hdw3
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hj_ne))
    exact hl0 hl_0
  have hw0 : w = 0 := by rw [hj1, one_mul, add_eq_right] at hdw3; exact hdw3
  have hl1 : l = 1 := by
    have h3 := congrFun hwC 3; rw [hcwC.2.2.2.1, hφc1, hφb_init, hcd_v] at h3
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail, hj1] using h3.symm
  have hi1 : i = 1 := by simpa [hj1, hl1] using hj_il.symm
  have hr0 : r = 0 := by simpa [hi1, hw0, hj1] using hrj
  have hv0 : v = 0 := by
    have h1 := congrFun hwD 1; rw [hcwD.2.1, hφd_init, hφb_init] at h1
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail, hr0, hl1] using h1
  have hu0 : u = 0 := by
    have h0 := congrFun hwD 0; rw [hcwD.1, hφd_init, hφb_init] at h0
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail, hr0, hw0, hv0] using h0
  have ht0 : t = 0 := by
    have h1 := congrFun hwC 1; rw [hcwC.2.1, hφc1, hφb_init, hcd_v] at h1
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail, hr0, hl1] using h1
  have hs0 : s = 0 := by
    have h0 := congrFun hwC 0; rw [hcwC.1, hφc1, hφb_init, hcd_v] at h0
    simpa [Fin.sum_univ_four, h2ABQ, Fin.tail, hr0, hw0, ht0] using h0
  exact ⟨by rw [hφa, hi1], by rw [hφb_init, hr0, hj1], by rw [hφc1, hs0, ht0],
    by rw [hφd_init, hu0, hv0, hw0, hl1]⟩

private lemma h2AB_isMillerGroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (H2ABQuot p) := by
  refine isMillerGroup_of_centralAutSubgroup_eq_top
    (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
      (h2AB_commutator_eq p) (h2AB_center_eq p)).1
    (fun _ ↦ by
      have h02 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm'
        (Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) 0)
        (Group.ClassTwoZModExtension.gen (p := p) (h2ABQ p) (h2ABC p) 2))
      have h0 := (commutatorElement_h2AB_w p
        (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0)
        (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)).1
      rw [h02] at h0; simp at h0) ?_
  rw [Subgroup.eq_top_iff']; intro φ; obtain ⟨h0, h1, h2, h3⟩ := h2AB_phi_v_eq hp2 φ
  let F := (ClassTwoExt.vHom (h2ABQ p) (h2ABC p)).comp φ.toMonoidHom
  have hgen : ∀ i : Fin 4, (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i)).v =
      (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i).v := fun j ↦ by
    fin_cases j
    · change (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 0)).v = _
      rw [h0, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
    · change (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 1)).v = _
      rw [h1, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
    · change (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 2)).v = _
      rw [h2, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
    · change (φ (Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) 3)).v = _
      rw [h3, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
  have hlist : ∀ (v : Fin 4 → ZMod p) (L : List (Fin 4)),
      F ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i ^
        (v i).val).prod) =
        ClassTwoExt.vHom (h2ABQ p) (h2ABC p)
          ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i ^
            (v i).val).prod) := by
    intro v L; induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]; congr 1; simp [F, hgen i]
  rw [MulAut.mem_centralAutSubgroup_iff]; intro a
  rw [h2AB_center_eq, ClassTwoExt.mem_ker_vHom_iff,
    Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.inv_v]
  have hzw : (φ (⟨0, a.w⟩ : H2ABQuot p)).v = 0 :=
    ClassTwoExt.mem_ker_vHom_iff.mp <| (h2AB_center_eq p) ▸
      (Subgroup.characteristic_iff_map_le.mp inferInstance) φ
        (Subgroup.mem_map_of_mem φ.toMonoidHom (Group.ClassTwoZModExtension.zero_mk_mem_center a.w))
  have ha : (φ a).v = a.v := by
    have hnf := Group.ClassTwoZModExtension.normalForm_eq a
    have hvprod : (φ (((List.finRange 4).map fun i ↦
        Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i ^ (a.v i).val).prod)).v =
        (((List.finRange 4).map fun i ↦
          Group.ClassTwoZModExtension.gen (h2ABQ p) (h2ABC p) i ^ (a.v i).val).prod).v :=
      Multiplicative.ofAdd.injective (hlist a.v (List.finRange 4))
    conv_lhs => rw [hnf, map_mul, Group.ClassTwoZModExtension.coe_ofW_apply,
      Group.ClassTwoZModExtension.mul_v, hvprod, hzw, add_zero]
    conv_rhs =>
      rw [hnf, Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.coe_ofW_apply]
    simp
  rw [ha, neg_add_cancel]

/-- `h2CommABSubgroup p` is normal in `MinimumOrderH2 p`. -/
@[expose] instance instNormalH2CommABSubgroup (p : ℕ) [Fact p.Prime] :
    (h2CommABSubgroup p).Normal := Subgroup.normal_of_le_center <| Subgroup.zpowers_le.mpr <| by
  rw [commutatorElement_h2GenA_h2GenB, center_minimumOrderH2_eq]
  exact ClassTwoExt.mem_ker_vHom_iff.mpr rfl

private noncomputable def h2CommABQuotientEquiv (p : ℕ) [Fact p.Prime] :
    MinimumOrderH2 p ⧸ h2CommABSubgroup p ≃* H2ABQuot p := by
  let N := Subgroup.zpowers (⟨0, Pi.single 0 1⟩ : MinimumOrderH2 p)
  have : N.Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (Group.ClassTwoZModExtension.zero_mk_mem_center _))
  let proj : MinimumOrderH2 p →* H2ABQuot p :=
    { toFun := fun a ↦ ⟨a.v, Fin.tail a.w⟩, map_one' := rfl
      map_mul' := fun a b ↦ by ext i <;> [rfl; simp [h2ABQ, h2ABC, Fin.tail, Finset.sum_apply]] }
  have hker : proj.ker = N := by
    refine le_antisymm (fun a ha ↦ ?_) (Subgroup.zpowers_le.mpr (by
      rw [MonoidHom.mem_ker]; ext i; · rfl
      · change (Fin.tail (Pi.single 0 (1 : ZMod p))) i = 0; simp [Fin.tail, i.succ_ne_zero]))
    rw [MonoidHom.mem_ker] at ha; rw [Subgroup.mem_zpowers_iff]; refine ⟨(a.w 0).val, ?_⟩
    rw [zpow_natCast, ClassTwoExt.zero_mk_pow]; ext i
    · exact (congrFun (congrArg Group.ClassTwoZModExtension.v ha) i).symm
    · refine Fin.cases (by simp) (fun j ↦ ?_) i
      have hj : a.w j.succ = 0 := congrFun (congrArg Group.ClassTwoZModExtension.w ha) j; simp [hj]
  exact (QuotientGroup.quotientMulEquivOfEq
    (by rw [h2CommABSubgroup_def, commutatorElement_h2GenA_h2GenB])).trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective proj fun a ↦ ⟨⟨a.v, Fin.cons 0 a.w⟩, rfl⟩))

/-- For every prime `p`, the quotient `MinimumOrderH2 p ⧸ h2CommABSubgroup p` is a special
$p$-group. -/
theorem isSpecialPGroup_quotient_h2CommABSubgroup (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup p (MinimumOrderH2 p ⧸ h2CommABSubgroup p) :=
  (isSpecialPGroup_congr (h2CommABQuotientEquiv p)).mpr
    (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
      (h2AB_commutator_eq p) (h2AB_center_eq p)).1

/-- For every odd prime `p`, the quotient `MinimumOrderH2 p ⧸ h2CommABSubgroup p` is a Miller
group. -/
theorem isMillerGroup_quotient_h2CommABSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (MinimumOrderH2 p ⧸ h2CommABSubgroup p) :=
  (Group.isMillerGroup_congr (h2CommABQuotientEquiv p)).mpr (h2AB_isMillerGroup hp2)

end MinimumOrderH2Quotient

end Papers.arxiv_1607_02247

end
