module

public import Papers.arxiv_1607_02247.CarantiTheorems
public import Papers.arxiv_1607_02247.CounterexampleGroup

import PaperLib.GroupTheory.PGroup.SpecialNonCapable

/-!
# Minimum-Order Special Miller $p$-Group $H_1$ and Order Lower Bounds

Formalization of the rank- and order-minimality remark in Section 5 of R. D. Kitture and
M. K. Yadav, *Note on Caranti's Method of Construction of Miller groups* (`arXiv:1607.02247v1`,
CC0 1.0, `main.tex`), together with the minimum-order Method 1
base group $H_1$ of order $p^9$. All declarations live in `namespace Papers.arxiv_1607_02247`:

1. **Order lower bounds**: any odd-prime `IsMethodOneBase p H` has `4 ≤ Group.rank H` and
   `p ^ 9 ≤ Nat.card H`; under `IsMethodTwoBase p H`, `p ^ 10 ≤ Nat.card H`.
2. **Minimum Method 1 base `MinimumOrderH1`**: order-$p^9$, rank-$4$ special Miller $p$-group
   ($R_1$) satisfying `(I)`–`(II)` and failing `(III)`, with admissible `h1CommABSubgroup p`
   whose quotient is a special Miller $p$-group.

## Main declarations

* `IsMethodOneBase.four_le_rank`, `IsMethodOneBase.pow_nine_le_natCard`,
  `IsMethodTwoBase.pow_ten_le_natCard`
* `MinimumOrderH1`, `natCard_minimumOrderH1`, `isMillerGroup_minimumOrderH1`,
  `isMethodOneBase_minimumOrderH1`, `not_isMethodTwoBase_minimumOrderH1`, `h1CommABSubgroup`,
  `isSpecialPGroup_quotient_h1CommABSubgroup`, `isMillerGroup_quotient_h1CommABSubgroup`

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0), Section 5
  (`lines 537–540` and `lines 756–765`, group $H_1$ with relations $R_1$).
-/

public section

namespace Papers.arxiv_1607_02247

open scoped ClassTwoExt commutatorElement IsMulCommutative

/-! ### 1. Rank and Order Lower Bounds for Caranti Base Groups -/

section OrderBounds

/-- Every finite odd-prime Method 1 base group `H` has rank at least `4`. -/
theorem IsMethodOneBase.four_le_rank {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Type*} [Group H] [Finite H] (h : IsMethodOneBase p H) : 4 ≤ Group.rank H := by
  have hp : p.Prime := Fact.out
  have hlt_card : Nat.card ↥((⊤ : Subgroup H).agemo p 1) < Nat.card ↥(commutator H) :=
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.agemo_lt_commutator.le))
      fun heq ↦ h.agemo_lt_commutator.ne
        (Subgroup.eq_of_le_of_card_ge h.agemo_lt_commutator.le heq.ge)
  rw [h.natCard_agemo_eq_pow_rank hp2] at hlt_card
  have hlt_exp : Group.rank H < (Group.rank H).choose 2 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (hlt_card.trans_le h.isSpecialPGroup.natCard_commutator_le_pow_rank_choose_two)
  by_contra hlt; push Not at hlt; interval_cases hr : Group.rank H <;> simp_all

/-- Every finite odd-prime Method 1 base group `H` has order at least `p ^ 9`. -/
theorem IsMethodOneBase.pow_nine_le_natCard {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Type*} [Group H] [Finite H] (h : IsMethodOneBase p H) : p ^ 9 ≤ Nat.card H := by
  have hp : p.Prime := Fact.out
  have hr4 : 4 ≤ Group.rank H := h.four_le_rank hp2
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp
    ((isSpecialPGroup_iff.mp h.isSpecialPGroup).1.to_subgroup (commutator H))
  have hlt_card : Nat.card ↥((⊤ : Subgroup H).agemo p 1) < Nat.card ↥(commutator H) :=
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.agemo_lt_commutator.le))
      fun heq ↦ h.agemo_lt_commutator.ne
        (Subgroup.eq_of_le_of_card_ge h.agemo_lt_commutator.le heq.ge)
  rw [h.natCard_agemo_eq_pow_rank hp2, hm] at hlt_card
  have hm_ge : Group.rank H + 1 ≤ m := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_card
  have hquot : Nat.card (H ⧸ commutator H) = p ^ Group.rank H := by
    rw [h.isSpecialPGroup.commutator_eq_center_of_not_isMulCommutative h.not_isMulCommutative,
      h.isSpecialPGroup.natCard_quotient_center_eq_pow_rank h.not_isMulCommutative]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator H), hquot, hm, ← pow_add]
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- Every finite odd-prime Method 2 base group `H` has order at least `p ^ 10`. -/
theorem IsMethodTwoBase.pow_ten_le_natCard {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Type*} [Group H] [Finite H] (h : IsMethodTwoBase p H) : p ^ 10 ≤ Nat.card H := by
  have hr4 := h.toMethodOneBase.four_le_rank hp2
  have hch : 6 ≤ (Group.rank H).choose 2 := by
    simpa [show (4 : ℕ).choose 2 = 6 by decide] using Nat.choose_le_choose 2 hr4
  rw [h.natCard_eq]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

end OrderBounds

/-! ### 2. Shared 4-Generator `ClassTwoZModExtension` Helpers -/

section SharedHelpers

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma comm_v_eq_zero {p n : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {q : Fin n → W} {c : Fin n → Fin n → W}
    (a b : Group.ClassTwoZModExtension p n W q c) : ⁅a, b⁆.v = 0 :=
  ClassTwoExt.mem_ker_vHom_iff.mp
    (ClassTwoExt.commutator_le_ker_vHom _ _
      (_root_.commutator_def (Group.ClassTwoZModExtension p n W q c) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))

private lemma commutatorElement_four_w {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {q : Fin 4 → W} {c : Fin 4 → Fin 4 → W}
    (a b : Group.ClassTwoZModExtension p 4 W q c) :
    ⁅a, b⁆.w = (a.v 0 * b.v 1 - a.v 1 * b.v 0) • c 0 1 +
      (a.v 0 * b.v 2 - a.v 2 * b.v 0) • c 0 2 + (a.v 0 * b.v 3 - a.v 3 * b.v 0) • c 0 3 +
      (a.v 1 * b.v 2 - a.v 2 * b.v 1) • c 1 2 + (a.v 1 * b.v 3 - a.v 3 * b.v 1) • c 1 3 +
      (a.v 2 * b.v 3 - a.v 3 * b.v 2) • c 2 3 := by
  rw [ClassTwoExt.commutatorElement_eq, Fin.sum_univ_four]
  simp only [show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by decide,
    show Finset.Iio (2 : Fin 4) = {0, 1} by decide,
    show Finset.Iio (3 : Fin 4) = {0, 1, 2} by decide, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), zero_add]
  abel

private lemma natCard_commImageSubgroup_le_of_factor {G B : Type*} [Group G] [Finite B]
    (hc : commutator G ≤ Subgroup.center G) (x : G) (f : B → G)
    (hf : ∀ g : G, ∃ u : B, ⁅x, g⁆ = f u) : Nat.card ↥(commImageSubgroup x) ≤ Nat.card B := by
  classical
  have hmem : ∀ y : ↥(commImageSubgroup x), ∃ g : G, ⁅x, g⁆ = y.1 := fun y ↦
    (mem_commImageSubgroup_iff_of_commutator_le_center hc).mp y.2
  refine Nat.card_le_card_of_injective
    (fun y ↦ Classical.choose (hf (Classical.choose (hmem y)))) fun y₁ y₂ hproj ↦ Subtype.ext <|
      (Classical.choose_spec (hmem y₁)).symm.trans <|
        (Classical.choose_spec (hf (Classical.choose (hmem y₁)))).trans <|
        (congrArg f hproj).trans <|
        (Classical.choose_spec (hf (Classical.choose (hmem y₂)))).symm.trans
        (Classical.choose_spec (hmem y₂))

private lemma pow_three_le_of_w_proj {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] [Finite W] {q : Fin 4 → W} {c : Fin 4 → Fin 4 → W}
    (x : Group.ClassTwoZModExtension p 4 W q c)
    (g : (Fin 3 → ZMod p) → Group.ClassTwoZModExtension p 4 W q c)
    (f : W → Fin 3 → ZMod p) (c₀ c₁ c₂ : ZMod p) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hf : ∀ t, f ⁅x, g t⁆.w = ![c₀ * t 0, c₁ * t 1, c₂ * t 2]) :
    p ^ 3 ≤ Nat.card ↥(commImageSubgroup x) := by
  have hinj : Function.Injective fun t ↦ ⁅x, g t⁆ := fun t₁ t₂ ht ↦ by
    have hfw := congrArg (fun z : Group.ClassTwoZModExtension p 4 W q c ↦ f z.w) ht
    rw [hf t₁, hf t₂] at hfw; ext i; fin_cases i <;>
      [exact mul_left_cancel₀ hc₀ (congrFun hfw 0);
       exact mul_left_cancel₀ hc₁ (congrFun hfw 1);
       exact mul_left_cancel₀ hc₂ (congrFun hfw 2)]
  exact (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] :
    Nat.card (Fin 3 → ZMod p) = p ^ 3) ▸ Nat.card_le_card_of_injective
      (fun t ↦ (⟨⁅x, g t⁆, commutatorElement_mem_commImageSubgroup x (g t)⟩ :
        ↥(commImageSubgroup x))) fun _ _ h ↦ hinj (congrArg Subtype.val h)

private lemma mem_centralAut_of_gen_v_eq {p n : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {q : Fin n → W} {c : Fin n → Fin n → W}
    (hZ : Subgroup.center (Group.ClassTwoZModExtension p n W q c) =
      (ClassTwoExt.vHom (p := p) q c).ker)
    (φ : MulAut (Group.ClassTwoZModExtension p n W q c))
    (hgen : ∀ i : Fin n, (φ (Group.ClassTwoZModExtension.gen (p := p) q c i)).v =
      (Group.ClassTwoZModExtension.gen (p := p) q c i).v) :
    φ ∈ MulAut.centralAutSubgroup (Group.ClassTwoZModExtension p n W q c) := by
  let F := (ClassTwoExt.vHom (p := p) q c).comp φ.toMonoidHom
  have hlist : ∀ (v : Fin n → ZMod p) (L : List (Fin n)),
      F ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (p := p) q c i ^ (v i).val).prod) =
        ClassTwoExt.vHom (p := p) q c
          ((L.map fun i ↦ Group.ClassTwoZModExtension.gen (p := p) q c i ^ (v i).val).prod) := by
    intro v L; induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]; congr 1; simp [F, hgen i]
  rw [MulAut.mem_centralAutSubgroup_iff]; intro a
  rw [hZ, ClassTwoExt.mem_ker_vHom_iff,
    Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.inv_v]
  have hzw : (φ (⟨0, a.w⟩ : Group.ClassTwoZModExtension p n W q c)).v = 0 :=
    ClassTwoExt.mem_ker_vHom_iff.mp <| hZ ▸
      (Subgroup.characteristic_iff_map_le.mp inferInstance) φ
        (Subgroup.mem_map_of_mem φ.toMonoidHom (Group.ClassTwoZModExtension.zero_mk_mem_center a.w))
  have ha : (φ a).v = a.v := by
    have hnf := Group.ClassTwoZModExtension.normalForm_eq a
    have hvprod : (φ (((List.finRange n).map fun i ↦
        Group.ClassTwoZModExtension.gen (p := p) q c i ^ (a.v i).val).prod)).v =
        (((List.finRange n).map fun i ↦
          Group.ClassTwoZModExtension.gen (p := p) q c i ^ (a.v i).val).prod).v :=
      Multiplicative.ofAdd.injective (hlist a.v (List.finRange n))
    conv_lhs => rw [hnf, map_mul, Group.ClassTwoZModExtension.coe_ofW_apply,
      Group.ClassTwoZModExtension.mul_v, hvprod, hzw, add_zero]
    conv_rhs =>
      rw [hnf, Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.coe_ofW_apply]
    simp
  rw [ha, neg_add_cancel]

private lemma isMillerGroup_of_four_gen_v_eq {p : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] {q : Fin 4 → W} {c : Fin 4 → Fin 4 → W}
    (hC : commutator (Group.ClassTwoZModExtension p 4 W q c) =
      (ClassTwoExt.vHom (p := p) q c).ker)
    (hZ : Subgroup.center (Group.ClassTwoZModExtension p 4 W q c) =
      (ClassTwoExt.vHom (p := p) q c).ker)
    (hnc : ¬ IsMulCommutative (Group.ClassTwoZModExtension p 4 W q c))
    (hφ : ∀ φ : MulAut (Group.ClassTwoZModExtension p 4 W q c),
      (φ (Group.ClassTwoZModExtension.gen (p := p) q c 0)).v = ![1, 0, 0, 0] ∧
      (φ (Group.ClassTwoZModExtension.gen (p := p) q c 1)).v = ![0, 1, 0, 0] ∧
      (φ (Group.ClassTwoZModExtension.gen (p := p) q c 2)).v = ![0, 0, 1, 0] ∧
      (φ (Group.ClassTwoZModExtension.gen (p := p) q c 3)).v = ![0, 0, 0, 1]) :
    Group.IsMillerGroup (Group.ClassTwoZModExtension p 4 W q c) := by
  refine isMillerGroup_of_centralAutSubgroup_eq_top
    (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom hC hZ).1 hnc ?_
  rw [Subgroup.eq_top_iff']; intro φ; obtain ⟨h0, h1, h2, h3⟩ := hφ φ
  refine mem_centralAut_of_gen_v_eq hZ φ fun j ↦ ?_
  fin_cases j
  · change (φ (Group.ClassTwoZModExtension.gen (p := p) q c 0)).v = _
    rw [h0, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
  · change (φ (Group.ClassTwoZModExtension.gen (p := p) q c 1)).v = _
    rw [h1, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
  · change (φ (Group.ClassTwoZModExtension.gen (p := p) q c 2)).v = _
    rw [h2, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp
  · change (φ (Group.ClassTwoZModExtension.gen (p := p) q c 3)).v = _
    rw [h3, Group.ClassTwoZModExtension.gen_v]; ext m; fin_cases m <;> simp

private lemma lin_indep_pow_prime {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] {q : Fin n → W} {c : Fin n → Fin n → W}
    (hq : ∀ v : Fin n → ZMod p, (∑ i : Fin n, v i • q i) = 0 → v = 0)
    (φ : MulAut (Group.ClassTwoZModExtension p n W q c)) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    {w₀ : W} (r₀ r₁ : ZMod p)
    (hp₀ : (φ (Group.ClassTwoZModExtension.gen (p := p) q c i₀)) ^ p = ⟨0, r₀ • w₀⟩)
    (hp₁ : (φ (Group.ClassTwoZModExtension.gen (p := p) q c i₁)) ^ p = ⟨0, r₁ • w₀⟩) : r₀ = 0 := by
  let x : Group.ClassTwoZModExtension p n W q c :=
    Group.ClassTwoZModExtension.gen (p := p) q c i₀ ^ r₁.val *
      (Group.ClassTwoZModExtension.gen (p := p) q c i₁ ^ r₀.val)⁻¹
  have hxp : x ^ p = 1 := by
    apply φ.injective
    rw [map_pow, map_mul, map_inv, map_pow, map_pow,
      ClassTwoExt.mul_pow_prime_of_odd hp2, inv_pow,
      pow_right_comm _ _ p, pow_right_comm _ _ p, hp₀, hp₁,
      ClassTwoExt.zero_mk_pow, ClassTwoExt.zero_mk_pow,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_smul, smul_smul, mul_comm r₁ r₀,
      mul_inv_cancel, map_one]
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hxp
  simpa [x, Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.inv_v,
    ClassTwoExt.pow_v, Group.ClassTwoZModExtension.gen_v,
    ← Nat.cast_smul_eq_nsmul (ZMod p), hne.symm] using
    congrFun (hq x.v (congrArg Group.ClassTwoZModExtension.w hxp)) i₁

private lemma v_ne_zero_of_mulAut {p n : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {q : Fin n → W} {c : Fin n → Fin n → W}
    (hZ : Subgroup.center (Group.ClassTwoZModExtension p n W q c) =
      (ClassTwoExt.vHom (p := p) q c).ker)
    (φ : MulAut (Group.ClassTwoZModExtension p n W q c))
    (x : Group.ClassTwoZModExtension p n W q c) (hx : x.v ≠ 0) : (φ x).v ≠ 0 := fun h0 ↦ by
  have hmem : φ.symm (φ x) ∈ Subgroup.center (Group.ClassTwoZModExtension p n W q c) :=
    (Subgroup.characteristic_iff_map_le.mp inferInstance) φ.symm
      ⟨φ x, hZ ▸ ClassTwoExt.mem_ker_vHom_iff.mpr h0, rfl⟩
  rw [φ.symm_apply_apply] at hmem
  exact hx (ClassTwoExt.mem_ker_vHom_iff.mp (hZ ▸ hmem))

private def subFirstTwo (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (q : Fin 4 → W) (c : Fin 4 → Fin 4 → W) : Subgroup (Group.ClassTwoZModExtension p 4 W q c) where
  carrier := {x | x.v 2 = 0 ∧ x.v 3 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' := fun ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩

private def subLastTwo (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (q : Fin 4 → W) (c : Fin 4 → Fin 4 → W) : Subgroup (Group.ClassTwoZModExtension p 4 W q c) where
  carrier := {x | x.v 0 = 0 ∧ x.v 1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' := fun ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma natCard_subFirstTwo {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] (q : Fin 4 → W) (c : Fin 4 → Fin 4 → W) :
    Nat.card ↥(subFirstTwo p q c) = p ^ 2 * Nat.card W := by
  have heq : ↥(subFirstTwo p q c) ≃ (ZMod p × ZMod p) × W :=
    { toFun := fun x ↦ ((x.1.v 0, x.1.v 1), x.1.w)
      invFun := fun y ↦ ⟨⟨![y.1.1, y.1.2, 0, 0], y.2⟩, rfl, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by ext i <;> [fin_cases i <;> simp [hx.1, hx.2]; rfl])
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_zmod, sq]

private lemma natCard_subLastTwo {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] (q : Fin 4 → W) (c : Fin 4 → Fin 4 → W) :
    Nat.card ↥(subLastTwo p q c) = p ^ 2 * Nat.card W := by
  have heq : ↥(subLastTwo p q c) ≃ (ZMod p × ZMod p) × W :=
    { toFun := fun x ↦ ((x.1.v 2, x.1.v 3), x.1.w)
      invFun := fun y ↦ ⟨⟨![0, 0, y.1.1, y.1.2], y.2⟩, rfl, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by ext i <;> [fin_cases i <;> simp [hx.1, hx.2]; rfl])
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_zmod, sq]

private lemma map_le_or_le_of_union_invariant {G : Type*} [Group G] (A B : Subgroup G)
    (φ : MulAut G) (hinv : ∀ x, (x ∈ A ∨ x ∈ B) → (φ x ∈ A ∨ φ x ∈ B)) (S : Subgroup G)
    (hSA : S ≤ A ∨ S ≤ B) : S.map φ.toMonoidHom ≤ A ∨ S.map φ.toMonoidHom ≤ B := by
  by_contra h; push Not at h; rcases h with ⟨hnotA, hnotB⟩
  rw [Subgroup.map_le_iff_le_comap] at hnotA hnotB
  obtain ⟨x, hxS, hxA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotA
  obtain ⟨y, hyS, hyB⟩ := IsConcreteLE.not_le_iff_exists.mp hnotB
  have hmem : ∀ z ∈ S, z ∈ A ∨ z ∈ B := fun z hz ↦ hSA.imp (fun h' ↦ h' hz) (fun h' ↦ h' hz)
  have hφxB : φ x ∈ B := (hinv x (hmem x hxS)).resolve_left hxA
  have hφyA : φ y ∈ A := (hinv y (hmem y hyS)).resolve_right hyB
  rcases hinv (x * y) (hmem (x * y) (S.mul_mem hxS hyS)) with hxyA | hxyB
  · exact hxA (show φ x ∈ A from by
      rw [← mul_inv_cancel_right (φ x) (φ y), ← map_mul]; exact A.mul_mem hxyA (A.inv_mem hφyA))
  · exact hyB (show φ y ∈ B from by
      rw [← inv_mul_cancel_left (φ x) (φ y), ← map_mul]
      exact B.mul_mem (B.inv_mem hφxB) hxyB)

private lemma map_eq_self_or_swap_of_union_invariant {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (hAB_ne : A ≠ B) (hcard : Nat.card ↥A = Nat.card ↥B) (φ : MulAut G)
    (hinv : ∀ x, (x ∈ A ∨ x ∈ B) → (φ x ∈ A ∨ φ x ∈ B)) :
    (A.map φ.toMonoidHom = A ∧ B.map φ.toMonoidHom = B) ∨
      (A.map φ.toMonoidHom = B ∧ B.map φ.toMonoidHom = A) := by
  have hmap_eq : ∀ S T : Subgroup G, Nat.card ↥S = Nat.card ↥T →
      S.map φ.toMonoidHom ≤ T → S.map φ.toMonoidHom = T := fun S T hST hle ↦
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ φ.injective).symm.toEquiv, hST])
  have hinj_map : ∀ S T : Subgroup G, S.map φ.toMonoidHom = T.map φ.toMonoidHom → S = T :=
    fun S T hST ↦ Subgroup.ext fun x ↦ by
      simpa [Subgroup.mem_map, φ.injective.eq_iff] using SetLike.ext_iff.mp hST (φ x)
  rcases map_le_or_le_of_union_invariant A B φ hinv A (Or.inl le_rfl) with hAA | hAB
  · have hAA' := hmap_eq A A rfl hAA
    rcases map_le_or_le_of_union_invariant A B φ hinv B (Or.inr le_rfl) with hBA | hBB
    · exact absurd (hinj_map B A ((hmap_eq B A hcard.symm hBA).trans hAA'.symm)) hAB_ne.symm
    · exact Or.inl ⟨hAA', hmap_eq B B rfl hBB⟩
  · have hAB' := hmap_eq A B hcard hAB
    rcases map_le_or_le_of_union_invariant A B φ hinv B (Or.inr le_rfl) with hBA | hBB
    · exact Or.inr ⟨hAB', hmap_eq B A hcard.symm hBA⟩
    · exact absurd (hinj_map B A ((hmap_eq B B rfl hBB).trans hAB'.symm)) hAB_ne.symm

private noncomputable def classTwoTailQuotientEquiv {p n m : ℕ} [Fact p.Prime]
    (q : Fin n → (Fin (m + 1) → ZMod p)) (c : Fin n → Fin n → (Fin (m + 1) → ZMod p)) :
    let _ : (Subgroup.zpowers (⟨0, Pi.single 0 1⟩ :
        Group.ClassTwoZModExtension p n (Fin (m + 1) → ZMod p) q c)).Normal :=
      Subgroup.normal_of_le_center
        (Subgroup.zpowers_le.mpr (Group.ClassTwoZModExtension.zero_mk_mem_center _))
    Group.ClassTwoZModExtension p n (Fin (m + 1) → ZMod p) q c ⧸
        Subgroup.zpowers (⟨0, Pi.single 0 1⟩ :
          Group.ClassTwoZModExtension p n (Fin (m + 1) → ZMod p) q c) ≃*
      Group.ClassTwoZModExtension p n (Fin m → ZMod p)
        (fun i ↦ Fin.tail (q i)) (fun i j ↦ Fin.tail (c i j)) := by
  let N := Subgroup.zpowers (⟨0, Pi.single 0 1⟩ :
    Group.ClassTwoZModExtension p n (Fin (m + 1) → ZMod p) q c)
  have _ : N.Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (Group.ClassTwoZModExtension.zero_mk_mem_center _))
  let proj : Group.ClassTwoZModExtension p n (Fin (m + 1) → ZMod p) q c →*
      Group.ClassTwoZModExtension p n (Fin m → ZMod p)
        (fun i ↦ Fin.tail (q i)) (fun i j ↦ Fin.tail (c i j)) :=
    { toFun := fun a ↦ ⟨a.v, Fin.tail a.w⟩, map_one' := rfl
      map_mul' := fun a b ↦ by ext i <;> [rfl; simp [Fin.tail, Finset.sum_apply]] }
  have hker : proj.ker = N := by
    refine le_antisymm (fun a ha ↦ ?_) (Subgroup.zpowers_le.mpr (by
      rw [MonoidHom.mem_ker]; ext i; · rfl
      · change (Fin.tail (Pi.single 0 (1 : ZMod p))) i = 0; simp [Fin.tail, i.succ_ne_zero]))
    rw [MonoidHom.mem_ker] at ha; rw [Subgroup.mem_zpowers_iff]; refine ⟨(a.w 0).val, ?_⟩
    rw [zpow_natCast, ClassTwoExt.zero_mk_pow]; ext i
    · exact (congrFun (congrArg Group.ClassTwoZModExtension.v ha) i).symm
    · refine Fin.cases (by simp) (fun j ↦ ?_) i
      have hj : a.w j.succ = 0 := congrFun (congrArg Group.ClassTwoZModExtension.w ha) j; simp [hj]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective proj fun a ↦ ⟨⟨a.v, Fin.cons 0 a.w⟩, rfl⟩)

private lemma exists_dual_pair_zmod {p : ℕ} [Fact p.Prime] {a b : ZMod p} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v : ZMod p, a * u + b * v = 1 := by
  rcases hab with ha | hb
  · exact ⟨a⁻¹, 0, by simp [mul_inv_cancel₀ ha]⟩
  · exact ⟨0, b⁻¹, by simp [mul_inv_cancel₀ hb]⟩

private lemma solve_bcd_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b₀ b₁ d₂ d₃ : ZMod p}
    (hb0_d : b₀ * (1 + d₂) = 0) (hbc1 : b₁ * (1 + d₂) = 1) (hjd : b₁ * d₃ = 1)
    (hd_sum : d₂ + d₃ = b₁ * d₃) : b₀ = 0 ∧ b₁ = 1 ∧ d₂ = 0 ∧ d₃ = 1 := by
  have hb0 : b₀ = 0 := (mul_eq_zero.mp hb0_d).resolve_right
    fun h0 ↦ by rw [h0, mul_zero] at hbc1; exact zero_ne_one hbc1
  have hd_eq : 1 + d₂ = d₃ := mul_left_cancel₀
    (fun h0 ↦ by rw [h0, zero_mul] at hjd; exact zero_ne_one hjd) (hbc1.trans hjd.symm)
  have h2d2 : 2 * d₂ = 0 := by
    calc 2 * d₂ = (d₂ + (1 + d₂)) - 1 := by ring
      _ = (d₂ + d₃) - 1 := by rw [hd_eq]
      _ = 0 := by rw [hd_sum, hjd, sub_self]
  have hd2 : d₂ = 0 := (mul_eq_zero.mp h2d2).resolve_left (two_ne_zero_zmod hp2)
  have hd3 : d₃ = 1 := by simpa [hd2, hjd] using hd_sum
  exact ⟨hb0, by simpa [hd3] using hjd, hd2, hd3⟩

end SharedHelpers

/-! ### 3. The Order-$p^9$ Minimum Special Miller $p$-Group `MinimumOrderH1` -/

section MinimumOrderH1Group

/-- Power cocycle for `MinimumOrderH1` (`0..4 ↔ [a,b], [a,c], [a,d], [b,c], [b,d]`, with
`[c,d] = 1`). -/
@[expose] def minimumH1Q (p : ℕ) : Fin 4 → (Fin 5 → ZMod p)
  | ⟨0, _⟩ => Pi.single 1 1
  | ⟨1, _⟩ => Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1
  | ⟨2, _⟩ => Pi.single 3 1 + Pi.single 4 1
  | ⟨3, _⟩ => Pi.single 4 1

/-- Definitional unfolding of `minimumH1Q`. -/
theorem minimumH1Q_def (p : ℕ) : minimumH1Q p = fun i ↦ match i with
    | ⟨0, _⟩ => Pi.single 1 1 | ⟨1, _⟩ => Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1
    | ⟨2, _⟩ => Pi.single 3 1 + Pi.single 4 1 | ⟨3, _⟩ => Pi.single 4 1 := rfl

@[simp, grind =] theorem minimumH1Q_zero (p : ℕ) : minimumH1Q p 0 = Pi.single 1 1 := rfl
@[simp, grind =] theorem minimumH1Q_one (p : ℕ) :
    minimumH1Q p 1 = Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 := rfl
@[simp, grind =] theorem minimumH1Q_two (p : ℕ) :
    minimumH1Q p 2 = Pi.single 3 1 + Pi.single 4 1 := rfl
@[simp, grind =] theorem minimumH1Q_three (p : ℕ) : minimumH1Q p 3 = Pi.single 4 1 := rfl

/-- Commutator parameters for `MinimumOrderH1` on `i < j` in `Fin 4` (`[c, d] = 1`). -/
@[expose] def minimumH1C (p : ℕ) : Fin 4 → Fin 4 → (Fin 5 → ZMod p)
  | ⟨0, _⟩, ⟨1, _⟩ => Pi.single 0 1 | ⟨0, _⟩, ⟨2, _⟩ => Pi.single 1 1
  | ⟨0, _⟩, ⟨3, _⟩ => Pi.single 2 1 | ⟨1, _⟩, ⟨2, _⟩ => Pi.single 3 1
  | ⟨1, _⟩, ⟨3, _⟩ => Pi.single 4 1 | _, _ => 0

/-- Definitional unfolding of `minimumH1C`. -/
theorem minimumH1C_def (p : ℕ) : minimumH1C p = fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => Pi.single 0 1 | ⟨0, _⟩, ⟨2, _⟩ => Pi.single 1 1
    | ⟨0, _⟩, ⟨3, _⟩ => Pi.single 2 1 | ⟨1, _⟩, ⟨2, _⟩ => Pi.single 3 1
    | ⟨1, _⟩, ⟨3, _⟩ => Pi.single 4 1 | _, _ => 0 := rfl

@[simp, grind =] theorem minimumH1C_zero_one (p : ℕ) : minimumH1C p 0 1 = Pi.single 0 1 := rfl
@[simp, grind =] theorem minimumH1C_zero_two (p : ℕ) : minimumH1C p 0 2 = Pi.single 1 1 := rfl
@[simp, grind =] theorem minimumH1C_zero_three (p : ℕ) : minimumH1C p 0 3 = Pi.single 2 1 := rfl
@[simp, grind =] theorem minimumH1C_one_two (p : ℕ) : minimumH1C p 1 2 = Pi.single 3 1 := rfl
@[simp, grind =] theorem minimumH1C_one_three (p : ℕ) : minimumH1C p 1 3 = Pi.single 4 1 := rfl
@[simp, grind =] theorem minimumH1C_two_three (p : ℕ) : minimumH1C p 2 3 = 0 := rfl

/-- The order-$p^9$ special Miller $p$-group $H_1$ satisfying Method 1 base hypotheses `(I)` and
`(II)` and failing `(III)` (`[c, d] = 1`). -/
abbrev MinimumOrderH1 (p : ℕ) : Type :=
  Group.ClassTwoZModExtension p 4 (Fin 5 → ZMod p) (minimumH1Q p) (minimumH1C p)

/-- Generator $a$ of `MinimumOrderH1 p`. -/
@[expose] def h1GenA (p : ℕ) [Fact p.Prime] : MinimumOrderH1 p :=
  Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 0
/-- Generator $b$ of `MinimumOrderH1 p`. -/
@[expose] def h1GenB (p : ℕ) [Fact p.Prime] : MinimumOrderH1 p :=
  Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 1
/-- Generator $c$ of `MinimumOrderH1 p`. -/
@[expose] def h1GenC (p : ℕ) [Fact p.Prime] : MinimumOrderH1 p :=
  Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 2
/-- Generator $d$ of `MinimumOrderH1 p`. -/
@[expose] def h1GenD (p : ℕ) [Fact p.Prime] : MinimumOrderH1 p :=
  Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 3

theorem h1GenA_def (p : ℕ) [Fact p.Prime] :
    h1GenA p = Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 0 := rfl
theorem h1GenB_def (p : ℕ) [Fact p.Prime] :
    h1GenB p = Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 1 := rfl
theorem h1GenC_def (p : ℕ) [Fact p.Prime] :
    h1GenC p = Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 2 := rfl
theorem h1GenD_def (p : ℕ) [Fact p.Prime] :
    h1GenD p = Group.ClassTwoZModExtension.gen (minimumH1Q p) (minimumH1C p) 3 := rfl
@[scoped simp, scoped grind =] theorem h1GenA_v (p : ℕ) [Fact p.Prime] :
    (h1GenA p).v = Pi.single 0 1 := by
  rw [h1GenA_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h1GenB_v (p : ℕ) [Fact p.Prime] :
    (h1GenB p).v = Pi.single 1 1 := by
  rw [h1GenB_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h1GenC_v (p : ℕ) [Fact p.Prime] :
    (h1GenC p).v = Pi.single 2 1 := by
  rw [h1GenC_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h1GenD_v (p : ℕ) [Fact p.Prime] :
    (h1GenD p).v = Pi.single 3 1 := by
  rw [h1GenD_def, Group.ClassTwoZModExtension.gen_v]
@[scoped simp, scoped grind =] theorem h1GenA_w (p : ℕ) [Fact p.Prime] : (h1GenA p).w = 0 := by
  rw [h1GenA_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h1GenB_w (p : ℕ) [Fact p.Prime] : (h1GenB p).w = 0 := by
  rw [h1GenB_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h1GenC_w (p : ℕ) [Fact p.Prime] : (h1GenC p).w = 0 := by
  rw [h1GenC_def, Group.ClassTwoZModExtension.gen_w]
@[scoped simp, scoped grind =] theorem h1GenD_w (p : ℕ) [Fact p.Prime] : (h1GenD p).w = 0 := by
  rw [h1GenD_def, Group.ClassTwoZModExtension.gen_w]

private lemma commutatorElement_h1_w (p : ℕ) [Fact p.Prime] (a b : MinimumOrderH1 p) :
    ⁅a, b⁆.w 0 = a.v 0 * b.v 1 - a.v 1 * b.v 0 ∧
    ⁅a, b⁆.w 1 = a.v 0 * b.v 2 - a.v 2 * b.v 0 ∧ ⁅a, b⁆.w 2 = a.v 0 * b.v 3 - a.v 3 * b.v 0 ∧
    ⁅a, b⁆.w 3 = a.v 1 * b.v 2 - a.v 2 * b.v 1 ∧ ⁅a, b⁆.w 4 = a.v 1 * b.v 3 - a.v 3 * b.v 1 := by
  have h := commutatorElement_four_w a b
  simp only [minimumH1C_zero_one, minimumH1C_zero_two, minimumH1C_zero_three,
    minimumH1C_one_two, minimumH1C_one_three, minimumH1C_two_three, smul_zero, add_zero] at h
  rw [h]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma commutatorElement_h1GenA_h1GenB (p : ℕ) [Fact p.Prime] :
    ⁅h1GenA p, h1GenB p⁆ = ⟨0, Pi.single 0 1⟩ := by
  rw [h1GenA_def, h1GenB_def,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 1)]; simp

private lemma h1GenA_pow_prime_eq (p : ℕ) [Fact p.Prime] : h1GenA p ^ p = ⁅h1GenA p, h1GenC p⁆ := by
  rw [h1GenA_def, h1GenC_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 2)]; simp

private lemma h1GenB_pow_prime_eq (p : ℕ) [Fact p.Prime] :
    h1GenB p ^ p = ⁅h1GenA p, h1GenB p * h1GenC p * h1GenD p⁆ := by
  have hc := Group.ClassTwoZModExtension.commutator_le_center
    (p := p) (n := 4) (W := Fin 5 → ZMod p) (q := minimumH1Q p) (c := minimumH1C p)
  rw [commutatorElement_mul_right_of_commutator_le_center hc,
    commutatorElement_mul_right_of_commutator_le_center hc,
    h1GenA_def, h1GenB_def, h1GenC_def, h1GenD_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 1),
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 2),
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (0 : Fin 4) < 3)]
  simp [add_assoc]

private lemma h1GenC_pow_prime_eq (p : ℕ) [Fact p.Prime] :
    h1GenC p ^ p = ⁅h1GenB p, h1GenC p * h1GenD p⁆ := by
  have hc := Group.ClassTwoZModExtension.commutator_le_center
    (p := p) (n := 4) (W := Fin 5 → ZMod p) (q := minimumH1Q p) (c := minimumH1C p)
  rw [commutatorElement_mul_right_of_commutator_le_center hc, h1GenB_def, h1GenC_def, h1GenD_def,
    Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 2),
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 3)]; simp

/-- `MinimumOrderH1 p` has order `p ^ 9`. -/
theorem natCard_minimumOrderH1 (p : ℕ) : Nat.card (MinimumOrderH1 p) = p ^ 9 := by
  rw [Group.natCard_classTwoZModExtension, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]; ring

/-- The commutator subgroup of `MinimumOrderH1 p` equals `(vHom _ _).ker`. -/
theorem commutator_minimumOrderH1_eq (p : ℕ) [Fact p.Prime] :
    commutator (MinimumOrderH1 p) =
      (ClassTwoExt.vHom (minimumH1Q p) (minimumH1C p)).ker := by
  refine ClassTwoExt.commutator_eq_ker_vHom_of_forall_single fun k ↦ ?_
  fin_cases k <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩;
    exact ⟨0, 3, by decide, rfl⟩; exact ⟨1, 2, by decide, rfl⟩; exact ⟨1, 3, by decide, rfl⟩]

/-- The center of `MinimumOrderH1 p` equals `(vHom _ _).ker`. -/
theorem center_minimumOrderH1_eq (p : ℕ) [Fact p.Prime] :
    Subgroup.center (MinimumOrderH1 p) =
      (ClassTwoExt.vHom (minimumH1Q p) (minimumH1C p)).ker := by
  refine ClassTwoExt.center_eq_ker_vHom_of_nondegenerate fun v hv ↦ ?_
  have h0 := commutatorElement_h1_w p ⟨v, 0⟩ (h1GenA p)
  have h1 := commutatorElement_h1_w p ⟨v, 0⟩ (h1GenB p)
  have hv0 : ⁅(⟨v, 0⟩ : MinimumOrderH1 p), h1GenA p⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 0)
  have hv1 : ⁅(⟨v, 0⟩ : MinimumOrderH1 p), h1GenB p⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 1)
  have hw1 : v 1 = 0 := by have := h0.1; rw [hv0] at this; simpa using this
  have hw2 : v 2 = 0 := by have := h0.2.1; rw [hv0] at this; simpa using this
  have hw3 : v 3 = 0 := by have := h0.2.2.1; rw [hv0] at this; simpa using this
  have hw0 : v 0 = 0 := by have := h1.1; rw [hv1] at this; simpa using this.symm
  ext i; fin_cases i <;> assumption

/-- `MinimumOrderH1 p` is a special $p$-group. -/
theorem isSpecialPGroup_minimumOrderH1 (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup p (MinimumOrderH1 p) :=
  (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH1_eq p) (center_minimumOrderH1_eq p)).1

/-- `MinimumOrderH1 p` is non-abelian. -/
theorem not_isMulCommutative_minimumOrderH1 (p : ℕ) [Fact p.Prime] :
    ¬ IsMulCommutative (MinimumOrderH1 p) := fun _ ↦ by
  have heq : ⁅h1GenA p, h1GenB p⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  rw [commutatorElement_h1GenA_h1GenB] at heq
  have h0 := congrFun (congrArg Group.ClassTwoZModExtension.w heq) 0; simp at h0

/-- `MinimumOrderH1 p` has rank `4`. -/
theorem rank_minimumOrderH1 (p : ℕ) [Fact p.Prime] : Group.rank (MinimumOrderH1 p) = 4 :=
  (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH1_eq p) (center_minimumOrderH1_eq p)).2.2

/-- For odd prime `p`, `MinimumOrderH1 p` satisfies Caranti's condition `(I)`. -/
theorem hasInjectivePowerMap_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HasInjectivePowerMap p (MinimumOrderH1 p) := by
  rw [ClassTwoExt.hasInjectivePowerMap_iff_of_commutator_eq_ker_vHom
    hp2 (isSpecialPGroup_minimumOrderH1 p) (commutator_minimumOrderH1_eq p)]
  intro v hv
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  have h3 := congrFun hv 3; have h4 := congrFun hv 4
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    minimumH1Q_zero, minimumH1Q_one, minimumH1Q_two, minimumH1Q_three,
    Pi.add_apply, Pi.single_apply] at h0 h1 h3 h4
  have hv1 : v 1 = 0 := by simpa using h0
  have hv0 : v 0 = 0 := by
    have h01 : v 0 + v 1 = 0 := by simpa using h1
    rwa [hv1, add_zero] at h01
  have hv2 : v 2 = 0 := by simpa using h3
  have hv3 : v 3 = 0 := by
    have h23 : v 2 + v 3 = 0 := by simpa using h4
    rwa [hv2, zero_add] at h23
  ext i; fin_cases i <;> assumption

/-- The subgroup `⟨[a, b]⟩` of order `p` in `MinimumOrderH1 p`. -/
@[expose] def h1CommABSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (MinimumOrderH1 p) :=
  Subgroup.zpowers ⁅h1GenA p, h1GenB p⁆
/-- Definitional unfolding of `h1CommABSubgroup`. -/
theorem h1CommABSubgroup_def (p : ℕ) [Fact p.Prime] :
    h1CommABSubgroup p = Subgroup.zpowers ⁅h1GenA p, h1GenB p⁆ := rfl

/-- For odd prime `p`, `h1CommABSubgroup p` is an admissible amalgam subgroup of
`MinimumOrderH1 p`. -/
theorem isAdmissibleAmalgamSubgroup_h1CommABSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsAdmissibleAmalgamSubgroup p (h1CommABSubgroup p) := by
  rw [h1CommABSubgroup_def, commutatorElement_h1GenA_h1GenB]
  refine ClassTwoExt.isAdmissibleAmalgamSubgroup_zpowers_zero_mk hp2
    (fun h ↦ by have := congrFun h 0; simp at this) (commutator_minimumOrderH1_eq p) fun v hv ↦ ?_
  have h0 := congrFun hv 0; have h2 := congrFun hv 2
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    minimumH1Q_zero, minimumH1Q_one, minimumH1Q_two, minimumH1Q_three, Pi.single_apply] at h0 h2
  exact one_ne_zero ((by simpa using h0 : v 1 = 1).symm.trans (by simpa using h2 : v 1 = 0))

/-- For odd prime `p`, `℧₁(p, H₁) < [H₁, H₁]` in `MinimumOrderH1 p` (condition `(II)`). -/
theorem agemo_lt_commutator_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (⊤ : Subgroup (MinimumOrderH1 p)).agemo p 1 < commutator (MinimumOrderH1 p) :=
  lt_of_le_of_ne ((isSpecialPGroup_minimumOrderH1 p).top_agemo_one_le_commutator
    (not_isMulCommutative_minimumOrderH1 p)) fun heq ↦
    (isAdmissibleAmalgamSubgroup_h1CommABSubgroup hp2).not_le_agemo
      (heq ▸ (isAdmissibleAmalgamSubgroup_h1CommABSubgroup hp2).le_commutator)

/-- `MinimumOrderH1 p` does not have a free commutator basis (fails condition `(III)`). -/
theorem not_hasFreeCommutatorBasis_minimumOrderH1 (p : ℕ) [Fact p.Prime] :
    ¬ IsSpecialPGroup.HasFreeCommutatorBasis p (MinimumOrderH1 p) := by
  rw [ClassTwoExt.hasFreeCommutatorBasis_iff_of_commutator_eq_ker_vHom
    (commutator_minimumOrderH1_eq p) (center_minimumOrderH1_eq p),
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro heq
  have h56 : (5 : ℕ) = 6 := Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (by simpa [show (4 : ℕ).choose 2 = 6 by decide] using heq)
  omega

private lemma mem_top_agemo_one_h1_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : MinimumOrderH1 p) :
    x ∈ (⊤ : Subgroup (MinimumOrderH1 p)).agemo p 1 ↔ x.v = 0 ∧ x.w 0 = x.w 2 := by
  rw [ClassTwoExt.mem_top_agemo_one_iff_of_odd hp2]
  constructor
  · rintro ⟨v, rfl⟩; refine ⟨rfl, ?_⟩; simp [Fin.sum_univ_four]
  · rintro ⟨hv0, hw02⟩; refine ⟨![x.w 1 - x.w 0, x.w 0, x.w 3, x.w 4 - x.w 3], ?_⟩
    ext m <;> [exact congrFun hv0 m; fin_cases m <;> simp [Fin.sum_univ_four, hw02]]

private def h1SubB (p : ℕ) [Fact p.Prime] : Subgroup (MinimumOrderH1 p) :=
  (Subgroup.center (MinimumOrderH1 p ⧸ (⊤ : Subgroup (MinimumOrderH1 p)).agemo p 1)).comap
    (QuotientGroup.mk' _)

private lemma mem_h1SubB_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : MinimumOrderH1 p) :
    x ∈ h1SubB p ↔ x.v 0 = 0 ∧ x.v 1 = x.v 3 := by
  let N := (⊤ : Subgroup (MinimumOrderH1 p)).agemo p 1
  have hmk : ∀ g : MinimumOrderH1 p,
      ⁅(x : MinimumOrderH1 p ⧸ N), (g : MinimumOrderH1 p ⧸ N)⁆ = 1 ↔ ⁅x, g⁆.w 0 = ⁅x, g⁆.w 2 :=
    fun g ↦ by
      rw [← QuotientGroup.mk'_apply N x, ← QuotientGroup.mk'_apply N g, ← map_commutatorElement,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_top_agemo_one_h1_iff hp2]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨comm_v_eq_zero x g, h⟩⟩
  rw [h1SubB, Subgroup.mem_comap, QuotientGroup.mk'_apply, Subgroup.mem_center_iff]
  constructor
  · intro h
    have hb := (hmk (h1GenB p)).mp (commutatorElement_eq_one_iff_mul_comm.mpr (h _).symm)
    have ha := (hmk (h1GenA p)).mp (commutatorElement_eq_one_iff_mul_comm.mpr (h _).symm)
    have hwb := commutatorElement_h1_w p x (h1GenB p)
    have hwa := commutatorElement_h1_w p x (h1GenA p)
    rw [hwb.1, hwb.2.2.1] at hb; rw [hwa.1, hwa.2.2.1] at ha
    simp only [h1GenB_v, h1GenA_v, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      sub_zero, zero_sub] at hb ha
    exact ⟨hb, neg_injective ha⟩
  · rintro ⟨hx0, hx13⟩ q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine (commutatorElement_eq_one_iff_mul_comm.mp ((hmk g).mpr ?_)).symm
    have hwg := commutatorElement_h1_w p x g; rw [hwg.1, hwg.2.2.1, hx0, hx13]; simp

private lemma h1SubB_map_eq {p : ℕ} [Fact p.Prime] (φ : MulAut (MinimumOrderH1 p)) :
    (h1SubB p).map φ.toMonoidHom = h1SubB p := by
  let N := (⊤ : Subgroup (MinimumOrderH1 p)).agemo p 1
  have hle : ∀ ψ : MulAut (MinimumOrderH1 p), (h1SubB p).map ψ.toMonoidHom ≤ h1SubB p := by
    rintro ψ _ ⟨x, hx, rfl⟩
    change (x : MinimumOrderH1 p ⧸ N) ∈ Subgroup.center (MinimumOrderH1 p ⧸ N) at hx
    change (ψ x : MinimumOrderH1 p ⧸ N) ∈ Subgroup.center (MinimumOrderH1 p ⧸ N)
    rw [← MulAut.mapQuotient_mk N ψ x]
    exact (Subgroup.characteristic_iff_map_le.mp inferInstance) (MulAut.mapQuotient N ψ)
      (Subgroup.mem_map_of_mem _ hx)
  refine le_antisymm (hle φ) fun x hx ↦ ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, by simp⟩

private lemma natCard_commImageSubgroup_h1_le_sq_iff {p : ℕ} [Fact p.Prime] (x : MinimumOrderH1 p) :
    Nat.card ↥(commImageSubgroup x) ≤ p ^ 2 ↔
      x ∈ subLastTwo p (minimumH1Q p) (minimumH1C p) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hle; by_contra hnot
    have h3 : p ^ 3 ≤ Nat.card ↥(commImageSubgroup x) := by
      by_cases hx0 : x.v 0 ≠ 0
      · refine pow_three_le_of_w_proj x (fun t ↦ ⟨![0, t 0, t 1, t 2], 0⟩)
          (fun w ↦ ![w 0, w 1, w 2]) (x.v 0) (x.v 0) (x.v 0) hx0 hx0 hx0 fun t ↦ ?_
        have hw := commutatorElement_h1_w p x ⟨![0, t 0, t 1, t 2], 0⟩
        ext i; fin_cases i <;> simp [hw.1, hw.2.1, hw.2.2.1]
      · push Not at hx0; have hx1 : x.v 1 ≠ 0 := fun h ↦ hnot ⟨hx0, h⟩
        refine pow_three_le_of_w_proj x (fun t ↦ ⟨![t 0, 0, t 1, t 2], 0⟩)
          (fun w ↦ ![w 0, w 3, w 4]) (-x.v 1) (x.v 1) (x.v 1)
          (neg_ne_zero.mpr hx1) hx1 hx1 fun t ↦ ?_
        have hw := commutatorElement_h1_w p x ⟨![t 0, 0, t 1, t 2], 0⟩
        ext i; fin_cases i <;> simp [hw.1, hw.2.2.2.1, hw.2.2.2.2, hx0]
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide); omega
  · rintro ⟨hx0, hx1⟩
    refine (natCard_commImageSubgroup_le_of_factor
      Group.ClassTwoZModExtension.commutator_le_center x
      (fun u : ZMod p × ZMod p ↦ ⁅x, ⟨![u.1, u.2, 0, 0], 0⟩⁆) fun g ↦ ⟨(g.v 0, g.v 1), by
        have hw := commutatorElement_h1_w p x g
        have hw' := commutatorElement_h1_w p x ⟨![g.v 0, g.v 1, 0, 0], 0⟩
        ext i <;> [rw [congrFun (comm_v_eq_zero x g) i, congrFun (comm_v_eq_zero x _) i];
          fin_cases i <;> simp [hw.1, hw'.1, hw.2.1, hw'.2.1, hw.2.2.1, hw'.2.2.1,
            hw.2.2.2.1, hw'.2.2.2.1, hw.2.2.2.2, hw'.2.2.2.2, hx0, hx1]]⟩).trans_eq
      (by rw [Nat.card_prod, Nat.card_zmod, sq])

private lemma h1GenD_pow_prime_eq (p : ℕ) [Fact p.Prime] : h1GenD p ^ p = ⁅h1GenB p, h1GenD p⁆ := by
  rw [h1GenB_def, h1GenD_def, Group.ClassTwoZModExtension.gen_pow_prime,
    Group.ClassTwoZModExtension.commutatorElement_gen_gen _ _ (by decide : (1 : Fin 4) < 3)]; simp

private lemma h1_phi_v_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (MinimumOrderH1 p)) :
    (φ (h1GenA p)).v = ![1, 0, 0, 0] ∧ (φ (h1GenB p)).v = ![0, 1, 0, 0] ∧
    (φ (h1GenC p)).v = ![0, 0, 1, 0] ∧ (φ (h1GenD p)).v = ![0, 0, 0, 1] := by
  have hcB : φ (h1GenC p) ∈ h1SubB p :=
    (h1SubB_map_eq φ) ▸ Subgroup.mem_map_of_mem _ ((mem_h1SubB_iff hp2 (h1GenC p)).mpr (by simp))
  have hcD : φ (h1GenC p) ∈ subLastTwo p (minimumH1Q p) (minimumH1C p) :=
    (natCard_commImageSubgroup_h1_le_sq_iff _).mp <| by
      rw [natCard_commImageSubgroup_mulAut]
      exact (natCard_commImageSubgroup_h1_le_sq_iff _).mpr ⟨by simp, by simp⟩
  have hdD : φ (h1GenD p) ∈ subLastTwo p (minimumH1Q p) (minimumH1C p) :=
    (natCard_commImageSubgroup_h1_le_sq_iff _).mp <| by
      rw [natCard_commImageSubgroup_mulAut]
      exact (natCard_commImageSubgroup_h1_le_sq_iff _).mpr ⟨by simp, by simp⟩
  have hc3 : (φ (h1GenC p)).v 3 = 0 := (hcD.2.symm.trans ((mem_h1SubB_iff hp2 _).mp hcB).2).symm
  set k : ZMod p := (φ (h1GenC p)).v 2
  have hφc_init : (φ (h1GenC p)).v = ![0, 0, k, 0] := by
    ext m; fin_cases m <;> simp [hcD.1, hcD.2, hc3, k]
  set α : ZMod p := (φ (h1GenD p)).v 2; set β : ZMod p := (φ (h1GenD p)).v 3
  have hφd_init : (φ (h1GenD p)).v = ![0, 0, α, β] := by
    ext m; fin_cases m <;> simp [hdD.1, hdD.2, α, β]
  have hwA : ((φ (h1GenA p)) ^ p).w = ⁅φ (h1GenA p), φ (h1GenC p)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, h1GenA_pow_prime_eq])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwA
  have ha_v := commutatorElement_h1_w p (φ (h1GenA p)) (φ (h1GenC p))
  have ha1 : (φ (h1GenA p)).v 1 = 0 := by
    have h0 := congrFun hwA 0; rw [ha_v.1, hφc_init] at h0; simpa [Fin.sum_univ_four] using h0
  have ha2 : (φ (h1GenA p)).v 2 = 0 := by
    have h3 := congrFun hwA 3; rw [ha_v.2.2.2.1, hφc_init] at h3
    simpa [Fin.sum_univ_four, ha1] using h3
  have ha3 : (φ (h1GenA p)).v 3 = 0 := by
    have h4 := congrFun hwA 4; rw [ha_v.2.2.2.2, hφc_init] at h4
    simpa [Fin.sum_univ_four, ha2] using h4
  set i : ZMod p := (φ (h1GenA p)).v 0
  have hi0 : i ≠ 0 := fun h0 ↦ v_ne_zero_of_mulAut (center_minimumOrderH1_eq p) φ (h1GenA p)
    (by intro h; have := congrFun h 0; simp at this)
    (by ext m; fin_cases m <;> [exact h0; exact ha1; exact ha2; exact ha3])
  have hk1 : k = 1 := mul_left_cancel₀ hi0 <|
    (by have h1 := congrFun hwA 1; rw [ha_v.2.1, hφc_init] at h1
        simpa [Fin.sum_univ_four, ha1, i] using h1 : i = i * k).symm.trans (mul_one i).symm
  have hφa : (φ (h1GenA p)).v = ![i, 0, 0, 0] := by ext m; fin_cases m <;> simp [ha1, ha2, ha3, i]
  have hφc1 : (φ (h1GenC p)).v = ![0, 0, 1, 0] := by rw [hφc_init, hk1]
  have hwB : ((φ (h1GenB p)) ^ p).w = ⁅φ (h1GenA p), φ (h1GenB p * h1GenC p * h1GenD p)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, h1GenB_pow_prime_eq])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwB
  have hbcd_init : (φ (h1GenB p * h1GenC p * h1GenD p)).v =
      ![(φ (h1GenB p)).v 0, (φ (h1GenB p)).v 1,
        (φ (h1GenB p)).v 2 + 1 + α, (φ (h1GenB p)).v 3 + β] := by
    simp only [map_mul, Group.ClassTwoZModExtension.mul_v, hφc1, hφd_init]
    ext m; fin_cases m <;> simp [Matrix.vecHead, Matrix.vecTail, add_assoc]
  have hb_v := commutatorElement_h1_w p (φ (h1GenA p)) (φ (h1GenB p * h1GenC p * h1GenD p))
  have hb2 : (φ (h1GenB p)).v 2 = 0 := by
    have h3 := congrFun hwB 3; rw [hb_v.2.2.2.1, hφa, hbcd_init] at h3
    simpa [Fin.sum_univ_four] using h3
  have hb3 : (φ (h1GenB p)).v 3 = 0 := by
    have h4 := congrFun hwB 4; rw [hb_v.2.2.2.2, hφa, hbcd_init] at h4
    simpa [Fin.sum_univ_four, hb2] using h4
  set b₀ : ZMod p := (φ (h1GenB p)).v 0; set b₁ : ZMod p := (φ (h1GenB p)).v 1
  have hφb_init : (φ (h1GenB p)).v = ![b₀, b₁, 0, 0] := by
    ext m; fin_cases m <;> simp [hb2, hb3, b₀, b₁]
  have hcd_v : (φ (h1GenC p * h1GenD p)).v = ![0, 0, 1 + α, β] := by
    rw [map_mul, Group.ClassTwoZModExtension.mul_v, hφc1, hφd_init]; ext m; fin_cases m <;> simp
  have hwC : ((φ (h1GenC p)) ^ p).w = ⁅φ (h1GenB p), φ (h1GenC p * h1GenD p)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, h1GenC_pow_prime_eq])
  have hwD : ((φ (h1GenD p)) ^ p).w = ⁅φ (h1GenB p), φ (h1GenD p)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w
      (by rw [← map_pow, ← map_commutatorElement, h1GenD_pow_prime_eq])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwC hwD
  have hc_v := commutatorElement_h1_w p (φ (h1GenB p)) (φ (h1GenC p * h1GenD p))
  obtain ⟨hb0, hb1, hα0, hβ1⟩ := solve_bcd_zmod hp2
    (by have h := congrFun hwC 1; rw [hc_v.2.1, hφc1, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four] using h.symm)
    (by have h := congrFun hwC 3; rw [hc_v.2.2.2.1, hφc1, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four] using h.symm)
    (by have h := congrFun hwC 4; rw [hc_v.2.2.2.2, hφc1, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four] using h.symm)
    (by have h := congrFun hwD 4
        rw [(commutatorElement_h1_w p (φ (h1GenB p)) (φ (h1GenD p))).2.2.2.2,
          hφd_init, hφb_init] at h; simpa [Fin.sum_univ_four] using h)
  have hi1 : i = 1 := mul_right_cancel₀ (by rw [hb1]; exact one_ne_zero) <|
    (by have h := congrFun hwB 0; rw [hb_v.1, hφa, hbcd_init] at h
        simpa [Fin.sum_univ_four, b₁] using h : b₁ = i * b₁).symm.trans (one_mul b₁).symm
  exact ⟨by rw [hφa, hi1], by rw [hφb_init, hb0, hb1], hφc1, by rw [hφd_init, hα0, hβ1]⟩

/-- For every odd prime `p`, `MinimumOrderH1 p` is a Miller group. -/
theorem isMillerGroup_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (MinimumOrderH1 p) :=
  isMillerGroup_of_four_gen_v_eq (commutator_minimumOrderH1_eq p) (center_minimumOrderH1_eq p)
    (not_isMulCommutative_minimumOrderH1 p) (h1_phi_v_eq hp2)

/-- For every odd prime `p`, `MinimumOrderH1 p` satisfies Method 1 base hypotheses. -/
theorem isMethodOneBase_minimumOrderH1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsMethodOneBase p (MinimumOrderH1 p) :=
  ⟨isSpecialPGroup_minimumOrderH1 p, isMillerGroup_minimumOrderH1 hp2,
    hasInjectivePowerMap_minimumOrderH1 hp2, agemo_lt_commutator_minimumOrderH1 hp2⟩

/-- `MinimumOrderH1 p` does not satisfy Method 2 base hypotheses. -/
theorem not_isMethodTwoBase_minimumOrderH1 (p : ℕ) [Fact p.Prime] :
    ¬ IsMethodTwoBase p (MinimumOrderH1 p) :=
  fun h ↦ not_hasFreeCommutatorBasis_minimumOrderH1 p h.hasFreeCommutatorBasis

private def h1ABQ (p : ℕ) : Fin 4 → (Fin 4 → ZMod p) := fun i ↦ Fin.tail (minimumH1Q p i)
private def h1ABC (p : ℕ) : Fin 4 → Fin 4 → (Fin 4 → ZMod p) :=
  fun i j ↦ Fin.tail (minimumH1C p i j)
private abbrev H1ABQuot (p : ℕ) : Type :=
  Group.ClassTwoZModExtension p 4 (Fin 4 → ZMod p) (h1ABQ p) (h1ABC p)

private lemma commutatorElement_h1AB_w (p : ℕ) [Fact p.Prime] (a b : H1ABQuot p) :
    ⁅a, b⁆.w 0 = a.v 0 * b.v 2 - a.v 2 * b.v 0 ∧
    ⁅a, b⁆.w 1 = a.v 0 * b.v 3 - a.v 3 * b.v 0 ∧
    ⁅a, b⁆.w 2 = a.v 1 * b.v 2 - a.v 2 * b.v 1 ∧
    ⁅a, b⁆.w 3 = a.v 1 * b.v 3 - a.v 3 * b.v 1 := by
  have h := commutatorElement_four_w a b
  have ht : ∀ i j, h1ABC p i j = Fin.tail (minimumH1C p i j) := fun _ _ ↦ rfl
  rw [ht 0 1, ht 0 2, ht 0 3, ht 1 2, ht 1 3, ht 2 3] at h
  simp only [minimumH1C_zero_one, minimumH1C_zero_two, minimumH1C_zero_three,
    minimumH1C_one_two, minimumH1C_one_three, minimumH1C_two_three] at h
  rw [h]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.tail]

private lemma h1AB_commutator_eq (p : ℕ) [Fact p.Prime] :
    commutator (H1ABQuot p) = (ClassTwoExt.vHom (h1ABQ p) (h1ABC p)).ker := by
  refine ClassTwoExt.commutator_eq_ker_vHom_of_forall_single fun k ↦ ?_
  fin_cases k <;>
    [exact ⟨0, 2, by decide, by ext i; fin_cases i <;> simp [h1ABC, Fin.tail]⟩;
     exact ⟨0, 3, by decide, by ext i; fin_cases i <;> simp [h1ABC, Fin.tail]⟩;
     exact ⟨1, 2, by decide, by ext i; fin_cases i <;> simp [h1ABC, Fin.tail]⟩;
     exact ⟨1, 3, by decide, by ext i; fin_cases i <;> simp [h1ABC, Fin.tail]⟩]

private lemma h1AB_center_eq (p : ℕ) [Fact p.Prime] :
    Subgroup.center (H1ABQuot p) = (ClassTwoExt.vHom (h1ABQ p) (h1ABC p)).ker := by
  refine ClassTwoExt.center_eq_ker_vHom_of_nondegenerate fun v hv ↦ ?_
  have ha := commutatorElement_h1AB_w p ⟨v, 0⟩
    (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0)
  have hc := commutatorElement_h1AB_w p ⟨v, 0⟩
    (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 2)
  have hva : ⁅(⟨v, 0⟩ : H1ABQuot p),
      Group.ClassTwoZModExtension.gen (p := p) (h1ABQ p) (h1ABC p) 0⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 0)
  have hvc : ⁅(⟨v, 0⟩ : H1ABQuot p),
      Group.ClassTwoZModExtension.gen (p := p) (h1ABQ p) (h1ABC p) 2⁆.w = 0 :=
    congrArg Group.ClassTwoZModExtension.w (hv 2)
  have hv2 : v 2 = 0 := by have := ha.1; rw [hva] at this; simpa using this
  have hv3 : v 3 = 0 := by have := ha.2.1; rw [hva] at this; simpa using this
  have hv0 : v 0 = 0 := by have := hc.1; rw [hvc] at this; simpa using this.symm
  have hv1 : v 1 = 0 := by have := hc.2.2.1; rw [hvc] at this; simpa using this.symm
  ext i; fin_cases i <;> assumption

private lemma h1AB_commImage_le_sq_iff {p : ℕ} [Fact p.Prime] (x : H1ABQuot p) :
    Nat.card ↥(commImageSubgroup x) ≤ p ^ 2 ↔
      x ∈ subFirstTwo p (h1ABQ p) (h1ABC p) ∨ x ∈ subLastTwo p (h1ABQ p) (h1ABC p) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hle; by_contra hnot; push Not at hnot
    obtain ⟨u₀, u₁, hu⟩ := exists_dual_pair_zmod (by by_contra h0; push Not at h0; exact hnot.2 h0)
    obtain ⟨v₂, v₃, hv⟩ := exists_dual_pair_zmod (by by_contra h0; push Not at h0; exact hnot.1 h0)
    have h3 : p ^ 3 ≤ Nat.card ↥(commImageSubgroup x) := by
      refine pow_three_le_of_w_proj x (fun t ↦ ⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩)
        (fun w ↦ ![v₂ * ((-x.v 1) * w 0 + x.v 0 * w 2) + v₃ * ((-x.v 1) * w 1 + x.v 0 * w 3),
          u₀ * w 0 + u₁ * w 2, u₀ * w 1 + u₁ * w 3])
        (-1) 1 1 (neg_ne_zero.mpr one_ne_zero) one_ne_zero one_ne_zero fun t ↦ ?_
      have hw := commutatorElement_h1AB_w p x ⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩
      have hw0 : ⁅x, (⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩ : H1ABQuot p)⁆.w 0 =
          x.v 0 * t 1 + x.v 2 * (t 0 * u₁) := by simpa using hw.1
      have hw1 : ⁅x, (⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩ : H1ABQuot p)⁆.w 1 =
          x.v 0 * t 2 + x.v 3 * (t 0 * u₁) := by simpa using hw.2.1
      have hw2 : ⁅x, (⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩ : H1ABQuot p)⁆.w 2 =
          x.v 1 * t 1 - x.v 2 * (t 0 * u₀) := by simpa using hw.2.2.1
      have hw3 : ⁅x, (⟨![-t 0 * u₁, t 0 * u₀, t 1, t 2], 0⟩ : H1ABQuot p)⁆.w 3 =
          x.v 1 * t 2 - x.v 3 * (t 0 * u₀) := by simpa using hw.2.2.2
      ext i; fin_cases i
      · change v₂ * ((-x.v 1) * _ + x.v 0 * _) + v₃ * ((-x.v 1) * _ + x.v 0 * _) = -1 * t 0
        rw [hw0, hw1, hw2, hw3]
        calc _ = -(t 0 * (x.v 2 * v₂ + x.v 3 * v₃) * (x.v 0 * u₀ + x.v 1 * u₁)) := by ring
          _ = -1 * t 0 := by rw [hv, hu]; ring
      · change u₀ * _ + u₁ * _ = 1 * t 1; rw [hw0, hw2]
        calc _ = t 1 * (x.v 0 * u₀ + x.v 1 * u₁) := by ring
          _ = 1 * t 1 := by rw [hu]; ring
      · change u₀ * _ + u₁ * _ = 1 * t 2; rw [hw1, hw3]
        calc _ = t 2 * (x.v 0 * u₀ + x.v 1 * u₁) := by ring
          _ = 1 * t 2 := by rw [hu]; ring
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide); omega
  · rintro (⟨hx2, hx3⟩ | ⟨hx0, hx1⟩)
    · refine (natCard_commImageSubgroup_le_of_factor
        Group.ClassTwoZModExtension.commutator_le_center x
        (fun u : ZMod p × ZMod p ↦ ⁅x, ⟨![0, 0, u.1, u.2], 0⟩⁆) fun g ↦ ⟨(g.v 2, g.v 3), by
          have hw := commutatorElement_h1AB_w p x g
          have hw' := commutatorElement_h1AB_w p x ⟨![0, 0, g.v 2, g.v 3], 0⟩
          ext i <;> [rw [congrFun (comm_v_eq_zero x g) i, congrFun (comm_v_eq_zero x _) i];
            fin_cases i <;> simp [hw.1, hw'.1, hw.2.1, hw'.2.1, hw.2.2.1, hw'.2.2.1,
              hw.2.2.2, hw'.2.2.2, hx2, hx3]]⟩).trans_eq
        (by rw [Nat.card_prod, Nat.card_zmod, sq])
    · refine (natCard_commImageSubgroup_le_of_factor
        Group.ClassTwoZModExtension.commutator_le_center x
        (fun u : ZMod p × ZMod p ↦ ⁅x, ⟨![u.1, u.2, 0, 0], 0⟩⁆) fun g ↦ ⟨(g.v 0, g.v 1), by
          have hw := commutatorElement_h1AB_w p x g
          have hw' := commutatorElement_h1AB_w p x ⟨![g.v 0, g.v 1, 0, 0], 0⟩
          ext i <;> [rw [congrFun (comm_v_eq_zero x g) i, congrFun (comm_v_eq_zero x _) i];
            fin_cases i <;> simp [hw.1, hw'.1, hw.2.1, hw'.2.1, hw.2.2.1, hw'.2.2.1,
              hw.2.2.2, hw'.2.2.2, hx0, hx1]]⟩).trans_eq
        (by rw [Nat.card_prod, Nat.card_zmod, sq])

private lemma h1AB_q_inj {p : ℕ} [Fact p.Prime] (v : Fin 4 → ZMod p)
    (hv : (∑ i : Fin 4, v i • h1ABQ p i) = 0) : v = 0 := by
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  have h2 := congrFun hv 2; have h3 := congrFun hv 3
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    h1ABQ, Fin.tail, minimumH1Q_zero, minimumH1Q_one, minimumH1Q_two, minimumH1Q_three,
    Pi.add_apply, Pi.single_apply] at h0 h1 h2 h3
  have hv1 : v 1 = 0 := by simpa using h1
  have hv0 : v 0 = 0 := by
    have : v 0 + v 1 = 0 := by simpa using h0
    simpa [hv1] using this
  have hv2 : v 2 = 0 := by simpa using h2
  have hv3 : v 3 = 0 := by
    have : v 2 + v 3 = 0 := by simpa using h3
    simpa [hv2] using this
  ext i; fin_cases i <;> assumption

private lemma h1AB_gen_pow_eq {p : ℕ} [Fact p.Prime] :
    let gA : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0
    let gB : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 1
    let gC : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 2
    let gD : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 3
    gA ^ p = ⁅gA, gC⁆ ∧ gB ^ p = ⁅gA, gC * gD⁆ ∧
      gC ^ p = ⁅gB, gC * gD⁆ ∧ gD ^ p = ⁅gB, gD⁆ := by
  intro gA gB gC gD
  have hmk : ∀ (x y : H1ABQuot p) (idx : Fin 4), (∀ m : Fin 4, ⁅x, y⁆.w m = h1ABQ p idx m) →
      Group.ClassTwoZModExtension.gen (p := p) (h1ABQ p) (h1ABC p) idx ^ p = ⁅x, y⁆ :=
    fun x y idx hw ↦ by
      rw [Group.ClassTwoZModExtension.gen_pow_prime, Group.ClassTwoZModExtension.coe_ofW_apply]
      ext m <;> [exact (congrFun (comm_v_eq_zero x y) m).symm; exact (hw m).symm]
  refine ⟨hmk gA gC 0 ?_, hmk gA (gC * gD) 1 ?_, hmk gB (gC * gD) 2 ?_, hmk gB gD 3 ?_⟩ <;>
    intro m <;>
    [have h := commutatorElement_h1AB_w p gA gC;
     have h := commutatorElement_h1AB_w p gA (gC * gD);
     have h := commutatorElement_h1AB_w p gB (gC * gD);
     have h := commutatorElement_h1AB_w p gB gD] <;>
    fin_cases m <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2, gA, gB, gC, gD, h1ABQ, Fin.tail]

private lemma h1AB_subA_map_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (H1ABQuot p)) :
    (subFirstTwo p (h1ABQ p) (h1ABC p)).map φ.toMonoidHom =
      subFirstTwo p (h1ABQ p) (h1ABC p) ∧
    (subLastTwo p (h1ABQ p) (h1ABC p)).map φ.toMonoidHom =
      subLastTwo p (h1ABQ p) (h1ABC p) := by
  let gA : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0
  let gB : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 1
  have hAB_ne : subFirstTwo p (h1ABQ p) (h1ABC p) ≠ subLastTwo p (h1ABQ p) (h1ABC p) := fun h ↦ by
    have h0 : gA ∈ subLastTwo p (h1ABQ p) (h1ABC p) :=
      h ▸ (by simp [subFirstTwo, gA] : gA ∈ subFirstTwo p (h1ABQ p) (h1ABC p))
    have hv0 : gA.v 0 = 0 := h0.1; simp [gA] at hv0
  have hcard : Nat.card ↥(subFirstTwo p (h1ABQ p) (h1ABC p)) =
      Nat.card ↥(subLastTwo p (h1ABQ p) (h1ABC p)) :=
    (natCard_subFirstTwo _ _).trans (natCard_subLastTwo _ _).symm
  rcases map_eq_self_or_swap_of_union_invariant _ _ hAB_ne hcard φ
    (fun x hx ↦ (h1AB_commImage_le_sq_iff (φ x)).mp <| by
      rw [natCard_commImageSubgroup_mulAut]; exact (h1AB_commImage_le_sq_iff x).mpr hx) with
    h | ⟨hAB, _⟩
  · exact h
  · exfalso; obtain ⟨hrelA, hrelB, _, _⟩ := h1AB_gen_pow_eq (p := p)
    have hφaB : φ gA ∈ subLastTwo p (h1ABQ p) (h1ABC p) :=
      hAB ▸ Subgroup.mem_map_of_mem _ (by simp [subFirstTwo, gA])
    have hφbB : φ gB ∈ subLastTwo p (h1ABQ p) (h1ABC p) :=
      hAB ▸ Subgroup.mem_map_of_mem _ (by simp [subFirstTwo, gB])
    have hrel_B : ∀ z : H1ABQuot p, z ∈ commImageSubgroup (φ gA) →
        z.w 2 * (φ gA).v 3 - z.w 3 * (φ gA).v 2 = 0 := fun z hz ↦ by
      obtain ⟨g, hg⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center
        Group.ClassTwoZModExtension.commutator_le_center).mp hz
      have hcw := commutatorElement_h1AB_w p (φ gA) g; rw [← hg, hcw.2.2.1, hcw.2.2.2, hφaB.2]; ring
    have ha2 : (φ gA).v 2 = 0 := by
      have ha_r := hrel_B ((φ gA) ^ p) (by
        rw [← commImageSubgroup_map_mulAut, ← map_pow, hrelA]
        exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commImageSubgroup _ _))
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at ha_r
      have hsq : -((φ gA).v 2 * (φ gA).v 2) = 0 := by
        calc _ = (φ gA).v 2 * (φ gA).v 3 - ((φ gA).v 2 + (φ gA).v 3) * (φ gA).v 2 := by ring
          _ = 0 := by simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, hφaB.1, hφaB.2] using ha_r
      exact mul_self_eq_zero.mp (neg_eq_zero.mp hsq)
    have hb2 : (φ gB).v 2 = 0 := by
      have hb_r := hrel_B ((φ gB) ^ p) (by
        rw [← commImageSubgroup_map_mulAut, ← map_pow, hrelB]
        exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commImageSubgroup _ _))
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hb_r
      have ha3 : (φ gA).v 3 ≠ 0 := fun h0 ↦ v_ne_zero_of_mulAut (h1AB_center_eq p) φ gA
        (by intro h; have := congrFun h 0; simp [gA] at this)
        (by ext m; fin_cases m <;> [exact hφaB.1; exact hφaB.2; exact ha2; exact h0])
      exact (mul_eq_zero.mp (by
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, hφbB.1, hφbB.2, ha2] using hb_r :
        (φ gB).v 2 * (φ gA).v 3 = 0)).resolve_right ha3
    have ha3_zero : (φ gA).v 3 = 0 := by
      refine lin_indep_pow_prime hp2 h1AB_q_inj φ (by decide : (0 : Fin 4) ≠ 1)
        (w₀ := Pi.single 3 1) ((φ gA).v 3) ((φ gB).v 3) ?_ ?_ <;>
      · rw [ClassTwoExt.pow_prime_eq_of_odd hp2]; congr 1; ext m
        fin_cases m <;> simp [Fin.sum_univ_four, h1ABQ, Fin.tail,
          gA, gB, hφaB.1, hφaB.2, ha2, hφbB.1, hφbB.2, hb2]
    exact v_ne_zero_of_mulAut (h1AB_center_eq p) φ gA
      (by intro h; have := congrFun h 0; simp [gA] at this)
      (by ext m; fin_cases m <;> [exact hφaB.1; exact hφaB.2; exact ha2; exact ha3_zero])

private lemma h1AB_phi_v_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : MulAut (H1ABQuot p)) :
    (φ (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0)).v = ![1, 0, 0, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 1)).v = ![0, 1, 0, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 2)).v = ![0, 0, 1, 0] ∧
    (φ (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 3)).v = ![0, 0, 0, 1] := by
  let gA : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0
  let gB : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 1
  let gC : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 2
  let gD : H1ABQuot p := Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 3
  obtain ⟨hrelA, hrelB, hrelC, hrelD⟩ := h1AB_gen_pow_eq (p := p)
  obtain ⟨hAA, hBB⟩ := h1AB_subA_map_eq hp2 φ
  have hφaA : φ gA ∈ subFirstTwo p (h1ABQ p) (h1ABC p) :=
    hAA ▸ Subgroup.mem_map_of_mem _ (by simp [subFirstTwo, gA])
  have hφbA : φ gB ∈ subFirstTwo p (h1ABQ p) (h1ABC p) :=
    hAA ▸ Subgroup.mem_map_of_mem _ (by simp [subFirstTwo, gB])
  have hφcB : φ gC ∈ subLastTwo p (h1ABQ p) (h1ABC p) :=
    hBB ▸ Subgroup.mem_map_of_mem _ (by simp [subLastTwo, gC])
  have hφdB : φ gD ∈ subLastTwo p (h1ABQ p) (h1ABC p) :=
    hBB ▸ Subgroup.mem_map_of_mem _ (by simp [subLastTwo, gD])
  have ha1 : (φ gA).v 1 = 0 := by
    by_contra ha1_nz
    have hrel_A : ∀ z : H1ABQuot p, z ∈ commImageSubgroup (φ gA) →
        z.w 0 * (φ gA).v 1 - z.w 2 * (φ gA).v 0 = 0 := fun z hz ↦ by
      obtain ⟨g, hg⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center
        Group.ClassTwoZModExtension.commutator_le_center).mp hz
      have hcw := commutatorElement_h1AB_w p (φ gA) g; rw [← hg, hcw.1, hcw.2.2.1, hφaA.1]; ring
    have ha0_eq : (φ gA).v 0 + (φ gA).v 1 = 0 := by
      have ha_r := hrel_A ((φ gA) ^ p) (by
        rw [← commImageSubgroup_map_mulAut, ← map_pow, hrelA]
        exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commImageSubgroup _ _))
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at ha_r
      exact (mul_eq_zero.mp (by
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, hφaA.1, hφaA.2] using ha_r :
        ((φ gA).v 0 + (φ gA).v 1) * (φ gA).v 1 = 0)).resolve_right ha1_nz
    have hb0_eq : (φ gB).v 0 + (φ gB).v 1 = 0 := by
      have hb_r := hrel_A ((φ gB) ^ p) (by
        rw [← commImageSubgroup_map_mulAut, ← map_pow, hrelB]
        exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commImageSubgroup _ _))
      rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hb_r
      exact (mul_eq_zero.mp (by
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, hφbA.1, hφbA.2] using hb_r :
        ((φ gB).v 0 + (φ gB).v 1) * (φ gA).v 1 = 0)).resolve_right ha1_nz
    refine ha1_nz (lin_indep_pow_prime hp2 h1AB_q_inj φ (by decide : (0 : Fin 4) ≠ 1)
      (w₀ := Pi.single 1 1) ((φ gA).v 1) ((φ gB).v 1) ?_ ?_) <;>
    · rw [ClassTwoExt.pow_prime_eq_of_odd hp2]; congr 1; ext m
      fin_cases m <;> simp [Fin.sum_univ_four, h1ABQ, Fin.tail,
        gA, gB, hφaA.1, hφaA.2, ha0_eq, hφbA.1, hφbA.2, hb0_eq]
  set i : ZMod p := (φ gA).v 0
  have hi0 : i ≠ 0 := fun h0 ↦ v_ne_zero_of_mulAut (h1AB_center_eq p) φ gA
    (by intro h; have := congrFun h 0; simp [gA] at this)
    (by ext m; fin_cases m <;> [exact h0; exact ha1; exact hφaA.1; exact hφaA.2])
  have hφa : (φ gA).v = ![i, 0, 0, 0] := by ext m; fin_cases m <;> simp [ha1, hφaA.1, hφaA.2, i]
  set c₂ : ZMod p := (φ gC).v 2; set c₃ : ZMod p := (φ gC).v 3
  have hφc_init : (φ gC).v = ![0, 0, c₂, c₃] := by
    ext m; fin_cases m <;> simp [hφcB.1, hφcB.2, c₂, c₃]
  have hwA : (((φ gA) ^ p).w : Fin 4 → ZMod p) = ⁅φ gA, φ gC⁆.w :=
    congrArg Group.ClassTwoZModExtension.w (by rw [← map_pow, ← map_commutatorElement, hrelA])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwA
  have hc2 : c₂ = 1 := mul_left_cancel₀ hi0 <|
    (by simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, (commutatorElement_h1AB_w p _ _).1, hφa,
      hφc_init] using congrFun hwA 0 : i = i * c₂).symm.trans (mul_one i).symm
  have hc3 : c₃ = 0 := (mul_eq_zero.mp (by
    simpa [Fin.sum_univ_four, h1ABQ, Fin.tail, (commutatorElement_h1AB_w p _ _).2.1, hφa,
      hφc_init] using (congrFun hwA 1).symm : i * c₃ = 0)).resolve_left hi0
  have hφc : (φ gC).v = ![0, 0, 1, 0] := by rw [hφc_init, hc2, hc3]
  set b₀ : ZMod p := (φ gB).v 0; set b₁ : ZMod p := (φ gB).v 1
  set d₂ : ZMod p := (φ gD).v 2; set d₃ : ZMod p := (φ gD).v 3
  have hφb_init : (φ gB).v = ![b₀, b₁, 0, 0] := by
    ext m; fin_cases m <;> simp [hφbA.1, hφbA.2, b₀, b₁]
  have hφd_init : (φ gD).v = ![0, 0, d₂, d₃] := by
    ext m; fin_cases m <;> simp [hφdB.1, hφdB.2, d₂, d₃]
  have hcd_v : (φ (gC * gD)).v = ![0, 0, 1 + d₂, d₃] := by
    rw [map_mul, Group.ClassTwoZModExtension.mul_v, hφc, hφd_init]; ext m; fin_cases m <;> simp
  have hwB : (((φ gB) ^ p).w : Fin 4 → ZMod p) = ⁅φ gA, φ (gC * gD)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w (by rw [← map_pow, ← map_commutatorElement, hrelB])
  have hwC : (((φ gC) ^ p).w : Fin 4 → ZMod p) = ⁅φ gB, φ (gC * gD)⁆.w :=
    congrArg Group.ClassTwoZModExtension.w (by rw [← map_pow, ← map_commutatorElement, hrelC])
  have hwD : (((φ gD) ^ p).w : Fin 4 → ZMod p) = ⁅φ gB, φ gD⁆.w :=
    congrArg Group.ClassTwoZModExtension.w (by rw [← map_pow, ← map_commutatorElement, hrelD])
  rw [ClassTwoExt.pow_prime_eq_of_odd hp2] at hwB hwC hwD
  obtain ⟨hb0, hb1, hd2, hd3⟩ := solve_bcd_zmod hp2
    (by have h := congrFun hwC 0
        rw [(commutatorElement_h1AB_w p (φ gB) (φ (gC * gD))).1, hφc, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail] using h.symm)
    (by have h := congrFun hwC 2
        rw [(commutatorElement_h1AB_w p (φ gB) (φ (gC * gD))).2.2.1, hφc, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail] using h.symm)
    (by have h := congrFun hwC 3
        rw [(commutatorElement_h1AB_w p (φ gB) (φ (gC * gD))).2.2.2, hφc, hφb_init, hcd_v] at h
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail] using h.symm)
    (by have h := congrFun hwD 3
        rw [(commutatorElement_h1AB_w p (φ gB) (φ gD)).2.2.2, hφd_init, hφb_init] at h
        simpa [Fin.sum_univ_four, h1ABQ, Fin.tail] using h)
  have hi1 : i = 1 := by
    have h := congrFun hwB 1
    rw [(commutatorElement_h1AB_w p (φ gA) (φ (gC * gD))).2.1, hφb_init, hφa, hcd_v] at h
    have hb1d : b₁ = i * d₃ := by simpa [Fin.sum_univ_four, h1ABQ, Fin.tail] using h
    simpa [hb1, hd3] using hb1d.symm
  exact ⟨by rw [hφa, hi1], by rw [hφb_init, hb0, hb1], hφc, by rw [hφd_init, hd2, hd3]⟩

private lemma h1AB_isMillerGroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (H1ABQuot p) :=
  isMillerGroup_of_four_gen_v_eq (h1AB_commutator_eq p) (h1AB_center_eq p) (fun _ ↦ by
    have h02 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm'
      (Group.ClassTwoZModExtension.gen (p := p) (h1ABQ p) (h1ABC p) 0)
      (Group.ClassTwoZModExtension.gen (p := p) (h1ABQ p) (h1ABC p) 2))
    have h0 := (commutatorElement_h1AB_w p
      (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 0)
      (Group.ClassTwoZModExtension.gen (h1ABQ p) (h1ABC p) 2)).1
    rw [h02] at h0; simp at h0)
    (h1AB_phi_v_eq hp2)

/-- `h1CommABSubgroup p` is normal in `MinimumOrderH1 p`. -/
@[expose] instance instNormalH1CommABSubgroup (p : ℕ) [Fact p.Prime] :
    (h1CommABSubgroup p).Normal := Subgroup.normal_of_le_center <| Subgroup.zpowers_le.mpr <| by
  rw [commutatorElement_h1GenA_h1GenB, center_minimumOrderH1_eq]
  exact ClassTwoExt.mem_ker_vHom_iff.mpr rfl

private noncomputable def h1CommABQuotientEquiv (p : ℕ) [Fact p.Prime] :
    MinimumOrderH1 p ⧸ h1CommABSubgroup p ≃* H1ABQuot p := by
  let N := Subgroup.zpowers (⟨0, Pi.single 0 1⟩ : MinimumOrderH1 p)
  have _ : N.Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (Group.ClassTwoZModExtension.zero_mk_mem_center _))
  exact (QuotientGroup.quotientMulEquivOfEq
    (by rw [h1CommABSubgroup_def, commutatorElement_h1GenA_h1GenB] : h1CommABSubgroup p = N)).trans
    (classTwoTailQuotientEquiv (minimumH1Q p) (minimumH1C p))

/-- For every prime `p`, the quotient `MinimumOrderH1 p ⧸ h1CommABSubgroup p` is a special
$p$-group. -/
theorem isSpecialPGroup_quotient_h1CommABSubgroup (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup p (MinimumOrderH1 p ⧸ h1CommABSubgroup p) :=
  (isSpecialPGroup_congr (h1CommABQuotientEquiv p)).mpr
    (ClassTwoExt.isSpecialPGroup_of_commutator_eq_ker_vHom
      (h1AB_commutator_eq p) (h1AB_center_eq p)).1

/-- For every odd prime `p`, the quotient `MinimumOrderH1 p ⧸ h1CommABSubgroup p` is a Miller
group. -/
theorem isMillerGroup_quotient_h1CommABSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (MinimumOrderH1 p ⧸ h1CommABSubgroup p) :=
  (Group.isMillerGroup_congr (h1CommABQuotientEquiv p)).mpr (h1AB_isMillerGroup hp2)

end MinimumOrderH1Group

end Papers.arxiv_1607_02247

end
