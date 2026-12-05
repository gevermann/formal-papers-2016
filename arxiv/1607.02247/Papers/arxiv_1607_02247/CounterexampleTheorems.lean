module

public import Papers.arxiv_1607_02247.CarantiTheorems
public import Papers.arxiv_1607_02247.CounterexampleGroup

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.PGroup

/-!
# Section 5 Counterexamples: Theorems A and B

Formalization of Section 5 (Theorem A and Theorem B) of R. D. Kitture and M. K. Yadav, *Note on
Caranti's Method of Construction of Miller groups* (`arXiv:1607.02247v1`, CC0 1.0,
`main.tex`). All declarations live in
`namespace Papers.arxiv_1607_02247`.

1. **`CounterexampleHAB p`**: `CounterexampleH p ⧸ commABSubgroup p` is a special Miller $p$-group
   of order $p^9$ (`isSpecialPGroup_counterexampleHAB`, `isMillerGroup_counterexampleHAB`).
2. **Non-inner central automorphism `counterexampleGamma p`**: $a \mapsto a d^p$, $b \mapsto b$,
   $c \mapsto c$, $d \mapsto d$ lies in `MulAut.centralAutSubgroup` outside `MulAut.innerAut`.
3. **Theorem A (`theoremA`, `theoremA_external`)**: the Method 1 central product $H \times_M
   \langle z \rangle$ ($|z| = p^2$) of order $p^{11}$ is Miller for $M = \langle [a, b] \rangle$
   and non-Miller for $M = \langle [a, d] \rangle$.
4. **Theorem B (`theoremB`, `theoremB_external`)**: the Method 2 amalgamated semidirect product
   $H \rtimes_M \langle w \rangle$ ($|w| = p^3$, action `counterexampleGamma p`) of order $p^{12}$
   is Miller for $M = \langle [a, b] \rangle$ and non-Miller for $M = \langle [a, d] \rangle$.

## Main declarations
* `CounterexampleHAB`, `isSpecialPGroup_counterexampleHAB`,
  `not_isMulCommutative_counterexampleHAB`, `natCard_counterexampleHAB`,
  `isMillerGroup_counterexampleHAB`
* `counterexampleGamma`, `counterexampleGamma_mem_centralAutSubgroup`,
  `counterexampleGamma_notMem_innerAut`
* `theoremA`, `theoremA_external`
* `counterexamplePsi`, `theoremB`, `theoremB_external`

## Source correspondence
* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0):
  Section 1 & Section 5 (Theorem A, `lines 92–100, 657–716`; Theorem B,
  `lines 102–114, 719–753`).
-/

public section

namespace Papers.arxiv_1607_02247

open scoped ClassTwoExt commutatorElement IsMulCommutative

/-! ### 1. Quotient `CounterexampleH p ⧸ commABSubgroup p` is a Special Miller `p`-Group -/

section QuotientAB

/-- `commABSubgroup p` is normal in `CounterexampleH p`. -/
@[expose] instance normal_commABSubgroup (p : ℕ) [Fact p.Prime] : (commABSubgroup p).Normal :=
  Subgroup.normal_of_le_center <| by
    rw [commABSubgroup_def, Subgroup.zpowers_le, commutatorElement_genA_genB]
    exact Group.ClassTwoZModExtension.zero_mk_mem_center _

/-- Quotient `CounterexampleH p ⧸ commABSubgroup p` (`H / ⟨[a, b]⟩`) of order $p^9$. -/
abbrev CounterexampleHAB (p : ℕ) [Fact p.Prime] : Type :=
  CounterexampleH p ⧸ commABSubgroup p

private lemma zero_mk_inv_H {p : ℕ} [Fact p.Prime] (w : Fin 6 → ZMod p) :
    (⟨0, w⟩ : CounterexampleH p)⁻¹ = ⟨0, -w⟩ := by
  apply mul_left_cancel (a := (⟨0, w⟩ : CounterexampleH p))
  rw [mul_inv_cancel, ClassTwoExt.zero_mk_mul, add_neg_cancel]; rfl

private lemma commutatorElement_counterexampleH_w (p : ℕ) [Fact p.Prime]
    (x g : CounterexampleH p) :
    ⁅x, g⁆.w 0 = x.v 0 * g.v 1 - x.v 1 * g.v 0 ∧ ⁅x, g⁆.w 1 = x.v 0 * g.v 2 - x.v 2 * g.v 0 ∧
    ⁅x, g⁆.w 2 = x.v 0 * g.v 3 - x.v 3 * g.v 0 ∧ ⁅x, g⁆.w 3 = x.v 1 * g.v 2 - x.v 2 * g.v 1 ∧
    ⁅x, g⁆.w 4 = x.v 1 * g.v 3 - x.v 3 * g.v 1 ∧ ⁅x, g⁆.w 5 = x.v 2 * g.v 3 - x.v 3 * g.v 2 := by
  rw [ClassTwoExt.commutatorElement_eq]
  have hsum : (∑ i : Fin 4, ∑ j ∈ Finset.Iio i,
      (x.v j * g.v i - x.v i * g.v j) • counterexampleC p j i) =
      (x.v 0 * g.v 1 - x.v 1 * g.v 0) • Pi.single 0 1 +
      (x.v 0 * g.v 2 - x.v 2 * g.v 0) • Pi.single 1 1 +
      (x.v 1 * g.v 2 - x.v 2 * g.v 1) • Pi.single 3 1 +
      (x.v 0 * g.v 3 - x.v 3 * g.v 0) • Pi.single 2 1 +
      (x.v 1 * g.v 3 - x.v 3 * g.v 1) • Pi.single 4 1 +
      (x.v 2 * g.v 3 - x.v 3 * g.v 2) • Pi.single 5 1 := by
    rw [Fin.sum_univ_four]
    simp only [show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by
        decide, show Finset.Iio (2 : Fin 4) = {0, 1} by decide, show Finset.Iio (3 : Fin 4) =
        {0, 1, 2} by decide, Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert
        (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))), Finset.sum_insert (by decide :
        (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))), Finset.sum_insert (by decide : (1 : Fin 4) ∉
        ({2} : Finset (Fin 4))), counterexampleC_zero_one, counterexampleC_zero_two,
      counterexampleC_zero_three, counterexampleC_one_two, counterexampleC_one_three,
      counterexampleC_two_three, zero_add, add_assoc]
  rw [hsum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma mem_commABSubgroup_iff {p : ℕ} [Fact p.Prime] {x : CounterexampleH p} :
    x ∈ commABSubgroup p ↔ x.v = 0 ∧ ∀ k : Fin 6, k ≠ 0 → x.w k = 0 := by
  let S : Subgroup (CounterexampleH p) :=
    { carrier := {x | x.v = 0 ∧ ∀ k : Fin 6, k ≠ 0 → x.w k = 0}
      one_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
      mul_mem' := fun {a b} ⟨hav, haw⟩ ⟨hbv, hbw⟩ ↦ by
        rw [show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun hav i; rfl],
          show b = ⟨0, b.w⟩ from by ext i <;> [exact congrFun hbv i; rfl],
          ClassTwoExt.zero_mk_mul]
        exact ⟨rfl, fun k hk ↦ by simp [haw k hk, hbw k hk]⟩
      inv_mem' := fun {a} ⟨hav, haw⟩ ↦ by
        rw [show a = ⟨0, a.w⟩ from by ext i <;> [exact congrFun hav i; rfl], zero_mk_inv_H]
        exact ⟨rfl, fun k hk ↦ by simp [haw k hk]⟩ }
  refine SetLike.ext_iff.mp (le_antisymm (by
    rw [commABSubgroup_def, Subgroup.zpowers_le, commutatorElement_genA_genB]
    exact ⟨rfl, fun k hk ↦ by simp [Pi.single_eq_of_ne hk]⟩) fun x hx ↦ by
    have hpow : (⟨0, Pi.single 0 1⟩ : CounterexampleH p) ^ (x.w 0).val = x := by
      rw [ClassTwoExt.zero_mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      ext i; · exact (congrFun hx.1 i).symm
      · fin_cases i <;> simp [hx.2 1 (by decide), hx.2 2 (by decide), hx.2 3 (by decide),
          hx.2 4 (by decide), hx.2 5 (by decide)]
    rw [commABSubgroup_def, commutatorElement_genA_genB, ← hpow]
    exact pow_mem (Subgroup.mem_zpowers _) _ : commABSubgroup p = S) x

private def vBarHom (p : ℕ) [Fact p.Prime] :
    CounterexampleHAB p →* Multiplicative (Fin 4 → ZMod p) :=
  QuotientGroup.lift (commABSubgroup p)
    (ClassTwoExt.vHom (counterexampleQ p) (counterexampleC p)) fun _ hx ↦ by
      rw [MonoidHom.mem_ker, ClassTwoExt.vHom_apply,
        (mem_commABSubgroup_iff.mp hx).1, ofAdd_zero]

private def vBar (p : ℕ) [Fact p.Prime] (q : CounterexampleHAB p) : Fin 4 → ZMod p :=
  (vBarHom p q).toAdd

private lemma vBar_mk {p : ℕ} [Fact p.Prime] (x : CounterexampleH p) :
    vBar p (x : CounterexampleHAB p) = x.v := rfl
private lemma vBar_mul {p : ℕ} [Fact p.Prime] (q₁ q₂ : CounterexampleHAB p) :
    vBar p (q₁ * q₂) = vBar p q₁ + vBar p q₂ := by simp [vBar, map_mul]
private lemma vBar_pow {p : ℕ} [Fact p.Prime] (q : CounterexampleHAB p) (n : ℕ) :
    vBar p (q ^ n) = n • vBar p q := by simp [vBar, map_pow]
private lemma vBar_inv {p : ℕ} [Fact p.Prime] (q : CounterexampleHAB p) :
    vBar p q⁻¹ = -vBar p q := by simp [vBar]
private lemma vBar_eq_zero_iff {p : ℕ} [Fact p.Prime] {q : CounterexampleHAB p} :
    vBar p q = 0 ↔ q ∈ (vBarHom p).ker := by rw [MonoidHom.mem_ker]; exact toAdd_eq_zero

private def wCoordsBar (p : ℕ) [Fact p.Prime] (q : CounterexampleHAB p) : Fin 5 → ZMod p :=
  Quotient.liftOn' q (fun x k ↦ x.w k.succ) fun x y hxy ↦ funext fun k ↦ by
    obtain ⟨hv0, hwk⟩ := mem_commABSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hxy)
    have hm_eq : x⁻¹ * y = ⟨0, (x⁻¹ * y).w⟩ := by ext i <;> [exact congrFun hv0 i; rfl]
    have hy_eq : y = x * ⟨0, (x⁻¹ * y).w⟩ := by rw [← hm_eq, mul_inv_cancel_left]
    have hw := congrArg (fun a : CounterexampleH p ↦ a.w k.succ) hy_eq
    rw [ClassTwoExt.mul_zero_mk] at hw
    change x.w k.succ = y.w k.succ; rw [hw]
    change x.w k.succ = x.w k.succ + (x⁻¹ * y).w k.succ
    rw [hwk k.succ (Fin.succ_ne_zero k), add_zero]

private lemma wCoordsBar_mk {p : ℕ} [Fact p.Prime] (x : CounterexampleH p) (k : Fin 5) :
    wCoordsBar p (x : CounterexampleHAB p) k = x.w k.succ := rfl
private lemma wCoordsBar_one {p : ℕ} [Fact p.Prime] : wCoordsBar p 1 = 0 := funext fun _ ↦ rfl
private lemma wCoordsBar_mul_of_vBar_eq_zero {p : ℕ} [Fact p.Prime] {q₁ q₂ : CounterexampleHAB p}
    (h₁ : vBar p q₁ = 0) (h₂ : vBar p q₂ = 0) (k : Fin 5) :
    wCoordsBar p (q₁ * q₂) k = wCoordsBar p q₁ k + wCoordsBar p q₂ k := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hx : x = ⟨0, x.w⟩ := by ext i <;> [exact congrFun h₁ i; rfl]
  have hy : y = ⟨0, y.w⟩ := by ext i <;> [exact congrFun h₂ i; rfl]
  rw [← QuotientGroup.mk_mul, wCoordsBar_mk, wCoordsBar_mk, wCoordsBar_mk]
  conv_lhs => rw [hx, hy, ClassTwoExt.zero_mk_mul]
  rfl
private lemma wCoordsBar_inv_of_vBar_eq_zero {p : ℕ} [Fact p.Prime] {q : CounterexampleHAB p}
    (hq : vBar p q = 0) (k : Fin 5) : wCoordsBar p q⁻¹ k = -wCoordsBar p q k := by
  have h := wCoordsBar_mul_of_vBar_eq_zero hq (by rw [vBar_inv, hq, neg_zero]) k
  rw [mul_inv_cancel, wCoordsBar_one] at h; exact eq_neg_of_add_eq_zero_right h.symm
private lemma wCoordsBar_pow_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : CounterexampleHAB p) :
    wCoordsBar p (q ^ p) 0 = vBar p q 0 + vBar p q 1 ∧ wCoordsBar p (q ^ p) 1 = vBar p q 1 ∧
    wCoordsBar p (q ^ p) 2 = vBar p q 2 ∧
    wCoordsBar p (q ^ p) 3 = vBar p q 2 + vBar p q 3 ∧ wCoordsBar p (q ^ p) 4 = 0 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, ClassTwoExt.pow_prime_eq_of_odd hp2]
  simp only [wCoordsBar_mk, vBar_mk, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    counterexampleQ_zero, counterexampleQ_one, counterexampleQ_two, counterexampleQ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
private lemma wCoordsBar_commutatorElement {p : ℕ} [Fact p.Prime] (q₁ q₂ : CounterexampleHAB p) :
    wCoordsBar p ⁅q₁, q₂⁆ 0 = vBar p q₁ 0 * vBar p q₂ 2 - vBar p q₁ 2 * vBar p q₂ 0 ∧
    wCoordsBar p ⁅q₁, q₂⁆ 1 = vBar p q₁ 0 * vBar p q₂ 3 - vBar p q₁ 3 * vBar p q₂ 0 ∧
    wCoordsBar p ⁅q₁, q₂⁆ 2 = vBar p q₁ 1 * vBar p q₂ 2 - vBar p q₁ 2 * vBar p q₂ 1 ∧
    wCoordsBar p ⁅q₁, q₂⁆ 3 = vBar p q₁ 1 * vBar p q₂ 3 - vBar p q₁ 3 * vBar p q₂ 1 ∧
    wCoordsBar p ⁅q₁, q₂⁆ 4 = vBar p q₁ 2 * vBar p q₂ 3 - vBar p q₁ 3 * vBar p q₂ 2 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply, ← map_commutatorElement,
    QuotientGroup.mk'_apply]
  have hc := commutatorElement_counterexampleH_w p x y
  exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma eq_one_of_vBar_eq_zero_of_wCoordsBar_eq_zero {p : ℕ} [Fact p.Prime]
    {q : CounterexampleHAB p} (hv : vBar p q = 0) (hw : wCoordsBar p q = 0) : q = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq_one_iff, mem_commABSubgroup_iff]
  refine ⟨hv, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
  have hk_lt : k.val - 1 < 5 := by have := k.isLt; omega
  have h0 := congrFun hw ⟨k.val - 1, hk_lt⟩
  rwa [wCoordsBar_mk, show (⟨k.val - 1, hk_lt⟩ : Fin 5).succ = k from Fin.ext (by simp; omega)]
    at h0
private lemma center_counterexampleHAB_eq_ker_vBarHom (p : ℕ) [Fact p.Prime] :
    Subgroup.center (CounterexampleHAB p) = (vBarHom p).ker := by
  refine le_antisymm (fun q hq ↦ vBar_eq_zero_iff.mp ?_) fun q hq ↦ ?_
  · have hq0 : ∀ g : CounterexampleHAB p, wCoordsBar p ⁅q, g⁆ = 0 := fun g ↦ by
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq g).symm,
        wCoordsBar_one]
    have ha_w := wCoordsBar_commutatorElement q (genA p : CounterexampleHAB p)
    have hc_w := wCoordsBar_commutatorElement q (genC p : CounterexampleHAB p)
    ext i; fin_cases i
    · have h := congrFun (hq0 (genC p : CounterexampleHAB p)) 0
      rw [hc_w.1, vBar_mk] at h; simpa using h
    · have h := congrFun (hq0 (genC p : CounterexampleHAB p)) 2
      rw [hc_w.2.2.1, vBar_mk] at h; simpa using h
    · have h := congrFun (hq0 (genA p : CounterexampleHAB p)) 0
      rw [ha_w.1, vBar_mk] at h; simpa using h
    · have h := congrFun (hq0 (genA p : CounterexampleHAB p)) 1
      rw [ha_w.2.1, vBar_mk] at h; simpa using h
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxZ : x ∈ Subgroup.center (CounterexampleH p) := by
      rw [center_counterexampleH_eq, ClassTwoExt.mem_ker_vHom_iff]
      exact vBar_eq_zero_iff.mpr hq
    rw [Subgroup.mem_center_iff]; intro g; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hxZ y]
private lemma commutator_counterexampleHAB_eq_ker_vBarHom (p : ℕ) [Fact p.Prime] :
    commutator (CounterexampleHAB p) = (vBarHom p).ker := by
  refine le_antisymm (Group.Abelianization.commutator_le_ker (vBarHom p)) fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ commutator (CounterexampleH p) := by
    rw [commutator_counterexampleH_eq, ClassTwoExt.mem_ker_vHom_iff]
    exact vBar_eq_zero_iff.mpr hq
  rw [show commutator (CounterexampleHAB p) = (commutator (CounterexampleH p)).map
    (QuotientGroup.mk' (commABSubgroup p)) by rw [_root_.commutator_def, _root_.commutator_def,
      Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]]
  exact ⟨x, hx, rfl⟩
/-- `CounterexampleHAB p` is non-abelian. -/
theorem not_isMulCommutative_counterexampleHAB (p : ℕ) [Fact p.Prime] :
    ¬ IsMulCommutative (CounterexampleHAB p) := fun _ ↦ by
  have heq : ⁅(genA p : CounterexampleHAB p), (genC p : CounterexampleHAB p)⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  have hw := congrFun (congrArg (wCoordsBar p) heq) 0
  rw [(wCoordsBar_commutatorElement (genA p : CounterexampleHAB p)
    (genC p : CounterexampleHAB p)).1, wCoordsBar_one] at hw
  simp [vBar_mk] at hw

/-- `CounterexampleHAB p` is a special $p$-group. -/
theorem isSpecialPGroup_counterexampleHAB (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup p (CounterexampleHAB p) := by
  have hP : IsPGroup p (CounterexampleHAB p) :=
    IsPGroup.to_quotient (isSpecialPGroup_iff.mp (isSpecialPGroup_counterexampleH p)).1
      (commABSubgroup p)
  have hcomm_Z : commutator (CounterexampleHAB p) = Subgroup.center (CounterexampleHAB p) := by
    rw [commutator_counterexampleHAB_eq_ker_vBarHom, center_counterexampleHAB_eq_ker_vBarHom]
  have hag : (⊤ : Subgroup (CounterexampleHAB p)).agemo p 1 ≤
      commutator (CounterexampleHAB p) := by
    rw [Subgroup.agemo_le_iff, commutator_counterexampleHAB_eq_ker_vBarHom]; intro q _
    rw [pow_one, ← vBar_eq_zero_iff, vBar_pow, ZModModule.char_nsmul_eq_zero p]
  exact isSpecialPGroup_iff.mpr ⟨hP, Or.inr
    ⟨hP.frattini_eq_top_agemo_sup_commutator.trans (sup_eq_right.mpr hag), hcomm_Z⟩⟩

/-- `CounterexampleHAB p` has order $p^9$. -/
theorem natCard_counterexampleHAB (p : ℕ) [Fact p.Prime] :
    Nat.card (CounterexampleHAB p) = p ^ 9 := by
  have hp : p.Prime := Fact.out
  have hmul := (commABSubgroup p).card_eq_card_quotient_mul_card_subgroup
  have hMcard : Nat.card (commABSubgroup p) = p := by
    rw [commABSubgroup_def, Nat.card_zpowers, commutatorElement_genA_genB]
    refine orderOf_eq_prime (ClassTwoExt.zero_mk_pow_prime _) fun h ↦ ?_
    have h0 := congrFun (congrArg Group.ClassTwoZModExtension.w h) 0; simp at h0
  rw [natCard_counterexampleH p, hMcard, show p ^ 10 = p ^ 9 * p by ring] at hmul
  exact mul_right_cancel₀ hp.ne_zero (hmul.symm.trans (by ring))

private def subAbar (p : ℕ) [Fact p.Prime] : Subgroup (CounterexampleHAB p) where
  carrier := {q | vBar p q 2 = 0 ∧ vBar p q 3 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' ha hb := ⟨by simp [vBar_mul, ha.1, hb.1], by simp [vBar_mul, ha.2, hb.2]⟩
  inv_mem' ha := ⟨by simp [vBar_inv, ha.1], by simp [vBar_inv, ha.2]⟩

private lemma mem_subAbar_iff {p : ℕ} [Fact p.Prime] {q : CounterexampleHAB p} :
    q ∈ subAbar p ↔ vBar p q 2 = 0 ∧ vBar p q 3 = 0 := Iff.rfl

private lemma mem_subAbar_iff_natCard_commImageSubgroup_le {p : ℕ} [Fact p.Prime]
    (q : CounterexampleHAB p) :
    q ∈ subAbar p ↔ Nat.card ↥(commImageSubgroup q) ≤ p ^ 2 := by
  have hp : p.Prime := Fact.out
  have hc : commutator (CounterexampleHAB p) ≤ Subgroup.center (CounterexampleHAB p) := by
    rw [commutator_counterexampleHAB_eq_ker_vBarHom, center_counterexampleHAB_eq_ker_vBarHom]
  have hv0_comm : ∀ a b : CounterexampleHAB p, vBar p ⁅a, b⁆ = 0 := fun a b ↦
    vBar_eq_zero_iff.mpr (Group.Abelianization.commutator_le_ker (vBarHom p)
      (_root_.commutator_def (CounterexampleHAB p) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))
  constructor
  · intro hq
    let f : ZMod p × ZMod p → ↥(commImageSubgroup q) := fun uv ↦
      ⟨⁅q, ((⟨![0, 0, uv.1, uv.2], 0⟩ : CounterexampleH p) : CounterexampleHAB p)⁆,
        commutatorElement_mem_commImageSubgroup q _⟩
    have hsurj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
      obtain ⟨g, rfl⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center hc).mp hy
      refine ⟨(vBar p g 2, vBar p g 3), Subtype.ext (mul_inv_eq_one.mp ?_)⟩
      have hv1 := hv0_comm q ((⟨![0, 0, vBar p g 2, vBar p g 3], 0⟩ : CounterexampleH p) :
        CounterexampleHAB p)
      have hv2 : vBar p (⁅q, g⁆⁻¹) = 0 := by rw [vBar_inv, hv0_comm, neg_zero]
      refine eq_one_of_vBar_eq_zero_of_wCoordsBar_eq_zero (by rw [vBar_mul, hv1, hv2, add_zero])
        (funext fun k ↦ ?_)
      rw [wCoordsBar_mul_of_vBar_eq_zero hv1 hv2, wCoordsBar_inv_of_vBar_eq_zero (hv0_comm q g)]
      have h1 := wCoordsBar_commutatorElement q
        ((⟨![0, 0, vBar p g 2, vBar p g 3], 0⟩ : CounterexampleH p) : CounterexampleHAB p)
      have h2 := wCoordsBar_commutatorElement q g
      fin_cases k <;> simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, vBar_mk, hq.1, hq.2]
    have hle := Nat.card_le_card_of_surjective f hsurj
    rwa [Nat.card_prod, Nat.card_zmod, ← sq] at hle
  · intro hcard; by_contra hnot
    have hcard3 : ∀ proj : ↥(commImageSubgroup q) → ZMod p × ZMod p × ZMod p,
        Function.Surjective proj → False := fun proj hsurj ↦ by
      have hge := Nat.card_le_card_of_surjective proj hsurj
      rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, show p * (p * p) = p ^ 3 by ring] at hge
      exact absurd (hge.trans hcard) (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by decide)))
    rcases not_and_or.mp hnot with hv2 | hv3
    · refine hcard3 (fun y ↦ (wCoordsBar p y.1 0, wCoordsBar p y.1 2, wCoordsBar p y.1 4))
        fun ⟨a, b, c⟩ ↦ ?_
      let g : CounterexampleH p :=
        ⟨![-(vBar p q 2)⁻¹ * a, -(vBar p q 2)⁻¹ * b, 0, (vBar p q 2)⁻¹ * c], 0⟩
      have hw := wCoordsBar_commutatorElement q (g : CounterexampleHAB p)
      exact ⟨⟨⁅q, (g : CounterexampleHAB p)⁆,
        commutatorElement_mem_commImageSubgroup q _⟩, by
        ext <;> dsimp only <;> [rw [hw.1, vBar_mk]; rw [hw.2.2.1, vBar_mk];
          rw [hw.2.2.2.2, vBar_mk]] <;> simp [g, hv2]⟩
    · refine hcard3 (fun y ↦ (wCoordsBar p y.1 1, wCoordsBar p y.1 3, wCoordsBar p y.1 4))
        fun ⟨a, b, c⟩ ↦ ?_
      let g : CounterexampleH p :=
        ⟨![-(vBar p q 3)⁻¹ * a, -(vBar p q 3)⁻¹ * b, -(vBar p q 3)⁻¹ * c, 0], 0⟩
      have hw := wCoordsBar_commutatorElement q (g : CounterexampleHAB p)
      exact ⟨⟨⁅q, (g : CounterexampleHAB p)⁆,
        commutatorElement_mem_commImageSubgroup q _⟩, by
        ext <;> dsimp only <;> [rw [hw.2.1, vBar_mk]; rw [hw.2.2.2.1, vBar_mk];
          rw [hw.2.2.2.2, vBar_mk]] <;> simp [g, hv3]⟩

private lemma characteristic_subAbar (p : ℕ) [Fact p.Prime] : (subAbar p).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]; rintro φ _ ⟨q, hq, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, mem_subAbar_iff_natCard_commImageSubgroup_le,
    natCard_commImageSubgroup_mulAut]
  exact (mem_subAbar_iff_natCard_commImageSubgroup_le q).mp hq

private def subBbar (p : ℕ) [Fact p.Prime] : Subgroup (CounterexampleHAB p) where
  carrier := {q | vBar p q 1 = 0 ∧ vBar p q 2 = 0 ∧ vBar p q 3 = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' ha hb := ⟨by simp [vBar_mul, ha.1, hb.1],
    by simp [vBar_mul, ha.2.1, hb.2.1], by simp [vBar_mul, ha.2.2, hb.2.2]⟩
  inv_mem' ha := ⟨by simp [vBar_inv, ha.1], by simp [vBar_inv, ha.2.1], by simp [vBar_inv, ha.2.2]⟩

private lemma mem_subBbar_iff {p : ℕ} [Fact p.Prime] {q : CounterexampleHAB p} :
    q ∈ subBbar p ↔ vBar p q 1 = 0 ∧ vBar p q 2 = 0 ∧ vBar p q 3 = 0 := Iff.rfl

private lemma mem_subAbar_agemo_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {y : CounterexampleHAB p} :
    y ∈ (subAbar p).agemo p 1 ↔
      vBar p y = 0 ∧ wCoordsBar p y 2 = 0 ∧ wCoordsBar p y 3 = 0 ∧ wCoordsBar p y 4 = 0 := by
  let S : Subgroup (CounterexampleHAB p) :=
    { carrier := {y | vBar p y = 0 ∧ wCoordsBar p y 2 = 0 ∧
        wCoordsBar p y 3 = 0 ∧ wCoordsBar p y 4 = 0}
      one_mem' := ⟨rfl, rfl, rfl, rfl⟩
      mul_mem' := fun ha hb ↦ ⟨by simp [vBar_mul, ha.1, hb.1],
        by simp [wCoordsBar_mul_of_vBar_eq_zero ha.1 hb.1, ha.2.1, hb.2.1],
        by simp [wCoordsBar_mul_of_vBar_eq_zero ha.1 hb.1, ha.2.2.1, hb.2.2.1],
        by simp [wCoordsBar_mul_of_vBar_eq_zero ha.1 hb.1, ha.2.2.2, hb.2.2.2]⟩
      inv_mem' := fun ha ↦ ⟨by simp [vBar_inv, ha.1],
        by simp [wCoordsBar_inv_of_vBar_eq_zero ha.1, ha.2.1],
        by simp [wCoordsBar_inv_of_vBar_eq_zero ha.1, ha.2.2.1],
        by simp [wCoordsBar_inv_of_vBar_eq_zero ha.1, ha.2.2.2]⟩ }
  have hS : (subAbar p).agemo p 1 = S := by
    refine le_antisymm (Subgroup.agemo_le_iff.mpr fun q hq ↦ ?_) fun y hy ↦ ?_
    · rw [pow_one]; have hw := wCoordsBar_pow_prime hp2 q
      refine ⟨by rw [vBar_pow, ZModModule.char_nsmul_eq_zero p],
        hw.2.2.1.trans (mem_subAbar_iff.mp hq).1, ?_, hw.2.2.2.2⟩
      rw [hw.2.2.2.1, (mem_subAbar_iff.mp hq).1, (mem_subAbar_iff.mp hq).2, add_zero]
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      let u : CounterexampleH p := ⟨![x.w 1 - x.w 2, x.w 2, 0, 0], 0⟩
      have hu_mem : (u : CounterexampleHAB p) ∈ subAbar p :=
        mem_subAbar_iff.mpr ⟨by simp [vBar_mk, u], by simp [vBar_mk, u]⟩
      have hup : (u : CounterexampleHAB p) ^ p = (x : CounterexampleHAB p) := by
        rw [← QuotientGroup.mk_pow, ClassTwoExt.pow_prime_eq_of_odd hp2,
          QuotientGroup.eq, mem_commABSubgroup_iff]
        have hx0 : x = ⟨0, x.w⟩ := by ext i <;> [exact congrFun hy.1 i; rfl]
        rw [zero_mk_inv_H]; conv_lhs => rw [hx0, ClassTwoExt.zero_mk_mul]
        refine ⟨rfl, fun k hk ↦ ?_⟩; fin_cases k <;>
          [exact absurd rfl hk; (simp [u, Fin.sum_univ_four]; ring); simp [u, Fin.sum_univ_four];
            simp [u, Fin.sum_univ_four, show x.w 3 = 0 by simpa [wCoordsBar_mk] using hy.2.1];
            simp [u, Fin.sum_univ_four, show x.w 4 = 0 by simpa [wCoordsBar_mk] using hy.2.2.1];
            simp [u, Fin.sum_univ_four, show x.w 5 = 0 by simpa [wCoordsBar_mk] using hy.2.2.2]]
      rw [← hup]; simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hu_mem
  exact SetLike.ext_iff.mp hS y

private lemma mem_subBbar_iff_commImageSubgroup_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q : CounterexampleHAB p) :
    q ∈ subBbar p ↔ commImageSubgroup q ≤ (subAbar p).agemo p 1 := by
  have hc : commutator (CounterexampleHAB p) ≤ Subgroup.center (CounterexampleHAB p) := by
    rw [commutator_counterexampleHAB_eq_ker_vBarHom, center_counterexampleHAB_eq_ker_vBarHom]
  constructor
  · intro hq y hy
    obtain ⟨g, rfl⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center hc).mp hy
    rw [mem_subAbar_agemo_iff hp2]; have hw := wCoordsBar_commutatorElement q g
    have hv0 : vBar p ⁅q, g⁆ = 0 := vBar_eq_zero_iff.mpr (Group.Abelianization.commutator_le_ker
      (vBarHom p) (_root_.commutator_def (CounterexampleHAB p) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    exact ⟨hv0, by simp [hw.2.2.1, hq.1, hq.2.1], by simp [hw.2.2.2.1, hq.1, hq.2.2],
      by simp [hw.2.2.2.2, hq.2.1, hq.2.2]⟩
  · intro hle
    have hC := (mem_subAbar_agemo_iff hp2).mp
      (hle (commutatorElement_mem_commImageSubgroup q (genC p : CounterexampleHAB p)))
    have hD := (mem_subAbar_agemo_iff hp2).mp
      (hle (commutatorElement_mem_commImageSubgroup q (genD p : CounterexampleHAB p)))
    have hwC := wCoordsBar_commutatorElement q (genC p : CounterexampleHAB p)
    have hwD := wCoordsBar_commutatorElement q (genD p : CounterexampleHAB p)
    refine ⟨?_, ?_, ?_⟩ <;> [have h := hC.2.1; have h := hD.2.2.2; have h := hC.2.2.2] <;>
      [rw [hwC.2.2.1, vBar_mk] at h; rw [hwD.2.2.2.2, vBar_mk] at h;
        rw [hwC.2.2.2.2, vBar_mk] at h] <;> simpa using h

private lemma characteristic_subBbar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (subBbar p).Characteristic := by
  have _ : (subAbar p).Characteristic := characteristic_subAbar p
  rw [Subgroup.characteristic_iff_map_le]; rintro φ _ ⟨q, hq, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, mem_subBbar_iff_commImageSubgroup_le hp2,
    ← commImageSubgroup_map_mulAut, ← MulEquiv.toMonoidHom_eq_coe]
  calc (commImageSubgroup q).map φ.toMonoidHom
      ≤ ((subAbar p).agemo p 1).map φ.toMonoidHom :=
        Subgroup.map_mono ((mem_subBbar_iff_commImageSubgroup_le hp2 q).mp hq)
    _ = (subAbar p).agemo p 1 := Subgroup.characteristic_iff_map_eq.mp inferInstance φ

private def subCbar (p : ℕ) [Fact p.Prime] : Subgroup (CounterexampleHAB p) where
  carrier := {q | vBar p q 3 = 0}
  one_mem' := rfl
  mul_mem' ha hb := show vBar p (_ * _) 3 = 0 by rw [vBar_mul, Pi.add_apply, ha, hb, add_zero]
  inv_mem' ha := show vBar p _ 3 = 0 by rw [vBar_inv, Pi.neg_apply, ha, neg_zero]

private lemma mem_subCbar_iff {p : ℕ} [Fact p.Prime] {q : CounterexampleHAB p} :
    q ∈ subCbar p ↔ vBar p q 3 = 0 := Iff.rfl
private lemma normal_subBbar_agemo {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((subBbar p).agemo p 1).Normal :=
  let _ : (subBbar p).Characteristic := characteristic_subBbar hp2; inferInstance
private lemma subBbar_agemo_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {z : CounterexampleHAB p} (hz : z ∈ (subBbar p).agemo p 1) :
    vBar p z = 0 ∧ ∀ k : Fin 4, wCoordsBar p z k.succ = 0 := by
  let S : Subgroup (CounterexampleHAB p) :=
    { carrier := {y | vBar p y = 0 ∧ ∀ k : Fin 4, wCoordsBar p y k.succ = 0}
      one_mem' := ⟨rfl, fun _ ↦ rfl⟩
      mul_mem' := fun ha hb ↦ ⟨by simp [vBar_mul, ha.1, hb.1],
        fun k ↦ by simp [wCoordsBar_mul_of_vBar_eq_zero ha.1 hb.1, ha.2 k, hb.2 k]⟩
      inv_mem' := fun ha ↦ ⟨by simp [vBar_inv, ha.1],
        fun k ↦ by simp [wCoordsBar_inv_of_vBar_eq_zero ha.1, ha.2 k]⟩ }
  exact (Subgroup.agemo_le_iff.mpr fun q hq ↦ by
    rw [pow_one]; have hw := wCoordsBar_pow_prime hp2 q
    refine ⟨by rw [vBar_pow, ZModModule.char_nsmul_eq_zero p], fun k ↦ ?_⟩
    fin_cases k <;> [exact hw.2.1.trans hq.1; exact hw.2.2.1.trans hq.2.1;
      (change wCoordsBar p (q ^ p) 3 = 0; rw [hw.2.2.2.1, hq.2.1, hq.2.2, add_zero]);
      exact hw.2.2.2.2] : (subBbar p).agemo p 1 ≤ S) hz
private def wCoordsTilde (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (qt : CounterexampleHAB p ⧸ (subBbar p).agemo p 1) : Fin 4 → ZMod p :=
  Quotient.liftOn' qt (fun q k ↦ wCoordsBar p q k.succ) fun q₁ q₂ hq ↦ funext fun k ↦ by
    let _ := normal_subBbar_agemo hp2
    obtain ⟨hv0, hwk⟩ := subBbar_agemo_le hp2 (QuotientGroup.leftRel_apply.mp hq)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (q₁⁻¹ * q₂)
    have hz0 : z = ⟨0, z.w⟩ := by ext i <;> [exact congrFun (by rwa [← vBar_mk, hz]) i; rfl]
    change wCoordsBar p q₁ k.succ = wCoordsBar p q₂ k.succ
    conv_rhs => rw [(mul_inv_cancel_left q₁ q₂).symm, ← hz, ← hx, ← QuotientGroup.mk_mul, hz0,
      ClassTwoExt.mul_zero_mk]
    rw [← hx, wCoordsBar_mk, wCoordsBar_mk]
    have hz_k : z.w k.succ.succ = 0 := by have := hwk k; rwa [← hz, wCoordsBar_mk] at this
    change x.w k.succ.succ = x.w k.succ.succ + z.w k.succ.succ; rw [hz_k, add_zero]
private lemma wCoordsTilde_mk (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (q : CounterexampleHAB p) (k : Fin 4) :
    wCoordsTilde p hp2 (q : CounterexampleHAB p ⧸ (subBbar p).agemo p 1) k =
      wCoordsBar p q k.succ := rfl
private lemma mem_N2_of_single_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((⟨0, c • Pi.single 1 1⟩ : CounterexampleH p) : CounterexampleHAB p) ∈
      (subBbar p).agemo p 1 := by
  let u : CounterexampleH p := ⟨![c, 0, 0, 0], 0⟩
  have hu : (u : CounterexampleHAB p) ∈ subBbar p :=
    ⟨by simp [vBar_mk, u], by simp [vBar_mk, u], by simp [vBar_mk, u]⟩
  have hup : (u : CounterexampleHAB p) ^ p =
      ((⟨0, c • Pi.single 1 1⟩ : CounterexampleH p) : CounterexampleHAB p) := by
    rw [← QuotientGroup.mk_pow, ClassTwoExt.pow_prime_eq_of_odd hp2]
    congr 1; ext i <;> [simp; skip]; fin_cases i <;> simp [u, Fin.sum_univ_four]
  rw [← hup]; simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hu

private lemma eq_of_commutator_wCoordsTilde_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [((subBbar p).agemo p 1).Normal] {x g₁ g₂ : CounterexampleH p} :
    let N2 := (subBbar p).agemo p 1
    wCoordsTilde p hp2 (⁅((x : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2),
        ((g₁ : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2)⁆) =
      wCoordsTilde p hp2 (⁅((x : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2),
        ((g₂ : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2)⁆) →
    ⁅((x : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2),
        ((g₁ : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2)⁆ =
      ⁅((x : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2),
        ((g₂ : CounterexampleHAB p) : CounterexampleHAB p ⧸ N2)⁆ := by
  intro N2 hw
  have mk_tilde : ∀ u v : CounterexampleHAB p, ⁅(u : CounterexampleHAB p ⧸ N2),
      (v : CounterexampleHAB p ⧸ N2)⁆ = ((⁅u, v⁆ : CounterexampleHAB p) :
        CounterexampleHAB p ⧸ N2) := fun u v ↦ by
    rw [← QuotientGroup.mk'_apply N2, ← QuotientGroup.mk'_apply N2, ← map_commutatorElement,
      QuotientGroup.mk'_apply]
  have mk_bar : ∀ u v : CounterexampleH p, ⁅(u : CounterexampleHAB p),
      (v : CounterexampleHAB p)⁆ = ((⁅u, v⁆ : CounterexampleH p) : CounterexampleHAB p) :=
    fun u v ↦ by rw [← QuotientGroup.mk'_apply (commABSubgroup p),
      ← QuotientGroup.mk'_apply (commABSubgroup p), ← map_commutatorElement,
      QuotientGroup.mk'_apply]
  rw [mk_tilde, mk_tilde] at hw ⊢; rw [QuotientGroup.eq]
  have hzero : ∀ u v : CounterexampleH p, ⁅u, v⁆ = ⟨0, ⁅u, v⁆.w⟩ := fun u v ↦ by
    ext i <;> [exact congrFun (ClassTwoExt.mem_ker_vHom_iff.mp
      (ClassTwoExt.commutator_le_ker_vHom (counterexampleQ p) (counterexampleC p)
        (_root_.commutator_def (CounterexampleH p) ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))) i; rfl]
  have hinv_mul : ⁅x, g₁⁆⁻¹ * ⁅x, g₂⁆ = (⟨0, ⁅x, g₂⁆.w - ⁅x, g₁⁆.w⟩ : CounterexampleH p) := by
    rw [hzero x g₁, hzero x g₂, zero_mk_inv_H, ClassTwoExt.zero_mk_mul, neg_add_eq_sub]
  have hk_eq : ∀ j : Fin 4, ⁅x, g₂⁆.w j.succ.succ = ⁅x, g₁⁆.w j.succ.succ := fun j ↦ by
    have hkj := congrFun hw j
    rw [wCoordsTilde_mk, wCoordsTilde_mk, mk_bar, mk_bar, wCoordsBar_mk, wCoordsBar_mk] at hkj
    exact hkj.symm
  rw [show ⁅(x : CounterexampleHAB p), (g₁ : CounterexampleHAB p)⁆⁻¹ *
      ⁅(x : CounterexampleHAB p), (g₂ : CounterexampleHAB p)⁆ =
      ((⟨0, (⁅x, g₂⁆.w - ⁅x, g₁⁆.w) 1 • Pi.single 1 1⟩ : CounterexampleH p) :
        CounterexampleHAB p) by
    rw [mk_bar, mk_bar, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      mem_commABSubgroup_iff, hinv_mul, zero_mk_inv_H, ClassTwoExt.zero_mk_mul]
    refine ⟨rfl, fun k hk ↦ ?_⟩
    fin_cases k <;> [exact absurd rfl hk; simp;
      simp [show ⁅x, g₂⁆.w 2 = ⁅x, g₁⁆.w 2 from hk_eq 0];
      simp [show ⁅x, g₂⁆.w 3 = ⁅x, g₁⁆.w 3 from hk_eq 1];
      simp [show ⁅x, g₂⁆.w 4 = ⁅x, g₁⁆.w 4 from hk_eq 2];
      simp [show ⁅x, g₂⁆.w 5 = ⁅x, g₁⁆.w 5 from hk_eq 3]]]
  exact mem_N2_of_single_one hp2 _

private lemma mem_subCbar_iff_natCard_commImageSubgroup_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [((subBbar p).agemo p 1).Normal] (q : CounterexampleHAB p) :
    q ∈ subCbar p ↔ Nat.card ↥(commImageSubgroup (q : CounterexampleHAB p ⧸
        (subBbar p).agemo p 1)) ≤ p ^ 2 := by
  have hp : p.Prime := Fact.out
  let N2 := (subBbar p).agemo p 1; let Htilde := CounterexampleHAB p ⧸ N2
  have hc_bar : commutator (CounterexampleHAB p) ≤ Subgroup.center (CounterexampleHAB p) := by
    rw [commutator_counterexampleHAB_eq_ker_vBarHom, center_counterexampleHAB_eq_ker_vBarHom]
  have hc_tilde : commutator Htilde ≤ Subgroup.center Htilde :=
    commutator_le_center_quotient hc_bar N2
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  let qx : Htilde := ((x : CounterexampleHAB p) : Htilde)
  have mk_tilde : ∀ u v : CounterexampleH p,
      ⁅((u : CounterexampleHAB p) : Htilde), ((v : CounterexampleHAB p) : Htilde)⁆ =
      ((⁅(u : CounterexampleHAB p), (v : CounterexampleHAB p)⁆ : CounterexampleHAB p) : Htilde) :=
    fun u v ↦ by rw [← QuotientGroup.mk'_apply N2, ← QuotientGroup.mk'_apply N2,
      ← map_commutatorElement, QuotientGroup.mk'_apply]
  constructor
  · intro hq; have hx3 : x.v 3 = 0 := hq
    by_cases hv012 : x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 2 = 0
    · have hxZ : (x : CounterexampleHAB p) ∈ Subgroup.center (CounterexampleHAB p) := by
        rw [center_counterexampleHAB_eq_ker_vBarHom, ← vBar_eq_zero_iff, vBar_mk]
        ext i; fin_cases i <;> [exact hv012.1; exact hv012.2.1; exact hv012.2.2; exact hx3]
      have hbot : commImageSubgroup qx = ⊥ := by
        rw [eq_bot_iff]; rintro y hy
        obtain ⟨g, rfl⟩ := (mem_commImageSubgroup_iff_of_commutator_le_center hc_tilde).mp hy
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g; dsimp only [qx]
        rw [← QuotientGroup.mk'_apply N2 (x : CounterexampleHAB p), ← QuotientGroup.mk'_apply N2 g₀,
          ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp hxZ g₀).symm, map_one]; exact Subgroup.mem_bot.mpr rfl
      rw [hbot, Subgroup.card_bot]; exact Nat.one_le_pow 2 p hp.pos
    · let proj : ↥(commImageSubgroup qx) → ZMod p × ZMod p := fun y ↦
        (if x.v 0 ≠ 0 then wCoordsTilde p hp2 y.1 0
         else if x.v 1 ≠ 0 then wCoordsTilde p hp2 y.1 2 else wCoordsTilde p hp2 y.1 3,
         wCoordsTilde p hp2 y.1 1)
      have hinj : Function.Injective proj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hproj ↦ by
        obtain ⟨g₁, hg₁⟩ :=
          (mem_commImageSubgroup_iff_of_commutator_le_center hc_tilde).mp hy₁
        obtain ⟨g₂, hg₂⟩ :=
          (mem_commImageSubgroup_iff_of_commutator_le_center hc_tilde).mp hy₂
        obtain ⟨q₁, rfl⟩ := QuotientGroup.mk_surjective g₁
        obtain ⟨q₂, rfl⟩ := QuotientGroup.mk_surjective g₂
        obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        subst hg₁ hg₂
        have hw_vals : ∀ z : CounterexampleH p,
            wCoordsTilde p hp2 ⁅qx, ((z : CounterexampleHAB p) : Htilde)⁆ 0 = x.v 0 * z.v 3 ∧
            wCoordsTilde p hp2 ⁅qx, ((z : CounterexampleHAB p) : Htilde)⁆ 2 = x.v 1 * z.v 3 ∧
            wCoordsTilde p hp2 ⁅qx, ((z : CounterexampleHAB p) : Htilde)⁆ 3 = x.v 2 * z.v 3 :=
          fun z ↦ by
            rw [mk_tilde, wCoordsTilde_mk]
            have hw := wCoordsBar_commutatorElement (x : CounterexampleHAB p) z
            rw [vBar_mk, vBar_mk, hx3] at hw; simp only [zero_mul, sub_zero] at hw
            exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
        have h1 := hw_vals z₁; have h2 := hw_vals z₂; have hfst := congrArg Prod.fst hproj
        have hz3 : z₁.v 3 = z₂.v 3 := by
          dsimp only [proj] at hfst; split_ifs at hfst with hv0 hv1
          · exact mul_left_cancel₀ hv0 (by rwa [← h1.1, ← h2.1])
          · exact mul_left_cancel₀ hv1 (by rwa [← h1.2.1, ← h2.2.1])
          · exact mul_left_cancel₀ (fun h2' ↦ hv012 ⟨not_not.mp hv0, not_not.mp hv1, h2'⟩)
              (by rwa [← h1.2.2, ← h2.2.2])
        exact Subtype.ext (eq_of_commutator_wCoordsTilde_eq hp2 (by
          ext k
          match k with
          | 0 => rw [h1.1, h2.1, hz3] | 1 => exact congrArg Prod.snd hproj
          | 2 => rw [h1.2.1, h2.2.1, hz3] | 3 => rw [h1.2.2, h2.2.2, hz3]))
      have hle := Nat.card_le_card_of_injective proj hinj
      rwa [Nat.card_prod, Nat.card_zmod, ← sq] at hle
  · intro hcard; by_contra hv3'; have hv3 : x.v 3 ≠ 0 := hv3'
    let proj : ↥(commImageSubgroup qx) → ZMod p × ZMod p × ZMod p := fun y ↦
      (wCoordsTilde p hp2 y.1 0, wCoordsTilde p hp2 y.1 2, wCoordsTilde p hp2 y.1 3)
    have hsurj : Function.Surjective proj := fun ⟨a, b, c⟩ ↦ by
      let g : CounterexampleH p := ⟨![-(x.v 3)⁻¹ * a, -(x.v 3)⁻¹ * b, -(x.v 3)⁻¹ * c, 0], 0⟩
      refine ⟨⟨⁅qx, ((g : CounterexampleHAB p) : Htilde)⁆,
        commutatorElement_mem_commImageSubgroup _ _⟩, ?_⟩
      have hw := wCoordsBar_commutatorElement (x : CounterexampleHAB p) (g : CounterexampleHAB p)
      dsimp only [proj]; rw [mk_tilde, wCoordsTilde_mk, wCoordsTilde_mk, wCoordsTilde_mk,
        show (0 : Fin 4).succ = 1 from rfl, show (2 : Fin 4).succ = 3 from rfl,
        show (3 : Fin 4).succ = 4 from rfl, hw.2.1, hw.2.2.2.1, hw.2.2.2.2, vBar_mk, vBar_mk]
      ext <;> simp [g, mul_inv_cancel_left₀ hv3]
    have hge := Nat.card_le_card_of_surjective proj hsurj
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, show p * (p * p) = p ^ 3 by ring] at hge
    exact absurd (hge.trans hcard) (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by decide)))

private lemma characteristic_subCbar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (subCbar p).Characteristic := by
  have _ : (subBbar p).Characteristic := characteristic_subBbar hp2
  let N2 := (subBbar p).agemo p 1
  have _ : N2.Characteristic := Subgroup.agemo_characteristic
  have _ : N2.Normal := inferInstance
  rw [Subgroup.characteristic_iff_map_le]; rintro φ _ ⟨q, hq, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, mem_subCbar_iff_natCard_commImageSubgroup_le hp2]
  have h1 := (mem_subCbar_iff_natCard_commImageSubgroup_le hp2 q).mp hq
  rw [← MulAut.mapQuotient_mk N2 φ q, natCard_commImageSubgroup_mulAut]; exact h1

/-- For every odd prime $p$, `CounterexampleHAB p` (`CounterexampleH p ⧸ ⟨[a, b]⟩`) is a
Miller group. -/
theorem isMillerGroup_counterexampleHAB {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsMillerGroup (CounterexampleHAB p) := by
  have hp : p.Prime := Fact.out
  refine isMillerGroup_of_centralAutSubgroup_eq_top
    (isSpecialPGroup_counterexampleHAB p) (not_isMulCommutative_counterexampleHAB p) ?_
  rw [Subgroup.eq_top_iff']; intro φ
  let a : CounterexampleHAB p := (genA p : CounterexampleHAB p)
  let b : CounterexampleHAB p := (genB p : CounterexampleHAB p)
  let c : CounterexampleHAB p := (genC p : CounterexampleHAB p)
  let d : CounterexampleHAB p := (genD p : CounterexampleHAB p)
  obtain ⟨ha1, ha2, ha3⟩ : vBar p (φ a) 1 = 0 ∧ vBar p (φ a) 2 = 0 ∧ vBar p (φ a) 3 = 0 :=
    (Subgroup.characteristic_iff_map_le.mp (characteristic_subBbar hp2)) φ
      (Subgroup.mem_map_of_mem _ ⟨by simp [a, vBar_mk], by simp [a, vBar_mk], by simp [a, vBar_mk]⟩)
  obtain ⟨hb2, hb3⟩ : vBar p (φ b) 2 = 0 ∧ vBar p (φ b) 3 = 0 :=
    (Subgroup.characteristic_iff_map_le.mp (characteristic_subAbar p)) φ
      (Subgroup.mem_map_of_mem _ ⟨by simp [b, vBar_mk], by simp [b, vBar_mk]⟩)
  have hc3 : vBar p (φ c) 3 = 0 :=
    (Subgroup.characteristic_iff_map_le.mp (characteristic_subCbar hp2)) φ
      (Subgroup.mem_map_of_mem _ (mem_subCbar_iff.mpr (by simp [c, vBar_mk])))
  have hi1_ne : vBar p (φ a) 0 ≠ 0 := fun hi1 ↦ by
    have hv0 : vBar p (φ a) = 0 := by
      ext m; fin_cases m <;> [exact hi1; exact ha1; exact ha2; exact ha3]
    have haZ : φ a ∈ Subgroup.center (CounterexampleHAB p) :=
      (center_counterexampleHAB_eq_ker_vBarHom p).symm ▸ vBar_eq_zero_iff.mp hv0
    have haZ' : a ∈ Subgroup.center (CounterexampleHAB p) := Subgroup.mem_center_iff.mpr fun g ↦
      φ.injective (by rw [map_mul, map_mul, Subgroup.mem_center_iff.mp haZ (φ g)])
    have h0 := congrFun (vBar_eq_zero_iff.mpr
      ((center_counterexampleHAB_eq_ker_vBarHom p) ▸ haZ')) 0
    simp [a, vBar_mk] at h0
  have hrel1 : φ a ^ p = ⁅φ a, φ c⁆ := by
    rw [← map_pow, ← map_commutatorElement]
    exact congrArg (⇑φ ∘ QuotientGroup.mk) (genA_pow_prime_eq p)
  have hrel2 : φ b ^ p = ⁅φ a, φ b * φ c * φ d⁆ := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_commutatorElement]
    exact congrArg (⇑φ ∘ QuotientGroup.mk) (genB_pow_prime_eq p)
  have hrel3 : φ c ^ p = ⁅φ b, φ c * φ d⁆ := by
    rw [← map_pow, ← map_mul, ← map_commutatorElement]
    exact congrArg (⇑φ ∘ QuotientGroup.mk) (genC_pow_prime_eq p)
  have hrel4 : φ d ^ p = ⁅φ b, φ d⁆ := by
    rw [← map_pow, ← map_commutatorElement]
    exact congrArg (⇑φ ∘ QuotientGroup.mk) (genD_pow_prime_eq p)
  have h1_0 : vBar p (φ a) 0 = vBar p (φ a) 0 * vBar p (φ c) 2 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, ha1, ha2] using
      congrFun (congrArg (wCoordsBar p) hrel1) 0
  have hk3' : vBar p (φ c) 2 = 1 :=
    mul_left_cancel₀ hi1_ne (h1_0.symm.trans (mul_one (vBar p (φ a) 0)).symm)
  have h2_0 : vBar p (φ b) 0 + vBar p (φ b) 1 = vBar p (φ a) 0 * (1 + vBar p (φ d) 2) := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, ha2, hb2, hk3'] using
      congrFun (congrArg (wCoordsBar p) hrel2) 0
  have h2_1 : vBar p (φ b) 1 = vBar p (φ a) 0 * vBar p (φ d) 3 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, ha3, hb3, hc3] using
      congrFun (congrArg (wCoordsBar p) hrel2) 1
  have h3_0 : vBar p (φ c) 0 + vBar p (φ c) 1 = vBar p (φ b) 0 * (1 + vBar p (φ d) 2) := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, hb2, hk3'] using
      congrFun (congrArg (wCoordsBar p) hrel3) 0
  have h3_1 : vBar p (φ c) 1 = vBar p (φ b) 0 * vBar p (φ d) 3 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, hb3, hc3] using
      congrFun (congrArg (wCoordsBar p) hrel3) 1
  have h3_2 : (1 : ZMod p) = vBar p (φ b) 1 * (1 + vBar p (φ d) 2) := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, hb2, hk3'] using
      congrFun (congrArg (wCoordsBar p) hrel3) 2
  have h3_3 : (1 : ZMod p) = vBar p (φ b) 1 * vBar p (φ d) 3 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, vBar_mul, hb3, hc3, hk3'] using
      congrFun (congrArg (wCoordsBar p) hrel3) 3
  have hj2_ne : vBar p (φ b) 1 ≠ 0 := fun hj2 ↦ by
    rw [hj2, zero_mul] at h3_3; exact one_ne_zero h3_3
  have hkl4 : 1 + vBar p (φ d) 2 = vBar p (φ d) 3 := mul_left_cancel₀ hj2_ne (h3_2.symm.trans h3_3)
  have hi2 : vBar p (φ b) 0 = 0 := add_right_cancel
    (show vBar p (φ b) 0 + vBar p (φ b) 1 = 0 + vBar p (φ b) 1 by rw [h2_0, hkl4, ← h2_1, zero_add])
  have hj3 : vBar p (φ c) 1 = 0 := by rw [h3_1, hi2, zero_mul]
  have hi3 : vBar p (φ c) 0 = 0 := by
    have h := h3_0; rw [hi2, zero_mul, hj3, add_zero] at h; exact h
  have h4_0 : vBar p (φ d) 0 + vBar p (φ d) 1 = 0 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, hi2, hb2] using
      congrFun (congrArg (wCoordsBar p) hrel4) 0
  have hj4 : vBar p (φ d) 1 = 0 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, hi2, hb3] using
      congrFun (congrArg (wCoordsBar p) hrel4) 1
  have h4_3 : vBar p (φ d) 2 + vBar p (φ d) 3 = 1 := by
    simpa [wCoordsBar_pow_prime hp2, wCoordsBar_commutatorElement, hb3, ← h3_3] using
      congrFun (congrArg (wCoordsBar p) hrel4) 3
  have hi4 : vBar p (φ d) 0 = 0 := by rwa [hj4, add_zero] at h4_0
  have hl4 : vBar p (φ d) 3 = 1 := by
    have h2l : (2 : ZMod p) * vBar p (φ d) 3 = 2 := by
      rw [eq_sub_of_add_eq' hkl4] at h4_3
      calc (2 : ZMod p) * vBar p (φ d) 3 = (vBar p (φ d) 3 - 1 + vBar p (φ d) 3) + 1 := by ring
        _ = 2 := by rw [h4_3]; ring
    have h2_ne : (2 : ZMod p) ≠ 0 := fun h20 ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp
        (by simpa using h20)) with h1 | h2 <;> [exact hp.ne_one h1; exact hp2 h2]
    exact mul_left_cancel₀ h2_ne (h2l.trans (mul_one (2 : ZMod p)).symm)
  have hk4 : vBar p (φ d) 2 = 0 := by
    rw [hl4] at hkl4; exact add_left_cancel (show 1 + vBar p (φ d) 2 = 1 + 0 by rw [hkl4, add_zero])
  have hj2 : vBar p (φ b) 1 = 1 := by rw [hl4, mul_one] at h3_3; exact h3_3.symm
  have hi1 : vBar p (φ a) 0 = 1 := by rw [hl4, hj2, mul_one] at h2_1; exact h2_1.symm
  have hgen_bar : Subgroup.closure ({a, b, c, d} : Set (CounterexampleHAB p)) = ⊤ := by
    rw [show ({a, b, c, d} : Set (CounterexampleHAB p)) = (QuotientGroup.mk' (commABSubgroup p)) ''
      {genA p, genB p, genC p, genD p} by ext y; simp [a, b, c, d], ← MonoidHom.map_closure,
      closure_gens_counterexampleH p, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective _)]
  have hhom_eq : (vBarHom p).comp φ.toMonoidHom = vBarHom p := by
    refine MonoidHom.eq_of_eqOn_dense hgen_bar ?_
    rintro g (rfl | rfl | rfl | rfl) <;> apply Multiplicative.toAdd.injective <;> funext m <;>
      [change vBar p (φ a) m = vBar p a m; change vBar p (φ b) m = vBar p b m;
       change vBar p (φ c) m = vBar p c m; change vBar p (φ d) m = vBar p d m] <;>
      fin_cases m <;> simp [hi1, ha1, ha2, ha3, hi2, hj2, hb2, hb3, hi3, hj3, hk3', hc3,
        hi4, hj4, hk4, hl4, a, b, c, d, vBar_mk]
  rw [MulAut.mem_centralAutSubgroup_iff]; intro q
  rw [center_counterexampleHAB_eq_ker_vBarHom, MonoidHom.mem_ker, map_mul, map_inv]
  have hq := DFunLike.congr_fun hhom_eq q
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hq; rw [hq, inv_mul_cancel]

end QuotientAB

/-! ### 2. Non-Inner Central Automorphism `counterexampleGamma` -/

section GammaAut

/-- The non-inner central automorphism `γ : a ↦ a * d^p, b ↦ b, c ↦ c, d ↦ d` of
`CounterexampleH p`. -/
@[expose] def counterexampleGamma (p : ℕ) [Fact p.Prime] : MulAut (CounterexampleH p) where
  toFun x := ⟨x.v, x.w + x.v 0 • Pi.single 4 1⟩
  invFun x := ⟨x.v, x.w - x.v 0 • Pi.single 4 1⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext i; · simp
    · simp only [Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.mul_w,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_smul]; ring

/-- Definitional unfolding of `counterexampleGamma`. -/
theorem counterexampleGamma_def (p : ℕ) [Fact p.Prime] (x : CounterexampleH p) :
    counterexampleGamma p x = ⟨x.v, x.w + x.v 0 • Pi.single 4 1⟩ := rfl
@[scoped simp, scoped grind =]
theorem counterexampleGamma_v (p : ℕ) [Fact p.Prime] (x : CounterexampleH p) :
    (counterexampleGamma p x).v = x.v := rfl
@[scoped simp, scoped grind =]
theorem counterexampleGamma_w (p : ℕ) [Fact p.Prime] (x : CounterexampleH p) :
    (counterexampleGamma p x).w = x.w + x.v 0 • Pi.single 4 1 := rfl

/-- `counterexampleGamma p (genA p) = genA p * genD p ^ p`. -/
theorem counterexampleGamma_genA (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p (genA p) = genA p * genD p ^ p := by
  rw [show genD p ^ p = (⟨0, Pi.single 4 1⟩ : CounterexampleH p) by
      rw [genD_def, Group.ClassTwoZModExtension.gen_pow_prime,
        Group.ClassTwoZModExtension.coe_ofW_apply, counterexampleQ_three],
    ClassTwoExt.mul_zero_mk]; ext i <;> simp [counterexampleGamma_def]

@[simp, grind =] theorem counterexampleGamma_genB (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p (genB p) = genB p := by ext i <;> simp [counterexampleGamma_def]
@[simp, grind =] theorem counterexampleGamma_genC (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p (genC p) = genC p := by ext i <;> simp [counterexampleGamma_def]
@[simp, grind =] theorem counterexampleGamma_genD (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p (genD p) = genD p := by ext i <;> simp [counterexampleGamma_def]

/-- `counterexampleGamma p` is a central automorphism of `CounterexampleH p`. -/
theorem counterexampleGamma_mem_centralAutSubgroup (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p ∈ MulAut.centralAutSubgroup (CounterexampleH p) := by
  rw [MulAut.mem_centralAutSubgroup_iff]; intro x
  rw [center_counterexampleH_eq, ClassTwoExt.mem_ker_vHom_iff,
    Group.ClassTwoZModExtension.mul_v, Group.ClassTwoZModExtension.inv_v,
    counterexampleGamma_v, neg_add_cancel]

/-- `counterexampleGamma p` is not an inner automorphism of `CounterexampleH p`. -/
theorem counterexampleGamma_notMem_innerAut (p : ℕ) [Fact p.Prime] :
    counterexampleGamma p ∉ MulAut.innerAut (CounterexampleH p) := by
  rintro ⟨g, hg⟩
  have hga := MulEquiv.congr_fun hg (genA p)
  rw [MulAut.conj_apply, counterexampleGamma_genA] at hga
  have hdp : genD p ^ p = (⟨0, Pi.single 4 1⟩ : CounterexampleH p) := by
    rw [genD_def, Group.ClassTwoZModExtension.gen_pow_prime,
      Group.ClassTwoZModExtension.coe_ofW_apply, counterexampleQ_three]
  have hcomm : ⁅g, genA p⁆ = (⟨0, Pi.single 4 1⟩ : CounterexampleH p) := by
    rw [commutatorElement_def, hga, hdp, Subgroup.mem_center_iff.mp
      (Group.ClassTwoZModExtension.zero_mk_mem_center (Pi.single 4 (1 : ZMod p))) (genA p),
      mul_inv_cancel_right]
  have h4 := congrFun (congrArg Group.ClassTwoZModExtension.w hcomm) 4
  rw [(commutatorElement_counterexampleH_w p g (genA p)).2.2.2.2.1] at h4; simp at h4

end GammaAut

/-! ### 3. Shared Helpers and Theorem A -/

section SharedHelpers

private lemma orderOf_commAB (p : ℕ) [Fact p.Prime] : orderOf ⁅genA p, genB p⁆ = p := by
  rw [commutatorElement_genA_genB]
  refine orderOf_eq_prime (ClassTwoExt.zero_mk_pow_prime _) fun h ↦ ?_
  simpa using congrFun (congrArg Group.ClassTwoZModExtension.w h) 0
private lemma orderOf_commAD (p : ℕ) [Fact p.Prime] : orderOf ⁅genA p, genD p⁆ = p := by
  rw [commutatorElement_genA_genD]
  refine orderOf_eq_prime (ClassTwoExt.zero_mk_pow_prime _) fun h ↦ ?_
  simpa using congrFun (congrArg Group.ClassTwoZModExtension.w h) 2
private lemma genD_notMem_center (p : ℕ) [Fact p.Prime] :
    genD p ∉ Subgroup.center (CounterexampleH p) := fun h ↦ by
  rw [center_counterexampleH_eq, ClassTwoExt.mem_ker_vHom_iff] at h
  simpa using congrFun h 3
private lemma exists_inj_zpowers_zmodPow {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {x : G}
    (hx : orderOf x = p) (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : Subgroup.zpowers x →* Multiplicative (ZMod (p ^ n)),
      Function.Injective θ ∧ ∀ m, θ m ^ p = 1 := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let x' : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  have hord : orderOf x' = p := by have := Subgroup.orderOf_coe x'; rwa [this] at hx
  have hxp : x' ^ p = 1 := hord ▸ pow_orderOf_eq_one x'
  let f : Multiplicative (ZMod p) →* Subgroup.zpowers x :=
    { toFun := fun a ↦ x' ^ a.toAdd.val, map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add]
        conv_rhs => rw [← pow_add, ← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) p,
          pow_add, pow_mul, hxp, one_pow, mul_one] }
  let e := MulEquiv.ofBijective f ⟨fun a b hab ↦ by
    have hmod := pow_eq_pow_iff_modEq.mp hab
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)]
      at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod), fun ⟨y, hy⟩ ↦ by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨Multiplicative.ofAdd (j : ZMod p), Subtype.ext ?_⟩
    have hxp' : x ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← hx, pow_orderOf_eq_one]
    change x ^ (j : ZMod p).val = x ^ j; rw [← zpow_natCast, ZMod.val_intCast]
    conv_rhs => rw [← Int.mul_ediv_add_emod j (p : ℤ), zpow_add, zpow_mul, hxp', one_zpow, one_mul]⟩
  let g : Multiplicative (ZMod p) →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((p ^ (n - 1) * a.toAdd.val : ℕ) : ZMod (p ^ n))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul, ZMod.val_add]
        have hpn : p ^ (n - 1) * p = p ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        simpa [ZMod.natCast_self] using show ((p ^ (n - 1) * ((a.toAdd.val + b.toAdd.val) % p) :
            ℕ) : ZMod (p ^ n)) + ((p ^ n * ((a.toAdd.val + b.toAdd.val) / p) : ℕ) : ZMod (p ^ n)) =
            ((p ^ (n - 1) * a.toAdd.val : ℕ) : ZMod (p ^ n)) +
              ((p ^ (n - 1) * b.toAdd.val : ℕ) : ZMod (p ^ n)) by
          rw [← Nat.cast_add, ← Nat.cast_add, ← hpn, mul_assoc, ← mul_add,
            Nat.mod_add_div (a.toAdd.val + b.toAdd.val) p, mul_add] }
  refine ⟨g.comp e.symm.toMonoidHom, fun y₁ y₂ heq ↦ e.symm.injective ?_, fun m ↦ ?_⟩
  · have h0 := congrArg (fun z : Multiplicative (ZMod (p ^ n)) ↦ z.toAdd.val) heq
    change ((p ^ (n - 1) * (e.symm y₁).toAdd.val : ℕ) : ZMod (p ^ n)).val =
      ((p ^ (n - 1) * (e.symm y₂).toAdd.val : ℕ) : ZMod (p ^ n)).val at h0
    have hpn : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hpn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos _)),
      Nat.mod_eq_of_lt (hpn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos _))] at h0
    exact Multiplicative.toAdd.injective
      (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (n - 1)) h0))
  · rw [← map_pow, show m ^ p = 1 from Subtype.ext (by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp m.2
      rw [Subgroup.coe_pow, ← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hx, pow_orderOf_eq_one, one_zpow]; rfl), map_one]
private lemma mod_zpow_pow_prime_eq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {u a : G}
    (hu : u ^ (p : ℤ) = 1) (hmem : a ∈ Subgroup.zpowers u) : ∃ r : ℕ, u ^ r = a := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hnn : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j (Int.natCast_pos.mpr (Fact.out : p.Prime).pos).ne'
  refine ⟨(j % (p : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  conv_rhs =>
    rw [← hj, ← Int.mul_ediv_add_emod j (p : ℤ), zpow_add, zpow_mul, hu, one_zpow, one_mul]
private lemma genD_notMem_center_of_mulEquiv {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H : Subgroup G} (eH : CounterexampleH p ≃* H) : (eH (genD p) : G) ∉ Subgroup.center G :=
  fun hZ ↦ genD_notMem_center p (Subgroup.mem_center_iff.mpr fun u ↦ eH.injective
    (by rw [map_mul, map_mul, Subgroup.mem_center_iff.mp
      (Subgroup.mem_center_iff.mpr fun x ↦ Subtype.ext (Subgroup.mem_center_iff.mp hZ x.1))
      (eH u)]))

private def adFlipHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hGc : commutator G ≤ Subgroup.center G) {H : Subgroup G} (eH : CounterexampleH p ≃* H)
    (z : G) (hz_Z : z ∈ Subgroup.center G) (hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G)) :
    CounterexampleH p →* G := by
  let emb := H.subtype.comp eH.toMonoidHom
  let a₁ := emb (genA p); let b₁ := emb (genB p); let c₁ := emb (genC p); let d₁ := emb (genD p)
  let y : Fin 4 → G := ![a₁ * z, b₁ * z, c₁ * d₁, d₁]
  let zComm : Fin 6 → G :=
    ![⁅a₁, b₁⁆, ⁅a₁, c₁⁆ * ⁅a₁, d₁⁆, ⁅a₁, d₁⁆, ⁅b₁, c₁⁆ * ⁅b₁, d₁⁆, ⁅b₁, d₁⁆, ⁅c₁, d₁⁆]
  have hmem : ∀ u v : G, ⁅u, v⁆ ∈ Subgroup.center G := fun u v ↦ hGc (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
  have hzZ : ∀ k : Fin 6, zComm k ∈ Subgroup.center G := fun k ↦ by
    fin_cases k <;> [exact hmem a₁ b₁; exact (Subgroup.center G).mul_mem (hmem a₁ c₁) (hmem a₁ d₁);
      exact hmem a₁ d₁; exact (Subgroup.center G).mul_mem (hmem b₁ c₁) (hmem b₁ d₁);
      exact hmem b₁ d₁; exact hmem c₁ d₁]
  have hcomm_pow : ∀ u v : CounterexampleH p, ⁅emb u, emb v⁆ ^ p = 1 := fun u v ↦ by
    rw [← map_commutatorElement, ← map_pow,
      (isSpecialPGroup_counterexampleH p).center_pow_prime_eq_one
        (Group.ClassTwoZModExtension.commutator_le_center
          (_root_.commutator_def (CounterexampleH p) ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))),
      map_one]
  have hzp_comm : ∀ k : Fin 6, zComm k ^ p = 1 := fun k ↦ by
    have hcpow : ∀ u v w t : CounterexampleH p, (⁅emb u, emb v⁆ * ⁅emb w, emb t⁆) ^ p = 1 :=
      fun u v w t ↦ by rw [(show Commute ⁅emb u, emb v⁆ ⁅emb w, emb t⁆ from
        Subgroup.mem_center_iff.mp (hmem _ _) _).mul_pow, hcomm_pow, hcomm_pow, one_mul]
    fin_cases k <;> [exact hcomm_pow (genA p) (genB p);
      exact hcpow (genA p) (genC p) (genA p) (genD p); exact hcomm_pow (genA p) (genD p);
      exact hcpow (genB p) (genC p) (genB p) (genD p); exact hcomm_pow (genB p) (genD p);
      exact hcomm_pow (genC p) (genD p)]
  have hap : a₁ ^ p = ⁅a₁, c₁⁆ := by simpa [a₁, c₁, emb] using congrArg emb (genA_pow_prime_eq p)
  have hbp : b₁ ^ p = ⁅a₁, b₁⁆ * ⁅a₁, c₁⁆ * ⁅a₁, d₁⁆ := by
    simpa [a₁, b₁, c₁, d₁, emb, map_pow, map_mul,
      commutatorElement_mul_right_of_commutator_le_center hGc] using
        congrArg emb (genB_pow_prime_eq p)
  have hcp : c₁ ^ p = ⁅b₁, c₁⁆ * ⁅b₁, d₁⁆ := by
    simpa [b₁, c₁, d₁, emb, map_pow, map_mul,
      commutatorElement_mul_right_of_commutator_le_center hGc] using
        congrArg emb (genC_pow_prime_eq p)
  have hdp : d₁ ^ p = ⁅b₁, d₁⁆ := by simpa [b₁, d₁, emb] using congrArg emb (genD_pow_prime_eq p)
  have h1val : (1 : ZMod p).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  have hprod_single : ∀ k₀ : Fin 6, ((∏ k : Fin 6, (⟨zComm k, hzZ k⟩ : Subgroup.center G) ^
      ((Pi.single k₀ (1 : ZMod p) : Fin 6 → ZMod p) k).val : Subgroup.center G) : G) = zComm k₀ :=
    fun k₀ ↦ by rw [Finset.prod_eq_single k₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [h1val]
  have had_eq : (eH ⁅genA p, genD p⁆ : G) = ⁅a₁, d₁⁆ := map_commutatorElement emb (genA p) (genD p)
  have hcomm_z : ∀ x : G, Commute x z := fun x ↦ Subgroup.mem_center_iff.mp hz_Z x
  have hq : ∀ i : Fin 4, y i ^ p = ((∏ k : Fin 6, (⟨zComm k, hzZ k⟩ : Subgroup.center G) ^
      (counterexampleQ p i k).val : Subgroup.center G) : G) := fun i ↦ by
    match i with
    | 0 => rw [show y 0 = a₁ * z from rfl, (hcomm_z a₁).mul_pow, hap, hzp, had_eq,
        counterexampleQ_zero, hprod_single 1]; rfl
    | 1 => rw [show y 1 = b₁ * z from rfl, (hcomm_z b₁).mul_pow, hbp, hzp, had_eq,
        counterexampleQ_one]; simp [Fin.prod_univ_six, h1val, zComm, mul_assoc]
    | 2 =>
      have hcd : (c₁ * d₁) ^ p = c₁ ^ p * d₁ ^ p := by
        simpa [c₁, d₁, emb] using congrArg emb (show (genC p * genD p) ^ p = genC p ^ p * genD p ^ p
          by rw [ClassTwoExt.pow_prime_eq_of_odd hp2, ClassTwoExt.pow_prime_eq_of_odd hp2,
            ClassTwoExt.pow_prime_eq_of_odd hp2, ClassTwoExt.zero_mk_mul]
             congr 1; ext m; simp [add_smul, Finset.sum_add_distrib, Fin.sum_univ_four])
      rw [show y 2 = c₁ * d₁ from rfl, hcd, hcp, hdp, counterexampleQ_two]
      simp [Fin.prod_univ_six, h1val, zComm, mul_assoc]
    | 3 => rw [show y 3 = d₁ from rfl, hdp, counterexampleQ_three, hprod_single 4]; rfl
  have hc : ∀ i j : Fin 4, i < j → ⁅y i, y j⁆ =
      ((∏ k : Fin 6, (⟨zComm k, hzZ k⟩ : Subgroup.center G) ^
        (counterexampleC p i j k).val : Subgroup.center G) : G) := fun i j hij ↦ by
    have hcz : ∀ u v : G, ⁅u * z, v⁆ = ⁅u, v⁆ := fun u v ↦ by
      conv_lhs => rw [← mul_one v]
      rw [TauCeti.commutatorElement_mul_mul_of_mem_center hz_Z (Subgroup.center G).one_mem]
    match i, j with
    | 0, 1 => rw [show y 0 = a₁ * z from rfl, show y 1 = b₁ * z from rfl,
        TauCeti.commutatorElement_mul_mul_of_mem_center hz_Z hz_Z, counterexampleC_zero_one,
        hprod_single 0]; rfl
    | 0, 2 => rw [show y 0 = a₁ * z from rfl, show y 2 = c₁ * d₁ from rfl, hcz,
        commutatorElement_mul_right_of_commutator_le_center hGc, counterexampleC_zero_two,
        hprod_single 1]; rfl
    | 0, 3 => rw [show y 0 = a₁ * z from rfl, show y 3 = d₁ from rfl, hcz,
        counterexampleC_zero_three, hprod_single 2]; rfl
    | 1, 2 => rw [show y 1 = b₁ * z from rfl, show y 2 = c₁ * d₁ from rfl, hcz,
        commutatorElement_mul_right_of_commutator_le_center hGc, counterexampleC_one_two,
        hprod_single 3]; rfl
    | 1, 3 => rw [show y 1 = b₁ * z from rfl, show y 3 = d₁ from rfl, hcz,
        counterexampleC_one_three, hprod_single 4]; rfl
    | 2, 3 => rw [show y 2 = c₁ * d₁ from rfl, show y 3 = d₁ from rfl,
        commutatorElement_mul_left_of_commutator_le_center hGc, commutatorElement_self, mul_one,
        counterexampleC_two_three, hprod_single 5]; rfl
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp at hij
  exact ClassTwoExt.liftOfPi hGc y zComm hzZ hzp_comm hq hc

private lemma adFlipHom_gens {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hGc : commutator G ≤ Subgroup.center G) {H : Subgroup G} (eH : CounterexampleH p ≃* H)
    (z : G) (hz_Z : z ∈ Subgroup.center G) (hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G)) :
    adFlipHom hp2 hGc eH z hz_Z hzp (genA p) = (eH (genA p) : G) * z ∧
    adFlipHom hp2 hGc eH z hz_Z hzp (genB p) = (eH (genB p) : G) * z ∧
    adFlipHom hp2 hGc eH z hz_Z hzp (genC p) = (eH (genC p) : G) * (eH (genD p) : G) ∧
    adFlipHom hp2 hGc eH z hz_Z hzp (genD p) = (eH (genD p) : G) ∧
    adFlipHom hp2 hGc eH z hz_Z hzp ⁅genA p, genD p⁆ = (eH ⁅genA p, genD p⁆ : G) := by
  refine ⟨ClassTwoExt.liftOfPi_gen _ _ _ _ _ _ _ 0, ClassTwoExt.liftOfPi_gen _ _ _ _ _ _ _ 1,
    ClassTwoExt.liftOfPi_gen _ _ _ _ _ _ _ 2, ClassTwoExt.liftOfPi_gen _ _ _ _ _ _ _ 3, ?_⟩
  rw [commutatorElement_genA_genD]
  exact (ClassTwoExt.liftOfPi_zero_mk_single _ _ _ _ _ _ _ 2).trans
    ((map_commutatorElement (H.subtype.comp eH.toMonoidHom) (genA p) (genD p)).symm.trans
      (congrArg (H.subtype.comp eH.toMonoidHom) (commutatorElement_genA_genD p)))

private lemma not_isMillerGroup_of_adFlip {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*}
    [Group G] [Finite G] (hGc : commutator G ≤ Subgroup.center G) {H K M : Subgroup G}
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M) (eH : CounterexampleH p ≃* H)
    (hM_eq : M.subgroupOf H = (commADSubgroup p).map eH.toMonoidHom)
    (z : G) (hz_Z : z ∈ Subgroup.center G) (hzK : z ∈ K)
    (hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G))
    (hconj : ∀ (k : K) (x : H),
      (adFlipHom hp2 hGc eH z hz_Z hzp).comp eH.symm.toMonoidHom (h_int.conjAutHom k x) =
        (k : G) * (adFlipHom hp2 hGc eH z hz_Z hzp).comp eH.symm.toMonoidHom x * (k : G)⁻¹) :
    ¬ Group.IsMillerGroup G := by
  let f₀ := adFlipHom hp2 hGc eH z hz_Z hzp; let f : H →* G := f₀.comp eH.symm.toMonoidHom
  have hgens := adFlipHom_gens hp2 hGc eH z hz_Z hzp
  have hagree : ∀ m : M.subgroupOf H, f (m : H) = (h_int.rightInclusion m : G) := fun m ↦ by
    have hm : (m : H) ∈ (commADSubgroup p).map eH.toMonoidHom := hM_eq ▸ m.2
    obtain ⟨u, hu, hu_eq⟩ := hm
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (commADSubgroup_def p ▸ SetLike.mem_coe.mp hu)
    have hm_symm : eH.symm (m : H) = ⁅genA p, genD p⁆ ^ j := eH.symm_apply_eq.mpr hu_eq.symm
    change f₀ (eH.symm (m : H)) = (m : G)
    rw [hm_symm, map_zpow, hgens.2.2.2.2, ← Subgroup.coe_zpow, ← map_zpow, ← hm_symm,
      eH.apply_symm_apply]
  let eG := Group.AmalgamatedSemidirect.internalMulEquiv h_int
  let φ : G →* G := (Group.AmalgamatedSemidirect.lift h_int.conjAutHom h_int.rightInclusion
    f K.subtype hconj hagree).comp eG.symm.toMonoidHom
  have hφ_H : ∀ x : H, φ (x : G) = f x := fun x ↦ by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eG.symm_apply_eq.mpr
      (Group.AmalgamatedSemidirect.internalMulEquiv_inl h_int x).symm]
    exact Group.AmalgamatedSemidirect.lift_inl _ _ _ _ _ _ x
  have hφ_K : ∀ k : K, φ (k : G) = (k : G) := fun k ↦ by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eG.symm_apply_eq.mpr
      (Group.AmalgamatedSemidirect.internalMulEquiv_inr h_int k).symm]
    exact Group.AmalgamatedSemidirect.lift_inr _ _ _ _ _ _ k
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← h_int.sup_eq_top, sup_le_iff]
    have hK_le : K ≤ φ.range := fun k hk ↦ ⟨k, hφ_K ⟨k, hk⟩⟩
    have hz_mem : z ∈ φ.range := hK_le hzK
    have hφ_eH : ∀ u : CounterexampleH p, φ (eH u : G) = f₀ u := fun u ↦ by rw [hφ_H]; simp [f]
    have hd_mem : (eH (genD p) : G) ∈ φ.range := ⟨_, by rw [hφ_eH, hgens.2.2.2.1]⟩
    have hc_mem : (eH (genC p) : G) ∈ φ.range := by
      simpa using φ.range.mul_mem
        (show (eH (genC p) : G) * (eH (genD p) : G) ∈ φ.range from
          ⟨_, by rw [hφ_eH, hgens.2.2.1]⟩) (φ.range.inv_mem hd_mem)
    have hb_mem : (eH (genB p) : G) ∈ φ.range := by
      simpa using φ.range.mul_mem
        (show (eH (genB p) : G) * z ∈ φ.range from ⟨_, by rw [hφ_eH, hgens.2.1]⟩)
        (φ.range.inv_mem hz_mem)
    have ha_mem : (eH (genA p) : G) ∈ φ.range := by
      simpa using φ.range.mul_mem
        (show (eH (genA p) : G) * z ∈ φ.range from ⟨_, by rw [hφ_eH, hgens.1]⟩)
        (φ.range.inv_mem hz_mem)
    refine ⟨fun x hx ↦ ?_, hK_le⟩
    have htop : (⊤ : Subgroup (CounterexampleH p)).map
        (H.subtype.comp eH.toMonoidHom) ≤ φ.range := by
      rw [← closure_gens_counterexampleH p, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨u, rfl | rfl | rfl | rfl, rfl⟩ <;> simp only [MonoidHom.coe_comp,
        MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Function.comp_apply] <;> assumption
    exact htop ⟨eH.symm ⟨x, hx⟩, Subgroup.mem_top _, by simp⟩
  let Φ := MulEquiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hφ_surj, hφ_surj⟩
  intro hmiller
  have hcent := MulAut.mem_centralAutSubgroup_iff.mp
    (hmiller.centralAutSubgroup_eq_top ▸ Subgroup.mem_top Φ) (eH (genC p) : G)
  have hΦc : Φ (eH (genC p) : G) = (eH (genC p) : G) * (eH (genD p) : G) := by
    change φ (eH (genC p) : G) = _; rw [hφ_H]; simpa [f] using hgens.2.2.1
  rw [hΦc, inv_mul_cancel_left] at hcent; exact genD_notMem_center_of_mulEquiv eH hcent

private lemma external_amalgam_run {p : ℕ} {H K : Type} [Group H] [Group K]
    [IsCyclic K] (hHsp : IsSpecialPGroup p H) {M : Subgroup H}
    (hM : IsAdmissibleAmalgamSubgroup p M) (ψ : K →* MulAut H) (θ : M →* K)
    (hθ : Function.Injective θ) (hfix : ∀ (k : K) (m : M), ψ k (m : H) = m)
    (hψθ : ∀ m : M, ψ (θ m) = 1) (hcommK : ∀ (k : K) (m : M), k * θ m = θ m * k) {P : Prop}
    (hP : ∀ {H₁ K₁ M₁ : Subgroup (Group.AmalgamatedSemidirect ψ θ)}
      (_h_int : Subgroup.IsInternalAmalgamatedSemidirect H₁ K₁ M₁) (eL : H ≃* H₁) (eR : K ≃* K₁),
      (∀ x : H, (eL x : Group.AmalgamatedSemidirect ψ θ) = Group.AmalgamatedSemidirect.inl ψ θ x) →
      (∀ y : K, (eR y : Group.AmalgamatedSemidirect ψ θ) = Group.AmalgamatedSemidirect.inr ψ θ y) →
      IsCyclic K₁ → Nat.card K₁ = Nat.card K → M.map eL.toMonoidHom = M₁.subgroupOf H₁ →
      IsAdmissibleAmalgamSubgroup p (M₁.subgroupOf H₁) → P) : P := by
  have hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M := fun k _ ⟨m, hm, h⟩ ↦ by
    rw [← h]; change ψ k (m : H) ∈ M; rw [hfix k ⟨m, hm⟩]; exact hm
  have h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹ := fun m h ↦ by
    rw [hψθ m, MulAut.one_apply, (Subgroup.mem_center_iff.mp
      (hM.le_center_of_isSpecialPGroup hHsp m.2) h).symm, mul_inv_cancel_right]
  have h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ = k * θ m * k⁻¹ := fun k m ↦ by
    rw [show (⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ : M) = m from Subtype.ext (hfix k m),
      hcommK k m, mul_inv_cancel_right]
  have h_int := Group.AmalgamatedSemidirect.isInternalAmalgamatedSemidirect
    ψ θ hM_inv h_compat₁ h_compat₂
  have hinl := Group.AmalgamatedSemidirect.inl_injective ψ θ hM_inv h_compat₁ h_compat₂ hθ
  have hinr := Group.AmalgamatedSemidirect.inr_injective ψ θ hM_inv h_compat₁ h_compat₂
  let eL := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inl ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinl (congrArg Subtype.val hab), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let eR := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inr ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinr (congrArg Subtype.val hab), fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hM_map_eq : M.map eL.toMonoidHom =
      (M.map (Group.AmalgamatedSemidirect.inl ψ θ)).subgroupOf
        (Group.AmalgamatedSemidirect.inl ψ θ).range := by
    ext ⟨z, hz⟩; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, eL]
    exact ⟨fun ⟨m, hm, hmeq⟩ ↦ ⟨m, hm, congrArg Subtype.val hmeq⟩,
      fun ⟨m, hm, hmz⟩ ↦ ⟨m, hm, Subtype.ext hmz⟩⟩
  have hM₁ : IsAdmissibleAmalgamSubgroup p
      ((M.map (Group.AmalgamatedSemidirect.inl ψ θ)).subgroupOf
        (Group.AmalgamatedSemidirect.inl ψ θ).range) := by
    rw [← hM_map_eq, isAdmissibleAmalgamSubgroup_iff]; refine ⟨?_, ?_, fun hle ↦ ?_⟩
    · rw [← Nat.card_congr (Subgroup.equivMapOfInjective M eL.toMonoidHom eL.injective).toEquiv]
      exact (isAdmissibleAmalgamSubgroup_iff.mp hM).1
    · rw [_root_.commutator_def _, ← Subgroup.map_top_of_surjective eL.toMonoidHom eL.surjective,
        ← Subgroup.map_commutator]
      exact Subgroup.map_mono ((_root_.commutator_def H).symm ▸ hM.le_commutator)
    · rw [← show ((⊤ : Subgroup H).agemo p 1).map eL.toMonoidHom = (⊤ : Subgroup
          (Group.AmalgamatedSemidirect.inl ψ θ).range).agemo p 1 by
        rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective eL.toMonoidHom eL.surjective]] at hle
      have hc := Subgroup.comap_mono (f := eL.toMonoidHom) hle
      rw [Subgroup.comap_map_eq_self_of_injective (f := eL.toMonoidHom) eL.injective,
        Subgroup.comap_map_eq_self_of_injective (f := eL.toMonoidHom) eL.injective] at hc
      exact hM.not_le_agemo hc
  exact hP h_int eL eR (fun _ ↦ rfl) (fun _ ↦ rfl) (eR.isCyclic.mp inferInstance)
    (Nat.card_congr eR.toEquiv).symm hM_map_eq hM₁

end SharedHelpers

section TheoremA

/-- Method 1 central product dichotomy (internal form): let $G_1 = H \times_M K$ where $H \cong
\mathrm{CounterexampleH}\ p$ ($p$ odd prime), $K = \langle z \rangle$ is cyclic of order $p^2$
acting trivially on $H$, and $M \le H'$ is an admissible subgroup of order $p$ with $M \not\le
H^p$. Then $G_1$ is a non-special $p$-group of order $p^{11}$ such that:
1. If $M = \langle [a, b] \rangle$, then $G_1$ is a Miller group.
2. If $M = \langle [a, d] \rangle$, then $G_1$ is not a Miller group. -/
theorem theoremA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G₁ : Type*} [Group G₁]
    {H K M : Subgroup G₁} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (eH : CounterexampleH p ≃* H) [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hM : IsAdmissibleAmalgamSubgroup p (M.subgroupOf H)) :
    IsPGroup p G₁ ∧ ¬ IsSpecialPGroup p G₁ ∧ Nat.card G₁ = p ^ 11 ∧
      (M.subgroupOf H = (commABSubgroup p).map eH.toMonoidHom → Group.IsMillerGroup G₁) ∧
      (M.subgroupOf H = (commADSubgroup p).map eH.toMonoidHom → ¬ Group.IsMillerGroup G₁) := by
  have hp : p.Prime := Fact.out
  have hH1 : IsMethodOneBase p H :=
    isMethodOneBase_of_mulEquiv (isMethodOneBase_counterexampleH hp2) eH
  have hHsp := hH1.isSpecialPGroup
  have : Finite H := Finite.of_equiv (CounterexampleH p) eH.toEquiv
  obtain ⟨hMcard, hMle, _⟩ := (isAdmissibleAmalgamSubgroup_subgroupOf_iff h_int.le_left).mp hM
  obtain ⟨hP, _, _, hcomm_eq, hZ_eq, _, _, hnot_sp, _, _, _⟩ :=
    methodOne_structure h_int hHsp hH1.not_isMulCommutative hKcard hcomm hMcard hMle
  have hcard11 : Nat.card G₁ = p ^ 11 := by
    have hmul := h_int.natCard_mul_natCard
    rw [show Nat.card H = p ^ 10 by rw [← Nat.card_congr eH.toEquiv, natCard_counterexampleH],
      hKcard, hMcard] at hmul; exact mul_right_cancel₀ hp.ne_zero (hmul.trans (by ring))
  refine ⟨hP, hnot_sp, hcard11, ?_, ?_⟩
  · intro hAB; let _ := hM.normal_of_isSpecialPGroup hHsp
    let eQ : CounterexampleHAB p ≃* (H ⧸ M.subgroupOf H) :=
      QuotientGroup.congr (commABSubgroup p) (M.subgroupOf H) eH hAB.symm
    exact (theoremC hp2 h_int hH1 hKcard hcomm hM
      ((isSpecialPGroup_counterexampleHAB p).of_mulEquiv eQ)
      ((isMillerGroup_counterexampleHAB hp2).of_mulEquiv eQ)).2
  · intro hAD
    have hGc : commutator G₁ ≤ Subgroup.center G₁ := by
      rw [hcomm_eq]
      exact (Subgroup.map_mono hHsp.commutator_le_center).trans (le_sup_left.trans hZ_eq.symm.le)
    obtain ⟨k₀, hk₀⟩ := IsCyclic.exists_generator (α := K)
    have hK_fin : Finite K := Nat.finite_of_card_ne_zero (hKcard ▸ pow_ne_zero 2 hp.ne_zero)
    have hord_k₀ : orderOf (k₀ : G₁) = p ^ 2 := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hk₀, hKcard]
    have hord_kp : orderOf ((k₀ : G₁) ^ p) = p := by
      rw [orderOf_pow, hord_k₀, sq, Nat.gcd_eq_right (dvd_mul_left p p),
        Nat.mul_div_cancel_left _ hp.pos]
    have hzp_K : Subgroup.zpowers ((k₀ : G₁) ^ p) ≤ K := Subgroup.zpowers_le.mpr (K.pow_mem k₀.2 p)
    have hM_fin : Finite M := Nat.finite_of_card_ne_zero (hMcard ▸ hp.ne_zero)
    have hM_eq_zp : M = Subgroup.zpowers ((k₀ : G₁) ^ p) := by
      have htot := IsPGroup.le_total_of_isCyclic (IsPGroup.of_card hKcard) (M.subgroupOf K)
        ((Subgroup.zpowers ((k₀ : G₁) ^ p)).subgroupOf K)
      have hc1 : Nat.card ↥(M.subgroupOf K) = p :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_int.le_right).toEquiv).trans hMcard
      have hc2 : Nat.card ↥((Subgroup.zpowers ((k₀ : G₁) ^ p)).subgroupOf K) = p := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzp_K).toEquiv, Nat.card_zpowers, hord_kp]
      rw [← Subgroup.map_subgroupOf_eq_of_le h_int.le_right,
        ← Subgroup.map_subgroupOf_eq_of_le hzp_K]
      rcases htot with hle | hle
      · rw [Subgroup.eq_of_le_of_card_ge hle (by rw [hc2, hc1])]
      · rw [← Subgroup.eq_of_le_of_card_ge hle (by rw [hc1, hc2])]
    obtain ⟨r, hr⟩ := mod_zpow_pow_prime_eq (by
      rw [zpow_natCast, ← pow_mul, ← sq, ← hord_k₀, pow_orderOf_eq_one]) (show
        (eH ⁅genA p, genD p⁆ : G₁) ∈ Subgroup.zpowers ((k₀ : G₁) ^ p) from by
          rw [← hM_eq_zp]; exact (show eH ⁅genA p, genD p⁆ ∈ M.subgroupOf H from by
            rw [hAD]; exact ⟨⁅genA p, genD p⁆, Subgroup.mem_zpowers _, rfl⟩))
    let z : G₁ := (k₀ : G₁) ^ r
    have hz_Z : z ∈ Subgroup.center G₁ := hZ_eq ▸ Subgroup.mem_sup_right (K.pow_mem k₀.2 r)
    have hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G₁) := by
      dsimp only [z]; rw [← pow_mul, mul_comm r p, pow_mul]; exact hr
    exact not_isMillerGroup_of_adFlip hp2 hGc h_int eH hAD z hz_Z (K.pow_mem k₀.2 r) hzp
      fun k x ↦ by
        have hc1 : h_int.conjAutHom k x = x := Subtype.ext (by
          rw [h_int.coe_conjAutHom_apply, (hcomm x.1 x.2 k.1 k.2).symm.eq, mul_inv_cancel_right])
        have hkZ : (k : G₁) ∈ Subgroup.center G₁ := hZ_eq ▸ Subgroup.mem_sup_right k.2
        rw [hc1, ← Subgroup.mem_center_iff.mp hkZ _, mul_inv_cancel_right]

/-- Method 1 central product dichotomy (external construction on `CounterexampleH p` and
`Multiplicative (ZMod (p ^ 2))`): both `commABSubgroup p` and `commADSubgroup p` yield
non-special $p$-groups of order $p^{11}$, with `commABSubgroup p` giving a Miller group and
`commADSubgroup p` giving a non-Miller group. -/
theorem theoremA_external {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let H := CounterexampleH p; let K := Multiplicative (ZMod (p ^ 2))
    (∃ (θ : commABSubgroup p →* K), Function.Injective θ ∧
      let G₁ := Group.AmalgamatedSemidirect (1 : K →* MulAut H) θ
      IsPGroup p G₁ ∧ ¬ IsSpecialPGroup p G₁ ∧ Nat.card G₁ = p ^ 11 ∧ Group.IsMillerGroup G₁) ∧
    (∃ (θ : commADSubgroup p →* K), Function.Injective θ ∧
      let G₁ := Group.AmalgamatedSemidirect (1 : K →* MulAut H) θ
      IsPGroup p G₁ ∧ ¬ IsSpecialPGroup p G₁ ∧ Nat.card G₁ = p ^ 11 ∧
        ¬ Group.IsMillerGroup G₁) := by
  let H := CounterexampleH p; let K := Multiplicative (ZMod (p ^ 2))
  have hKcard : Nat.card K = p ^ 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ 2))
  have hcommon : ∀ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M) (θ : M →* K)
      (hθ : Function.Injective θ), let G₁ := Group.AmalgamatedSemidirect (1 : K →* MulAut H) θ
      IsPGroup p G₁ ∧ ¬ IsSpecialPGroup p G₁ ∧ Nat.card G₁ = p ^ 11 ∧
        (M = commABSubgroup p → Group.IsMillerGroup G₁) ∧
        (M = commADSubgroup p → ¬ Group.IsMillerGroup G₁) := fun M hM θ hθ ↦ by
    refine external_amalgam_run (isSpecialPGroup_counterexampleH p) hM 1 θ hθ (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun k m ↦ mul_comm' k (θ m))
      fun {H₁ K₁ _} h_int eL eR heL heR _ hK₁card hM_map_eq hM₁ ↦ ?_
    have hcomm₁ : ∀ h ∈ H₁, ∀ k ∈ K₁, Commute h k := fun h hh k hk ↦ by
      obtain ⟨x, hx⟩ := eL.surjective ⟨h, hh⟩; obtain ⟨y, hy⟩ := eR.surjective ⟨k, hk⟩
      have hc := Group.AmalgamatedSemidirect.conj_inr_inl (1 : K →* MulAut H) θ y x
      simp only [MonoidHom.one_apply, MulAut.one_apply] at hc
      rw [show h = Group.AmalgamatedSemidirect.inl _ _ x from
          (congrArg Subtype.val hx).symm.trans (heL x),
        show k = Group.AmalgamatedSemidirect.inr _ _ y from
          (congrArg Subtype.val hy).symm.trans (heR y)]
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm
    have hthm := theoremA hp2 h_int eL (hK₁card.trans hKcard) hcomm₁ hM₁
    exact ⟨hthm.1, hthm.2.1, hthm.2.2.1,
      fun hAB ↦ hthm.2.2.2.1 (hM_map_eq.symm.trans (congrArg (·.map eL.toMonoidHom) hAB)),
      fun hAD ↦ hthm.2.2.2.2 (hM_map_eq.symm.trans (congrArg (·.map eL.toMonoidHom) hAD))⟩
  obtain ⟨θ₁, hθ₁, _⟩ := exists_inj_zpowers_zmodPow (orderOf_commAB p) 2 (by decide)
  obtain ⟨θ₂, hθ₂, _⟩ := exists_inj_zpowers_zmodPow (orderOf_commAD p) 2 (by decide)
  have h1 := hcommon (commABSubgroup p) (isAdmissibleAmalgamSubgroup_commABSubgroup hp2) θ₁ hθ₁
  have h2 := hcommon (commADSubgroup p) (isAdmissibleAmalgamSubgroup_commADSubgroup hp2) θ₂ hθ₂
  exact ⟨⟨θ₁, hθ₁, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1 rfl⟩,
    ⟨θ₂, hθ₂, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2 rfl⟩⟩
end TheoremA

/-! ### 4. Theorem B (Internal and External Forms) -/
section TheoremB

/-- The cyclic action `Multiplicative (ZMod (p ^ 3)) →* MulAut (CounterexampleH p)` sending
`Multiplicative.ofAdd 1` to `counterexampleGamma p`. -/
@[expose] def counterexamplePsi (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod (p ^ 3)) →* MulAut (CounterexampleH p) where
  toFun k := counterexampleGamma p ^ k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    have hgp3 : counterexampleGamma p ^ (p ^ 3) = 1 := by
      rw [show p ^ 3 = p * p ^ 2 by ring, pow_mul,
        pow_prime_eq_one_of_mem_centralAutSubgroup (isSpecialPGroup_counterexampleH p)
          (not_isMulCommutative_counterexampleH p)
          (counterexampleGamma_mem_centralAutSubgroup p), one_pow]
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs => rw [← pow_add, ← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) (p ^ 3),
      pow_add, pow_mul, hgp3, one_pow, mul_one]

/-- Definitional unfolding of `counterexamplePsi`. -/
theorem counterexamplePsi_def (p : ℕ) [Fact p.Prime] (k : Multiplicative (ZMod (p ^ 3))) :
    counterexamplePsi p k = counterexampleGamma p ^ k.toAdd.val := rfl

/-- Evaluation of `counterexamplePsi`. -/
@[simp, grind =] theorem counterexamplePsi_apply (p : ℕ) [Fact p.Prime]
    (k : Multiplicative (ZMod (p ^ 3))) :
    counterexamplePsi p k = counterexampleGamma p ^ k.toAdd.val := rfl

private lemma adFlipHom_conj_gamma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G₂ : Type*} [Group G₂]
    (hGc : commutator G₂ ≤ Subgroup.center G₂) {H K M : Subgroup G₂}
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M) (eH : CounterexampleH p ≃* H)
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hact : h_int.conjAutHom w = MulAut.congr eH (counterexampleGamma p))
    (z : G₂) (hz_Z : z ∈ Subgroup.center G₂) (hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G₂)) :
    ∀ (k : K) (x : H),
      (adFlipHom hp2 hGc eH z hz_Z hzp).comp eH.symm.toMonoidHom (h_int.conjAutHom k x) =
        (k : G₂) * (adFlipHom hp2 hGc eH z hz_Z hzp).comp eH.symm.toMonoidHom x * (k : G₂)⁻¹ := by
  let f₀ := adFlipHom hp2 hGc eH z hz_Z hzp; let f : H →* G₂ := f₀.comp eH.symm.toMonoidHom
  have hgens := adFlipHom_gens hp2 hGc eH z hz_Z hzp
  have hw_conj : ∀ u : CounterexampleH p,
      (w : G₂) * (eH u : G₂) * (w : G₂)⁻¹ = (eH (counterexampleGamma p u) : G₂) := fun u ↦ by
    simpa [h_int.coe_conjAutHom_apply, MulAut.congr_apply] using
      congrArg (fun φ : MulAut H ↦ (φ (eH u) : G₂)) hact
  have hconj_w0 : ∀ u : CounterexampleH p,
      f₀ (counterexampleGamma p u) = (w : G₂) * f₀ u * (w : G₂)⁻¹ := by
    let cL : CounterexampleH p →* G₂ := f₀.comp (counterexampleGamma p).toMonoidHom
    let cR : CounterexampleH p →* G₂ := (MulAut.conj (w : G₂)).toMonoidHom.comp f₀
    change ∀ u : CounterexampleH p, cL u = cR u
    refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense (closure_gens_counterexampleH p) ?_)
    have hzw : z = (w : G₂) * z * (w : G₂)⁻¹ := by
      rw [Subgroup.mem_center_iff.mp hz_Z (w : G₂), mul_inv_cancel_right]
    rintro u (rfl | rfl | rfl | rfl) <;> dsimp only [cL, cR] <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    · have ha := hw_conj (genA p)
      rw [counterexampleGamma_genA, map_mul, map_pow, Subgroup.coe_mul, Subgroup.coe_pow] at ha
      rw [counterexampleGamma_genA, map_mul, map_pow, hgens.1, hgens.2.2.2.1, mul_assoc,
        (Subgroup.mem_center_iff.mp hz_Z ((eH (genD p) : G₂) ^ p)).symm, ← mul_assoc]
      (conv_lhs => rw [← ha, hzw]); group
    · have hb := hw_conj (genB p); rw [counterexampleGamma_genB] at hb
      rw [counterexampleGamma_genB, hgens.2.1]; (conv_lhs => rw [← hb, hzw]); group
    · have hwc := hw_conj (genC p); rw [counterexampleGamma_genC] at hwc
      have hwd := hw_conj (genD p); rw [counterexampleGamma_genD] at hwd
      rw [counterexampleGamma_genC, hgens.2.2.1]; (conv_lhs => rw [← hwc, ← hwd]); group
    · have hwd := hw_conj (genD p); rw [counterexampleGamma_genD] at hwd
      rw [counterexampleGamma_genD, hgens.2.2.2.1, hwd]
  have hconj_w : ∀ x : H, f (h_int.conjAutHom w x) = (w : G₂) * f x * (w : G₂)⁻¹ := fun x ↦ by
    have hx : h_int.conjAutHom w x = eH (counterexampleGamma p (eH.symm x)) := by rw [hact]; rfl
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx, eH.symm_apply_apply]
    exact hconj_w0 (eH.symm x)
  have hconj_winv : ∀ x : H, f (h_int.conjAutHom w⁻¹ x) = (w : G₂)⁻¹ * f x * (w : G₂) := fun x ↦ by
    have hw := hconj_w (h_int.conjAutHom w⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hw
    rw [hw]; group
  have hconj_zpow : ∀ (t : ℤ) (x : H),
      f (h_int.conjAutHom (w ^ t) x) = (w : G₂) ^ t * f x * ((w : G₂) ^ t)⁻¹ := fun t ↦ by
    refine Int.induction_on t (fun x ↦ by simp) (fun n ih x ↦ ?_) (fun n ih x ↦ ?_)
    · rw [zpow_add_one, map_mul, MulAut.mul_apply, ih, hconj_w]; simp only [zpow_add_one]; group
    · rw [zpow_sub_one, map_mul, MulAut.mul_apply, ih, hconj_winv]; simp only [zpow_sub_one]; group
  intro k x; have hk : (k : G₂) ∈ Subgroup.zpowers (w : G₂) := by rw [hwgen]; exact k.2
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hk
  rw [show k = w ^ t from Subtype.ext (by simp [ht]), hconj_zpow, Subgroup.coe_zpow]

/-- Method 2 amalgamated semidirect product dichotomy (internal form): let $G_2 = H \rtimes_M
\langle w \rangle$ where $H \cong \mathrm{CounterexampleH}\ p$ ($p$ odd prime), $K = \langle w
\rangle$ is cyclic of order $p^3$ with $w$ acting by `counterexampleGamma p`, and $M \le
H'$ is an admissible subgroup of order $p$ with $M \not\le H^p$. Then $G_2$ is a non-special
$p$-group of order $p^{12}$ such that:
1. If $M = \langle [a, b] \rangle$, then $G_2$ is a Miller group.
2. If $M = \langle [a, d] \rangle$, then $G_2$ is not a Miller group. -/
theorem theoremB {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (eH : CounterexampleH p ≃* H) [IsCyclic K] (hKcard : Nat.card K = p ^ 3)
    (hM : IsAdmissibleAmalgamSubgroup p (M.subgroupOf H)) (w : K)
    (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hact : h_int.conjAutHom w = MulAut.congr eH (counterexampleGamma p)) :
    IsPGroup p G₂ ∧ ¬ IsSpecialPGroup p G₂ ∧ Nat.card G₂ = p ^ 12 ∧
      (M.subgroupOf H = (commABSubgroup p).map eH.toMonoidHom → Group.IsMillerGroup G₂) ∧
      (M.subgroupOf H = (commADSubgroup p).map eH.toMonoidHom → ¬ Group.IsMillerGroup G₂) := by
  have hp : p.Prime := Fact.out
  have hH2 : IsMethodTwoBase p H :=
    isMethodTwoBase_of_mulEquiv (isMethodTwoBase_counterexampleH hp2) eH
  have hHsp := hH2.toMethodOneBase.isSpecialPGroup
  have : Finite H := Finite.of_equiv (CounterexampleH p) eH.toEquiv
  obtain ⟨hMcard, hMle, _⟩ := (isAdmissibleAmalgamSubgroup_subgroupOf_iff h_int.le_left).mp hM
  have hKp : IsPGroup p K := IsPGroup.of_card hKcard
  have hK_gt : p ^ 2 < Nat.card K := hKcard ▸ Nat.pow_lt_pow_right hp.one_lt (by decide)
  have hwcent : h_int.conjAutHom w ∈ MulAut.centralAutSubgroup H := by
    rw [hact, mulAut_congr_mem_centralAutSubgroup_iff]
    exact counterexampleGamma_mem_centralAutSubgroup p
  have hwninn : h_int.conjAutHom w ∉ MulAut.innerAut H := by
    rw [hact, mulAut_congr_mem_innerAut_iff]; exact counterexampleGamma_notMem_innerAut p
  obtain ⟨hP, _, _, ⟨m, _, hmK, hord_w, hM_zp⟩, hwp_Z, _, hcomm_eq, hZ_eq, _, _, hnot_sp, _⟩ :=
    methodTwo_structure h_int hHsp hH2.toMethodOneBase.not_isMulCommutative hKp hK_gt hMcard hMle
      w hwgen hwcent hwninn
  have hm_eq : m = 2 := by have := Nat.pow_right_injective hp.two_le (hmK.symm.trans hKcard); omega
  subst hm_eq
  have hcard12 : Nat.card G₂ = p ^ 12 := by
    have hmul := h_int.natCard_mul_natCard
    rw [show Nat.card H = p ^ 10 by rw [← Nat.card_congr eH.toEquiv, natCard_counterexampleH],
      hKcard, hMcard] at hmul; exact mul_right_cancel₀ hp.ne_zero (hmul.trans (by ring))
  refine ⟨hP, hnot_sp, hcard12, ?_, ?_⟩
  · intro hAB; let _ := hM.normal_of_isSpecialPGroup hHsp
    let eQ : CounterexampleHAB p ≃* (H ⧸ M.subgroupOf H) :=
      QuotientGroup.congr (commABSubgroup p) (M.subgroupOf H) eH hAB.symm
    exact (theoremD hp2 h_int hH2 hKp hK_gt hM w hwgen hwcent hwninn
      ((isSpecialPGroup_counterexampleHAB p).of_mulEquiv eQ)
      ((isMillerGroup_counterexampleHAB hp2).of_mulEquiv eQ)).2
  · intro hAD
    have hGc : commutator G₂ ≤ Subgroup.center G₂ := by
      rw [hcomm_eq]; exact (Subgroup.map_mono hHsp.commutator_le_center).trans
        (le_sup_left.trans hZ_eq.symm.le)
    obtain ⟨r, hr⟩ := mod_zpow_pow_prime_eq (by
      rw [zpow_natCast, ← pow_mul, show p ^ 2 * p = p ^ (2 + 1) by ring, ← hord_w,
        pow_orderOf_eq_one]) (show (eH ⁅genA p, genD p⁆ : G₂) ∈ Subgroup.zpowers
          ((w : G₂) ^ (p ^ 2)) from by rw [← hM_zp]; exact (show eH ⁅genA p, genD p⁆ ∈
            M.subgroupOf H from by rw [hAD]; exact ⟨⁅genA p, genD p⁆, Subgroup.mem_zpowers _, rfl⟩))
    let z : G₂ := ((w : G₂) ^ p) ^ r
    have hzp : z ^ p = (eH ⁅genA p, genD p⁆ : G₂) := by
      dsimp only [z]
      rw [← pow_mul, ← pow_mul, show p * (r * p) = p ^ 2 * r by ring, pow_mul]; exact hr
    exact not_isMillerGroup_of_adFlip hp2 hGc h_int eH hAD z
      ((Subgroup.center G₂).pow_mem hwp_Z r) (K.pow_mem (K.pow_mem w.2 p) r) hzp
      (adFlipHom_conj_gamma hp2 hGc h_int eH w hwgen hact z ((Subgroup.center G₂).pow_mem hwp_Z r)
        hzp)

/-- Method 2 amalgamated semidirect product dichotomy (external construction on `CounterexampleH p`,
`Multiplicative (ZMod (p ^ 3))`, and `counterexamplePsi p`): both `commABSubgroup p` and
`commADSubgroup p` yield non-special $p$-groups of order $p^{12}$, with `commABSubgroup p` giving a
Miller group and `commADSubgroup p` giving a non-Miller group. -/
theorem theoremB_external {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let K := Multiplicative (ZMod (p ^ 3)); let ψ := counterexamplePsi p
    (∃ (θ : commABSubgroup p →* K), Function.Injective θ ∧
      let G₂ := Group.AmalgamatedSemidirect ψ θ
      IsPGroup p G₂ ∧ ¬ IsSpecialPGroup p G₂ ∧ Nat.card G₂ = p ^ 12 ∧ Group.IsMillerGroup G₂) ∧
    (∃ (θ : commADSubgroup p →* K), Function.Injective θ ∧
      let G₂ := Group.AmalgamatedSemidirect ψ θ
      IsPGroup p G₂ ∧ ¬ IsSpecialPGroup p G₂ ∧ Nat.card G₂ = p ^ 12 ∧
        ¬ Group.IsMillerGroup G₂) := by
  have hp : p.Prime := Fact.out
  let H := CounterexampleH p; let K := Multiplicative (ZMod (p ^ 3)); let ψ := counterexamplePsi p
  have hKcard : Nat.card K = p ^ 3 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ 3))
  have hgp : counterexampleGamma p ^ p = 1 :=
    pow_prime_eq_one_of_mem_centralAutSubgroup (isSpecialPGroup_counterexampleH p)
      (not_isMulCommutative_counterexampleH p) (counterexampleGamma_mem_centralAutSubgroup p)
  have hcommon : ∀ (M : Subgroup H) (hM : IsAdmissibleAmalgamSubgroup p M) (θ : M →* K)
      (hθ : Function.Injective θ) (hmp : ∀ m : M, (θ m) ^ p = 1),
      let G₂ := Group.AmalgamatedSemidirect ψ θ
      IsPGroup p G₂ ∧ ¬ IsSpecialPGroup p G₂ ∧ Nat.card G₂ = p ^ 12 ∧
        (M = commABSubgroup p → Group.IsMillerGroup G₂) ∧
        (M = commADSubgroup p → ¬ Group.IsMillerGroup G₂) := fun M hM θ hθ hmp ↦ by
    have hfix : ∀ (k : K) (m : M), ψ k (m : H) = m := fun k m ↦ by
      have hgam : counterexampleGamma p (m : H) = m :=
        MulAut.centralAutSubgroup_eqOn_commutator (counterexampleGamma_mem_centralAutSubgroup p)
          (hM.le_commutator m.2)
      rw [counterexamplePsi_apply]; induction k.toAdd.val with
      | zero => simp | succ n ihn => rw [pow_succ', MulAut.mul_apply, ihn, hgam]
    have hψθ : ∀ m : M, ψ (θ m) = 1 := fun m ↦ by
      have h0 := congrArg Multiplicative.toAdd (hmp m); dsimp only [K] at h0
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (θ m).toAdd,
        ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp
        (dvd_trans (dvd_of_eq (by ring : p * p ^ 2 = p ^ 3)) h0)
      rw [counterexamplePsi_apply, ht, sq, mul_assoc, pow_mul, hgp, one_pow]
    refine external_amalgam_run (isSpecialPGroup_counterexampleH p) hM ψ θ hθ hfix hψθ
      (fun k m ↦ mul_comm' k (θ m)) fun {_ K₁ _} h_int eL eR heL heR _ hK₁card hM_map_eq hM₁ ↦ ?_
    let w₀ : K := Multiplicative.ofAdd 1; let w := eR w₀
    have hwgen : Subgroup.zpowers (w : Group.AmalgamatedSemidirect ψ θ) = K₁ := by
      refine le_antisymm (Subgroup.zpowers_le.mpr w.2) fun k₁ hk₁ ↦ ?_
      obtain ⟨k, hk⟩ := eR.surjective ⟨k₁, hk₁⟩
      have hk' : k = w₀ ^ k.toAdd.val := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
      have hk1_eq : k₁ = (eR k : Group.AmalgamatedSemidirect ψ θ) := (congrArg Subtype.val hk).symm
      rw [hk1_eq, hk', map_pow, Subgroup.coe_pow]; exact pow_mem (Subgroup.mem_zpowers _) _
    have hact : h_int.conjAutHom w = MulAut.congr eL (counterexampleGamma p) := by
      apply MulEquiv.ext; intro y; obtain ⟨x, rfl⟩ := eL.surjective y; apply Subtype.ext
      have hψw₀ : ψ w₀ = counterexampleGamma p := by
        rw [counterexamplePsi_apply, toAdd_ofAdd, ← Nat.cast_one, ZMod.val_natCast,
          Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide)), pow_one]
      rw [h_int.coe_conjAutHom_apply, MulAut.congr_apply, MulEquiv.trans_apply,
        MulEquiv.trans_apply, eL.symm_apply_apply, heR w₀, heL x,
        Group.AmalgamatedSemidirect.conj_inr_inl, hψw₀, heL]
    have hthm := theoremB hp2 h_int eL (hK₁card.trans hKcard) hM₁ w hwgen hact
    exact ⟨hthm.1, hthm.2.1, hthm.2.2.1,
      fun hAB ↦ hthm.2.2.2.1 (hM_map_eq.symm.trans (congrArg (·.map eL.toMonoidHom) hAB)),
      fun hAD ↦ hthm.2.2.2.2 (hM_map_eq.symm.trans (congrArg (·.map eL.toMonoidHom) hAD))⟩
  obtain ⟨θ₁, hθ₁, hmp₁⟩ := exists_inj_zpowers_zmodPow (orderOf_commAB p) 3 (by decide)
  obtain ⟨θ₂, hθ₂, hmp₂⟩ := exists_inj_zpowers_zmodPow (orderOf_commAD p) 3 (by decide)
  have h1 := hcommon (commABSubgroup p) (isAdmissibleAmalgamSubgroup_commABSubgroup hp2) θ₁ hθ₁ hmp₁
  have h2 := hcommon (commADSubgroup p) (isAdmissibleAmalgamSubgroup_commADSubgroup hp2) θ₂ hθ₂ hmp₂
  exact ⟨⟨θ₁, hθ₁, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1 rfl⟩,
    ⟨θ₂, hθ₂, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2 rfl⟩⟩
end TheoremB
end Papers.arxiv_1607_02247
end
