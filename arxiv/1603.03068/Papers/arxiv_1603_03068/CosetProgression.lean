module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.JohnRankReduction
public import Papers.arxiv_1603_03068.WanderingAvoidance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonstandard Coset Progressions and Minimal-Rank Descent

This module formalizes nonstandard coset progressions, properness, ultrafilter
transfer of the Balog–Szemerédi–Gowers + Freiman coset-progression theorem from a large residual
set `A'`, and minimal-rank descent establishing properness, unbounded progression scales, and the
basepoint dichotomy (`\label{nanv}` to `\label{nvr}`) from Section 3 (`lines 517–550`) of Terence
Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.ultraSymBoxProg`, `Papers.arxiv_1603_03068.ultraOneIdxProg`:
  nonstandard symmetric and 1-indexed progressions in `UltraAddGroup α G`.
* `Papers.arxiv_1603_03068.UltraCosetProgression`,
  `Papers.arxiv_1603_03068.UltraCosetProgression.IsProper`: nonstandard coset progressions
  `H + P`, formal volume `|H| ∏_i N_i`, and properness.
* `Papers.arxiv_1603_03068.exists_pos_mul_sq_le_pairCount_residual`: dense additive pairs in a
  large coset-avoiding residual subset `A'`.
* `Papers.arxiv_1603_03068.exists_ultraCosetProgression_of_pairCount`: nonstandard transfer of
  `exists_abelian_cosetProgression_of_pairCount`.
* `Papers.arxiv_1603_03068.exists_minimal_rank_ultraCosetProgression`,
  `Papers.arxiv_1603_03068.exists_proper_unbounded_basepoint_dichotomy`: minimal-rank descent
  yielding properness, unbounded scales, and the basepoint dichotomy.

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 3 (`lines
  517–550`), including `\label{never}`, and `\label{nvr}`.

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

/-! ### Nonstandard Integer Action and Embeddings -/

/-- Canonical embedding of nonstandard natural numbers `*ℕ` into nonstandard integers `*ℤ`. -/
def UltraNat.toUltraInt {α : Ultrafilter ℕ} : UltraNat α → UltraInt α :=
  Filter.Germ.map Nat.cast

section UltraIntAction

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

@[simp]
theorem UltraNat.toUltraInt_coe (f : ℕ → ℕ) :
    UltraNat.toUltraInt (f : UltraNat α) = ((fun n ↦ (f n : ℤ)) : UltraInt α) := by
  rfl

@[simp]
theorem UltraNat.toUltraReal_toUltraInt (N : UltraNat α) :
    UltraInt.toUltraReal (UltraNat.toUltraInt N) = UltraNat.toUltraReal N :=
  Filter.Germ.inductionOn N fun _ ↦ rfl

@[simp]
theorem UltraNat.toUltraInt_zero : UltraNat.toUltraInt (0 : UltraNat α) = 0 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Nat.cast_zero

@[simp]
theorem UltraNat.toUltraInt_one : UltraNat.toUltraInt (1 : UltraNat α) = 1 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Nat.cast_one

@[simp]
theorem UltraNat.toUltraInt_natCast (k : ℕ) :
    UltraNat.toUltraInt (k : UltraNat α) = (k : UltraInt α) :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl

@[simp]
theorem UltraNat.toUltraInt_add (x y : UltraNat α) :
    UltraNat.toUltraInt (x + y) = UltraNat.toUltraInt x + UltraNat.toUltraInt y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Nat.cast_add (f n) (g n)

@[simp]
theorem UltraNat.toUltraInt_mul (x y : UltraNat α) :
    UltraNat.toUltraInt (x * y) = UltraNat.toUltraInt x * UltraNat.toUltraInt y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Nat.cast_mul (f n) (g n)

@[simp]
theorem UltraNat.toUltraInt_le_iff {x y : UltraNat α} :
    UltraNat.toUltraInt x ≤ UltraNat.toUltraInt y ↔ x ≤ y := by
  rw [← UltraInt.toUltraReal_le_iff, UltraNat.toUltraReal_toUltraInt,
    UltraNat.toUltraReal_toUltraInt, UltraNat.toUltraReal_le_iff]

theorem UltraNat.toUltraInt_nonneg (x : UltraNat α) : 0 ≤ UltraNat.toUltraInt x := by
  rw [← UltraNat.toUltraInt_zero, UltraNat.toUltraInt_le_iff]
  exact Filter.Germ.inductionOn x fun f ↦ Filter.Eventually.of_forall fun n ↦ Nat.zero_le (f n)

private lemma ultraInt_abs_le_toUltraInt_iff {f : ℕ → ℤ} {g : ℕ → ℕ} :
    |(f : UltraInt α)| ≤ UltraNat.toUltraInt (g : UltraNat α) ↔
      ∀ᶠ n in (α : Filter ℕ), (f n).natAbs ≤ g n := by
  rw [Filter.Germ.abs_def, Filter.Germ.map_coe, UltraNat.toUltraInt_coe, Filter.Germ.coe_le]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ by
    change |f n| ≤ (g n : ℤ) ↔ (f n).natAbs ≤ g n
    rw [← Int.natCast_natAbs, Int.ofNat_le])

private lemma ultraInt_abs_le_mul_toUltraInt_iff {f : ℕ → ℤ} {M : ℕ} {g : ℕ → ℕ} :
    |(f : UltraInt α)| ≤ (M : UltraInt α) * UltraNat.toUltraInt (g : UltraNat α) ↔
      ∀ᶠ n in (α : Filter ℕ), (f n).natAbs ≤ M * g n := by
  have hM : (M : UltraInt α) = ((fun _ : ℕ ↦ (M : ℤ)) : UltraInt α) :=
    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [Filter.Germ.abs_def, Filter.Germ.map_coe, hM, UltraNat.toUltraInt_coe,
    ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
  change |f n| ≤ (M : ℤ) * (g n : ℤ) ↔ (f n).natAbs ≤ M * g n
  rw [← Int.natCast_natAbs, ← Nat.cast_mul]
  exact Int.ofNat_le

/-- Coordinatewise `*ℤ`-module structure on the nonstandard additive group `UltraAddGroup α G`. -/
instance UltraAddGroup.instModuleUltraInt : Module (UltraInt α) (UltraAddGroup α G) where
  smul := Quotient.lift₂ (fun (m : ℕ → ℤ) (x : ∀ n, G n) ↦ UltraAddGroup.mk fun n ↦ m n • x n)
    fun _ _ _ _ (hm : ∀ᶠ n in (α : Filter ℕ), _ = _) (hx : ∀ᶠ n in (α : Filter ℕ), _ = _) ↦
      UltraAddGroup.mk_eq_mk_iff.mpr <| (hm.and hx).mono fun _ ⟨h1, h2⟩ ↦ by rw [h1, h2]
  one_smul x := UltraAddGroup.ind (fun x ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ one_smul ℤ (x n)) x
  mul_smul m₁ m₂ x := Filter.Germ.inductionOn₂ m₁ m₂ fun f g ↦
    UltraAddGroup.ind (fun x ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
      Filter.Eventually.of_forall fun n ↦ mul_smul (f n) (g n) (x n)) x
  smul_zero m := Filter.Germ.inductionOn m fun f ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ smul_zero (f n)
  smul_add m x y := Filter.Germ.inductionOn m fun f ↦
    UltraAddGroup.ind₂ (fun x y ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
      Filter.Eventually.of_forall fun n ↦ smul_add (f n) (x n) (y n)) x y
  add_smul m₁ m₂ x := Filter.Germ.inductionOn₂ m₁ m₂ fun f g ↦
    UltraAddGroup.ind (fun x ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
      Filter.Eventually.of_forall fun n ↦ add_smul (f n) (g n) (x n)) x
  zero_smul x := UltraAddGroup.ind (fun x ↦ UltraAddGroup.mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ zero_smul ℤ (x n)) x

@[simp]
theorem UltraAddGroup.mk_ultraInt_smul (m : ℕ → ℤ) (x : ∀ n, G n) :
    (m : UltraInt α) • (UltraAddGroup.mk x : UltraAddGroup α G) =
      UltraAddGroup.mk fun n ↦ m n • x n := by
  rfl

@[simp]
theorem UltraAddGroup.intCast_ultraInt_smul (k : ℤ) (x : UltraAddGroup α G) :
    (k : UltraInt α) • x = k • x := by
  induction x using UltraAddGroup.ind with | _ x => ?_
  have hk : (k : UltraInt α) = ((fun _ : ℕ ↦ k) : UltraInt α) :=
    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hk, UltraAddGroup.mk_ultraInt_smul, UltraAddGroup.mk_zsmul]

@[simp]
theorem UltraAddGroup.natCast_ultraInt_smul (k : ℕ) (x : UltraAddGroup α G) :
    (k : UltraInt α) • x = k • x := by
  induction x using UltraAddGroup.ind with | _ x => ?_
  have hk : (k : UltraInt α) = ((fun _ : ℕ ↦ (k : ℤ)) : UltraInt α) :=
    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ Int.cast_natCast k)
  rw [hk, UltraAddGroup.mk_ultraInt_smul, UltraAddGroup.mk_nsmul, UltraAddGroup.mk_eq_mk_iff]
  exact Filter.Eventually.of_forall fun n ↦ natCast_zsmul (x n) k

/-- Internal finite subgroups are closed under `*ℤ`-scalar multiplication. -/
theorem UltraAddSubgroup.ultraInt_smul_mem (H : UltraAddSubgroup α G) (m : UltraInt α)
    {x : UltraAddGroup α G} (hx : x ∈ H) : m • x ∈ H := by
  induction H using UltraAddSubgroup.ind with | _ H => ?_
  induction x using UltraAddGroup.ind with | _ x => ?_
  refine Filter.Germ.inductionOn m fun m_seq ↦ ?_
  rw [← UltraAddSubgroup.mem_toUltraFinset, UltraAddSubgroup.toUltraFinset_mk] at hx ⊢
  rw [UltraAddGroup.mk_ultraInt_smul]
  rw [UltraFinset.mem_mk_iff] at hx ⊢
  exact hx.mono fun n hxn ↦ by
    change x n ∈ H n at hxn
    exact zsmul_mem hxn (m_seq n)

private lemma ultraAddGroup_mk_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, G n) :
    (∑ i ∈ s, (UltraAddGroup.mk (f i) : UltraAddGroup α G)) =
      UltraAddGroup.mk fun n ↦ ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih, UltraAddGroup.mk_add]

private lemma germ_coe_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) :
    (((fun n ↦ ∏ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) =
      ∏ i ∈ s, ((f i : ℕ → ℕ) : UltraNat α) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    change (((f a * fun n ↦ ∏ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) = _
    rw [Filter.Germ.coe_mul, ih]

private lemma toUltraReal_prod_nat {ι : Type*} (s : Finset ι) (f : ι → UltraNat α) :
    UltraNat.toUltraReal (∏ i ∈ s, f i) = ∏ i ∈ s, UltraNat.toUltraReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact UltraNat.toUltraReal_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, UltraNat.toUltraReal_mul, ih]

private lemma toUltraReal_sum_nat {ι : Type*} (s : Finset ι) (f : ι → UltraNat α) :
    UltraNat.toUltraReal (∑ i ∈ s, f i) = ∑ i ∈ s, UltraNat.toUltraReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact UltraNat.toUltraReal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UltraNat.toUltraReal_add, ih]

end UltraIntAction

/-! ### Nonstandard Progressions and Coset Progressions (`taovu2016.tex:530–540`) -/

section UltraProgressions

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Nonstandard symmetric multi-dimensional progression
`{∑ i, n_i • v_i : -N_i ≤ n_i ≤ N_i}` obtained by lifting `symBoxProg` along `α`. -/
noncomputable def ultraSymBoxProg {r : ℕ} (v : Fin r → UltraAddGroup α G)
    (N : Fin r → UltraNat α) : UltraFinset α G :=
  UltraFinset.mk fun n ↦
    let := Classical.decEq (G n)
    symBoxProg (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n)

/-- Definitional unfolding of `ultraSymBoxProg`. -/
theorem ultraSymBoxProg_def {r : ℕ} (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α) :
    ultraSymBoxProg v N =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        symBoxProg (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n) := by
  rfl

/-- Coordinatewise `mk` evaluation of `ultraSymBoxProg`. -/
@[simp]
theorem ultraSymBoxProg_mk {r : ℕ} (v : Fin r → ∀ n, G n) (N : Fin r → ℕ → ℕ) :
    ultraSymBoxProg (fun i ↦ (UltraAddGroup.mk (v i) : UltraAddGroup α G))
        (fun i ↦ ((N i : ℕ → ℕ) : UltraNat α)) =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        symBoxProg (fun i ↦ v i n) (fun i ↦ N i n) := by
  rw [ultraSymBoxProg_def, UltraFinset.mk_eq_mk_iff]
  have hv : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin r, (UltraAddGroup.mk (v i) : UltraAddGroup α G).rep n = v i n := by
    rw [Filter.eventually_all]
    intro i
    exact UltraAddGroup.mk_eq_mk_iff.mp (UltraAddGroup.mk_rep (UltraAddGroup.mk (v i)))
  have hN : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin r, (Quotient.out ((N i : ℕ → ℕ) : UltraNat α) : ℕ → ℕ) n = N i n := by
    rw [Filter.eventually_all]
    intro i
    exact Quotient.exact (Quotient.out_eq ((N i : ℕ → ℕ) : UltraNat α))
  refine (hv.and hN).mono fun n ⟨hvn, hNn⟩ ↦ ?_
  dsimp only
  rw [funext hvn, funext hNn]

/-- Nonstandard 1-indexed progression
`P = {a + ∑ i, n_i • v_i : 1 ≤ n_i ≤ N_i}` (`taovu2016.tex:533`), obtained by lifting `oneIdxProg`
componentwise along `α`. -/
noncomputable def ultraOneIdxProg {r : ℕ} (a : UltraAddGroup α G)
    (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α) : UltraFinset α G :=
  UltraFinset.mk fun n ↦
    let := Classical.decEq (G n)
    oneIdxProg (a.rep n) (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n)

/-- Definitional unfolding of `ultraOneIdxProg`. -/
theorem ultraOneIdxProg_def {r : ℕ} (a : UltraAddGroup α G) (v : Fin r → UltraAddGroup α G)
    (N : Fin r → UltraNat α) :
    ultraOneIdxProg a v N =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        oneIdxProg (a.rep n) (fun i ↦ (v i).rep n) (fun i ↦ (Quotient.out (N i) : ℕ → ℕ) n) := by
  rfl

/-- Coordinatewise `mk` evaluation of `ultraOneIdxProg`. -/
@[simp]
theorem ultraOneIdxProg_mk {r : ℕ} (a : ∀ n, G n) (v : Fin r → ∀ n, G n) (N : Fin r → ℕ → ℕ) :
    ultraOneIdxProg (UltraAddGroup.mk a : UltraAddGroup α G)
        (fun i ↦ (UltraAddGroup.mk (v i) : UltraAddGroup α G))
        (fun i ↦ ((N i : ℕ → ℕ) : UltraNat α)) =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        oneIdxProg (a n) (fun i ↦ v i n) (fun i ↦ N i n) := by
  rw [ultraOneIdxProg_def, UltraFinset.mk_eq_mk_iff]
  have ha : ∀ᶠ n in (α : Filter ℕ),
      (UltraAddGroup.mk a : UltraAddGroup α G).rep n = a n :=
    UltraAddGroup.mk_eq_mk_iff.mp (UltraAddGroup.mk_rep (UltraAddGroup.mk a))
  have hv : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin r, (UltraAddGroup.mk (v i) : UltraAddGroup α G).rep n = v i n := by
    rw [Filter.eventually_all]
    intro i
    exact UltraAddGroup.mk_eq_mk_iff.mp (UltraAddGroup.mk_rep (UltraAddGroup.mk (v i)))
  have hN : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin r, (Quotient.out ((N i : ℕ → ℕ) : UltraNat α) : ℕ → ℕ) n = N i n := by
    rw [Filter.eventually_all]
    intro i
    exact Quotient.exact (Quotient.out_eq ((N i : ℕ → ℕ) : UltraNat α))
  refine (ha.and (hv.and hN)).mono fun n ⟨han, hvn, hNn⟩ ↦ ?_
  dsimp only
  rw [han, funext hvn, funext hNn]

/-- Membership characterization of `ultraSymBoxProg` in terms of `*ℤ` coefficients. -/
@[simp]
theorem mem_ultraSymBoxProg_iff {r : ℕ} {v : Fin r → UltraAddGroup α G} {N : Fin r → UltraNat α}
    {x : UltraAddGroup α G} :
    x ∈ ultraSymBoxProg v N ↔
      ∃ m : Fin r → UltraInt α,
        (∀ i : Fin r, |m i| ≤ UltraNat.toUltraInt (N i)) ∧
        ∑ i : Fin r, m i • v i = x := by
  classical
  let N_seq : Fin r → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  have hN_eq : ∀ i : Fin r, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦
    Quotient.out_eq (N i)
  have hv_eq : ∀ i : Fin r, UltraAddGroup.mk (v i).rep = v i := fun i ↦
    UltraAddGroup.mk_rep (v i)
  conv_lhs =>
    rw [← UltraAddGroup.mk_rep x, ultraSymBoxProg_def, UltraFinset.mem_mk_iff]
  constructor
  · intro hx
    let m_seq : Fin r → ℕ → ℤ := fun i n ↦
      let := Classical.decEq (G n)
      if h : x.rep n ∈ symBoxProg (fun j ↦ (v j).rep n) (fun j ↦ N_seq j n) then
        (mem_symBoxProg_iff_natAbs.mp h).choose i
      else 0
    refine ⟨fun i ↦ (m_seq i : UltraInt α), fun i ↦ ?_, ?_⟩
    · dsimp only
      rw [← hN_eq i, ultraInt_abs_le_toUltraInt_iff]
      refine hx.mono fun n hxn ↦ ?_
      let := Classical.decEq (G n)
      dsimp only [m_seq]
      rw [dite_eq_left hxn]
      exact (mem_symBoxProg_iff_natAbs.mp hxn).choose_spec.1 i
    · have hsum : (∑ i : Fin r, (m_seq i : UltraInt α) • v i) =
          UltraAddGroup.mk fun n ↦ ∑ i : Fin r, m_seq i n • (v i).rep n := by
        conv_lhs =>
          arg 2; ext i; rw [← hv_eq i, UltraAddGroup.mk_ultraInt_smul]
        exact ultraAddGroup_mk_sum Finset.univ _
      rw [hsum, ← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff]
      refine hx.mono fun n hxn ↦ ?_
      let := Classical.decEq (G n)
      have hspec := (mem_symBoxProg_iff_natAbs.mp hxn).choose_spec.2
      exact (Finset.sum_congr rfl fun i _ ↦ by dsimp only [m_seq]; rw [dite_eq_left hxn]).trans
        hspec
  · rintro ⟨m, hm, hsum⟩
    let m_seq : Fin r → ℕ → ℤ := fun i ↦ Quotient.out (m i)
    have hm_eq : ∀ i : Fin r, (m_seq i : UltraInt α) = m i := fun i ↦ Quotient.out_eq (m i)
    have hbd_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin r, (m_seq i n).natAbs ≤ N_seq i n := by
      rw [Filter.eventually_all]
      intro i
      have hi := hm i
      rwa [← hm_eq i, ← hN_eq i, ultraInt_abs_le_toUltraInt_iff] at hi
    have hsum_mk : UltraAddGroup.mk (fun n ↦ ∑ i : Fin r, m_seq i n • (v i).rep n) = x := by
      rw [← ultraAddGroup_mk_sum, ← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← UltraAddGroup.mk_ultraInt_smul, hm_eq i, hv_eq i]
    have hsum_ev : ∀ᶠ n in (α : Filter ℕ), ∑ i : Fin r, m_seq i n • (v i).rep n = x.rep n := by
      rw [← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff] at hsum_mk
      exact hsum_mk
    refine (hbd_ev.and hsum_ev).mono fun n ⟨hbdn, hsumn⟩ ↦ ?_
    let := Classical.decEq (G n)
    exact mem_symBoxProg_iff_natAbs.mpr ⟨fun i ↦ m_seq i n, hbdn, hsumn⟩

/-- Membership characterization of `ultraOneIdxProg` in terms of `*ℤ` coefficients. -/
@[simp]
theorem mem_ultraOneIdxProg_iff {r : ℕ} {a : UltraAddGroup α G}
    {v : Fin r → UltraAddGroup α G} {N : Fin r → UltraNat α} {x : UltraAddGroup α G} :
    x ∈ ultraOneIdxProg a v N ↔
      ∃ m : Fin r → UltraInt α,
        (∀ i : Fin r, (1 : UltraInt α) ≤ m i ∧ m i ≤ UltraNat.toUltraInt (N i)) ∧
        a + ∑ i : Fin r, m i • v i = x := by
  classical
  let N_seq : Fin r → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  have hN_eq : ∀ i : Fin r, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦
    Quotient.out_eq (N i)
  have hv_eq : ∀ i : Fin r, UltraAddGroup.mk (v i).rep = v i := fun i ↦
    UltraAddGroup.mk_rep (v i)
  conv_lhs =>
    rw [← UltraAddGroup.mk_rep x, ultraOneIdxProg_def, UltraFinset.mem_mk_iff]
  constructor
  · intro hx
    let m_seq : Fin r → ℕ → ℤ := fun i n ↦
      let := Classical.decEq (G n)
      if h : x.rep n ∈ oneIdxProg (a.rep n) (fun j ↦ (v j).rep n) (fun j ↦ N_seq j n) then
        (mem_oneIdxProg_iff.mp h).choose i
      else 1
    refine ⟨fun i ↦ (m_seq i : UltraInt α), fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · change ((fun _ : ℕ ↦ (1 : ℤ)) : UltraInt α) ≤ (m_seq i : UltraInt α)
      rw [Filter.Germ.coe_le]
      refine hx.mono fun n hxn ↦ ?_
      let := Classical.decEq (G n)
      dsimp only [m_seq]
      rw [dite_eq_left hxn]
      exact ((mem_oneIdxProg_iff.mp hxn).choose_spec.1 i).1
    · dsimp only
      rw [← hN_eq i, UltraNat.toUltraInt_coe, Filter.Germ.coe_le]
      refine hx.mono fun n hxn ↦ ?_
      let := Classical.decEq (G n)
      dsimp only [m_seq]
      rw [dite_eq_left hxn]
      exact ((mem_oneIdxProg_iff.mp hxn).choose_spec.1 i).2
    · have hsum : a + ∑ i : Fin r, (m_seq i : UltraInt α) • v i =
          UltraAddGroup.mk fun n ↦ a.rep n + ∑ i : Fin r, m_seq i n • (v i).rep n := by
        conv_lhs =>
          rw [← UltraAddGroup.mk_rep a]
          arg 2; arg 2; ext i; rw [← hv_eq i, UltraAddGroup.mk_ultraInt_smul]
        rw [ultraAddGroup_mk_sum, UltraAddGroup.mk_add]
      rw [hsum, ← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff]
      refine hx.mono fun n hxn ↦ ?_
      let := Classical.decEq (G n)
      have hspec := (mem_oneIdxProg_iff.mp hxn).choose_spec.2
      have hcongr : ∑ i : Fin r, m_seq i n • (v i).rep n =
          ∑ i : Fin r, (mem_oneIdxProg_iff.mp hxn).choose i • (v i).rep n :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [m_seq]; rw [dite_eq_left hxn]
      rw [hcongr, hspec]
  · rintro ⟨m, hm, hsum⟩
    let m_seq : Fin r → ℕ → ℤ := fun i ↦ Quotient.out (m i)
    have hm_eq : ∀ i : Fin r, (m_seq i : UltraInt α) = m i := fun i ↦ Quotient.out_eq (m i)
    have hbd_ev : ∀ᶠ n in (α : Filter ℕ),
        ∀ i : Fin r, 1 ≤ m_seq i n ∧ m_seq i n ≤ (N_seq i n : ℤ) := by
      rw [Filter.eventually_all]
      intro i
      rcases hm i with ⟨h1, h2⟩
      rw [← hm_eq i] at h1 h2
      change ((fun _ : ℕ ↦ (1 : ℤ)) : UltraInt α) ≤ (m_seq i : UltraInt α) at h1
      rw [Filter.Germ.coe_le] at h1
      rw [← hN_eq i, UltraNat.toUltraInt_coe, Filter.Germ.coe_le] at h2
      exact h1.and h2
    have hsum_mk :
        UltraAddGroup.mk (fun n ↦ a.rep n + ∑ i : Fin r, m_seq i n • (v i).rep n) = x := by
      rw [← UltraAddGroup.mk_add, ← ultraAddGroup_mk_sum, UltraAddGroup.mk_rep, ← hsum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← UltraAddGroup.mk_ultraInt_smul, hm_eq i, hv_eq i]
    have hsum_ev : ∀ᶠ n in (α : Filter ℕ),
        a.rep n + ∑ i : Fin r, m_seq i n • (v i).rep n = x.rep n := by
      rw [← UltraAddGroup.mk_rep x, UltraAddGroup.mk_eq_mk_iff] at hsum_mk
      exact hsum_mk
    refine (hbd_ev.and hsum_ev).mono fun n ⟨hbdn, hsumn⟩ ↦ ?_
    let := Classical.decEq (G n)
    exact mem_oneIdxProg_iff.mpr ⟨fun i ↦ m_seq i n, hbdn, hsumn⟩

/-- Rank-`0` nonstandard symmetric progressions collapse to `{0}`. -/
@[simp]
theorem ultraSymBoxProg_zero_rank (v : Fin 0 → UltraAddGroup α G) (N : Fin 0 → UltraNat α) :
    ultraSymBoxProg v N = {0} := by
  ext x; simp [eq_comm]

/-- Rank-`0` nonstandard 1-indexed progressions collapse to `{a}`. -/
@[simp]
theorem ultraOneIdxProg_zero_rank (a : UltraAddGroup α G) (v : Fin 0 → UltraAddGroup α G)
    (N : Fin 0 → UltraNat α) :
    ultraOneIdxProg a v N = {a} := by
  ext x; simp [eq_comm]

/-- When `1 ≤ N i` for all `i`, `ultraOneIdxProg a v N` is nonempty. -/
theorem ultraOneIdxProg_ne_empty {r : ℕ} (a : UltraAddGroup α G)
    (v : Fin r → UltraAddGroup α G) {N : Fin r → UltraNat α}
    (hN : ∀ i : Fin r, (1 : UltraNat α) ≤ N i) :
    ultraOneIdxProg a v N ≠ ∅ := by
  rw [UltraFinset.ne_empty_iff_nonempty]
  refine ⟨a + ∑ i : Fin r, (1 : UltraInt α) • v i,
    mem_ultraOneIdxProg_iff.mpr ⟨fun _ ↦ 1, ?_, rfl⟩⟩
  intro i
  exact ⟨le_rfl, by rw [← UltraNat.toUltraInt_one, UltraNat.toUltraInt_le_iff]; exact hN i⟩

/-- Coordinate decomposition of `ultraOneIdxProg a v N` along `i₀ : Fin (r + 1)` when
`N i₀ = (B : UltraNat α)` is a standard natural number (`taovu2016.tex:540`). -/
theorem ultraOneIdxProg_eq_sup_succAbove {r : ℕ} (i₀ : Fin (r + 1)) (a : UltraAddGroup α G)
    (v : Fin (r + 1) → UltraAddGroup α G) {N : Fin (r + 1) → UltraNat α} {B : ℕ}
    (hNi₀ : N i₀ = (B : UltraNat α)) :
    ultraOneIdxProg a v N =
      (Finset.Icc (1 : ℤ) (B : ℤ)).sup fun t ↦
        ultraOneIdxProg (a + t • v i₀) (v ∘ i₀.succAbove) (N ∘ i₀.succAbove) := by
  ext x
  rw [mem_ultraOneIdxProg_iff, UltraFinset.mem_finset_sup]
  have hB : UltraNat.toUltraInt (N i₀) = (B : UltraInt α) := by
    rw [hNi₀, UltraNat.toUltraInt_natCast]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm₀ := hm i₀
    rw [hB] at hm₀
    have hex_t : ∃ t : ℤ, 1 ≤ t ∧ t ≤ (B : ℤ) ∧ m i₀ = (t : UltraInt α) := by
      refine Filter.Germ.inductionOn (m i₀) (fun f hf1 hfB ↦ ?_) hm₀.1 hm₀.2
      change ((fun _ : ℕ ↦ (1 : ℤ)) : UltraInt α) ≤ (f : UltraInt α) at hf1
      have hBcast : (B : UltraInt α) = ((fun _ : ℕ ↦ (B : ℤ)) : UltraInt α) :=
        Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ Int.cast_natCast B)
      rw [hBcast] at hfB
      rw [Filter.Germ.coe_le] at hf1 hfB
      have hnat : (((fun n ↦ (f n).toNat) : ℕ → ℕ) : UltraNat α) ≤ (B : UltraNat α) := by
        rw [← Filter.Germ.natCast_def B, Filter.Germ.coe_le]
        exact hfB.mono fun n hBn ↦ Int.toNat_le.mpr hBn
      obtain ⟨k, hkB, hk_eq⟩ := UltraNat.exists_eq_const_of_le_const hnat
      have hk_ev : ∀ᶠ n in (α : Filter ℕ), (f n).toNat = k := by
        rw [← Filter.Germ.natCast_def k] at hk_eq
        exact Filter.Germ.coe_eq.mp hk_eq
      have hf_ev : ∀ᶠ n in (α : Filter ℕ), f n = (k : ℤ) :=
        (hf1.and hk_ev).mono fun n ⟨h1n, hkn⟩ ↦ by
          have h0n : 0 ≤ f n := le_trans zero_le_one h1n
          rw [← hkn, Int.toNat_of_nonneg h0n]
      have hf_eq : (f : UltraInt α) = ((k : ℤ) : UltraInt α) := by
        have hkcast : ((k : ℤ) : UltraInt α) = ((fun _ : ℕ ↦ (k : ℤ)) : UltraInt α) :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
        rw [hkcast, Filter.Germ.coe_eq]
        exact hf_ev
      rcases (hf1.and hf_ev).exists with ⟨n₀, h1n, hfn⟩
      have hk1 : 1 ≤ (k : ℤ) := hfn ▸ h1n
      exact ⟨(k : ℤ), hk1, by exact_mod_cast hkB, hf_eq⟩
    rcases hex_t with ⟨t, ht1, htB, hmt⟩
    refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, htB⟩, mem_ultraOneIdxProg_iff.mpr
      ⟨fun j ↦ m (i₀.succAbove j), fun j ↦ hm (i₀.succAbove j), ?_⟩⟩
    rw [Fin.sum_univ_succAbove _ i₀, hmt, UltraAddGroup.intCast_ultraInt_smul, add_assoc]
    rfl
  · rintro ⟨t, ht, hx⟩
    rw [Finset.mem_Icc] at ht
    rcases mem_ultraOneIdxProg_iff.mp hx with ⟨m', hm', rfl⟩
    refine ⟨i₀.insertNth (t : UltraInt α) m', ?_, ?_⟩
    · refine i₀.succAboveCases ?_ fun j ↦ ?_
      · rw [Fin.insertNth_apply_same, hB]
        have htcast : (t : UltraInt α) = ((fun _ : ℕ ↦ t) : UltraInt α) :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hBcast : (B : UltraInt α) = ((fun _ : ℕ ↦ (B : ℤ)) : UltraInt α) :=
          Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ Int.cast_natCast B)
        rw [htcast, hBcast]
        constructor
        · change ((fun _ : ℕ ↦ (1 : ℤ)) : UltraInt α) ≤ ((fun _ : ℕ ↦ t) : UltraInt α)
          exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun _ ↦ ht.1)
        · exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun _ ↦ ht.2)
      · rw [Fin.insertNth_apply_succAbove]
        exact hm' j
    · rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, Function.comp_apply,
        UltraAddGroup.intCast_ultraInt_smul, add_assoc]

/-- Cardinality upper bound `(H + ultraOneIdxProg a v N).card ≤ |H| * ∏ i, N i`. -/
theorem card_add_ultraOneIdxProg_le {r : ℕ} (H : UltraAddSubgroup α G)
    (a : UltraAddGroup α G) (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α) :
    (H.toUltraFinset + ultraOneIdxProg a v N).card ≤
      H.toUltraFinset.card * ∏ i : Fin r, N i := by
  let N_seq : Fin r → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  have hN_eq : ∀ i : Fin r, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦
    Quotient.out_eq (N i)
  conv_lhs => rw [← UltraAddSubgroup.mk_rep H, UltraAddSubgroup.toUltraFinset_mk,
    ultraOneIdxProg_def, UltraFinset.mk_add, UltraFinset.card_mk]
  conv_rhs =>
    rw [← UltraAddSubgroup.mk_rep H, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk]
    arg 2; arg 2; ext i; rw [← hN_eq i]
  rw [← germ_coe_prod_nat, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact card_add_oneIdxProg_le (H.rep n) (a.rep n) (fun i ↦ (v i).rep n) (fun i ↦ N_seq i n)

/-- Real cardinality upper bound `(H + ultraOneIdxProg a v N).rcard ≤ |H| * ∏ i, N i`. -/
theorem rcard_add_ultraOneIdxProg_le {r : ℕ} (H : UltraAddSubgroup α G)
    (a : UltraAddGroup α G) (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α) :
    (H.toUltraFinset + ultraOneIdxProg a v N).rcard ≤
      H.toUltraFinset.rcard * ∏ i : Fin r, UltraNat.toUltraReal (N i) := by
  rw [UltraFinset.rcard_def, UltraFinset.rcard_def, ← toUltraReal_prod_nat,
    ← UltraNat.toUltraReal_mul, UltraNat.toUltraReal_le_iff]
  exact card_add_ultraOneIdxProg_le H a v N

/-- Cardinality upper bound `(H + ultraSymBoxProg v N).card ≤ |H| * ∏ i, (2 * N i + 1)`. -/
theorem card_add_ultraSymBoxProg_le {r : ℕ} (H : UltraAddSubgroup α G)
    (v : Fin r → UltraAddGroup α G) (N : Fin r → UltraNat α) :
    (H.toUltraFinset + ultraSymBoxProg v N).card ≤
      H.toUltraFinset.card * ∏ i : Fin r, (2 * N i + 1) := by
  let N_seq : Fin r → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  have hN_eq : ∀ i : Fin r, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦
    Quotient.out_eq (N i)
  have h2N1 : (∏ i : Fin r, (2 * N i + 1)) =
      ((fun n ↦ ∏ i : Fin r, (2 * N_seq i n + 1)) : UltraNat α) := by
    rw [germ_coe_prod_nat]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hN_eq i]
    exact Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h2N1]
  conv_lhs => rw [← UltraAddSubgroup.mk_rep H, UltraAddSubgroup.toUltraFinset_mk,
    ultraSymBoxProg_def, UltraFinset.mk_add, UltraFinset.card_mk]
  conv_rhs =>
    rw [← UltraAddSubgroup.mk_rep H, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk,
      ← Filter.Germ.coe_mul]
  rw [Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact card_add_symBoxProg_le (H.rep n) (fun i ↦ (v i).rep n) (fun i ↦ N_seq i n)

private lemma prod_le_prod_nat {ι : Type*} (s : Finset ι) {f g : ι → UltraNat α}
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa_le := h a (Finset.mem_insert_self a s)
    have hps_le := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [← UltraNat.toUltraReal_le_iff, UltraNat.toUltraReal_mul, UltraNat.toUltraReal_mul]
    exact mul_le_mul (UltraNat.toUltraReal_le_iff.mpr hfa_le)
      (UltraNat.toUltraReal_le_iff.mpr hps_le) (UltraNat.toUltraReal_nonneg _)
      (UltraNat.toUltraReal_nonneg _)

/-- Real cardinality upper bound `(H + ultraSymBoxProg v N).rcard ≤ 3^r * |H| * ∏ i, N i` when
`1 ≤ N i` for all `i`. -/
theorem rcard_add_ultraSymBoxProg_le_three_pow {r : ℕ} (H : UltraAddSubgroup α G)
    (v : Fin r → UltraAddGroup α G) {N : Fin r → UltraNat α}
    (hN : ∀ i : Fin r, (1 : UltraNat α) ≤ N i) :
    (H.toUltraFinset + ultraSymBoxProg v N).rcard ≤
      (((3 : ℝ) ^ r : ℝ) : UltraReal α) *
        (H.toUltraFinset.rcard * ∏ i : Fin r, UltraNat.toUltraReal (N i)) := by
  have hfactor : ∀ i : Fin r, 2 * N i + 1 ≤ 3 * N i := fun i ↦ by
    refine Filter.Germ.inductionOn (N i) (fun f hf ↦ ?_) (hN i)
    change ((fun _ : ℕ ↦ 1) : UltraNat α) ≤ (f : UltraNat α) at hf
    rw [Filter.Germ.coe_le] at hf
    change ((fun n ↦ 2 * f n + 1) : UltraNat α) ≤ ((fun n ↦ 3 * f n) : UltraNat α)
    exact Filter.Germ.coe_le.2 (hf.mono fun n hfn ↦ by dsimp only at hfn ⊢; omega)
  have hprod_nat : (∏ i : Fin r, (2 * N i + 1)) ≤ (3 ^ r : UltraNat α) * ∏ i : Fin r, N i := by
    calc ∏ i : Fin r, (2 * N i + 1)
        ≤ ∏ i : Fin r, (3 * N i) := prod_le_prod_nat Finset.univ fun i _ ↦ hfactor i
      _ = (3 ^ r : UltraNat α) * ∏ i : Fin r, N i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_nat : (H.toUltraFinset + ultraSymBoxProg v N).card ≤
      H.toUltraFinset.card * ((3 ^ r : UltraNat α) * ∏ i : Fin r, N i) :=
    (card_add_ultraSymBoxProg_le H v N).trans (mul_le_mul_right hprod_nat _)
  have hreal := UltraNat.toUltraReal_le_iff.mpr hcard_nat
  rw [UltraNat.toUltraReal_mul, UltraNat.toUltraReal_mul, toUltraReal_prod_nat,
    ← UltraFinset.rcard_def, ← UltraFinset.rcard_def] at hreal
  have hpow_cast : UltraNat.toUltraReal (3 ^ r : UltraNat α) = (((3 : ℝ) ^ r : ℝ) : UltraReal α) :=
    Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [hpow_cast] at hreal
  exact hreal.trans_eq (by ring)

/-- A nonstandard coset progression `H + P` of standard rank `r` in `UltraAddGroup α G`
(`taovu2016.tex:530–534`). -/
structure UltraCosetProgression (α : Ultrafilter ℕ) (G : ℕ → Type u)
    [∀ n, AddCommGroup (G n)] where
  /-- Standard non-negative integer rank `r` of the coset progression. -/
  r : ℕ
  /-- Internal finite subgroup part `H`. -/
  H : UltraAddSubgroup α G
  /-- Basepoint `a ∈ G`. -/
  a : UltraAddGroup α G
  /-- Generators `v₁, …, v_r ∈ G`. -/
  v : Fin r → UltraAddGroup α G
  /-- Nonstandard dimension scales `N₁, …, N_r ∈ *ℕ`. -/
  N : Fin r → UltraNat α

namespace UltraCosetProgression

/-- The 1-indexed progression part `P = ultraOneIdxProg a v N`. -/
noncomputable def prog (P : UltraCosetProgression α G) : UltraFinset α G :=
  ultraOneIdxProg P.a P.v P.N

/-- Definitional unfolding of `UltraCosetProgression.prog`. -/
theorem prog_def (P : UltraCosetProgression α G) :
    P.prog = ultraOneIdxProg P.a P.v P.N := by
  rfl

/-- Underlying nonstandard finite set `H + P` of a nonstandard coset progression. -/
noncomputable def toUltraFinset (P : UltraCosetProgression α G) : UltraFinset α G :=
  P.H.toUltraFinset + ultraOneIdxProg P.a P.v P.N

/-- Definitional unfolding of `UltraCosetProgression.toUltraFinset`. -/
theorem toUltraFinset_def (P : UltraCosetProgression α G) :
    P.toUltraFinset = P.H.toUltraFinset + ultraOneIdxProg P.a P.v P.N := by
  rfl

/-- Formal volume `|H| · ∏_{i=1}^r N_i ∈ *ℝ` of a nonstandard coset progression. -/
noncomputable def formalVol (P : UltraCosetProgression α G) : UltraReal α :=
  P.H.toUltraFinset.rcard * ∏ i : Fin P.r, UltraNat.toUltraReal (P.N i)

/-- Definitional unfolding of `UltraCosetProgression.formalVol`. -/
theorem formalVol_def (P : UltraCosetProgression α G) :
    P.formalVol = P.H.toUltraFinset.rcard * ∏ i : Fin P.r, UltraNat.toUltraReal (P.N i) := by
  rfl

/-- Every nonstandard coset progression satisfies `|H + P| ≤ formalVol`. -/
theorem rcard_toUltraFinset_le_formalVol (P : UltraCosetProgression α G) :
    P.toUltraFinset.rcard ≤ P.formalVol :=
  rcard_add_ultraOneIdxProg_le P.H P.a P.v P.N

/-- Formal volume is nonnegative. -/
theorem formalVol_nonneg (P : UltraCosetProgression α G) : 0 ≤ P.formalVol :=
  mul_nonneg (UltraFinset.rcard_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ UltraNat.toUltraReal_nonneg (P.N i))

/-- Properness of a nonstandard coset progression (`taovu2016.tex:536–540`):
there is no non-trivial tuple `m : Fin r → *ℤ` (`m ≠ 0`) with `m i = O(N i)` for all `i` such that
`∑ i, m i • v i ∈ H`. -/
def IsProper (P : UltraCosetProgression α G) : Prop :=
  ∀ m : Fin P.r → UltraInt α, m ≠ 0 →
    (∀ i : Fin P.r, IsBigO (UltraInt.toUltraReal (m i)) (UltraNat.toUltraReal (P.N i))) →
    ∑ i : Fin P.r, m i • P.v i ∉ P.H

/-- Definitional unfolding of `UltraCosetProgression.IsProper`. -/
theorem isProper_def (P : UltraCosetProgression α G) :
    P.IsProper =
      (∀ m : Fin P.r → UltraInt α, m ≠ 0 →
        (∀ i : Fin P.r, IsBigO (UltraInt.toUltraReal (m i)) (UltraNat.toUltraReal (P.N i))) →
        ∑ i : Fin P.r, m i • P.v i ∉ P.H) := by
  rfl

/-- Equivalence between `m i = O(N i)` for all `i` and a uniform standard integer bound
`|m i| ≤ M * N i` (`M ≥ 1`). -/
theorem forall_isBigO_iff_exists_nat_mul_le {r : ℕ} (m : Fin r → UltraInt α)
    (N : Fin r → UltraNat α) :
    (∀ i : Fin r, IsBigO (UltraInt.toUltraReal (m i)) (UltraNat.toUltraReal (N i))) ↔
      ∃ M : ℕ, 1 ≤ M ∧ ∀ i : Fin r, |m i| ≤ (M : UltraInt α) * UltraNat.toUltraInt (N i) := by
  classical
  constructor
  · intro hbig
    choose C _ hle using hbig
    let M : ℕ := max 1 (Finset.univ.sup fun i : Fin r ↦ Nat.ceil (C i))
    refine ⟨M, le_max_left _ _, fun i ↦ ?_⟩
    rw [← UltraInt.toUltraReal_le_iff, ← UltraInt.toUltraReal_abs, UltraInt.toUltraReal_mul,
      UltraInt.toUltraReal_natCast, UltraNat.toUltraReal_toUltraInt]
    have hCM : C i ≤ (M : ℝ) :=
      (Nat.le_ceil (C i)).trans <| by
        exact_mod_cast (Finset.le_sup (f := fun j : Fin r ↦ Nat.ceil (C j))
          (Finset.mem_univ i)).trans (le_max_right 1 _)
    have hMcast : ((M : ℝ) : UltraReal α) = (M : UltraReal α) :=
      Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
    calc |UltraInt.toUltraReal (m i)|
        ≤ (C i : UltraReal α) * UltraNat.toUltraReal (N i) := hle i
      _ ≤ ((M : ℝ) : UltraReal α) * UltraNat.toUltraReal (N i) :=
          mul_le_mul_of_nonneg_right (Filter.Germ.const_le hCM)
            (UltraNat.toUltraReal_nonneg (N i))
      _ = (M : UltraReal α) * UltraNat.toUltraReal (N i) := by rw [hMcast]
  · rintro ⟨M, hM, hbd⟩ i
    refine ⟨(M : ℝ), by exact_mod_cast (show 0 < M by omega), ?_⟩
    have hi := UltraInt.toUltraReal_le_iff.mpr (hbd i)
    rw [← UltraInt.toUltraReal_abs, UltraInt.toUltraReal_mul, UltraInt.toUltraReal_natCast,
      UltraNat.toUltraReal_toUltraInt] at hi
    have hMcast : (M : UltraReal α) = ((M : ℝ) : UltraReal α) :=
      Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
    rwa [hMcast] at hi

/-- Characterization of `IsProper` via standard natural bounds `|m i| ≤ M * N i`. -/
theorem isProper_iff_forall_nat_bound (P : UltraCosetProgression α G) :
    P.IsProper ↔
      ∀ (M : ℕ), 1 ≤ M → ∀ (m : Fin P.r → UltraInt α), m ≠ 0 →
        (∀ i : Fin P.r, |m i| ≤ (M : UltraInt α) * UltraNat.toUltraInt (P.N i)) →
        ∑ i : Fin P.r, m i • P.v i ∉ P.H := by
  rw [isProper_def]
  constructor
  · intro h M hM m hm0 hbd
    exact h m hm0 ((forall_isBigO_iff_exists_nat_mul_le m P.N).mpr ⟨M, hM, hbd⟩)
  · intro h m hm0 hbig
    obtain ⟨M, hM, hbd⟩ := (forall_isBigO_iff_exists_nat_mul_le m P.N).mp hbig
    exact h M hM m hm0 hbd

/-- Every rank-`0` nonstandard coset progression is vacuously proper. -/
theorem isProper_of_rank_zero (P : UltraCosetProgression α G) (hr : P.r = 0) : P.IsProper := by
  intro m hm0 _
  exfalso
  apply hm0
  ext i
  exact Fin.elim0 (hr ▸ i)

end UltraCosetProgression

end UltraProgressions

/-! ### Residual Pair-Counting, BSG–Freiman Transfer, and Minimal-Rank Descent -/

section MinimalRankDescent

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma finsetPairCount_eq_card_filter {H : Type u} [AddCommGroup H] [DecidableEq H]
    (A₁ A₂ S : Finset H) :
    UltraFinset.finsetPairCount A₁ A₂ S =
      ((A₁ ×ˢ A₂).filter fun p : H × H ↦ p.1 + p.2 ∈ S).card := by
  rw [UltraFinset.finsetPairCount_eq_sum, Finset.card_eq_sum_card_fiberwise
    (f := fun p : H × H ↦ p.1) (t := A₁)
    (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact hp.1.1)]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ (Finset.card_bij (fun p _ ↦ p.1 + p.2)
    (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) (fun z hz ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_vadd_finset.mpr
      ⟨p.2, hp.1.1.2, by rw [← hp.2, vadd_eq_add]⟩, hp.1.2⟩
  · simp only [Finset.mem_filter] at hp hq
    have hp1 : p.1 = q.1 := hp.2.trans hq.2.symm
    exact Prod.ext hp1 (add_left_cancel (hp1 ▸ hpq))
  · rcases Finset.mem_inter.mp hz with ⟨hzv, hzS⟩
    rcases Finset.mem_vadd_finset.mp hzv with ⟨a₂, ha₂, rfl⟩
    exact ⟨(a₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, by simpa [vadd_eq_add] using hzS⟩, rfl⟩, rfl⟩

/-- Dense additive pairs in a large coset-avoiding residual set `A'` (`taovu2016.tex:520–525`):
if `A` is somewhat sum-closed, `A' ≤ A` is large with `A \ A' ≤ ⋃_l H_l`, and every coset of each
`H_l` avoids `A'`, then `pairCount A' A' A' ≥ c |A'|^2` for some standard `c > 0`. -/
theorem exists_pos_mul_sq_le_pairCount_residual {m : ℕ} {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A)
    {H_fam : Fin m → UltraAddSubgroup α G}
    (hA'_sdiff : A \ A' ≤ Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset)
    (hA'_large : IsLarge A')
    (h_avoid_A' : ∀ l : Fin m, ∀ x : UltraAddGroup α G,
      Avoids (UltraAddSubgroup.coset x (H_fam l)) A') :
    ∃ c : ℝ, 0 < c ∧
      (c : UltraReal α) * (A'.rcard * A'.rcard) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount A' A' A') := by
  obtain ⟨c₀, hc₀, hpc_A⟩ :=
    exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed hA hA'_sub hA'_large
  have hcov : A ≤ A' ∪ Finset.univ.sup (fun l : Fin m ↦ (H_fam l).toUltraFinset) := by
    rw [UltraFinset.le_iff_subset]
    intro x hxA
    by_cases hxA' : x ∈ A'
    · exact (UltraFinset.mem_union x _ _).mpr (Or.inl hxA')
    · refine (UltraFinset.mem_union x _ _).mpr (Or.inr ?_)
      exact UltraFinset.le_iff_subset.mp hA'_sdiff x
        ((UltraFinset.mem_sdiff x A A').mpr ⟨hxA, hxA'⟩)
  have hpc_split : UltraFinset.pairCount A' A' A ≤
      UltraFinset.pairCount A' A' A' +
        ∑ l : Fin m, UltraFinset.pairCount A' A' (H_fam l).toUltraFinset := by
    calc UltraFinset.pairCount A' A' A
        ≤ UltraFinset.pairCount A' A'
            (A' ∪ Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset) :=
          UltraFinset.pairCount_mono le_rfl le_rfl hcov
      _ ≤ UltraFinset.pairCount A' A' A' +
            UltraFinset.pairCount A' A'
              (Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset) :=
          UltraFinset.pairCount_union_le _ _ _ _
      _ ≤ UltraFinset.pairCount A' A' A' +
            ∑ l : Fin m, UltraFinset.pairCount A' A' (H_fam l).toUltraFinset :=
          add_le_add le_rfl (UltraFinset.pairCount_finset_sup_le Finset.univ A' A' _)
  have hpc_real : UltraNat.toUltraReal (UltraFinset.pairCount A' A' A) ≤
      UltraNat.toUltraReal (UltraFinset.pairCount A' A' A') +
        ∑ l : Fin m,
          UltraNat.toUltraReal (UltraFinset.pairCount A' A' (H_fam l).toUltraFinset) := by
    have h := UltraNat.toUltraReal_le_iff.mpr hpc_split
    rwa [UltraNat.toUltraReal_add, toUltraReal_sum_nat] at h
  have hsum_littleO : IsLittleO
      (∑ l : Fin m, UltraNat.toUltraReal (UltraFinset.pairCount A' A' (H_fam l).toUltraFinset))
      (A'.rcard * A'.rcard) := by
    refine IsLittleO.sum Finset.univ
      (mul_nonneg (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_nonneg _)) fun l _ ↦ ?_
    refine isLittleO_pairCount_of_forall_left_fiber fun a₁ _ ↦ ?_
    have hshift : ((-a₁) +ᵥ ((a₁ +ᵥ A') ∩ (H_fam l).toUltraFinset)).rcard =
        (UltraAddSubgroup.coset (-a₁) (H_fam l) ∩ A').rcard := by
      rw [UltraFinset.vadd_inter, UltraFinset.vadd_assoc, neg_add_cancel, UltraFinset.zero_vadd,
        inter_comm_ultraFinset]
      rfl
    rw [← UltraFinset.rcard_vadd (-a₁), hshift]
    exact (avoids_iff _ _).mp (h_avoid_A' l (-a₁))
  have herr := hsum_littleO (c₀ / 2) (half_pos hc₀)
  rw [abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ UltraNat.toUltraReal_nonneg _)] at herr
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  have hsum_c₀ : (c₀ : UltraReal α) * (A'.rcard * A'.rcard) =
      ((c₀ / 2 : ℝ) : UltraReal α) * (A'.rcard * A'.rcard) +
        ((c₀ / 2 : ℝ) : UltraReal α) * (A'.rcard * A'.rcard) := by
    rw [← add_mul, ← ultraReal_const_add]; congr 2; ring
  have hle_total := hpc_A.trans hpc_real
  rw [hsum_c₀] at hle_total
  exact le_of_add_le_add_right (hle_total.trans (add_le_add le_rfl herr))

private noncomputable def mkProgSeq (r : ℕ) (H_seq : ∀ n, FinAddSubgroup (G n))
    (a_seq : ∀ n, G n) (v_seq : Fin r → ∀ n, G n) (N_seq : Fin r → ℕ → ℕ) :
    UltraCosetProgression α G where
  r := r
  H := UltraAddSubgroup.mk H_seq
  a := UltraAddGroup.mk a_seq
  v := fun i ↦ UltraAddGroup.mk (v_seq i)
  N := fun i ↦ (N_seq i : UltraNat α)

private lemma mkProgSeq_toUltraFinset (r : ℕ) (H_seq : ∀ n, FinAddSubgroup (G n))
    (a_seq : ∀ n, G n) (v_seq : Fin r → ∀ n, G n) (N_seq : Fin r → ℕ → ℕ) :
    (mkProgSeq (α := α) r H_seq a_seq v_seq N_seq).toUltraFinset =
      UltraFinset.mk fun n ↦
        let := Classical.decEq (G n)
        (H_seq n).carrier + oneIdxProg (a_seq n) (fun i ↦ v_seq i n) (fun i ↦ N_seq i n) := by
  dsimp only [mkProgSeq, UltraCosetProgression.toUltraFinset]
  rw [UltraAddSubgroup.toUltraFinset_mk, ultraOneIdxProg_mk, UltraFinset.mk_add]

private lemma mkProgSeq_formalVol (r : ℕ) (H_seq : ∀ n, FinAddSubgroup (G n))
    (a_seq : ∀ n, G n) (v_seq : Fin r → ∀ n, G n) (N_seq : Fin r → ℕ → ℕ) :
    (mkProgSeq (α := α) r H_seq a_seq v_seq N_seq).formalVol =
      ((fun n ↦ ((H_seq n).carrier.card : ℝ) * ∏ i : Fin r, (N_seq i n : ℝ)) : UltraReal α) := by
  dsimp only [mkProgSeq, UltraCosetProgression.formalVol]
  rw [← toUltraReal_prod_nat, UltraFinset.rcard_def, UltraAddSubgroup.toUltraFinset_mk,
    UltraFinset.card_mk, ← germ_coe_prod_nat, ← UltraNat.toUltraReal_mul,
    ← Filter.Germ.coe_mul, UltraNat.toUltraReal_coe]
  exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by
    change (((H_seq n).carrier.card * ∏ i : Fin r, N_seq i n : ℕ) : ℝ) = _
    push_cast; rfl

private lemma toUltraFinset_eq_mk_rep (P : UltraCosetProgression α G) :
    P.toUltraFinset = UltraFinset.mk fun n ↦
      let := Classical.decEq (G n)
      (P.H.rep n).carrier + oneIdxProg (P.a.rep n) (fun i ↦ (P.v i).rep n)
        (fun i ↦ (Quotient.out (P.N i) : ℕ → ℕ) n) := by
  conv_lhs =>
    rw [UltraCosetProgression.toUltraFinset, ← UltraAddSubgroup.mk_rep P.H,
      UltraAddSubgroup.toUltraFinset_mk, ultraOneIdxProg_def, UltraFinset.mk_add]

private lemma formalVol_eq_rep (P : UltraCosetProgression α G) :
    P.formalVol = ((fun n ↦ ((P.H.rep n).carrier.card : ℝ) *
      ∏ i : Fin P.r, ((Quotient.out (P.N i) : ℕ → ℕ) n : ℝ)) : UltraReal α) := by
  have hN : P.N = fun i ↦ (((Quotient.out (P.N i) : ℕ → ℕ)) : UltraNat α) :=
    funext fun i ↦ (Quotient.out_eq (P.N i)).symm
  dsimp only [UltraCosetProgression.formalVol]
  conv_lhs => rw [← UltraAddSubgroup.mk_rep P.H, hN]
  exact mkProgSeq_formalVol P.r P.H.rep P.a.rep (fun i ↦ (P.v i).rep)
    (fun i ↦ Quotient.out (P.N i))

/-- Nonstandard transfer of `exists_abelian_cosetProgression_of_pairCount`
(`taovu2016.tex:528–535`): if `A' ≠ ∅` satisfies `pairCount A' A' A' ≥ c |A'|^2` (`c > 0`), then
there exists a nonstandard coset progression `P` commensurate with `A'` with `1 ≤ P.N i` and
`P.formalVol = O(|P|)`. -/
theorem exists_ultraCosetProgression_of_pairCount {A' : UltraFinset α G} (hA'_ne : A' ≠ ∅)
    {c : ℝ} (hc : 0 < c)
    (hpc : (c : UltraReal α) * (A'.rcard * A'.rcard) ≤
      UltraNat.toUltraReal (UltraFinset.pairCount A' A' A')) :
    ∃ P : UltraCosetProgression α G,
      (∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) ∧
      Commensurate A' P.toUltraFinset ∧
      IsBigO P.formalVol P.toUltraFinset.rcard := by
  classical
  obtain ⟨r_max, C_size, c_occ, hC_size, hc_occ, hfin⟩ :=
    exists_abelian_cosetProgression_of_pairCount.{u} (c := c / 2) (half_pos hc)
  have hA'_ev : ∀ᶠ n in (α : Filter ℕ), (A'.rep n).Nonempty := by
    rwa [← UltraFinset.ne_empty_mk_iff, UltraFinset.mk_rep]
  have hpc_ev : ∀ᶠ n in (α : Filter ℕ),
      (c / 2) * ((A'.rep n).card : ℝ) ^ 2 ≤
        (UltraFinset.finsetPairCount (A'.rep n) (A'.rep n) (A'.rep n) : ℝ) := by
    have hA'pos : 0 < A'.rcard := UltraFinset.rcard_pos_iff_ne_empty.mpr hA'_ne
    have h1 : ((c / 2 : ℝ) : UltraReal α) * (A'.rcard * A'.rcard) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount A' A' A') :=
      (mul_lt_mul_of_pos_right (Filter.Germ.const_lt (half_lt_self hc))
        (mul_pos hA'pos hA'pos)).le.trans hpc
    conv at h1 =>
      lhs; rw [UltraFinset.rcard_def, ← UltraFinset.mk_rep A', UltraFinset.card_mk,
        UltraNat.toUltraReal_coe]
    conv at h1 =>
      rhs; rw [← UltraFinset.mk_rep A', UltraFinset.pairCount_mk, UltraNat.toUltraReal_coe]
    change ((fun _ : ℕ ↦ c / 2) : UltraReal α) *
        (((fun n ↦ ((A'.rep n).card : ℝ)) : UltraReal α) *
          ((fun n ↦ ((A'.rep n).card : ℝ)) : UltraReal α)) ≤ _ at h1
    rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, Filter.Germ.coe_le] at h1
    exact h1.mono fun n hn ↦ by
      change (c / 2) * (((A'.rep n).card : ℝ) * ((A'.rep n).card : ℝ)) ≤ _ at hn
      rwa [← sq] at hn
  let GoodAt (n : ℕ) (r : ℕ) : Prop :=
    let := Classical.decEq (G n)
    ∃ t : FinAddSubgroup (G n) × G n × (Fin r → G n) × (Fin r → ℕ),
      (∀ i : Fin r, 1 ≤ t.2.2.2 i) ∧
      c_occ * ((A'.rep n).card : ℝ) ≤
        (((A'.rep n) ∩ (t.1.carrier + oneIdxProg t.2.1 t.2.2.1 t.2.2.2)).card : ℝ) ∧
      ((t.1.carrier + oneIdxProg t.2.1 t.2.2.1 t.2.2.2).card : ℝ) ≤
        C_size * ((A'.rep n).card : ℝ) ∧
      (t.1.carrier.card : ℝ) * (∏ i : Fin r, (t.2.2.2 i : ℝ)) ≤
        C_size * ((t.1.carrier + oneIdxProg t.2.1 t.2.2.1 t.2.2.2).card : ℝ)
  have hex_r : ∀ᶠ n in (α : Filter ℕ), ∃ r_fin : Fin (r_max + 1), GoodAt n r_fin.1 :=
    (hA'_ev.and hpc_ev).mono fun n ⟨hne, hpcn⟩ ↦ by
      let := Classical.decEq (G n)
      rw [finsetPairCount_eq_card_filter] at hpcn
      obtain ⟨r, H, a, v, N, hr_le, hN1, hocc, hsize, hvol⟩ := hfin (A'.rep n) hne hpcn
      exact ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, (H, a, v, N), hN1, hocc, hsize, hvol⟩
  rcases Ultrafilter.eventually_exists_iff.mp hex_r with ⟨r_fin, hr_ev⟩
  let r := r_fin.1
  let defaultH : ∀ n, FinAddSubgroup (G n) := fun n ↦
    { carrier := {0}
      zero_mem' := Finset.mem_singleton_self 0
      add_mem' := fun hx hy ↦ by rw [Finset.mem_singleton] at hx hy ⊢; rw [hx, hy, add_zero]
      neg_mem' := fun hx ↦ by rw [Finset.mem_singleton] at hx ⊢; rw [hx, neg_zero] }
  let sel (n : ℕ) : FinAddSubgroup (G n) × G n × (Fin r → G n) × (Fin r → ℕ) :=
    if h : GoodAt n r then h.choose else (defaultH n, 0, 0, fun _ ↦ 1)
  let P := mkProgSeq (α := α) r (fun n ↦ (sel n).1) (fun n ↦ (sel n).2.1)
    (fun i n ↦ (sel n).2.2.1 i) (fun i n ↦ (sel n).2.2.2 i)
  have hP_set := mkProgSeq_toUltraFinset (α := α) r (fun n ↦ (sel n).1) (fun n ↦ (sel n).2.1)
    (fun i n ↦ (sel n).2.2.1 i) (fun i n ↦ (sel n).2.2.2 i)
  have hP_N1 : ∀ i : Fin r, (1 : UltraNat α) ≤ P.N i := fun i ↦ by
    change ((fun _ : ℕ ↦ 1) : UltraNat α) ≤ ((fun n ↦ (sel n).2.2.2 i) : UltraNat α)
    exact Filter.Germ.coe_le.2 <| hr_ev.mono fun n hn ↦ by
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.1 i
  have hocc_le : (c_occ : UltraReal α) * A'.rcard ≤ (A' ∩ P.toUltraFinset).rcard := by
    conv_lhs => rw [UltraFinset.rcard_def, ← UltraFinset.mk_rep A', UltraFinset.card_mk,
      UltraNat.toUltraReal_coe]
    conv_rhs => rw [UltraFinset.rcard_def, ← UltraFinset.mk_rep A', hP_set, UltraFinset.mk_inter,
      UltraFinset.card_mk, UltraNat.toUltraReal_coe]
    change ((fun _ : ℕ ↦ c_occ) : UltraReal α) * _ ≤ _
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact hr_ev.mono fun n hn ↦ by
      let := Classical.decEq (G n)
      dsimp only [Pi.mul_apply, sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.1
  have hsize_le : P.toUltraFinset.rcard ≤ (C_size : UltraReal α) * A'.rcard := by
    conv_lhs => rw [UltraFinset.rcard_def, hP_set, UltraFinset.card_mk, UltraNat.toUltraReal_coe]
    conv_rhs => rw [UltraFinset.rcard_def, ← UltraFinset.mk_rep A', UltraFinset.card_mk,
      UltraNat.toUltraReal_coe]
    change _ ≤ ((fun _ : ℕ ↦ C_size) : UltraReal α) * _
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact hr_ev.mono fun n hn ↦ by
      let := Classical.decEq (G n)
      dsimp only [Pi.mul_apply, sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.1
  have hvol_le : P.formalVol ≤ (C_size : UltraReal α) * P.toUltraFinset.rcard := by
    rw [mkProgSeq_formalVol]
    conv_rhs => rw [UltraFinset.rcard_def, hP_set, UltraFinset.card_mk, UltraNat.toUltraReal_coe]
    change _ ≤ ((fun _ : ℕ ↦ C_size) : UltraReal α) * _
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact hr_ev.mono fun n hn ↦ by
      let := Classical.decEq (G n)
      dsimp only [Pi.mul_apply, sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.2
  have hC_pos : 0 < C_size := zero_lt_one.trans_le hC_size
  have hocc_PA' : Occupies P.toUltraFinset A' := by
    rw [occupies_iff_exists_pos_mul_le, inter_comm_ultraFinset]
    exact ⟨hA'_ne, c_occ, hc_occ, hocc_le⟩
  have hP_ne : P.toUltraFinset ≠ ∅ := by
    rintro h0
    rw [h0, inter_comm_ultraFinset, ← UltraFinset.inf_eq_inter, ← UltraFinset.bot_eq_empty,
      bot_inf_eq, UltraFinset.bot_eq_empty, UltraFinset.rcard_empty] at hocc_le
    exact (not_lt_of_ge hocc_le)
      (mul_pos (Filter.Germ.const_lt hc_occ) (UltraFinset.rcard_pos_iff_ne_empty.mpr hA'_ne))
  have hocc_A'P : Occupies A' P.toUltraFinset := by
    rw [occupies_iff_exists_pos_mul_le]
    refine ⟨hP_ne, c_occ / C_size, div_pos hc_occ hC_pos, ?_⟩
    have hcdiv_nn : (0 : UltraReal α) ≤ ((c_occ / C_size : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (div_pos hc_occ hC_pos).le
    calc ((c_occ / C_size : ℝ) : UltraReal α) * P.toUltraFinset.rcard
        ≤ ((c_occ / C_size : ℝ) : UltraReal α) * ((C_size : UltraReal α) * A'.rcard) :=
          mul_le_mul_of_nonneg_left hsize_le hcdiv_nn
      _ = ((c_occ / C_size * C_size : ℝ) : UltraReal α) * A'.rcard := by
          rw [← mul_assoc, ← ultraReal_const_mul]
      _ = (c_occ : UltraReal α) * A'.rcard := by rw [div_mul_cancel₀ _ hC_pos.ne']
      _ ≤ (A' ∩ P.toUltraFinset).rcard := hocc_le
  exact ⟨P, hP_N1, ⟨hocc_A'P, hocc_PA'⟩,
    ⟨C_size, hC_pos, (abs_of_nonneg P.formalVol_nonneg).trans_le hvol_le⟩⟩

/-- Predicate packaging the three structural properties of a good coset-progression approximation
`P` to `A'`: positive scales, commensurability with `A'`, and bounded formal-to-actual volume
ratio. -/
def IsGoodProgressionFor (A' : UltraFinset α G) (P : UltraCosetProgression α G) : Prop :=
  (∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) ∧
    Commensurate A' P.toUltraFinset ∧
    IsBigO P.formalVol P.toUltraFinset.rcard

/-- Definitional unfolding of `IsGoodProgressionFor`. -/
theorem isGoodProgressionFor_def (A' : UltraFinset α G) (P : UltraCosetProgression α G) :
    IsGoodProgressionFor A' P =
      ((∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) ∧
        Commensurate A' P.toUltraFinset ∧
        IsBigO P.formalVol P.toUltraFinset.rcard) := by
  rfl

private lemma isGoodProgressionFor_of_le_of_formalVol_isBigO {A' : UltraFinset α G}
    {P Q : UltraCosetProgression α G} (hP : IsGoodProgressionFor A' P)
    (hQN : ∀ j : Fin Q.r, (1 : UltraNat α) ≤ Q.N j)
    (hle : P.toUltraFinset ≤ Q.toUltraFinset)
    (hvol : IsBigO Q.formalVol P.formalVol) :
    IsGoodProgressionFor A' Q := by
  rcases hP with ⟨_, hP_comm, hP_vol⟩
  have hQ_ne : Q.toUltraFinset ≠ ∅ := fun h0 ↦
    hP_comm.1.ne_empty_right (le_bot_iff.mp ((UltraFinset.bot_eq_empty ▸ h0) ▸ hle))
  have hocc_QA' : Occupies Q.toUltraFinset A' := hP_comm.2.mono_left hle
  have hA'_to_int : IsBigO A'.rcard (A' ∩ Q.toUltraFinset).rcard := by
    rw [inter_comm_ultraFinset]; exact ((occupies_iff_isBigO Q.toUltraFinset A').mp hocc_QA').2
  have hQ_le_fvol := IsBigO.of_le (UltraFinset.rcard_nonneg _) Q.rcard_toUltraFinset_le_formalVol
  have hQfvol_to_P : IsBigO Q.formalVol P.toUltraFinset.rcard := hvol.trans hP_vol
  have hQ_to_A' := (hQ_le_fvol.trans hQfvol_to_P).trans hP_comm.hasComparableSize.2
  exact ⟨hQN, ⟨(occupies_iff_isBigO A' Q.toUltraFinset).mpr ⟨hQ_ne, hQ_to_A'.trans hA'_to_int⟩,
    hocc_QA'⟩, hQfvol_to_P.mono Q.formalVol_nonneg le_rfl (UltraFinset.rcard_mono hle)⟩

/-- Nonstandard transfer of `exists_oneIdxProg_rank_reduction`: an improper
nonstandard coset progression of rank `r₀ + 1` with `1 ≤ N i` is contained in a rank-`r₀`
coset progression of bounded formal-volume ratio. -/
theorem exists_rank_reduction_of_not_isProper {r₀ : ℕ} (P : UltraCosetProgression α G)
    (hr : P.r = r₀ + 1) (hN : ∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) (himproper : ¬ P.IsProper) :
    ∃ Q : UltraCosetProgression α G,
      Q.r = r₀ ∧
      P.H ≤ Q.H ∧
      (∀ j : Fin Q.r, (1 : UltraNat α) ≤ Q.N j) ∧
      P.toUltraFinset ≤ Q.toUltraFinset ∧
      IsBigO Q.formalVol P.formalVol := by
  classical
  cases P with | mk r_P H a v N => ?_
  dsimp only at hr; subst hr
  rw [UltraCosetProgression.isProper_iff_forall_nat_bound] at himproper
  push Not at himproper
  rcases himproper with ⟨M, hM, m, hm0, hm_bd, hmH⟩
  dsimp only at hN m hm0 hm_bd hmH ⊢
  obtain ⟨C_john, hC_john, hjohn⟩ := exists_oneIdxProg_rank_reduction.{u} r₀ M hM
  let N_seq : Fin (r₀ + 1) → ℕ → ℕ := fun i ↦ Quotient.out (N i)
  let m_seq : Fin (r₀ + 1) → ℕ → ℤ := fun i ↦ Quotient.out (m i)
  have hN_eq : ∀ i, ((N_seq i : ℕ → ℕ) : UltraNat α) = N i := fun i ↦ Quotient.out_eq (N i)
  have hm_eq : ∀ i, (m_seq i : UltraInt α) = m i := fun i ↦ Quotient.out_eq (m i)
  have hN_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin (r₀ + 1), 1 ≤ N_seq i n :=
    Filter.eventually_all.mpr fun i ↦ by
      have hi := hN i; rw [← hN_eq i] at hi; exact Filter.Germ.coe_le.mp hi
  have hm0_ev : ∀ᶠ n in (α : Filter ℕ), (fun i ↦ m_seq i n) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm0
    rw [← hm_eq i₀] at hi₀
    change (m_seq i₀ : UltraInt α) ≠ ((fun _ : ℕ ↦ (0 : ℤ)) : UltraInt α) at hi₀
    rw [ne_eq, Filter.Germ.coe_eq, Filter.EventuallyEq, ← Ultrafilter.eventually_not] at hi₀
    exact hi₀.mono fun n hne hfun ↦ hne (congrFun hfun i₀)
  have hmbd_ev : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin (r₀ + 1), (m_seq i n).natAbs ≤ M * N_seq i n :=
    Filter.eventually_all.mpr fun i ↦ by
      have hi := hm_bd i; rwa [← hm_eq i, ← hN_eq i, ultraInt_abs_le_mul_toUltraInt_iff] at hi
  have hmH_ev : ∀ᶠ n in (α : Filter ℕ),
      ∑ i : Fin (r₀ + 1), m_seq i n • (v i).rep n ∈ H.rep n := by
    have hsum_eq : (∑ i : Fin (r₀ + 1), m i • v i) =
        UltraAddGroup.mk fun n ↦ ∑ i : Fin (r₀ + 1), m_seq i n • (v i).rep n := by
      conv_lhs =>
        arg 2; ext i; rw [← hm_eq i, ← UltraAddGroup.mk_rep (v i), UltraAddGroup.mk_ultraInt_smul]
      exact ultraAddGroup_mk_sum Finset.univ _
    have hmH' := hmH
    rwa [← UltraAddSubgroup.mem_toUltraFinset, ← UltraAddSubgroup.mk_rep H,
      UltraAddSubgroup.toUltraFinset_mk, hsum_eq, UltraFinset.mem_mk_iff] at hmH'
  let OutAt (n : ℕ) : Prop :=
    let := Classical.decEq (G n)
    ∃ t : FinAddSubgroup (G n) × G n × (Fin r₀ → G n) × (Fin r₀ → ℕ),
      (H.rep n).carrier ⊆ t.1.carrier ∧
      (∀ j : Fin r₀, 1 ≤ t.2.2.2 j) ∧
      (H.rep n).carrier + oneIdxProg (a.rep n) (fun i ↦ (v i).rep n) (fun i ↦ N_seq i n) ⊆
        t.1.carrier + oneIdxProg t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1.carrier.card * (∏ j : Fin r₀, t.2.2.2 j) ≤
        C_john * ((H.rep n).carrier.card * ∏ i : Fin (r₀ + 1), N_seq i n)
  have hOut_ev : ∀ᶠ n in (α : Filter ℕ), OutAt n :=
    (hN_ev.and (hm0_ev.and (hmbd_ev.and hmH_ev))).mono fun n ⟨h1, h2, h3, h4⟩ ↦ by
      let := Classical.decEq (G n)
      obtain ⟨H', a', u', N', hs1, hs2, hs3, hs4⟩ :=
        hjohn (H.rep n) (a.rep n) (fun i ↦ (v i).rep n) (fun i ↦ N_seq i n)
          (fun i ↦ m_seq i n) h1 h2 h3 h4
      exact ⟨(H', a', u', N'), hs1, hs2, hs3, hs4⟩
  let sel (n : ℕ) : FinAddSubgroup (G n) × G n × (Fin r₀ → G n) × (Fin r₀ → ℕ) :=
    if h : OutAt n then h.choose else (H.rep n, 0, 0, fun _ ↦ 1)
  let Q := mkProgSeq (α := α) r₀ (fun n ↦ (sel n).1) (fun n ↦ (sel n).2.1)
    (fun j n ↦ (sel n).2.2.1 j) (fun j n ↦ (sel n).2.2.2 j)
  refine ⟨Q, rfl, ?_, ?_, ?_, ?_⟩
  · change H.toUltraFinset ≤ (UltraAddSubgroup.mk fun n ↦ (sel n).1).toUltraFinset
    rw [← UltraAddSubgroup.mk_rep H, UltraAddSubgroup.toUltraFinset_mk,
      UltraAddSubgroup.toUltraFinset_mk, UltraFinset.le_mk_iff]
    exact hOut_ev.mono fun n hn ↦ by dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.1
  · intro j
    change ((fun _ : ℕ ↦ 1) : UltraNat α) ≤ ((fun n ↦ (sel n).2.2.2 j) : UltraNat α)
    exact Filter.Germ.coe_le.2 <| hOut_ev.mono fun n hn ↦ by
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.1 j
  · rw [toUltraFinset_eq_mk_rep, mkProgSeq_toUltraFinset, UltraFinset.le_mk_iff]
    exact hOut_ev.mono fun n hn ↦ by
      let := Classical.decEq (G n)
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.1
  · refine ⟨(C_john : ℝ), by exact_mod_cast (show 0 < C_john by omega), ?_⟩
    rw [abs_of_nonneg Q.formalVol_nonneg, mkProgSeq_formalVol, formalVol_eq_rep]
    change _ ≤ ((fun _ : ℕ ↦ (C_john : ℝ)) : UltraReal α) * _
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact hOut_ev.mono fun n hn ↦ by
      dsimp only [Pi.mul_apply, sel]; rw [dite_eq_left hn]
      have h : (((hn.choose.1.carrier.card * ∏ j : Fin r₀, hn.choose.2.2.2 j : ℕ) : ℝ)) ≤
          ((C_john * ((H.rep n).carrier.card * ∏ i : Fin (r₀ + 1), N_seq i n) : ℕ) : ℝ) := by
        exact_mod_cast hn.choose_spec.2.2.2
      simpa only [Nat.cast_mul, Nat.cast_prod] using h

/-- Nonstandard transfer of `exists_oneIdxProg_basepoint_reduction` (`\label{nanv}` to
`\label{nvr}`): if a proper coset progression `P` satisfies a non-trivial relation
`n₀ • P.a + ∑ i, m i • P.v i ∈ P.H` with standard `n₀ : ℤ` and `m i = O(P.N i)`, then `P` is
contained in a coset progression `Q` of the same rank `P.r` and bounded formal-volume ratio whose
basepoint satisfies `Q.a = ∑ j, c j • Q.v j` with `|c j| ≤ Q.N j`. -/
theorem exists_basepoint_reduction_of_relation (P : UltraCosetProgression α G)
    (hN : ∀ i : Fin P.r, (1 : UltraNat α) ≤ P.N i) (hproper : P.IsProper)
    {n₀ : ℤ} {m : Fin P.r → UltraInt α} (hne : n₀ ≠ 0 ∨ m ≠ 0)
    (hm_bigO : ∀ i : Fin P.r, IsBigO (UltraInt.toUltraReal (m i)) (UltraNat.toUltraReal (P.N i)))
    (hrel : n₀ • P.a + ∑ i : Fin P.r, m i • P.v i ∈ P.H) :
    ∃ (Q : UltraCosetProgression α G) (c : Fin Q.r → UltraInt α),
      Q.r = P.r ∧
      P.H ≤ Q.H ∧
      (∀ j : Fin Q.r, (1 : UltraNat α) ≤ Q.N j) ∧
      Q.a = ∑ j : Fin Q.r, c j • Q.v j ∧
      (∀ j : Fin Q.r, |c j| ≤ UltraNat.toUltraInt (Q.N j)) ∧
      P.toUltraFinset ≤ Q.toUltraFinset ∧
      IsBigO Q.formalVol P.formalVol := by
  classical
  have hn₀_ne : n₀ ≠ 0 := by
    rcases hne with hn₀ | hm0
    · exact hn₀
    · intro hn₀; subst hn₀; rw [zero_zsmul, zero_add] at hrel; exact hproper m hm0 hm_bigO hrel
  obtain ⟨M, hM, hm_bd⟩ :=
    (UltraCosetProgression.forall_isBigO_iff_exists_nat_mul_le m P.N).mp hm_bigO
  obtain ⟨C_john, hC_john, hjohn⟩ :=
    exists_oneIdxProg_basepoint_reduction.{u} P.r n₀.natAbs M (Int.natAbs_pos.mpr hn₀_ne) hM
  let N_seq : Fin P.r → ℕ → ℕ := fun i ↦ Quotient.out (P.N i)
  let m_seq : Fin P.r → ℕ → ℤ := fun i ↦ Quotient.out (m i)
  have hN_eq : ∀ i, ((N_seq i : ℕ → ℕ) : UltraNat α) = P.N i := fun i ↦ Quotient.out_eq (P.N i)
  have hm_eq : ∀ i, (m_seq i : UltraInt α) = m i := fun i ↦ Quotient.out_eq (m i)
  have hN_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin P.r, 1 ≤ N_seq i n :=
    Filter.eventually_all.mpr fun i ↦ by
      have hi := hN i; rw [← hN_eq i] at hi; exact Filter.Germ.coe_le.mp hi
  have hmbd_ev : ∀ᶠ n in (α : Filter ℕ),
      ∀ i : Fin P.r, (m_seq i n).natAbs ≤ M * N_seq i n :=
    Filter.eventually_all.mpr fun i ↦ by
      have hi := hm_bd i; rwa [← hm_eq i, ← hN_eq i, ultraInt_abs_le_mul_toUltraInt_iff] at hi
  have hrel_ev : ∀ᶠ n in (α : Filter ℕ),
      n₀ • P.a.rep n + ∑ i : Fin P.r, m_seq i n • (P.v i).rep n ∈ P.H.rep n := by
    have hsum_eq : n₀ • P.a + ∑ i : Fin P.r, m i • P.v i =
        UltraAddGroup.mk fun n ↦ n₀ • P.a.rep n + ∑ i : Fin P.r, m_seq i n • (P.v i).rep n := by
      conv_lhs =>
        rw [← UltraAddGroup.mk_rep P.a, UltraAddGroup.mk_zsmul]
        arg 2; arg 2; ext i; rw [← hm_eq i, ← UltraAddGroup.mk_rep (P.v i),
          UltraAddGroup.mk_ultraInt_smul]
      rw [ultraAddGroup_mk_sum, UltraAddGroup.mk_add]
    have hrel' := hrel
    rwa [← UltraAddSubgroup.mem_toUltraFinset, ← UltraAddSubgroup.mk_rep P.H,
      UltraAddSubgroup.toUltraFinset_mk, hsum_eq, UltraFinset.mem_mk_iff] at hrel'
  let OutAt (n : ℕ) : Prop :=
    let := Classical.decEq (G n)
    ∃ t : FinAddSubgroup (G n) × G n × (Fin P.r → G n) × (Fin P.r → ℕ) × (Fin P.r → ℤ),
      (P.H.rep n).carrier ⊆ t.1.carrier ∧
      (∀ j : Fin P.r, 1 ≤ t.2.2.2.1 j) ∧
      t.2.1 = ∑ j : Fin P.r, t.2.2.2.2 j • t.2.2.1 j ∧
      (∀ j : Fin P.r, (t.2.2.2.2 j).natAbs ≤ t.2.2.2.1 j) ∧
      (P.H.rep n).carrier + oneIdxProg (P.a.rep n) (fun i ↦ (P.v i).rep n) (fun i ↦ N_seq i n) ⊆
        t.1.carrier + oneIdxProg t.2.1 t.2.2.1 t.2.2.2.1 ∧
      t.1.carrier.card * (∏ j : Fin P.r, t.2.2.2.1 j) ≤
        C_john * ((P.H.rep n).carrier.card * ∏ i : Fin P.r, N_seq i n)
  have hOut_ev : ∀ᶠ n in (α : Filter ℕ), OutAt n :=
    (hN_ev.and (hmbd_ev.and hrel_ev)).mono fun n ⟨h1, h2, h3⟩ ↦ by
      let := Classical.decEq (G n)
      obtain ⟨H', a', u', N', c', hs1, hs2, hs3, hs4, hs5, hs6⟩ :=
        hjohn (P.H.rep n) (P.a.rep n) (fun i ↦ (P.v i).rep n) (fun i ↦ N_seq i n) n₀
          (fun i ↦ m_seq i n) h1 hn₀_ne le_rfl h2 h3
      exact ⟨(H', a', u', N', c'), hs1, hs2, hs3, hs4, hs5, hs6⟩
  let sel (n : ℕ) : FinAddSubgroup (G n) × G n × (Fin P.r → G n) × (Fin P.r → ℕ) ×
      (Fin P.r → ℤ) :=
    if h : OutAt n then h.choose else (P.H.rep n, 0, 0, fun _ ↦ 1, 0)
  let Q := mkProgSeq (α := α) P.r (fun n ↦ (sel n).1) (fun n ↦ (sel n).2.1)
    (fun j n ↦ (sel n).2.2.1 j) (fun j n ↦ (sel n).2.2.2.1 j)
  refine ⟨Q, fun j ↦ (((fun n ↦ (sel n).2.2.2.2 j) : ℕ → ℤ) : UltraInt α),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change P.H.toUltraFinset ≤ (UltraAddSubgroup.mk fun n ↦ (sel n).1).toUltraFinset
    rw [← UltraAddSubgroup.mk_rep P.H, UltraAddSubgroup.toUltraFinset_mk,
      UltraAddSubgroup.toUltraFinset_mk, UltraFinset.le_mk_iff]
    exact hOut_ev.mono fun n hn ↦ by dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.1
  · intro j
    change ((fun _ : ℕ ↦ 1) : UltraNat α) ≤ ((fun n ↦ (sel n).2.2.2.1 j) : UltraNat α)
    exact Filter.Germ.coe_le.2 <| hOut_ev.mono fun n hn ↦ by
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.1 j
  · dsimp only [Q, mkProgSeq]
    simp_rw [UltraAddGroup.mk_ultraInt_smul]
    rw [ultraAddGroup_mk_sum, UltraAddGroup.mk_eq_mk_iff]
    exact hOut_ev.mono fun n hn ↦ by
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.1
  · intro j
    dsimp only [Q, mkProgSeq]
    rw [ultraInt_abs_le_toUltraInt_iff]
    exact hOut_ev.mono fun n hn ↦ by
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.2.1 j
  · rw [toUltraFinset_eq_mk_rep, mkProgSeq_toUltraFinset, UltraFinset.le_mk_iff]
    exact hOut_ev.mono fun n hn ↦ by
      let := Classical.decEq (G n)
      dsimp only [sel]; rw [dite_eq_left hn]; exact hn.choose_spec.2.2.2.2.1
  · refine ⟨(C_john : ℝ), by exact_mod_cast (show 0 < C_john by omega), ?_⟩
    rw [abs_of_nonneg Q.formalVol_nonneg, mkProgSeq_formalVol, formalVol_eq_rep]
    change _ ≤ ((fun _ : ℕ ↦ (C_john : ℝ)) : UltraReal α) * _
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_le]
    exact hOut_ev.mono fun n hn ↦ by
      dsimp only [Pi.mul_apply, sel]; rw [dite_eq_left hn]
      have h : (((hn.choose.1.carrier.card * ∏ j : Fin P.r, hn.choose.2.2.2.1 j : ℕ) : ℝ)) ≤
          ((C_john * ((P.H.rep n).carrier.card * ∏ i : Fin P.r, N_seq i n) : ℕ) : ℝ) := by
        exact_mod_cast hn.choose_spec.2.2.2.2.2
      simpa only [Nat.cast_mul, Nat.cast_prod] using h

private lemma exists_lower_rank_of_bounded_scale {A' : UltraFinset α G} {r₀ : ℕ}
    (P : UltraCosetProgression α G) (hr : P.r = r₀ + 1) (hP : IsGoodProgressionFor A' P)
    (i₀ : Fin P.r) (hbd : IsBounded (UltraNat.toUltraReal (P.N i₀))) :
    ∃ Q : UltraCosetProgression α G, Q.r = r₀ ∧ IsGoodProgressionFor A' Q := by
  classical
  cases P with | mk r_P H a v N => ?_
  dsimp only at hr; subst hr
  rcases hP with ⟨hN1, hP_comm, hP_vol⟩
  dsimp only [UltraCosetProgression.toUltraFinset, UltraCosetProgression.formalVol]
    at i₀ hbd hN1 hP_comm hP_vol
  obtain ⟨B, hNi₀⟩ := (isBounded_toUltraReal_iff_exists_nat (N i₀)).mp hbd
  have hB1 : 1 ≤ B := by
    have h1 := hNi₀ ▸ hN1 i₀
    by_contra hlt; obtain rfl : B = 0 := by omega
    exact (not_lt_of_ge h1)
      (Filter.Germ.coe_lt.2 (Filter.Eventually.of_forall fun _ ↦ Nat.zero_lt_one))
  let S_idx : Finset ℤ := Finset.Icc (1 : ℤ) (B : ℤ)
  have hS_ne : S_idx.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hB1⟩⟩
  have hS_card : S_idx.card = B := by simp [S_idx]
  let Q_fam : ℤ → UltraCosetProgression α G := fun t ↦
    ⟨r₀, H, a + t • v i₀, v ∘ i₀.succAbove, N ∘ i₀.succAbove⟩
  have hslice := ultraOneIdxProg_eq_sup_succAbove i₀ a v hNi₀
  have hQt_sub : ∀ t ∈ S_idx,
      (Q_fam t).toUltraFinset ≤ H.toUltraFinset + ultraOneIdxProg a v N := fun t ht ↦ by
    dsimp only [UltraCosetProgression.toUltraFinset, Q_fam]; rw [hslice]
    exact UltraFinset.add_mono le_rfl (Finset.le_sup (f := fun s ↦
      ultraOneIdxProg (a + s • v i₀) (v ∘ i₀.succAbove) (N ∘ i₀.succAbove)) ht)
  have hcov : A' ∩ (H.toUltraFinset + ultraOneIdxProg a v N) ≤
      S_idx.sup fun t ↦ A' ∩ (Q_fam t).toUltraFinset := by
    rw [UltraFinset.le_iff_subset]; intro x hx
    rw [UltraFinset.mem_inter, UltraFinset.mem_add] at hx
    rcases hx with ⟨hxA', h, hh, p, hpb, rfl⟩
    rw [hslice, UltraFinset.mem_finset_sup] at hpb; rcases hpb with ⟨t, ht, hpt⟩
    rw [UltraFinset.mem_finset_sup]
    exact ⟨t, ht, (UltraFinset.mem_inter _ _ _).mpr ⟨hxA',
      UltraFinset.mem_add.mpr ⟨h, hh, p, hpt, rfl⟩⟩⟩
  have hsum_ge := (UltraFinset.rcard_mono hcov).trans (UltraFinset.rcard_finset_sup_le S_idx _)
  have hB_upos : (0 : UltraReal α) < ((B : ℝ) : UltraReal α) :=
    Filter.Germ.const_lt (by exact_mod_cast hB1)
  have hex_t : ∃ t₀ ∈ S_idx,
      (A' ∩ (H.toUltraFinset + ultraOneIdxProg a v N)).rcard / ((B : ℝ) : UltraReal α) ≤
        (A' ∩ (Q_fam t₀).toUltraFinset).rcard := by
    by_contra hno; push Not at hno
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hno
    have hBcast : (B : UltraReal α) = ((B : ℝ) : UltraReal α) :=
      Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
    rw [Finset.sum_const, hS_card, nsmul_eq_mul, hBcast, mul_div_cancel₀ _ hB_upos.ne'] at hsum_lt
    exact (not_lt_of_ge hsum_ge) hsum_lt
  rcases hex_t with ⟨t₀, ht₀, ht₀_le⟩
  refine ⟨Q_fam t₀, rfl, fun j ↦ hN1 (i₀.succAbove j), ?_, ?_⟩
  · rcases (occupies_iff_exists_pos_mul_le _ _).mp hP_comm.2 with ⟨hA'_ne, c₁, hc₁, hc₁_le⟩
    rw [inter_comm_ultraFinset] at hc₁_le
    have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hocc_lower : ((c₁ / B : ℝ) : UltraReal α) * A'.rcard ≤
        (A' ∩ (Q_fam t₀).toUltraFinset).rcard := by
      calc ((c₁ / B : ℝ) : UltraReal α) * A'.rcard
          = ((c₁ : UltraReal α) * A'.rcard) / ((B : ℝ) : UltraReal α) := by
            rw [ultraReal_const_div]; ring
        _ ≤ (A' ∩ (H.toUltraFinset + ultraOneIdxProg a v N)).rcard / ((B : ℝ) : UltraReal α) :=
            div_le_div_of_nonneg_right hc₁_le hB_upos.le
        _ ≤ (A' ∩ (Q_fam t₀).toUltraFinset).rcard := ht₀_le
    have hocc_QA' : Occupies (Q_fam t₀).toUltraFinset A' := by
      rw [occupies_iff_exists_pos_mul_le, inter_comm_ultraFinset]
      exact ⟨hA'_ne, c₁ / B, div_pos hc₁ hB_posR, hocc_lower⟩
    have hQt₀_ne : (Q_fam t₀).toUltraFinset ≠ ∅ := fun h0 ↦ by
      rw [h0, inter_comm_ultraFinset, ← UltraFinset.inf_eq_inter, ← UltraFinset.bot_eq_empty,
        bot_inf_eq, UltraFinset.bot_eq_empty, UltraFinset.rcard_empty] at hocc_lower
      exact (not_lt_of_ge hocc_lower) (mul_pos (Filter.Germ.const_lt (div_pos hc₁ hB_posR))
        (UltraFinset.rcard_pos_iff_ne_empty.mpr hA'_ne))
    have hQt₀_to_A' := hP_comm.hasComparableSize.2.mono (UltraFinset.rcard_nonneg _)
      (UltraFinset.rcard_mono (hQt_sub t₀ ht₀)) le_rfl
    have hA'_to_int : IsBigO A'.rcard (A' ∩ (Q_fam t₀).toUltraFinset).rcard := by
      rw [inter_comm_ultraFinset]; exact ((occupies_iff_isBigO _ _).mp hocc_QA').2
    exact ⟨(occupies_iff_isBigO _ _).mpr ⟨hQt₀_ne, hQt₀_to_A'.trans hA'_to_int⟩, hocc_QA'⟩
  · have hfvol_le : (Q_fam t₀).formalVol ≤
        H.toUltraFinset.rcard * ∏ i : Fin (r₀ + 1), UltraNat.toUltraReal (N i) := by
      rw [Fin.prod_univ_succAbove _ i₀, hNi₀, UltraNat.toUltraReal_natCast]
      dsimp only [UltraCosetProgression.formalVol, Q_fam, Function.comp_apply]
      have h1B : (1 : UltraReal α) ≤ (B : UltraReal α) := by
        have hBcast : (B : UltraReal α) = ((B : ℝ) : UltraReal α) :=
          Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
        rw [hBcast, ← ultraReal_const_one]; exact Filter.Germ.const_le (by exact_mod_cast hB1)
      calc H.toUltraFinset.rcard * ∏ j : Fin r₀, UltraNat.toUltraReal (N (i₀.succAbove j))
          = 1 * (H.toUltraFinset.rcard *
              ∏ j : Fin r₀, UltraNat.toUltraReal (N (i₀.succAbove j))) := (one_mul _).symm
        _ ≤ (B : UltraReal α) * (H.toUltraFinset.rcard *
              ∏ j : Fin r₀, UltraNat.toUltraReal (N (i₀.succAbove j))) :=
            mul_le_mul_of_nonneg_right h1B (Q_fam t₀).formalVol_nonneg
        _ = H.toUltraFinset.rcard * ((B : UltraReal α) *
              ∏ j : Fin r₀, UltraNat.toUltraReal (N (i₀.succAbove j))) := by ring
    have h1 := ((occupies_iff_isBigO _ _).mp hP_comm.1).2
    have h2 : IsBigO (A' ∩ (H.toUltraFinset + ultraOneIdxProg a v N)).rcard
        (A' ∩ (Q_fam t₀).toUltraFinset).rcard :=
      ⟨(B : ℝ), by exact_mod_cast hB1, by
        rw [UltraFinset.abs_rcard]; exact (div_le_iff₀' hB_upos).mp ht₀_le⟩
    have hint_le : (A' ∩ (Q_fam t₀).toUltraFinset).rcard ≤ (Q_fam t₀).toUltraFinset.rcard :=
      UltraFinset.rcard_mono (by rw [← UltraFinset.inf_eq_inter]; exact inf_le_right)
    exact (hP_vol.mono (Q_fam t₀).formalVol_nonneg hfvol_le le_rfl).trans
      ((h1.trans h2).mono (UltraFinset.rcard_nonneg _) le_rfl hint_le)

/-- Minimal-rank descent (`taovu2016.tex:535–541`): if `A'` admits at least one good coset
progression approximation, then selecting one of minimal rank `r_min` yields a family in which
**every** rank-`r_min` good approximation is proper and has unbounded scales. -/
theorem exists_minimal_rank_ultraCosetProgression {A' : UltraFinset α G}
    (hex : ∃ P : UltraCosetProgression α G, IsGoodProgressionFor A' P) :
    ∃ r_min : ℕ,
      (∃ P : UltraCosetProgression α G, P.r = r_min ∧ IsGoodProgressionFor A' P) ∧
      (∀ P : UltraCosetProgression α G, P.r = r_min → IsGoodProgressionFor A' P →
        P.IsProper ∧ ∀ i : Fin P.r, IsUnbounded (UltraNat.toUltraReal (P.N i))) := by
  classical
  have hex_r : ∃ r : ℕ, ∃ P : UltraCosetProgression α G, P.r = r ∧ IsGoodProgressionFor A' P := by
    rcases hex with ⟨P, hP⟩
    exact ⟨P.r, P, rfl, hP⟩
  let r_min : ℕ := Nat.find hex_r
  refine ⟨r_min, Nat.find_spec hex_r, fun P hr hP ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r_min with hr0 | hr_pos
  · exact ⟨P.isProper_of_rank_zero (hr.trans hr0), fun i ↦ Fin.elim0 ((hr.trans hr0) ▸ i)⟩
  · obtain ⟨r₀, hr₀⟩ : ∃ r₀, r_min = r₀ + 1 := ⟨r_min - 1, by omega⟩
    have hrP : P.r = r₀ + 1 := hr.trans hr₀
    have hlt : r₀ < r_min := by omega
    refine ⟨?_, fun i hbd ↦ ?_⟩
    · by_contra himproper
      obtain ⟨Q, hQr, _, hQN, hle, hvol⟩ :=
        exists_rank_reduction_of_not_isProper P hrP hP.1 himproper
      exact Nat.find_min hex_r hlt ⟨Q, hQr,
        isGoodProgressionFor_of_le_of_formalVol_isBigO hP hQN hle hvol⟩
    · obtain ⟨Q, hQr, hQgood⟩ := exists_lower_rank_of_bounded_scale P hrP hP i hbd
      exact Nat.find_min hex_r hlt ⟨Q, hQr, hQgood⟩

/-- Full Section 3 minimal-rank coset progression theorem with basepoint dichotomy
(`taovu2016.tex:517–550`):
given `A` somewhat sum-closed and a large residual set `A' ≤ A` with `A \ A' ≤ ⋃_l H_l` such that
every coset of each `H_l` avoids `A'`, there exists a proper, unbounded-scale coset progression `P`
commensurate with `A'` satisfying `1 ≤ P.N i` and `P.formalVol = O(|P|)` such that **either**:
* no non-trivial relation `n₀ • P.a + ∑ i, m i • P.v i ∈ P.H` (`(n₀ : ℤ, m) ≠ 0`, `m i = O(P.N i)`)
  exists (`¬ \eqref{nanv}`), **or**
* `P.a = ∑ i, c i • P.v i` for some `c : Fin P.r → *ℤ` with `|c i| ≤ P.N i` (`\eqref{nvr}`). -/
theorem exists_proper_unbounded_basepoint_dichotomy {m : ℕ} {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'_sub : A' ≤ A)
    {H_fam : Fin m → UltraAddSubgroup α G}
    (hA'_sdiff : A \ A' ≤ Finset.univ.sup fun l : Fin m ↦ (H_fam l).toUltraFinset)
    (hA'_large : IsLarge A')
    (h_avoid_A' : ∀ l : Fin m, ∀ x : UltraAddGroup α G,
      Avoids (UltraAddSubgroup.coset x (H_fam l)) A') :
    ∃ P : UltraCosetProgression α G,
      IsGoodProgressionFor A' P ∧
      P.IsProper ∧
      (∀ i : Fin P.r, IsUnbounded (UltraNat.toUltraReal (P.N i))) ∧
      ((∀ (n₀ : ℤ) (coeff : Fin P.r → UltraInt α), (n₀ ≠ 0 ∨ coeff ≠ 0) →
          (∀ i : Fin P.r,
            IsBigO (UltraInt.toUltraReal (coeff i)) (UltraNat.toUltraReal (P.N i))) →
          n₀ • P.a + ∑ i : Fin P.r, coeff i • P.v i ∉ P.H) ∨
        (∃ c : Fin P.r → UltraInt α,
          P.a = ∑ i : Fin P.r, c i • P.v i ∧
          ∀ i : Fin P.r, |c i| ≤ UltraNat.toUltraInt (P.N i))) := by
  classical
  obtain ⟨c, hc, hpc⟩ :=
    exists_pos_mul_sq_le_pairCount_residual hA hA'_sub hA'_sdiff hA'_large h_avoid_A'
  obtain ⟨P₀, hN₀, hcomm₀, hvol₀⟩ :=
    exists_ultraCosetProgression_of_pairCount hA'_large.ne_empty hc hpc
  obtain ⟨r_min, ⟨P₁, hr₁, hP₁_good⟩, hmin_prop⟩ :=
    exists_minimal_rank_ultraCosetProgression ⟨P₀, hN₀, hcomm₀, hvol₀⟩
  obtain ⟨hP₁_proper, hP₁_unbd⟩ := hmin_prop P₁ hr₁ hP₁_good
  by_cases hrel_ex : ∃ (n₀ : ℤ) (coeff : Fin P₁.r → UltraInt α), (n₀ ≠ 0 ∨ coeff ≠ 0) ∧
      (∀ i : Fin P₁.r,
        IsBigO (UltraInt.toUltraReal (coeff i)) (UltraNat.toUltraReal (P₁.N i))) ∧
      n₀ • P₁.a + ∑ i : Fin P₁.r, coeff i • P₁.v i ∈ P₁.H
  · rcases hrel_ex with ⟨n₀, coeff, hne, hbig, hrel⟩
    obtain ⟨Q, c_vec, hQr, _, hQN, hQa, hc_bd, hle, hvol⟩ :=
      exists_basepoint_reduction_of_relation P₁ hP₁_good.1 hP₁_proper hne hbig hrel
    have hQ_good : IsGoodProgressionFor A' Q :=
      isGoodProgressionFor_of_le_of_formalVol_isBigO hP₁_good hQN hle hvol
    obtain ⟨hQ_proper, hQ_unbd⟩ := hmin_prop Q (hQr.trans hr₁) hQ_good
    exact ⟨Q, hQ_good, hQ_proper, hQ_unbd, Or.inr ⟨c_vec, hQa, hc_bd⟩⟩
  · push Not at hrel_ex
    exact ⟨P₁, hP₁_good, hP₁_proper, hP₁_unbd, Or.inl hrel_ex⟩

end MinimalRankDescent

end Papers.arxiv_1603_03068
