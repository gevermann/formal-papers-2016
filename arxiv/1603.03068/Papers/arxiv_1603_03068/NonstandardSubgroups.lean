module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_1603_03068.NonstandardFinsets

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Subgroups, Nonstandard Finite Subgroups, and Bounded-Torsion Extensions

`Finset`-backed finite subgroups (`FinAddSubgroup`), ultraproduct internal finite subgroups
(`UltraAddSubgroup`), cosets (`UltraAddSubgroup.coset`), product-intersection cardinality formulas,
and finite bounded-torsion extensions (`UltraAddSubgroup.adjoinBoundedTorsion`) used in Sections 2
and 3 of Terence Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.FinAddSubgroup`: `Finset`-backed finite additive subgroup.
* `Papers.arxiv_1603_03068.UltraAddSubgroup`: nonstandard finite subgroup of `UltraAddGroup α G`.
* `Papers.arxiv_1603_03068.UltraAddSubgroup.coset`: coset `x + H` as an `UltraFinset`.
* `Papers.arxiv_1603_03068.UltraAddSubgroup.card_add_mul_card_inf`:
  `|H₁ + H₂| · |H₁ ∩ H₂| = |H₁| · |H₂|`.
* `Papers.arxiv_1603_03068.UltraAddSubgroup.adjoinBoundedTorsion`,
  `Papers.arxiv_1603_03068.UltraAddSubgroup.exists_mul_card_adjoinBoundedTorsion`:
  enlarging `H` by finitely many bounded-torsion elements preserves commensurability.

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 2 (lines 313–338,
  383–392) and Section 3 (lines 566–572, 627–629).

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

/-! ### Finite Subgroups and Internal Finite Subgroups -/

/-- A `Finset`-backed finite subgroup of an additive abelian group `H`. -/
@[ext]
structure FinAddSubgroup (H : Type u) [AddCommGroup H] where
  /-- Underlying finite carrier of the subgroup. -/
  carrier : Finset H
  /-- Membership of `0`. -/
  zero_mem' : (0 : H) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {x y : H}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under negation. -/
  neg_mem' : ∀ {x : H}, x ∈ carrier → -x ∈ carrier

namespace FinAddSubgroup

section Basic

variable {H : Type u} [AddCommGroup H]

instance instSetLike : SetLike (FinAddSubgroup H) H where
  coe K := (K.carrier : Set H)
  coe_injective K₁ K₂ h := by
    ext x
    have := Set.ext_iff.mp h x
    simpa using this

instance instAddSubgroupClass : AddSubgroupClass (FinAddSubgroup H) H where
  zero_mem K := K.zero_mem'
  add_mem {K _ _} hx hy := K.add_mem' hx hy
  neg_mem {K _} hx := K.neg_mem' hx

@[simp]
theorem mem_carrier {K : FinAddSubgroup H} {x : H} : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

/-- View a `FinAddSubgroup H` as an `AddSubgroup H`. -/
def toAddSubgroup (K : FinAddSubgroup H) : AddSubgroup H where
  carrier := K.carrier
  zero_mem' := K.zero_mem'
  add_mem' := K.add_mem'
  neg_mem' := K.neg_mem'

@[simp]
theorem mem_toAddSubgroup {K : FinAddSubgroup H} {x : H} : x ∈ K.toAddSubgroup ↔ x ∈ K :=
  Iff.rfl

theorem toAddSubgroup_finite (K : FinAddSubgroup H) : (K.toAddSubgroup : Set H).Finite :=
  K.carrier.finite_toSet

/-- Construct a `FinAddSubgroup H` from a finite `AddSubgroup H`. -/
noncomputable def ofAddSubgroup (K : AddSubgroup H) (hK : (K : Set H).Finite) :
    FinAddSubgroup H where
  carrier := hK.toFinset
  zero_mem' := hK.mem_toFinset.mpr K.zero_mem
  add_mem' hx hy := hK.mem_toFinset.mpr (K.add_mem (hK.mem_toFinset.mp hx) (hK.mem_toFinset.mp hy))
  neg_mem' hx := hK.mem_toFinset.mpr (K.neg_mem (hK.mem_toFinset.mp hx))

@[simp]
theorem mem_ofAddSubgroup {K : AddSubgroup H} (hK : (K : Set H).Finite) {x : H} :
    x ∈ ofAddSubgroup K hK ↔ x ∈ K :=
  hK.mem_toFinset

noncomputable instance instInf : Min (FinAddSubgroup H) where
  min K₁ K₂ := by
    classical
    exact
      { carrier := K₁.carrier ∩ K₂.carrier
        zero_mem' := Finset.mem_inter.mpr ⟨K₁.zero_mem', K₂.zero_mem'⟩
        add_mem' := fun hx hy ↦ by
          rw [Finset.mem_inter] at hx hy ⊢
          exact ⟨K₁.add_mem' hx.1 hy.1, K₂.add_mem' hx.2 hy.2⟩
        neg_mem' := fun hx ↦ by
          rw [Finset.mem_inter] at hx ⊢
          exact ⟨K₁.neg_mem' hx.1, K₂.neg_mem' hx.2⟩ }

noncomputable instance instAdd : Add (FinAddSubgroup H) where
  add K₁ K₂ := by
    classical
    exact
      { carrier := K₁.carrier + K₂.carrier
        zero_mem' := Finset.mem_add.mpr ⟨0, K₁.zero_mem', 0, K₂.zero_mem', zero_add 0⟩
        add_mem' := fun hx hy ↦ by
          rcases Finset.mem_add.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
          rcases Finset.mem_add.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact Finset.mem_add.mpr ⟨a₁ + a₂, K₁.add_mem' ha₁ ha₂,
            b₁ + b₂, K₂.add_mem' hb₁ hb₂, (add_add_add_comm a₁ b₁ a₂ b₂).symm⟩
        neg_mem' := fun hx ↦ by
          rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
          exact Finset.mem_add.mpr ⟨-a, K₁.neg_mem' ha, -b, K₂.neg_mem' hb, by abel⟩ }

@[simp]
theorem carrier_inf (K₁ K₂ : FinAddSubgroup H) :
    (K₁ ⊓ K₂).carrier = by classical exact K₁.carrier ∩ K₂.carrier := rfl

@[simp]
theorem carrier_add (K₁ K₂ : FinAddSubgroup H) :
    (K₁ + K₂).carrier = by classical exact K₁.carrier + K₂.carrier := rfl

theorem card_add_mul_card_inf (K₁ K₂ : FinAddSubgroup H) :
    (K₁ + K₂).carrier.card * (K₁ ⊓ K₂).carrier.card = K₁.carrier.card * K₂.carrier.card := by
  classical
  have hfib : ∀ s ∈ K₁.carrier + K₂.carrier,
      ((K₁.carrier ×ˢ K₂.carrier).filter fun p : H × H ↦ p.1 + p.2 = s).card =
        (K₁ ⊓ K₂).carrier.card := by
    intro s hs
    rcases Finset.mem_add.mp hs with ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    refine Finset.card_bij (fun p _ ↦ p.1 - a₀) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [carrier_inf, Finset.mem_inter]
      have h1 : p.1 - a₀ ∈ K₁.carrier := sub_mem (H := K₁) hp.1.1 ha₀
      have hd : p.1 - a₀ = b₀ - p.2 := by
        calc p.1 - a₀ = (p.1 + p.2) - p.2 - a₀ := by abel
          _ = (a₀ + b₀) - p.2 - a₀ := by rw [hp.2]
          _ = b₀ - p.2 := by abel
      exact ⟨h1, hd ▸ sub_mem (H := K₂) hb₀ hp.1.2⟩
    · simp only [Finset.mem_filter] at hp hq
      have hp1 : p.1 = q.1 := sub_left_inj.mp hpq
      have hp2 : p.2 = q.2 := by
        have h : p.1 + p.2 = q.1 + q.2 := hp.2.trans hq.2.symm
        rw [hp1] at h
        exact add_left_cancel h
      exact Prod.ext hp1 hp2
    · rw [carrier_inf, Finset.mem_inter] at hd
      refine ⟨(a₀ + d, b₀ - d), ?_, add_sub_cancel_left a₀ d⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨K₁.add_mem' ha₀ hd.1, sub_mem (H := K₂) hb₀ hd.2⟩, ?_⟩
      rw [add_assoc, add_sub_cancel]
  have hsum : (K₁.carrier ×ˢ K₂.carrier).card =
      ∑ s ∈ K₁.carrier + K₂.carrier,
        ((K₁.carrier ×ˢ K₂.carrier).filter fun p : H × H ↦ p.1 + p.2 = s).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : H × H ↦ p.1 + p.2)
      (s := K₁.carrier ×ˢ K₂.carrier) (t := K₁.carrier + K₂.carrier)]
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
    exact Finset.add_mem_add hp.1 hp.2
  rw [Finset.card_product] at hsum
  rw [carrier_add, hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

end Basic

end FinAddSubgroup

/-- Ultraproduct of finite subgroups `(n : ℕ) → FinAddSubgroup (G n)` modulo agreement
`α`-everywhere. -/
def UltraAddSubgroup (α : Ultrafilter ℕ) (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] : Type u :=
  Quotient ((α : Filter ℕ).productSetoid fun n ↦ FinAddSubgroup (G n))

namespace UltraAddSubgroup

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Canonical quotient projection from sequences of finite subgroups to `UltraAddSubgroup`. -/
def mk (H : ∀ n : ℕ, FinAddSubgroup (G n)) : UltraAddSubgroup α G :=
  Quotient.mk ((α : Filter ℕ).productSetoid fun n ↦ FinAddSubgroup (G n)) H

/-- Choice of a representative sequence of finite subgroups for an `UltraAddSubgroup`. -/
noncomputable def rep (H : UltraAddSubgroup α G) : ∀ n : ℕ, FinAddSubgroup (G n) :=
  Quotient.out H

@[simp]
theorem mk_rep (H : UltraAddSubgroup α G) : mk H.rep = H :=
  Quotient.out_eq H

@[simp]
theorem mk_eq_mk_iff {H₁ H₂ : ∀ n, FinAddSubgroup (G n)} :
    (mk H₁ : UltraAddSubgroup α G) = mk H₂ ↔ ∀ᶠ n in (α : Filter ℕ), H₁ n = H₂ n :=
  Quotient.eq (r := (α : Filter ℕ).productSetoid fun n ↦ FinAddSubgroup (G n))

@[elab_as_elim]
theorem ind {p : UltraAddSubgroup α G → Prop}
    (h : ∀ H : ∀ n, FinAddSubgroup (G n), p (mk H)) (K : UltraAddSubgroup α G) : p K :=
  Quotient.ind h K

@[elab_as_elim]
theorem ind₂ {p : UltraAddSubgroup α G → UltraAddSubgroup α G → Prop}
    (h : ∀ H₁ H₂ : ∀ n, FinAddSubgroup (G n), p (mk H₁) (mk H₂))
    (K₁ K₂ : UltraAddSubgroup α G) : p K₁ K₂ :=
  Quotient.inductionOn₂' K₁ K₂ h

/-- Underlying internal finite subset of an `UltraAddSubgroup`. -/
def toUltraFinset (H : UltraAddSubgroup α G) : UltraFinset α G :=
  Quotient.lift (fun H_seq ↦ UltraFinset.mk fun n ↦ (H_seq n).carrier)
    (fun H₁ H₂ (h : ∀ᶠ n in (α : Filter ℕ), H₁ n = H₂ n) ↦
      UltraFinset.mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn])
    H

@[simp]
theorem toUltraFinset_mk (H : ∀ n, FinAddSubgroup (G n)) :
    (mk H : UltraAddSubgroup α G).toUltraFinset = UltraFinset.mk fun n ↦ (H n).carrier := rfl

theorem toUltraFinset_injective : Function.Injective (toUltraFinset (α := α) (G := G)) := by
  intro H₁ H₂ h
  induction H₁ using ind with | _ H₁ => ?_
  induction H₂ using ind with | _ H₂ => ?_
  rw [toUltraFinset_mk, toUltraFinset_mk, UltraFinset.mk_eq_mk_iff] at h
  exact mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ FinAddSubgroup.ext hn

/-- `SetLike` instance viewing an `UltraAddSubgroup` as a subset of `UltraAddGroup α G`. -/
instance instSetLike : SetLike (UltraAddSubgroup α G) (UltraAddGroup α G) where
  coe H := (H.toUltraFinset : Set (UltraAddGroup α G))
  coe_injective _ _ h := toUltraFinset_injective (SetLike.coe_injective h)

/-- `AddSubgroupClass` instance showing each `UltraAddSubgroup` is closed under `0`, `+`, `-`. -/
instance instAddSubgroupClass : AddSubgroupClass (UltraAddSubgroup α G) (UltraAddGroup α G) where
  zero_mem H := by
    induction H using ind with | _ H => ?_
    change UltraAddGroup.mk (fun _ ↦ 0) ∈ (mk H).toUltraFinset
    rw [toUltraFinset_mk, UltraFinset.mem_mk_iff]
    exact Filter.Eventually.of_forall fun n ↦ (H n).zero_mem'
  add_mem {H x y} hx hy := by
    induction H using ind with | _ H => ?_
    induction x using UltraAddGroup.ind with | _ x => ?_
    induction y using UltraAddGroup.ind with | _ y => ?_
    change UltraAddGroup.mk (fun n ↦ x n + y n) ∈ (mk H).toUltraFinset
    change UltraAddGroup.mk x ∈ (mk H).toUltraFinset at hx
    change UltraAddGroup.mk y ∈ (mk H).toUltraFinset at hy
    rw [toUltraFinset_mk, UltraFinset.mem_mk_iff] at hx hy ⊢
    exact (hx.and hy).mono fun n ⟨hxn, hyn⟩ ↦ (H n).add_mem' hxn hyn
  neg_mem {H x} hx := by
    induction H using ind with | _ H => ?_
    induction x using UltraAddGroup.ind with | _ x => ?_
    change UltraAddGroup.mk (fun n ↦ -x n) ∈ (mk H).toUltraFinset
    change UltraAddGroup.mk x ∈ (mk H).toUltraFinset at hx
    rw [toUltraFinset_mk, UltraFinset.mem_mk_iff] at hx ⊢
    exact hx.mono fun n hxn ↦ (H n).neg_mem' hxn

@[ext]
theorem ext {H₁ H₂ : UltraAddSubgroup α G} (h : ∀ x, x ∈ H₁ ↔ x ∈ H₂) : H₁ = H₂ :=
  SetLike.ext h

@[simp]
theorem mem_toUltraFinset {H : UltraAddSubgroup α G} {x : UltraAddGroup α G} :
    x ∈ H.toUltraFinset ↔ x ∈ H := Iff.rfl

/-- View an `UltraAddSubgroup` as an external `AddSubgroup (UltraAddGroup α G)`. -/
def toAddSubgroup (H : UltraAddSubgroup α G) : AddSubgroup (UltraAddGroup α G) where
  carrier := (H : Set (UltraAddGroup α G))
  zero_mem' := zero_mem H
  add_mem' hx hy := add_mem hx hy
  neg_mem' hx := neg_mem hx

@[simp]
theorem mem_toAddSubgroup {H : UltraAddSubgroup α G} {x : UltraAddGroup α G} :
    x ∈ H.toAddSubgroup ↔ x ∈ H := Iff.rfl

theorem mem_toUltraFinset_iff_mem_toAddSubgroup (H : UltraAddSubgroup α G)
    (x : UltraAddGroup α G) : x ∈ H.toUltraFinset ↔ x ∈ H.toAddSubgroup :=
  Iff.rfl

/-- Coset `x + H` of an internal finite subgroup `H`, as an `UltraFinset`. -/
noncomputable def coset (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) : UltraFinset α G :=
  x +ᵥ H.toUltraFinset

@[simp]
theorem mem_coset_iff {y x : UltraAddGroup α G} {H : UltraAddSubgroup α G} :
    y ∈ coset x H ↔ y - x ∈ H := by
  simp [coset]

@[simp]
theorem card_coset (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    (coset x H).card = H.toUltraFinset.card :=
  UltraFinset.card_vadd x H.toUltraFinset

@[simp]
theorem rcard_coset (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    (coset x H).rcard = H.toUltraFinset.rcard :=
  UltraFinset.rcard_vadd x H.toUltraFinset

@[simp]
theorem coset_zero (H : UltraAddSubgroup α G) : coset 0 H = H.toUltraFinset :=
  UltraFinset.zero_vadd H.toUltraFinset

theorem coset_ne_empty (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    coset x H ≠ ∅ := by
  rw [UltraFinset.ne_empty_iff_nonempty]
  exact ⟨x, by simp⟩

theorem coset_eq_coset_iff {x y : UltraAddGroup α G} {H : UltraAddSubgroup α G} :
    coset x H = coset y H ↔ x - y ∈ H := by
  constructor
  · intro h
    have hx : x ∈ coset y H := by rw [← h]; simp [zero_mem H]
    exact mem_coset_iff.mp hx
  · intro hxy
    ext z
    simp only [mem_coset_iff]
    constructor
    · intro hz
      have hsub : z - y = (z - x) + (x - y) := by abel
      rw [hsub]; exact add_mem hz hxy
    · intro hz
      have hsub : z - x = (z - y) - (x - y) := by abel
      rw [hsub]; exact sub_mem hz hxy

theorem coset_disjoint_of_notMem {x y : UltraAddGroup α G} {H : UltraAddSubgroup α G}
    (h : x - y ∉ H) : Disjoint (coset x H) (coset y H) := by
  rw [UltraFinset.disjoint_iff_forall_notMem]
  intro z hzx hzy
  rw [mem_coset_iff] at hzx hzy
  have hsub : x - y = (z - y) - (z - x) := by abel
  exact h (hsub ▸ sub_mem hzy hzx)

theorem coset_add_coset (x y : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    coset x H + coset y H = coset (x + y) H := by
  ext z
  simp only [UltraFinset.mem_add, mem_coset_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hsub : (a + b) - (x + y) = (a - x) + (b - y) := by abel
    rw [hsub]; exact add_mem ha hb
  · intro hz
    refine ⟨x, by simp [zero_mem H], z - x, ?_, add_sub_cancel x z⟩
    simpa [sub_sub, add_comm] using hz

instance instLE : LE (UltraAddSubgroup α G) where
  le H₁ H₂ := H₁.toUltraFinset ≤ H₂.toUltraFinset

instance instPartialOrder : PartialOrder (UltraAddSubgroup α G) where
  le_refl _ := le_refl (_ : UltraFinset α G)
  le_trans _ _ _ h1 h2 := LE.le.trans (α := UltraFinset α G) h1 h2
  le_antisymm _ _ h1 h2 := toUltraFinset_injective (le_antisymm h1 h2)

theorem le_iff_subset {H₁ H₂ : UltraAddSubgroup α G} :
    H₁ ≤ H₂ ↔ ∀ x ∈ H₁, x ∈ H₂ :=
  UltraFinset.le_iff_subset

theorem le_iff_toAddSubgroup {H₁ H₂ : UltraAddSubgroup α G} :
    H₁ ≤ H₂ ↔ H₁.toAddSubgroup ≤ H₂.toAddSubgroup :=
  le_iff_subset

noncomputable instance instInf : Min (UltraAddSubgroup α G) where
  min := Quotient.lift₂ (fun H₁ H₂ ↦ mk fun n ↦ H₁ n ⊓ H₂ n) fun _ _ _ _ h1 h2 ↦
    mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨a, b⟩ ↦ by rw [a, b]

noncomputable instance instAdd : Add (UltraAddSubgroup α G) where
  add := Quotient.lift₂ (fun H₁ H₂ ↦ mk fun n ↦ H₁ n + H₂ n) fun _ _ _ _ h1 h2 ↦
    mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨a, b⟩ ↦ by rw [a, b]

@[simp]
theorem toUltraFinset_inf (H₁ H₂ : UltraAddSubgroup α G) :
    (H₁ ⊓ H₂).toUltraFinset = H₁.toUltraFinset ∩ H₂.toUltraFinset := by
  induction H₁ using ind with | _ H₁ => ?_
  induction H₂ using ind with | _ H₂ => ?_
  rfl

@[simp]
theorem toUltraFinset_add (H₁ H₂ : UltraAddSubgroup α G) :
    (H₁ + H₂).toUltraFinset = H₁.toUltraFinset + H₂.toUltraFinset := by
  induction H₁ using ind with | _ H₁ => ?_
  induction H₂ using ind with | _ H₂ => ?_
  change UltraFinset.mk (fun n ↦ (H₁ n + H₂ n).carrier) =
    UltraFinset.mk (fun n ↦ (H₁ n).carrier) + UltraFinset.mk (fun n ↦ (H₂ n).carrier)
  rw [UltraFinset.mk_add]
  refine UltraFinset.mk_eq_mk_iff.mpr <| Filter.Eventually.of_forall fun n ↦ ?_
  classical
  rfl

theorem le_add_left (H₁ H₂ : UltraAddSubgroup α G) : H₁ ≤ H₁ + H₂ := by
  rw [le_iff_subset]
  intro x hx
  rw [← mem_toUltraFinset, toUltraFinset_add, UltraFinset.mem_add]
  exact ⟨x, hx, 0, zero_mem H₂, add_zero x⟩

theorem le_add_right (H₁ H₂ : UltraAddSubgroup α G) : H₂ ≤ H₁ + H₂ := by
  rw [le_iff_subset]
  intro x hx
  rw [← mem_toUltraFinset, toUltraFinset_add, UltraFinset.mem_add]
  exact ⟨0, zero_mem H₁, x, hx, zero_add x⟩

theorem inf_le_left (H₁ H₂ : UltraAddSubgroup α G) : H₁ ⊓ H₂ ≤ H₁ := by
  change (H₁ ⊓ H₂).toUltraFinset ≤ H₁.toUltraFinset
  rw [toUltraFinset_inf, ← UltraFinset.inf_eq_inter]
  exact _root_.inf_le_left

theorem inf_le_right (H₁ H₂ : UltraAddSubgroup α G) : H₁ ⊓ H₂ ≤ H₂ := by
  change (H₁ ⊓ H₂).toUltraFinset ≤ H₂.toUltraFinset
  rw [toUltraFinset_inf, ← UltraFinset.inf_eq_inter]
  exact _root_.inf_le_right

theorem card_add_mul_card_inf (H₁ H₂ : UltraAddSubgroup α G) :
    (H₁ + H₂).toUltraFinset.card * (H₁ ⊓ H₂).toUltraFinset.card =
      H₁.toUltraFinset.card * H₂.toUltraFinset.card :=
  ind₂ (fun _ _ ↦ Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦
    FinAddSubgroup.card_add_mul_card_inf _ _) H₁ H₂

theorem rcard_add_mul_rcard_inf (H₁ H₂ : UltraAddSubgroup α G) :
    (H₁ + H₂).toUltraFinset.rcard * (H₁ ⊓ H₂).toUltraFinset.rcard =
      H₁.toUltraFinset.rcard * H₂.toUltraFinset.rcard := by
  rw [UltraFinset.rcard_def, UltraFinset.rcard_def, UltraFinset.rcard_def, UltraFinset.rcard_def,
    ← UltraNat.toUltraReal_mul, ← UltraNat.toUltraReal_mul, card_add_mul_card_inf]

/-- Finite subgroup obtained by adjoining one element `x` with `m • x ∈ K` (`1 ≤ m`) to `K`. -/
noncomputable def adjoinOneFinAddSubgroup {H : Type u} [AddCommGroup H]
    (K : FinAddSubgroup H) (x : H) (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ K) :
    FinAddSubgroup H where
  carrier := by
    classical
    exact ((Finset.range m).image (fun c : ℕ ↦ c • x)) + K.carrier
  zero_mem' := by
    classical
    refine Finset.mem_add.mpr ⟨0 • x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩,
      0, K.zero_mem', by simp⟩
  add_mem' {u v} hu hv := by
    classical
    rcases Finset.mem_add.mp hu with ⟨_, huc, h₁, hh₁, rfl⟩
    rcases Finset.mem_image.mp huc with ⟨c₁, _, rfl⟩
    rcases Finset.mem_add.mp hv with ⟨_, hvc, h₂, hh₂, rfl⟩
    rcases Finset.mem_image.mp hvc with ⟨c₂, _, rfl⟩
    have hmpos : 0 < m := hm
    let q := (c₁ + c₂) / m
    let r := (c₁ + c₂) % m
    have hdiv : q * m + r = c₁ + c₂ := by rw [mul_comm]; exact Nat.div_add_mod (c₁ + c₂) m
    have hr : r < m := Nat.mod_lt (c₁ + c₂) hmpos
    have hsum : (c₁ • x + h₁) + (c₂ • x + h₂) = r • x + (q • (m • x) + (h₁ + h₂)) := by
      calc (c₁ • x + h₁) + (c₂ • x + h₂)
          = (c₁ + c₂) • x + (h₁ + h₂) := by rw [add_nsmul]; abel
        _ = (q * m + r) • x + (h₁ + h₂) := by rw [hdiv]
        _ = r • x + (q • (m • x) + (h₁ + h₂)) := by
            rw [add_nsmul, mul_comm q m, mul_nsmul]; abel
    rw [hsum]
    refine Finset.mem_add.mpr ⟨r • x, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩,
      q • (m • x) + (h₁ + h₂), K.add_mem' (nsmul_mem hmx q) (K.add_mem' hh₁ hh₂), rfl⟩
  neg_mem' {u} hu := by
    classical
    rcases Finset.mem_add.mp hu with ⟨_, huc, h, hh, rfl⟩
    rcases Finset.mem_image.mp huc with ⟨c, hc, rfl⟩
    rw [Finset.mem_range] at hc
    by_cases hc0 : c = 0
    · subst hc0
      refine Finset.mem_add.mpr ⟨0 • x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩,
        -h, K.neg_mem' hh, by simp⟩
    · have hlt : m - c < m := Nat.sub_lt hm (Nat.pos_of_ne_zero hc0)
      have hneg : -(c • x + h) = (m - c) • x + (-(m • x) - h) := by
        have hmc : (m - c) + c = m := Nat.sub_add_cancel hc.le
        have h1 : (m - c) • x + c • x = m • x := by rw [← add_nsmul, hmc]
        calc -(c • x + h) = -(c • x) - h := by abel
          _ = ((m - c) • x - m • x) - h := by
              congr 1; rw [← h1]; abel
          _ = (m - c) • x + (-(m • x) - h) := by abel
      rw [hneg]
      refine Finset.mem_add.mpr ⟨(m - c) • x,
        Finset.mem_image.mpr ⟨m - c, Finset.mem_range.mpr hlt, rfl⟩,
        -(m • x) - h, sub_mem (H := K) (K.neg_mem' hmx) hh, rfl⟩

private lemma card_adjoinOneFinAddSubgroup_le {H : Type u} [AddCommGroup H]
    (K : FinAddSubgroup H) (x : H) (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ K) :
    (adjoinOneFinAddSubgroup K x m hm hmx).carrier.card ≤ m * K.carrier.card := by
  classical
  change (((Finset.range m).image (fun c : ℕ ↦ c • x)) + K.carrier).card ≤ m * K.carrier.card
  calc (((Finset.range m).image (fun c : ℕ ↦ c • x)) + K.carrier).card
      ≤ ((Finset.range m).image (fun c : ℕ ↦ c • x)).card * K.carrier.card :=
        Finset.card_add_le
    _ ≤ (Finset.range m).card * K.carrier.card :=
        Nat.mul_le_mul_right _ Finset.card_image_le
    _ = m * K.carrier.card := by rw [Finset.card_range]

/-- Internal finite subgroup obtained by adjoining one bounded-torsion element `x` (with
`m • x ∈ H`) to `H`. -/
noncomputable def adjoinOneBoundedTorsion (H : UltraAddSubgroup α G)
    (x : UltraAddGroup α G) (m : ℕ) (hm : 1 ≤ m) : UltraAddSubgroup α G := by
  classical
  exact mk fun n ↦
    if h : m • x.rep n ∈ H.rep n then
      adjoinOneFinAddSubgroup (H.rep n) (x.rep n) m hm h
    else
      H.rep n

private lemma eventually_rep_nsmul_mem (H : UltraAddSubgroup α G) (x : UltraAddGroup α G)
    (m : ℕ) (hmx : m • x ∈ H.toAddSubgroup) :
    ∀ᶠ n in (α : Filter ℕ), m • x.rep n ∈ H.rep n := by
  have h1 : UltraAddGroup.mk (fun n ↦ m • x.rep n) = m • x := by
    rw [← UltraAddGroup.mk_nsmul, UltraAddGroup.mk_rep]
  have h2 : H = mk H.rep := (mk_rep H).symm
  rw [mem_toAddSubgroup, ← mem_toUltraFinset, h2, toUltraFinset_mk, ← h1,
    UltraFinset.mem_mk_iff] at hmx
  exact hmx

private lemma le_adjoinOneBoundedTorsion (H : UltraAddSubgroup α G) (x : UltraAddGroup α G)
    (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ H.toAddSubgroup) :
    H ≤ adjoinOneBoundedTorsion H x m hm := by
  classical
  rw [le_iff_subset]
  intro y hy
  rw [← mem_toUltraFinset, ← mk_rep H, toUltraFinset_mk] at hy
  change y ∈ (adjoinOneBoundedTorsion H x m hm).toUltraFinset
  rw [adjoinOneBoundedTorsion, toUltraFinset_mk]
  induction y using UltraAddGroup.ind with | _ y_seq => ?_
  rw [UltraFinset.mem_mk_iff] at hy ⊢
  refine (hy.and (eventually_rep_nsmul_mem H x m hmx)).mono fun n ⟨hyn, hmxn⟩ ↦ ?_
  rw [dite_eq_left hmxn]
  change y_seq n ∈ ((Finset.range m).image (fun c : ℕ ↦ c • x.rep n)) + (H.rep n).carrier
  refine Finset.mem_add.mpr ⟨0 • x.rep n,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩, y_seq n, hyn, by simp⟩

private lemma mem_adjoinOneBoundedTorsion (H : UltraAddSubgroup α G) (x : UltraAddGroup α G)
    (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ H.toAddSubgroup) :
    x ∈ (adjoinOneBoundedTorsion H x m hm).toAddSubgroup := by
  classical
  let S : ∀ n, Finset (G n) := fun n ↦
    (if h : m • x.rep n ∈ H.rep n then
      adjoinOneFinAddSubgroup (H.rep n) (x.rep n) m hm h else H.rep n).carrier
  have hS : (adjoinOneBoundedTorsion H x m hm).toUltraFinset = UltraFinset.mk S := rfl
  rw [mem_toAddSubgroup, ← mem_toUltraFinset, hS, ← UltraAddGroup.mk_rep x, UltraFinset.mem_mk_iff]
  refine (eventually_rep_nsmul_mem H x m hmx).mono fun n hmxn ↦ ?_
  dsimp only [S]
  rw [dite_eq_left hmxn]
  change x.rep n ∈ ((Finset.range m).image (fun c : ℕ ↦ c • x.rep n)) + (H.rep n).carrier
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · refine Finset.mem_add.mpr ⟨0 • x.rep n,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, rfl⟩,
      1 • x.rep n, hmxn, by simp⟩
  · refine Finset.mem_add.mpr ⟨1 • x.rep n,
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hgt, rfl⟩,
      0, (H.rep n).zero_mem', by simp⟩

private lemma card_adjoinOneBoundedTorsion_le (H : UltraAddSubgroup α G) (x : UltraAddGroup α G)
    (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ H.toAddSubgroup) :
    (adjoinOneBoundedTorsion H x m hm).toUltraFinset.card ≤
      (m : UltraNat α) * H.toUltraFinset.card := by
  classical
  conv_rhs => rw [← mk_rep H]
  rw [adjoinOneBoundedTorsion, toUltraFinset_mk, toUltraFinset_mk,
    UltraFinset.card_mk, UltraFinset.card_mk, ← Filter.Germ.natCast_def m,
    ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  refine (eventually_rep_nsmul_mem H x m hmx).mono fun n hmxn ↦ ?_
  change (if h : m • x.rep n ∈ H.rep n then
      adjoinOneFinAddSubgroup (H.rep n) (x.rep n) m hm h else H.rep n).carrier.card ≤
    m * (H.rep n).carrier.card
  rw [dite_eq_left hmxn]
  exact card_adjoinOneFinAddSubgroup_le (H.rep n) (x.rep n) m hm hmxn

/-- Internal finite supergroup obtained by adjoining finitely many elements `xs` of bounded torsion
modulo `H`. -/
noncomputable def adjoinBoundedTorsion (H : UltraAddSubgroup α G) (xs : List (UltraAddGroup α G))
    (hxs : ∀ x ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup) : UltraAddSubgroup α G :=
  match xs with
  | [] => H
  | x :: xs' =>
    let H₁ := adjoinBoundedTorsion H xs' (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
    have hx : ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup := hxs x List.mem_cons_self
    adjoinOneBoundedTorsion H₁ x hx.choose hx.choose_spec.1

theorem le_adjoinBoundedTorsion (H : UltraAddSubgroup α G) (xs : List (UltraAddGroup α G))
    (hxs : ∀ x ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup) :
    H ≤ adjoinBoundedTorsion H xs hxs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs' ih =>
    have hxs' : ∀ y ∈ xs', ∃ m : ℕ, 1 ≤ m ∧ m • y ∈ H.toAddSubgroup :=
      fun y hy ↦ hxs y (List.mem_cons_of_mem a hy)
    have ha : ∃ m : ℕ, 1 ≤ m ∧ m • a ∈ H.toAddSubgroup := hxs a List.mem_cons_self
    have hle : H ≤ adjoinBoundedTorsion H xs' hxs' := ih hxs'
    have ha' : ha.choose • a ∈ (adjoinBoundedTorsion H xs' hxs').toAddSubgroup :=
      le_iff_toAddSubgroup.mp hle ha.choose_spec.2
    exact hle.trans (le_adjoinOneBoundedTorsion _ a ha.choose ha.choose_spec.1 ha')

theorem mem_adjoinBoundedTorsion (H : UltraAddSubgroup α G) (xs : List (UltraAddGroup α G))
    (hxs : ∀ x ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup) :
    ∀ x ∈ xs, x ∈ (adjoinBoundedTorsion H xs hxs).toAddSubgroup := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons a xs' ih =>
    intro x hx
    have hxs' : ∀ y ∈ xs', ∃ m : ℕ, 1 ≤ m ∧ m • y ∈ H.toAddSubgroup :=
      fun y hy ↦ hxs y (List.mem_cons_of_mem a hy)
    have ha : ∃ m : ℕ, 1 ≤ m ∧ m • a ∈ H.toAddSubgroup := hxs a List.mem_cons_self
    have hleH : H ≤ adjoinBoundedTorsion H xs' hxs' := le_adjoinBoundedTorsion H xs' hxs'
    have ha' : ha.choose • a ∈ (adjoinBoundedTorsion H xs' hxs').toAddSubgroup :=
      le_iff_toAddSubgroup.mp hleH ha.choose_spec.2
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact mem_adjoinOneBoundedTorsion _ x ha.choose ha.choose_spec.1 ha'
    · exact le_iff_toAddSubgroup.mp
        (le_adjoinOneBoundedTorsion _ a ha.choose ha.choose_spec.1 ha') (ih hxs' x hx')

theorem exists_mul_card_adjoinBoundedTorsion (H : UltraAddSubgroup α G)
    (xs : List (UltraAddGroup α G))
    (hxs : ∀ x ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m • x ∈ H.toAddSubgroup) :
    ∃ M : ℕ, 1 ≤ M ∧
      (adjoinBoundedTorsion H xs hxs).toUltraFinset.card ≤
        (M : UltraNat α) * H.toUltraFinset.card := by
  induction xs with
  | nil => exact ⟨1, le_rfl, by simp [adjoinBoundedTorsion]⟩
  | cons a xs' ih =>
    have hxs' : ∀ y ∈ xs', ∃ m : ℕ, 1 ≤ m ∧ m • y ∈ H.toAddSubgroup :=
      fun y hy ↦ hxs y (List.mem_cons_of_mem a hy)
    obtain ⟨M', hM', hcard'⟩ := ih hxs'
    have ha : ∃ m : ℕ, 1 ≤ m ∧ m • a ∈ H.toAddSubgroup := hxs a List.mem_cons_self
    let m := ha.choose
    have hm : 1 ≤ m := ha.choose_spec.1
    have hleH : H ≤ adjoinBoundedTorsion H xs' hxs' := le_adjoinBoundedTorsion H xs' hxs'
    have ha' : m • a ∈ (adjoinBoundedTorsion H xs' hxs').toAddSubgroup :=
      le_iff_toAddSubgroup.mp hleH ha.choose_spec.2
    refine ⟨m * M', Nat.mul_pos hm hM', ?_⟩
    have h1 : (adjoinBoundedTorsion H (a :: xs') hxs).toUltraFinset.card ≤
        (m : UltraNat α) * (adjoinBoundedTorsion H xs' hxs').toUltraFinset.card :=
      card_adjoinOneBoundedTorsion_le (adjoinBoundedTorsion H xs' hxs') a m hm ha'
    calc (adjoinBoundedTorsion H (a :: xs') hxs).toUltraFinset.card
        ≤ (m : UltraNat α) * (adjoinBoundedTorsion H xs' hxs').toUltraFinset.card := h1
      _ ≤ (m : UltraNat α) * ((M' : UltraNat α) * H.toUltraFinset.card) :=
          mul_le_mul_right hcard' (m : UltraNat α)
      _ = ((m * M' : ℕ) : UltraNat α) * H.toUltraFinset.card := by
          push_cast; ring

end UltraAddSubgroup

end Papers.arxiv_1603_03068
