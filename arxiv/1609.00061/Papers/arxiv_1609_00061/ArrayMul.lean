/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, Magdalen R. C. Dobson,
   Sapna Kumari, Lawrence Wu, "Pixel Arrays: A fast and elementary method for solving nonlinear
   systems", arXiv:1609.00061v2, https://arxiv.org/abs/1609.00061. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_1609_00061.Packs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Array Multiplication, Operadic Associativity, and Classical Matrix Operations

Formalizes Section 3.3 (`\label{sec:GAM}`) of Spivak, Dobson, Kumari, and Wu
(`arXiv:1609.00061v2`), together with the algebraic operad/associativity theorem
(`\label{thm:associative}`) over arbitrary commutative semirings (and ordered semirings for
monotonicity).

## Main declarations

- `Papers.arxiv_1609_00061.WiringDiagram.arrayMul`: the generalized array multiplication formula
  `\eqref{eqn:GAM}` over any `CommSemiring β`, specialized to `BoolSemifield` via `boolArrayMul`.
- `Papers.arxiv_1609_00061.WiringDiagram.arrayMul_mono`,
  `Papers.arxiv_1609_00061.WiringDiagram.boolArrayMul_mono`: pointwise monotonicity (no false
  negatives) when `β` has a monotone addition and multiplication (such as `BoolSemifield`, `ℕ`, or
  `ℝ≥0`).
- `Papers.arxiv_1609_00061.WiringDiagram.arrayMul_linear_at`: linearity in each input array
  (part 1 of the second theorem in Section 3.3).
- `Papers.arxiv_1609_00061.WiringDiagram.graft`: nesting / operadic substitution of an inner
  family of wiring diagrams `Ψ i` into an outer wiring diagram `Φ`.
- `Papers.arxiv_1609_00061.WiringDiagram.arrayMul_graft`: generalized associativity under
  nesting of wiring diagrams (`\label{thm:associative}`).
- `Papers.arxiv_1609_00061.WiringDiagram.matMulDiagram`, `arrayMul_matMulDiagram`,
  `traceDiagram`, `arrayMul_traceDiagram`, `kroneckerDiagram`, `arrayMul_kroneckerDiagram`:
  explicit wiring diagrams realizing matrix multiplication, trace, and Kronecker product.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{eqn:GAM}`, `\label{alg:AMF}`: `WiringDiagram.arrayMul`,
    `WiringDiagram.boolArrayMul`, `WiringDiagram.boolArrayMul_eq_one_iff`.
  - `\label{thm:associative}`: `WiringDiagram.arrayMul_mono`, `WiringDiagram.graft`,
    `WiringDiagram.arrayMul_graft`.
  - Unlabeled theorem after `\eqref{eqn:GAM}` (linearity and generalization of matrix
    multiplication, trace, and Kronecker product): `WiringDiagram.arrayMul_linear_at`,
    `WiringDiagram.arrayMul_matMulDiagram`, `WiringDiagram.arrayMul_traceDiagram`,
    `WiringDiagram.arrayMul_kroneckerDiagram`.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

namespace WiringDiagram

section ArrayMul

variable {ι β : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- Generalized array multiplication formula `\eqref{eqn:GAM}` over a commutative semiring `β`:
`A'(e') = ∑_{e ∈ Entr(Λ), entrOuter e = e'} ∏ i, A_i (entrInner i e)`. -/
@[expose]
noncomputable def arrayMul [CommSemiring β] (A : ∀ i : ι, (inner i).Arr β) : outer.Arr β :=
  fun e' ↦ by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    exact ∑ e ∈ Finset.univ.filter (fun e : Φ.linkPack.Entr ↦ Φ.entrOuter e = e'),
      ∏ i : ι, A i (Φ.entrInner i e)

/-- Generalized array multiplication over the Boolean semiring `BoolSemifield`. -/
noncomputable abbrev boolArrayMul (A : ∀ i : ι, (inner i).BoolArr) : outer.BoolArr :=
  Φ.arrayMul A

end ArrayMul

section ArrayMulApply

/-- Entrywise evaluation of `arrayMul` using any `Fintype` instance on `ι`. -/
theorem arrayMul_apply {ι β : Type} [instF : Fintype ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) [CommSemiring β] [DecidableEq outer.Entr]
    (A : ∀ i : ι, (inner i).Arr β) (e' : outer.Entr) :
    Φ.arrayMul A e' =
      ∑ e ∈ Finset.univ.filter (fun e : Φ.linkPack.Entr ↦ Φ.entrOuter e = e'),
        ∏ i : ι, A i (Φ.entrInner i e) := by
  classical
  dsimp [arrayMul]
  refine Finset.sum_congr ?_ fun e _ ↦ ?_
  · ext e
    simp
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    exact congrArg (@Finset.univ ι) (Subsingleton.elim _ instF)

end ArrayMulApply

section ArrayMul

variable {ι β : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- In `BoolSemifield`, a sum over a finite set equals `1` if and only if at least one summand
equals `1`. -/
private theorem boolSemifield_sum_eq_one_iff {α : Type*} (s : Finset α)
    (f : α → BoolSemifield) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases BoolSemifield.eq_zero_or_eq_one (f a) with hfa | hfa
    · rw [hfa, zero_add, ih]
      constructor
      · rintro ⟨b, hb, hfb⟩
        exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩
      · rintro ⟨b, hb, hfb⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd (hfa.symm.trans hfb) (by decide)
        · exact ⟨b, hb', hfb⟩
    · rw [hfa]
      have h1 : (1 : BoolSemifield) + ∑ b ∈ s, f b = 1 := by
        rcases BoolSemifield.eq_zero_or_eq_one (∑ b ∈ s, f b) with hs | hs
        · rw [hs, add_zero]
        · rw [hs, BoolSemifield.one_add_one]
      rw [h1]
      exact ⟨fun _ ↦ ⟨a, Finset.mem_insert_self _ _, hfa⟩, fun _ ↦ rfl⟩

/-- In `BoolSemifield`, a finite product equals `1` if and only if every factor equals `1`. -/
private theorem boolSemifield_prod_eq_one_iff {α : Type*} (s : Finset α)
    (f : α → BoolSemifield) :
    ∏ a ∈ s, f a = 1 ↔ ∀ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases BoolSemifield.eq_zero_or_eq_one (f a) with hfa | hfa
    · rw [hfa, zero_mul]
      constructor
      · intro h0
        exact absurd h0 (by decide)
      · intro hall
        exact absurd (hfa.symm.trans (hall a (Finset.mem_insert_self _ _))) (by decide)
    · rw [hfa, one_mul, ih]
      constructor
      · intro hs b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hfa
        · exact hs b hb'
      · intro hall b hb
        exact hall b (Finset.mem_insert_of_mem hb)

/-- Boolean entry `e'` of `Φ.boolArrayMul A` is `1` if and only if there exists `e ∈ Entr(Λ)`
projecting to `e'` such that `A i (entrInner i e) = 1` for every `i`. -/
theorem boolArrayMul_eq_one_iff (A : ∀ i : ι, (inner i).BoolArr) (e' : outer.Entr) :
    Φ.boolArrayMul A e' = 1 ↔
      ∃ e : Φ.linkPack.Entr, Φ.entrOuter e = e' ∧ ∀ i : ι, A i (Φ.entrInner i e) = 1 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  dsimp [boolArrayMul, arrayMul]
  rw [boolSemifield_sum_eq_one_iff]
  constructor
  · rintro ⟨e, he, hprod⟩
    rw [Finset.mem_filter] at he
    rw [boolSemifield_prod_eq_one_iff] at hprod
    exact ⟨e, he.2, fun i ↦ hprod i (Finset.mem_univ i)⟩
  · rintro ⟨e, he, hall⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, ?_⟩
    rw [boolSemifield_prod_eq_one_iff]
    intro i _
    exact hall i

/-- Boolean entry `e'` of `Φ.boolArrayMul A` is `0` if and only if for every `e ∈ Entr(Λ)`
projecting to `e'`, some `i` has `A i (entrInner i e) = 0`. -/
theorem boolArrayMul_eq_zero_iff (A : ∀ i : ι, (inner i).BoolArr) (e' : outer.Entr) :
    Φ.boolArrayMul A e' = 0 ↔
      ∀ e : Φ.linkPack.Entr, Φ.entrOuter e = e' → ∃ i : ι, A i (Φ.entrInner i e) = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero, ne_eq, Φ.boolArrayMul_eq_one_iff]
  push Not
  constructor
  · intro h e he
    obtain ⟨i, hi⟩ := h e he
    exact ⟨i, BoolSemifield.ne_one_iff_eq_zero.mp hi⟩
  · intro h e he
    obtain ⟨i, hi⟩ := h e he
    exact ⟨i, BoolSemifield.ne_one_iff_eq_zero.mpr hi⟩

/-- Monotonicity of `arrayMul` (`thm:associative`, part 1 / "no false negatives") over any
partially ordered commutative semiring with nonnegative elements (for instance `BoolSemifield`,
`ℕ`, or `ℝ≥0`). -/
theorem arrayMul_mono [CommSemiring β] [PartialOrder β] [AddLeftMono β]
    [MulLeftMono β] [ZeroLEOneClass β]
    {A B : ∀ i : ι, (inner i).Arr β}
    (hnonneg : ∀ i e, 0 ≤ A i e)
    (hle : ∀ i e, A i e ≤ B i e) :
    ∀ e', Φ.arrayMul A e' ≤ Φ.arrayMul B e' := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro e'
  dsimp [arrayMul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hprod_nonneg : ∀ s : Finset ι, 0 ≤ ∏ j ∈ s, A j (Φ.entrInner j e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j t hj iht =>
      rw [Finset.prod_insert hj]
      exact mul_nonneg (hnonneg j _) iht
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hle i _) ih (hprod_nonneg s) (le_trans (hnonneg i _) (hle i _))

/-- Monotonicity of `boolArrayMul` ("no false negatives"): increasing any entries of the input
arrays can only increase the output array. -/
theorem boolArrayMul_mono {A B : ∀ i : ι, (inner i).BoolArr}
    (hle : ∀ i e, A i e ≤ B i e) :
    ∀ e', Φ.boolArrayMul A e' ≤ Φ.boolArrayMul B e' :=
  Φ.arrayMul_mono (fun _ _ ↦ bot_le) hle

/-- Linearity of `arrayMul` in a chosen slot `i₀` (Theorem 3.3, part 1):
`arrayMul(c • M + N at i₀) = c • arrayMul(M) + arrayMul(N)`. -/
theorem arrayMul_linear_at [CommSemiring β] [DecidableEq ι] (i₀ : ι) (c : β)
    (M N : (inner i₀).Arr β) (A : ∀ i : ι, (inner i).Arr β) :
    Φ.arrayMul (Function.update A i₀ (fun e ↦ c * M e + N e)) =
      fun e' ↦ c * Φ.arrayMul (Function.update A i₀ M) e' +
        Φ.arrayMul (Function.update A i₀ N) e' := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  funext e'
  dsimp [arrayMul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hprod : ∀ (X : (inner i₀).Arr β),
      ∏ i : ι, Function.update A i₀ X i (Φ.entrInner i e) =
        X (Φ.entrInner i₀ e) *
          ∏ i ∈ Finset.univ.erase i₀, A i (Φ.entrInner i e) := by
    intro X
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod _, hprod M, hprod N]
  ring

end ArrayMul

section OperadicAssociativity

/-- Generating relation for the pushout of link sets `Φ.Link ⊔ (Σ i, (Ψ i).Link)` along the
shared intermediate ports `Σ i, (inner i).Port`:
`inl (Φ.mapInner i q) ~ inr ⟨i, (Ψ i).mapOuter q⟩`. -/
inductive GraftStep
    {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    {sub : ∀ i : ι, κ i → Pack} {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (Ψ : ∀ i : ι, WiringDiagram (sub i) (inner i)) :
    Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → Prop
  | /-- Identify `Φ.mapInner i q` with `(Ψ i).mapOuter q` across intermediate port `q`. -/
    attach (i : ι) (q : (inner i).Port) :
      GraftStep Φ Ψ (Sum.inl (Φ.mapInner i q)) (Sum.inr ⟨i, (Ψ i).mapOuter q⟩)

variable {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
variable {sub : ∀ i : ι, κ i → Pack} {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)
variable (Ψ : ∀ i : ι, WiringDiagram (sub i) (inner i))

/-- Equivalence relation generated by `GraftStep Φ Ψ` on `Φ.Link ⊕ (Σ i, (Ψ i).Link)`. -/
@[expose] def graftEqv :
    Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → Prop :=
  Relation.EqvGen (GraftStep Φ Ψ)

/-- Setoid generated by `GraftStep Φ Ψ` on `Φ.Link ⊕ (Σ i, (Ψ i).Link)`. -/
@[expose] def graftSetoid : Setoid (Φ.Link ⊕ (Σ i : ι, (Ψ i).Link)) :=
  Relation.EqvGen.setoid (GraftStep Φ Ψ)

/-- Lower bound function before quotienting in `graft`. -/
@[expose] def graftLinkLoRaw : Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → ℝ
  | Sum.inl ℓ => Φ.linkLo ℓ
  | Sum.inr ⟨i, ℓ⟩ => (Ψ i).linkLo ℓ

/-- Upper bound function before quotienting in `graft`. -/
@[expose] def graftLinkHiRaw : Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → ℝ
  | Sum.inl ℓ => Φ.linkHi ℓ
  | Sum.inr ⟨i, ℓ⟩ => (Ψ i).linkHi ℓ

/-- Resolution function before quotienting in `graft`. -/
@[expose] def graftLinkResRaw : Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → ℕ
  | Sum.inl ℓ => Φ.linkRes ℓ
  | Sum.inr ⟨i, ℓ⟩ => (Ψ i).linkRes ℓ

theorem graftLinkLoRaw_eq {x y} (h : (graftSetoid Φ Ψ).r x y) :
    graftLinkLoRaw Φ Ψ x = graftLinkLoRaw Φ Ψ y := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | attach i q =>
      simp [graftLinkLoRaw, Φ.linkLo_inner, (Ψ i).linkLo_outer]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem graftLinkHiRaw_eq {x y} (h : (graftSetoid Φ Ψ).r x y) :
    graftLinkHiRaw Φ Ψ x = graftLinkHiRaw Φ Ψ y := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | attach i q =>
      simp [graftLinkHiRaw, Φ.linkHi_inner, (Ψ i).linkHi_outer]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem graftLinkResRaw_eq {x y} (h : (graftSetoid Φ Ψ).r x y) :
    graftLinkResRaw Φ Ψ x = graftLinkResRaw Φ Ψ y := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | attach i q =>
      simp [graftLinkResRaw, Φ.linkRes_inner, (Ψ i).linkRes_outer]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Operadic grafting (nesting composition) `Φ.graft Ψ : (Σ i, κ i) → outer` of inner wiring
diagrams `Ψ i : sub i ⟶ inner i` into `Φ : inner ⟶ outer`. Its link set is the pushout of
`Φ.Link` and `Σ i, (Ψ i).Link` along the shared intermediate ports `Σ i, (inner i).Port`. -/
@[expose] def graft : WiringDiagram (fun p : Σ i, κ i ↦ sub p.1 p.2) outer where
  Link := Quotient (graftSetoid Φ Ψ)
  finiteLink := Quotient.finite (graftSetoid Φ Ψ)
  mapInner p q := Quotient.mk (graftSetoid Φ Ψ) (Sum.inr ⟨p.1, (Ψ p.1).mapInner p.2 q⟩)
  mapOuter p := Quotient.mk (graftSetoid Φ Ψ) (Sum.inl (Φ.mapOuter p))
  surj_inner c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rcases x with ℓ | ⟨i, ℓ⟩
    · obtain ⟨⟨i, q⟩, hq⟩ := Φ.surj_inner ℓ
      dsimp at hq
      obtain ⟨⟨j, r⟩, hj⟩ := (Ψ i).surj_inner ((Ψ i).mapOuter q)
      dsimp at hj
      refine ⟨⟨⟨i, j⟩, r⟩, Quotient.sound ?_⟩
      change Relation.EqvGen (GraftStep Φ Ψ)
        (Sum.inr ⟨i, (Ψ i).mapInner j r⟩) (Sum.inl ℓ)
      rw [hj, ← hq]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (GraftStep.attach i q))
    · obtain ⟨⟨j, r⟩, rfl⟩ := (Ψ i).surj_inner ℓ
      exact ⟨⟨⟨i, j⟩, r⟩, rfl⟩
  linkLo := Quotient.lift (graftLinkLoRaw Φ Ψ) (fun _ _ h ↦ graftLinkLoRaw_eq Φ Ψ h)
  linkHi := Quotient.lift (graftLinkHiRaw Φ Ψ) (fun _ _ h ↦ graftLinkHiRaw_eq Φ Ψ h)
  linkRes := Quotient.lift (graftLinkResRaw Φ Ψ) (fun _ _ h ↦ graftLinkResRaw_eq Φ Ψ h)
  linkLo_inner p q := by
    change graftLinkLoRaw Φ Ψ (Sum.inr ⟨p.1, (Ψ p.1).mapInner p.2 q⟩) = (sub p.1 p.2).lo q
    exact (Ψ p.1).linkLo_inner p.2 q
  linkLo_outer p := by
    change graftLinkLoRaw Φ Ψ (Sum.inl (Φ.mapOuter p)) = outer.lo p
    exact Φ.linkLo_outer p
  linkHi_inner p q := by
    change graftLinkHiRaw Φ Ψ (Sum.inr ⟨p.1, (Ψ p.1).mapInner p.2 q⟩) = (sub p.1 p.2).hi q
    exact (Ψ p.1).linkHi_inner p.2 q
  linkHi_outer p := by
    change graftLinkHiRaw Φ Ψ (Sum.inl (Φ.mapOuter p)) = outer.hi p
    exact Φ.linkHi_outer p
  linkRes_inner p q := by
    change graftLinkResRaw Φ Ψ (Sum.inr ⟨p.1, (Ψ p.1).mapInner p.2 q⟩) = (sub p.1 p.2).res q
    exact (Ψ p.1).linkRes_inner p.2 q
  linkRes_outer p := by
    change graftLinkResRaw Φ Ψ (Sum.inl (Φ.mapOuter p)) = outer.res p
    exact Φ.linkRes_outer p

private theorem graft_linkRes_inl (ℓ : Φ.Link) :
    (Φ.graft Ψ).linkPack.res (Quotient.mk (graftSetoid Φ Ψ) (Sum.inl ℓ)) = Φ.linkRes ℓ :=
  rfl

private theorem graft_linkRes_inr (i : ι) (ℓ : (Ψ i).Link) :
    (Φ.graft Ψ).linkPack.res (Quotient.mk (graftSetoid Φ Ψ) (Sum.inr ⟨i, ℓ⟩)) =
      (Ψ i).linkRes ℓ :=
  rfl

private def graftRawVal
    (p : {p : Φ.linkPack.Entr × (∀ i : ι, (Ψ i).linkPack.Entr) //
      ∀ i : ι, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1}) :
    Φ.Link ⊕ (Σ i : ι, (Ψ i).Link) → ℕ
  | Sum.inl ℓ => (p.1.1 ℓ).val
  | Sum.inr ⟨i, ℓ⟩ => (p.1.2 i ℓ).val

private theorem graftRawVal_eq
    (p : {p : Φ.linkPack.Entr × (∀ i : ι, (Ψ i).linkPack.Entr) //
      ∀ i : ι, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1})
    {a b : Φ.Link ⊕ (Σ i : ι, (Ψ i).Link)} (hab : Relation.EqvGen (GraftStep Φ Ψ) a b) :
    graftRawVal Φ Ψ p a = graftRawVal Φ Ψ p b := by
  induction hab with
  | rel _ _ hstep =>
    cases hstep with
    | attach i q =>
      have hcompat := congrArg (fun f ↦ (f q).val) (p.2 i)
      exact hcompat.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem graftRawVal_lt
    (p : {p : Φ.linkPack.Entr × (∀ i : ι, (Ψ i).linkPack.Entr) //
      ∀ i : ι, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1})
    (x : Φ.Link ⊕ (Σ i : ι, (Ψ i).Link)) :
    graftRawVal Φ Ψ p x < graftLinkResRaw Φ Ψ x := by
  rcases x with ℓ | ⟨i, ℓ⟩
  · exact (p.1.1 ℓ).isLt
  · exact (p.1.2 i ℓ).isLt

/-- An entry `e : (Φ.graft Ψ).linkPack.Entr` pulls back to a compatible tuple consisting of
an entry `e₀ : Φ.linkPack.Entr` and entries `eᵢ : (Ψ i).linkPack.Entr` satisfying
`(Ψ i).entrOuter eᵢ = Φ.entrInner i e₀` for all `i`. -/
private noncomputable def graftEntrEquiv :
    (Φ.graft Ψ).linkPack.Entr ≃
      {p : Φ.linkPack.Entr × (∀ i : ι, (Ψ i).linkPack.Entr) //
        ∀ i : ι, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1} where
  toFun e :=
    ⟨(fun ℓ ↦ Fin.cast (graft_linkRes_inl Φ Ψ ℓ) (e (Quotient.mk (graftSetoid Φ Ψ) (Sum.inl ℓ))),
      fun i ℓ ↦ Fin.cast (graft_linkRes_inr Φ Ψ i ℓ)
        (e (Quotient.mk (graftSetoid Φ Ψ) (Sum.inr ⟨i, ℓ⟩)))), by
      intro i
      funext q
      apply Fin.ext
      dsimp [entrOuter, entrInner]
      have hq : Quotient.mk (graftSetoid Φ Ψ) (Sum.inl (Φ.mapInner i q)) =
          Quotient.mk (graftSetoid Φ Ψ) (Sum.inr ⟨i, (Ψ i).mapOuter q⟩) :=
        Quotient.sound (Relation.EqvGen.rel _ _ (GraftStep.attach i q))
      change (e (Quotient.mk (graftSetoid Φ Ψ) (Sum.inr ⟨i, (Ψ i).mapOuter q⟩))).val =
          (e (Quotient.mk (graftSetoid Φ Ψ) (Sum.inl (Φ.mapInner i q)))).val
      rw [hq]⟩
  invFun p c :=
    ⟨Quotient.lift (graftRawVal Φ Ψ p) (fun _ _ h ↦ graftRawVal_eq Φ Ψ p h) c,
      Quotient.inductionOn c (graftRawVal_lt Φ Ψ p)⟩
  left_inv e := by
    funext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rcases x with ℓ | ⟨i, ℓ⟩ <;>
      · apply Fin.ext
        rfl
  right_inv p := by
    apply Subtype.ext
    ext1
    · funext ℓ
      apply Fin.ext
      rfl
    · funext i ℓ
      apply Fin.ext
      rfl

/-- Generalized associativity of array multiplication under operadic grafting
(`\label{thm:associative}`):
`arrayMul (Φ.graft Ψ) A = arrayMul Φ (fun i ↦ arrayMul (Ψ i) (fun j ↦ A ⟨i, j⟩))`. -/
theorem arrayMul_graft {β : Type} [CommSemiring β]
    (A : ∀ p : Σ i : ι, κ i, (sub p.1 p.2).Arr β) :
    (Φ.graft Ψ).arrayMul A =
      Φ.arrayMul (fun i ↦ (Ψ i).arrayMul (fun j ↦ A ⟨i, j⟩)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  funext e'
  dsimp [arrayMul]
  have hL :
      ∑ e ∈ Finset.univ.filter (fun e : (Φ.graft Ψ).linkPack.Entr ↦
          (Φ.graft Ψ).entrOuter e = e'),
        ∏ p ∈ (@Finset.univ (Σ i, κ i) (Fintype.ofFinite (Σ i, κ i))),
          A p ((Φ.graft Ψ).entrInner p e) =
      ∑ p ∈ Finset.univ.filter (fun p :
          {p : Φ.linkPack.Entr × (∀ i, (Ψ i).linkPack.Entr) //
            ∀ i, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1} ↦
          Φ.entrOuter p.1.1 = e'),
        ∏ i : ι, ∏ j : κ i, A ⟨i, j⟩ ((Ψ i).entrInner j (p.1.2 i)) := by
    refine Finset.sum_bij (fun e _ ↦ Φ.graftEntrEquiv Ψ e) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      funext q
      apply Fin.ext
      exact congrArg (fun f ↦ (f q).val) he.2
    · intro e₁ _ e₂ _ h
      exact (Φ.graftEntrEquiv Ψ).injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨(Φ.graftEntrEquiv Ψ).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (Φ.graftEntrEquiv Ψ).apply_symm_apply p⟩
      funext q
      apply Fin.ext
      exact congrArg (fun f ↦ (f q).val) hp.2
    · intro e _
      have huniv : (@Finset.univ (Σ i, κ i) (Fintype.ofFinite (Σ i, κ i))) =
          Finset.univ.sigma (fun _ : ι ↦ Finset.univ) := by
        ext ⟨i, j⟩
        simp
      rw [huniv, Finset.prod_sigma]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
  have hSigma :
      ∑ e ∈ Finset.univ.filter (fun e : (Φ.graft Ψ).linkPack.Entr ↦
          (Φ.graft Ψ).entrOuter e = e'),
        ∏ p ∈ (@Finset.univ (Σ i, κ i) (Fintype.ofFinite (Σ i, κ i))),
          A p ((Φ.graft Ψ).entrInner p e) =
      ∑ p ∈ Finset.univ.filter (fun p :
          {p : Φ.linkPack.Entr × (∀ i, (Ψ i).linkPack.Entr) //
            ∀ i, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1} ↦
          Φ.entrOuter p.1.1 = e'),
        ∏ i : ι, ∏ j : κ i, A ⟨i, j⟩ ((Ψ i).entrInner j (p.1.2 i)) := hL
  rw [hL]
  have hM :
      ∑ p ∈ Finset.univ.filter (fun p :
          {p : Φ.linkPack.Entr × (∀ i, (Ψ i).linkPack.Entr) //
            ∀ i, (Ψ i).entrOuter (p.2 i) = Φ.entrInner i p.1} ↦
          Φ.entrOuter p.1.1 = e'),
        ∏ i : ι, ∏ j : κ i, A ⟨i, j⟩ ((Ψ i).entrInner j (p.1.2 i)) =
      ∑ x ∈ Finset.univ.filter (fun e₀ : Φ.linkPack.Entr ↦ Φ.entrOuter e₀ = e'),
        ∑ f ∈ Finset.univ.pi (fun i : ι ↦
            Finset.univ.filter (fun eᵢ : (Ψ i).linkPack.Entr ↦
              (Ψ i).entrOuter eᵢ = Φ.entrInner i x)),
          ∏ i : ι, ∏ j : κ i, A ⟨i, j⟩ ((Ψ i).entrInner j (f i (Finset.mem_univ i))) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1, fun i _ ↦ p.1.2 i⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, ?_⟩
      rw [Finset.mem_pi]
      intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2 i⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1.1 = p₂.1.1 := congrArg Sigma.fst h
      have h2 : ∀ i, p₁.1.2 i = p₂.1.2 i := fun i ↦ by
        have hs : (fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ p₁.1.2 j) ≍
            (fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ p₂.1.2 j) :=
          (Sigma.ext_iff.mp h).2
        have hp' := eq_of_heq hs
        exact congrFun (congrFun hp' i) (Finset.mem_univ i)
      apply Subtype.ext
      ext1
      · exact h1
      · funext i
        exact h2 i
    · rintro ⟨e₀, eVec⟩ hq
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_pi] at hq
      refine ⟨⟨(e₀, fun i ↦ eVec i (Finset.mem_univ i)), fun i ↦ ?_⟩, ?_, rfl⟩
      · exact (Finset.mem_filter.mp (hq.2 i (Finset.mem_univ i))).2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.2⟩
    · intro p _
      rfl
  rw [hM]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (Finset.prod_attach (Finset.univ : Finset ι)
    (fun i ↦ ∏ j : κ i, A ⟨i, j⟩ ((Ψ i).entrInner j (f i (Finset.mem_univ i))))).symm

end OperadicAssociativity

section AlgorithmOne

/-- Explicit imperative-style fold implementation of Algorithm 1 (`\label{alg:AMF}`) iterating over
lists of link entries `Entr(Λ)` and inner pack indices `ι`. -/
@[expose] noncomputable def arrayMulAlg {ι β : Type} [Finite ι] [CommSemiring β]
    {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (enumι : List ι) (enumE : List Φ.linkPack.Entr)
    (A : ∀ i : ι, (inner i).Arr β) : outer.Arr β := by
  classical
  exact enumE.foldl (fun acc e ↦
    let ae : β := enumι.foldl (fun a i ↦ a * A i (Φ.entrInner i e)) 1
    fun e' ↦ if Φ.entrOuter e = e' then acc e' + ae else acc e') (fun _ ↦ 0)

private theorem list_foldl_mul_acc {α β : Type*} [CommSemiring β] (f : α → β)
    (l : List α) (a : β) :
    l.foldl (fun acc x ↦ acc * f x) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    ring

private theorem foldl_algStep_apply {ι β : Type} [Finite ι] [CommSemiring β]
    {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (enumι : List ι) (enumE : List Φ.linkPack.Entr)
    (A : ∀ i : ι, (inner i).Arr β) (acc : outer.Arr β) (e' : outer.Entr) :
    enumE.foldl (fun acc e ↦
        let ae : β := enumι.foldl (fun a i ↦ a * A i (Φ.entrInner i e)) 1
        fun e'' ↦ if Φ.entrOuter e = e'' then acc e'' + ae else acc e'') acc e' =
      acc e' + (enumE.map (fun e ↦
        if Φ.entrOuter e = e' then enumι.foldl (fun a i ↦ a * A i (Φ.entrInner i e)) 1
        else 0)).sum := by
  classical
  induction enumE generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    split_ifs with h <;> ring

/-- Equivalence between Algorithm 1 (`\label{alg:AMF}`) on any duplicate-free exhaustive listings of
`ι` and `Entr(Λ)` and the generalized array multiplication formula `\eqref{eqn:GAM}`. -/
theorem arrayMulAlg_eq_arrayMul {ι β : Type} [Finite ι] [CommSemiring β]
    {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) {enumι : List ι} {enumE : List Φ.linkPack.Entr}
    (hι_nd : enumι.Nodup) (hι_mem : ∀ i : ι, i ∈ enumι)
    (hE_nd : enumE.Nodup) (hE_mem : ∀ e : Φ.linkPack.Entr, e ∈ enumE)
    (A : ∀ i : ι, (inner i).Arr β) :
    Φ.arrayMulAlg enumι enumE A = Φ.arrayMul A := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  funext e'
  unfold arrayMulAlg
  rw [foldl_algStep_apply, zero_add]
  have hterm : ∀ e : Φ.linkPack.Entr,
      enumι.foldl (fun a i ↦ a * A i (Φ.entrInner i e)) 1 =
        ∏ i : ι, A i (Φ.entrInner i e) := by
    intro e
    rw [list_foldl_mul_acc, one_mul]
    have htoFinset : enumι.toFinset = (Finset.univ : Finset ι) := by
      ext i
      simp [hι_mem i]
    rw [← htoFinset, ← List.prod_toFinset _ hι_nd]
  simp_rw [hterm]
  have hsum : (enumE.map (fun e ↦
      if Φ.entrOuter e = e' then ∏ i : ι, A i (Φ.entrInner i e) else 0)).sum =
      ∑ e ∈ enumE.toFinset,
        if Φ.entrOuter e = e' then ∏ i : ι, A i (Φ.entrInner i e) else 0 :=
    (List.sum_toFinset _ hE_nd).symm
  rw [hsum]
  have hEuniv : enumE.toFinset = (Finset.univ : Finset Φ.linkPack.Entr) := by
    ext e
    simp [hE_mem e]
  rw [hEuniv, ← Finset.sum_filter]
  rfl

end AlgorithmOne

section MatrixOperations

/-- Helper builder for a 2-port rectangular matrix pack `Fin 2` with identical bounds on rows and
columns and prescribed resolutions `(m, n)`. -/
@[expose]
def matPack (lo hi : ℝ) (hle : lo ≤ hi) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Pack where
  Port := Fin 2
  lo := fun _ ↦ lo
  hi := fun _ ↦ hi
  lo_le_hi := fun _ ↦ hle
  res := fun q ↦ match q with | 0 => m | 1 => n
  two_le_res i := by fin_cases i <;> assumption

/-- Convert a matrix `M : Matrix (Fin m) (Fin n) β` into an array on `matPack lo hi hle m n`. -/
@[expose]
def arrOfMatrix {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n} {β : Type}
    (M : Matrix (Fin m) (Fin n) β) : (matPack lo hi hle m n hm hn).Arr β :=
  fun e ↦ M (e (0 : Fin 2)) (e (1 : Fin 2))

/-- Canonical `matPack` entry determined by matrix indices `(i, j)`. -/
@[expose] def matEntr {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}
    (i : Fin m) (j : Fin n) : (matPack lo hi hle m n hm hn).Entr :=
  fun q : Fin 2 ↦ match q with | 0 => i | 1 => j

/-- Convert an array on `matPack lo hi hle m n` back into a `Matrix (Fin m) (Fin n) β`. -/
@[expose]
def matrixOfArr {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n} {β : Type}
    (A : (matPack lo hi hle m n hm hn).Arr β) : Matrix (Fin m) (Fin n) β :=
  Matrix.of fun i j ↦ A (matEntr (hle := hle) (hm := hm) (hn := hn) i j)

@[simp, grind =]
theorem matrixOfArr_apply {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}
    {β : Type} (A : (matPack lo hi hle m n hm hn).Arr β) (i : Fin m) (j : Fin n) :
    matrixOfArr A i j = A (matEntr (hle := hle) (hm := hm) (hn := hn) i j) := rfl

@[simp, grind =]
theorem matrixOfArr_arrOfMatrix {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}
    {β : Type} (M : Matrix (Fin m) (Fin n) β) :
    matrixOfArr (arrOfMatrix (hle := hle) (hm := hm) (hn := hn) M) = M := by
  ext i j
  simp [matrixOfArr_apply, arrOfMatrix, matEntr]

/-- Series wiring diagram for matrix multiplication `(m × n) * (n × p) → (m × p)` from
`\eqref{dia:series_parallel}` (left diagram). -/
@[expose] def matMulDiagram (lo hi : ℝ) (hle : lo ≤ hi) (m n p : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    WiringDiagram
      (fun i : Fin 2 ↦ match i with
        | 0 => matPack lo hi hle m n hm hn
        | 1 => matPack lo hi hle n p hn hp)
      (matPack lo hi hle m p hm hp) where
  Link := Fin 3
  mapInner i := match i with
    | 0 => fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 1
    | 1 => fun q : Fin 2 ↦ match q with | 0 => 1 | 1 => 2
  mapOuter := fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 2
  surj_inner ℓ := by
    fin_cases ℓ
    · exact ⟨⟨0, (0 : Fin 2)⟩, rfl⟩
    · exact ⟨⟨0, (1 : Fin 2)⟩, rfl⟩
    · exact ⟨⟨1, (1 : Fin 2)⟩, rfl⟩
  linkLo _ := lo
  linkHi _ := hi
  linkRes ℓ := match ℓ with | 0 => m | 1 => n | 2 => p
  linkLo_inner i := by
    fin_cases i <;> intro _ <;> rfl
  linkLo_outer _ := rfl
  linkHi_inner i := by
    fin_cases i <;> intro _ <;> rfl
  linkHi_outer _ := rfl
  linkRes_inner i := by
    fin_cases i
    · intro (q : Fin 2)
      fin_cases q <;> rfl
    · intro (q : Fin 2)
      fin_cases q <;> rfl
  linkRes_outer := by
    intro (q : Fin 2)
    fin_cases q <;> rfl

/-- Generalized array multiplication along `matMulDiagram` recovers standard matrix multiplication
`M * N`. -/
theorem arrayMul_matMulDiagram {lo hi : ℝ} {hle : lo ≤ hi} {m n p : ℕ}
    {hm : 2 ≤ m} {hn : 2 ≤ n} {hp : 2 ≤ p} {β : Type} [CommSemiring β]
    (M : Matrix (Fin m) (Fin n) β) (N : Matrix (Fin n) (Fin p) β) :
    matrixOfArr
        ((matMulDiagram lo hi hle m n p hm hn hp).arrayMul
          (fun i ↦ match i with
            | 0 => arrOfMatrix (hle := hle) (hm := hm) (hn := hn) M
            | 1 => arrOfMatrix (hle := hle) (hm := hn) (hn := hp) N)) =
      M * N := by
  classical
  ext i k
  rw [matrixOfArr_apply]
  rw [(matMulDiagram lo hi hle m n p hm hn hp).arrayMul_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_bij (fun e _ ↦ Fin.cast rfl (e (1 : Fin 3))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ h1
    rw [Finset.mem_filter] at he₁ he₂
    have h0 : (e₁ (0 : Fin 3)).val = (e₂ (0 : Fin 3)).val := by
      have h := congrArg (fun f ↦ (f (0 : Fin 2)).val) (he₁.2.trans he₂.2.symm)
      exact h
    have h2 : (e₁ (2 : Fin 3)).val = (e₂ (2 : Fin 3)).val := by
      have h := congrArg (fun f ↦ (f (1 : Fin 2)).val) (he₁.2.trans he₂.2.symm)
      exact h
    funext (t : Fin 3)
    fin_cases t
    · exact Fin.ext h0
    · exact Fin.ext (congrArg Fin.val h1)
    · exact Fin.ext h2
  · intro j _
    let e : (matMulDiagram lo hi hle m n p hm hn hp).linkPack.Entr := fun (t : Fin 3) ↦
      match t with
      | 0 => i
      | 1 => j
      | 2 => k
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · funext (q : Fin 2)
      fin_cases q <;> rfl
    · exact Fin.ext rfl
  · intro e he
    rw [Finset.mem_filter] at he
    have hi_eq : (e (0 : Fin 3)).val = i.val := by
      have h := congrArg (fun f ↦ (f (0 : Fin 2)).val) he.2
      exact h
    have hk_eq : (e (2 : Fin 3)).val = k.val := by
      have h := congrArg (fun f ↦ (f (1 : Fin 2)).val) he.2
      exact h
    rw [Fin.prod_univ_two]
    change arrOfMatrix M ((matMulDiagram lo hi hle m n p hm hn hp).entrInner 0 e) *
        arrOfMatrix N ((matMulDiagram lo hi hle m n p hm hn hp).entrInner 1 e) =
      M i (Fin.cast rfl (e (1 : Fin 3))) * N (Fin.cast rfl (e (1 : Fin 3))) k
    dsimp [arrOfMatrix]
    have hM0 : (matMulDiagram lo hi hle m n p hm hn hp).entrInner 0 e (0 : Fin 2) = i :=
      Fin.ext hi_eq
    have hM1 : (matMulDiagram lo hi hle m n p hm hn hp).entrInner 0 e (1 : Fin 2) =
        Fin.cast rfl (e (1 : Fin 3)) := Fin.ext rfl
    have hN0 : (matMulDiagram lo hi hle m n p hm hn hp).entrInner 1 e (0 : Fin 2) =
        Fin.cast rfl (e (1 : Fin 3)) := Fin.ext rfl
    have hN1 : (matMulDiagram lo hi hle m n p hm hn hp).entrInner 1 e (1 : Fin 2) = k :=
      Fin.ext hk_eq
    rw [hM0, hM1, hN0, hN1]
    rfl

/-- Feedback-loop wiring diagram for the matrix trace `Tr : (n × n) → ∅` from
`\eqref{dia:series_parallel}` (middle diagram). -/
@[expose] def traceDiagram (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    WiringDiagram (fun _ : Fin 1 ↦ matPack lo hi hle n n hn hn) Pack.empty where
  Link := Fin 1
  mapInner _ _ := 0
  mapOuter q := q.elim
  surj_inner ℓ := by
    fin_cases ℓ
    exact ⟨⟨0, (0 : Fin 2)⟩, rfl⟩
  linkLo _ := lo
  linkHi _ := hi
  linkRes _ := n
  linkLo_inner _ _ := rfl
  linkLo_outer q := q.elim
  linkHi_inner _ _ := rfl
  linkHi_outer q := q.elim
  linkRes_inner _ := by
    intro (q : Fin 2)
    fin_cases q <;> rfl
  linkRes_outer q := q.elim

/-- Generalized array multiplication along `traceDiagram` recovers `Matrix.trace P`. -/
theorem arrayMul_traceDiagram {lo hi : ℝ} {hle : lo ≤ hi} {n : ℕ} {hn : 2 ≤ n}
    {β : Type} [CommSemiring β] (P : Matrix (Fin n) (Fin n) β) :
    Pack.arrEmptyEquiv β
        ((traceDiagram lo hi hle n hn).arrayMul
          (fun _ ↦ arrOfMatrix (hle := hle) (hm := hn) (hn := hn) P)) =
      Matrix.trace P := by
  classical
  rw [Pack.arrEmptyEquiv_apply, (traceDiagram lo hi hle n hn).arrayMul_apply]
  rw [Matrix.trace]
  refine Finset.sum_bij (fun e _ ↦ Fin.cast rfl (e (0 : Fin 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ _ e₂ _ h
    funext (t : Fin 1)
    fin_cases t
    exact Fin.ext (congrArg Fin.val h)
  · intro i _
    refine ⟨fun _ ↦ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    funext p
    exact p.elim
  · intro e _
    simp [arrOfMatrix]
    rfl

/-- Pack of dimensions `(m₁ × m₂, n₁ × n₂)` represented as `Fin 4` ports ordered
`(m₁, m₂, n₁, n₂)` for the Kronecker product wiring diagram. -/
@[expose] def kronOuterPack (lo hi : ℝ) (hle : lo ≤ hi) (m₁ n₁ m₂ n₂ : ℕ)
    (hm₁ : 2 ≤ m₁) (hn₁ : 2 ≤ n₁) (hm₂ : 2 ≤ m₂) (hn₂ : 2 ≤ n₂) : Pack where
  Port := Fin 4
  lo := fun _ ↦ lo
  hi := fun _ ↦ hi
  lo_le_hi := fun _ ↦ hle
  res q := match q with | 0 => m₁ | 1 => m₂ | 2 => n₁ | 3 => n₂
  two_le_res i := by fin_cases i <;> assumption

/-- Canonical outer entry of `kronOuterPack` corresponding to row pair `i` and column pair `j`. -/
@[expose] def kronEntr {lo hi : ℝ} {hle : lo ≤ hi} {m₁ n₁ m₂ n₂ : ℕ}
    {hm₁ : 2 ≤ m₁} {hn₁ : 2 ≤ n₁} {hm₂ : 2 ≤ m₂} {hn₂ : 2 ≤ n₂}
    (i : Fin m₁ × Fin m₂) (j : Fin n₁ × Fin n₂) :
    (kronOuterPack lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).Entr :=
  fun q : Fin 4 ↦ match q with
    | 0 => i.1
    | 1 => i.2
    | 2 => j.1
    | 3 => j.2

/-- Parallel wiring diagram for the Kronecker product `M₁ ⊗ₖ M₂` from
`\eqref{dia:series_parallel}` (right diagram). -/
@[expose] def kroneckerDiagram (lo hi : ℝ) (hle : lo ≤ hi) (m₁ n₁ m₂ n₂ : ℕ)
    (hm₁ : 2 ≤ m₁) (hn₁ : 2 ≤ n₁) (hm₂ : 2 ≤ m₂) (hn₂ : 2 ≤ n₂) :
    WiringDiagram
      (fun i : Fin 2 ↦ match i with
        | 0 => matPack lo hi hle m₁ n₁ hm₁ hn₁
        | 1 => matPack lo hi hle m₂ n₂ hm₂ hn₂)
      (kronOuterPack lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂) where
  Link := Fin 4
  mapInner i := match i with
    | 0 => fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 2
    | 1 => fun q : Fin 2 ↦ match q with | 0 => 1 | 1 => 3
  mapOuter := fun q : Fin 4 ↦ q
  surj_inner ℓ := by
    fin_cases ℓ
    · exact ⟨⟨0, (0 : Fin 2)⟩, rfl⟩
    · exact ⟨⟨1, (0 : Fin 2)⟩, rfl⟩
    · exact ⟨⟨0, (1 : Fin 2)⟩, rfl⟩
    · exact ⟨⟨1, (1 : Fin 2)⟩, rfl⟩
  linkLo _ := lo
  linkHi _ := hi
  linkRes ℓ := match ℓ with | 0 => m₁ | 1 => m₂ | 2 => n₁ | 3 => n₂
  linkLo_inner i := by
    fin_cases i <;> intro _ <;> rfl
  linkLo_outer _ := rfl
  linkHi_inner i := by
    fin_cases i <;> intro _ <;> rfl
  linkHi_outer _ := rfl
  linkRes_inner i := by
    fin_cases i
    · intro (q : Fin 2)
      fin_cases q <;> rfl
    · intro (q : Fin 2)
      fin_cases q <;> rfl
  linkRes_outer := by
    intro (q : Fin 4)
    fin_cases q <;> rfl

/-- Generalized array multiplication along `kroneckerDiagram` recovers the Kronecker product
`M₁ ⊗ₖ M₂` (entry `(i₁, i₂), (j₁, j₂)` equals `M₁ i₁ j₁ * M₂ i₂ j₂`). -/
theorem arrayMul_kroneckerDiagram {lo hi : ℝ} {hle : lo ≤ hi} {m₁ n₁ m₂ n₂ : ℕ}
    {hm₁ : 2 ≤ m₁} {hn₁ : 2 ≤ n₁} {hm₂ : 2 ≤ m₂} {hn₂ : 2 ≤ n₂}
    {β : Type} [CommSemiring β]
    (M₁ : Matrix (Fin m₁) (Fin n₁) β) (M₂ : Matrix (Fin m₂) (Fin n₂) β)
    (i : Fin m₁ × Fin m₂) (j : Fin n₁ × Fin n₂) :
    ((kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).arrayMul
        (fun idx ↦ match idx with
          | 0 => arrOfMatrix (hle := hle) (hm := hm₁) (hn := hn₁) M₁
          | 1 => arrOfMatrix (hle := hle) (hm := hm₂) (hn := hn₂) M₂))
        (kronEntr (hle := hle) (hm₁ := hm₁) (hn₁ := hn₁) (hm₂ := hm₂) (hn₂ := hn₂) i j) =
      Matrix.kroneckerMap (· * ·) M₁ M₂ i j := by
  classical
  rw [(kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).arrayMul_apply]
  let e₀ : (kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).linkPack.Entr :=
    fun (q : Fin 4) ↦ match q with
      | 0 => i.1
      | 1 => i.2
      | 2 => j.1
      | 3 => j.2
  have huniq : Finset.univ.filter (fun e :
      (kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).linkPack.Entr ↦
        (kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).entrOuter e =
          kronEntr (hle := hle) (hm₁ := hm₁) (hn₁ := hn₁) (hm₂ := hm₂) (hn₂ := hn₂) i j) =
      {e₀} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro he
      funext (t : Fin 4)
      have hq := congrArg (fun f ↦ (f t).val) he
      fin_cases t <;> exact Fin.ext hq
    · rintro rfl
      funext (q : Fin 4)
      fin_cases q <;> rfl
  rw [huniq, Finset.sum_singleton, Fin.prod_univ_two]
  change arrOfMatrix M₁ ((kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).entrInner 0 e₀) *
      arrOfMatrix M₂ ((kroneckerDiagram lo hi hle m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂).entrInner 1 e₀) =
    M₁ i.1 j.1 * M₂ i.2 j.2
  rfl

end MatrixOperations

end WiringDiagram

end Papers.arxiv_1609_00061
