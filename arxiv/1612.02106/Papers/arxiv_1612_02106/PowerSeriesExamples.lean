module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_1612_02106.SemiringExamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order

/-!
# Countable-Support and Algebraic Power Series over $\mathbb{N}_\infty$

This module formalizes the power-series examples from Section 6 (`\label{sec:examples}`,
Example 6.1) of Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered
Algebras" (`arXiv:1612.02106v5`, `Regalg.tex`, lines 576–602):

1. **Formal power series $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ (`PowerSeriesENat`)
   and countable-support power series (`CountablePowerSeries`)**:
   the $\omega$-continuous ordered semiring of formal power series over $X^*$ with coefficients in
   $\mathbb{N}_\infty$ (`ENat`) and Cauchy product, and its $\omega$-continuous ordered subalgebra
   `CountablePowerSeries X` of series with countable support.
2. **Freeness of `CountablePowerSeries X` (`CountablePowerSeries.liftEquiv`,
   `freeOmegaSemiringIsoCountablePowerSeries`)**:
   universal property proving that `CountablePowerSeries X` is the free $\omega$-continuous
   semiring on generators $X$ (Example 6.1, `Regalg.tex`, lines 577–582, 589–591), together with
   the canonical $\omega$-continuous isomorphism $F_\omega(X) \cong \mathbb{N}_\infty\langle\langle
   X^* \rangle\rangle$.
3. **Algebraic power series $\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$
   (`AlgebraicPowerSeries`, `freeRegularSemiringIsoAlgebraicPowerSeries`)**:
   the $\Delta_{\mathrm{reg}}$-subalgebra of algebraic elements of $\mathbb{N}_\infty\langle\langle
   X^* \rangle\rangle$ (Example 6.1, `Regalg.tex`, lines 583–584, 592–595), its isomorphism with
   the free regular semiring $F_\Delta(X)$ ($\Delta = \Delta_{\mathrm{reg}}$) and
   $\Delta_{\mathrm{reg}}$-ideal completion $I_{\Delta_{\mathrm{reg}}}(F(X))$, its universal
   property `AlgebraicPowerSeries.liftEquiv`, and non-vacuity on `Bool`.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `PowerSeriesENat`, `instOrderedAlgebraPowerSeriesENat`,
  `instIsOmegaContinuousAlgebraPowerSeriesENat`, `satisfiesInequalities_powerSeriesENat`.
- `countablePowerSeriesSubalgebra`, `CountablePowerSeries`,
  `instIsOmegaContinuousAlgebraCountablePowerSeries`, `satisfiesInequalities_countablePowerSeries`,
  `singletonSeries`, `CountablePowerSeries.lift`, `CountablePowerSeries.lift_singletonSeries`,
  `CountablePowerSeries.hom_ext`, `CountablePowerSeries.liftEquiv`,
  `freeOmegaSemiringIsoCountablePowerSeries`.
- `algebraicPowerSeriesSubalgebra`, `AlgebraicPowerSeries`,
  `satisfiesInequalities_algebraicPowerSeries`, `AlgebraicPowerSeries.var`,
  `freeRegularSemiringIsoAlgebraicPowerSeries`, `AlgebraicPowerSeries.liftEquiv`,
  `AlgebraicPowerSeries.hom_ext`, `deltaIdealFreeSemiringIsoAlgebraicPowerSeries`,
  `freeRegularSemiring_nonvacuous`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`, Section 6,
Example 6.1, lines 576–602):
- Free $\omega$-continuous semiring $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ with
  countable support (lines 577–582, 589–591): `PowerSeriesENat`,
  `countablePowerSeriesSubalgebra`, `CountablePowerSeries`, `CountablePowerSeries.liftEquiv`,
  `freeOmegaSemiringIsoCountablePowerSeries`.
- Free regular semiring $\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ of
  algebraic power series (lines 583–584, 592–595): `algebraicPowerSeriesSubalgebra`,
  `AlgebraicPowerSeries`, `freeRegularSemiringIsoAlgebraicPowerSeries`,
  `AlgebraicPowerSeries.liftEquiv`, `deltaIdealFreeSemiringIsoAlgebraicPowerSeries`,
  `freeRegularSemiring_nonvacuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

universe u v

@[expose] section Exposed

private theorem pair_mem {α : Type*} {D : Fin 2 → Set α} {S₀ S₁ : α}
    (h₀ : S₀ ∈ D 0) (h₁ : S₁ ∈ D 1) (i : Fin 2) :
    (if i.val = 0 then S₀ else S₁) ∈ D i := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h₀
  · exact h₁
  · omega

/-! ### Formal Power Series over $\mathbb{N}_\infty$ -/

section PowerSeriesENat

/-- Formal power series over $X^*$ with coefficients in $\mathbb{N}_\infty$ (`ENat`). -/
structure PowerSeriesENat (X : Type u) : Type u where
  /-- Coefficient of a word $w \in X^*$. -/
  coeff : List X → ℕ∞

namespace PowerSeriesENat

instance (X : Type u) : FunLike (PowerSeriesENat X) (List X) ℕ∞ where
  coe := PowerSeriesENat.coeff
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {X : Type u} {f g : PowerSeriesENat X} (h : ∀ w, f w = g w) : f = g :=
  DFunLike.ext f g h

noncomputable instance (X : Type u) : PartialOrder (PowerSeriesENat X) :=
  PartialOrder.lift PowerSeriesENat.coeff DFunLike.coe_injective

theorem le_def {X : Type u} {f g : PowerSeriesENat X} : f ≤ g ↔ ∀ w, f w ≤ g w := Iff.rfl

instance (X : Type u) : OrderBot (PowerSeriesENat X) where
  bot := ⟨fun _ ↦ 0⟩
  bot_le _ _ := bot_le

instance (X : Type u) : Zero (PowerSeriesENat X) := ⟨⟨fun _ ↦ 0⟩⟩
instance (X : Type u) : One (PowerSeriesENat X) := ⟨⟨fun w ↦ if w = [] then 1 else 0⟩⟩
instance (X : Type u) : Add (PowerSeriesENat X) := ⟨fun f g ↦ ⟨fun w ↦ f w + g w⟩⟩
instance (X : Type u) : Mul (PowerSeriesENat X) :=
  ⟨fun f g ↦ ⟨fun w ↦ ∑ k : Fin (w.length + 1), f (w.take k) * g (w.drop k)⟩⟩

@[simp] theorem zero_apply {X : Type u} (w : List X) : (0 : PowerSeriesENat X) w = 0 := rfl
@[simp] theorem one_apply {X : Type u} (w : List X) :
    (1 : PowerSeriesENat X) w = if w = [] then 1 else 0 := rfl
@[simp] theorem add_apply {X : Type u} (f g : PowerSeriesENat X) (w : List X) :
    (f + g) w = f w + g w := rfl
theorem mul_apply {X : Type u} (f g : PowerSeriesENat X) (w : List X) :
    (f * g) w = ∑ k : Fin (w.length + 1), f (w.take k) * g (w.drop k) := rfl
@[simp] theorem bot_apply {X : Type u} (w : List X) : (⊥ : PowerSeriesENat X) w = 0 := rfl

theorem add_assoc {X : Type u} (f g h : PowerSeriesENat X) : (f + g) + h = f + (g + h) := by
  ext w; simp [_root_.add_assoc]

theorem add_comm {X : Type u} (f g : PowerSeriesENat X) : f + g = g + f := by
  ext w; simp [_root_.add_comm]

theorem zero_add {X : Type u} (f : PowerSeriesENat X) : 0 + f = f := by ext w; simp
theorem add_zero {X : Type u} (f : PowerSeriesENat X) : f + 0 = f := by ext w; simp
theorem zero_mul {X : Type u} (f : PowerSeriesENat X) : 0 * f = 0 := by ext w; simp [mul_apply]
theorem mul_zero {X : Type u} (f : PowerSeriesENat X) : f * 0 = 0 := by ext w; simp [mul_apply]

theorem one_mul {X : Type u} (f : PowerSeriesENat X) : 1 * f = f := by
  ext w
  rw [mul_apply, Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · simp
  · intro k _ hk
    have hne : w.take k ≠ [] := fun hnil ↦ by
      have hlen := congrArg List.length hnil
      rw [List.length_take_of_le (Nat.lt_succ_iff.mp k.2), List.length_nil] at hlen
      exact hk (Fin.ext hlen)
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

theorem mul_one {X : Type u} (f : PowerSeriesENat X) : f * 1 = f := by
  ext w
  let last : Fin (w.length + 1) := ⟨w.length, Nat.lt_succ_self _⟩
  rw [mul_apply, Finset.sum_eq_single last]
  · simp [last]
  · intro k _ hk
    have hne : w.drop k ≠ [] := fun hnil ↦ by
      have hlen := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at hlen
      exact hk (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp k.2) (Nat.sub_eq_zero_iff_le.mp hlen)))
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

theorem left_distrib {X : Type u} (f g h : PowerSeriesENat X) :
    f * (g + h) = f * g + f * h := by
  ext w; simp [mul_apply, mul_add, Finset.sum_add_distrib]

theorem right_distrib {X : Type u} (f g h : PowerSeriesENat X) :
    (f + g) * h = f * h + g * h := by
  ext w; simp [mul_apply, add_mul, Finset.sum_add_distrib]

theorem mul_assoc {X : Type u} (f g h : PowerSeriesENat X) :
    (f * g) * h = f * (g * h) := by
  ext w
  rw [mul_apply]
  simp_rw [mul_apply]
  have h1 : ∀ m : Fin (w.length + 1),
      (∑ i : Fin ((w.take m).length + 1), f ((w.take m).take i) * g ((w.take m).drop i)) *
        h (w.drop m) =
      ∑ i : Fin (m.1 + 1), f (w.take i) * g ((w.take m).drop i) * h (w.drop m) := fun m ↦ by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv
      (finCongr (congrArg (· + 1) (List.length_take_of_le (Nat.lt_succ_iff.mp m.2))))
      _ _ fun i ↦ ?_
    have him : min i.1 m.1 = i.1 :=
      min_eq_left (Nat.le_trans (Nat.lt_succ_iff.mp i.2) (List.length_take_le _ _))
    simp [List.take_take, him]
  have h2 : ∀ i : Fin (w.length + 1),
      f (w.take i) * ∑ j : Fin ((w.drop i).length + 1),
        g ((w.drop i).take j) * h ((w.drop i).drop j) =
      ∑ j : Fin (w.length - i.1 + 1),
        f (w.take i) * (g ((w.drop i).take j) * h ((w.drop i).drop j)) := fun i ↦ by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (finCongr (congrArg (· + 1) List.length_drop)) _ _ fun _ ↦ rfl
  simp_rw [h1, h2]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  let e : (Σ m : Fin (w.length + 1), Fin (m.1 + 1)) ≃
      (Σ i : Fin (w.length + 1), Fin (w.length - i.1 + 1)) :=
    { toFun := fun ⟨m, i⟩ ↦
        ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.2))⟩,
         ⟨m.1 - i.1, Nat.lt_succ_iff.mpr (Nat.sub_le_sub_right (Nat.lt_succ_iff.mp m.2) i.1)⟩⟩
      invFun := fun ⟨i, j⟩ ↦
        ⟨⟨i.1 + j.1, Nat.lt_succ_iff.mpr (Nat.add_comm j.1 i.1 ▸
          Nat.add_le_of_le_sub (b := i.1) (c := w.length)
            (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2))⟩,
         ⟨i.1, Nat.lt_succ_of_le (Nat.le_add_right i.1 j.1)⟩⟩
      left_inv := fun ⟨⟨m, hm⟩, ⟨i, hi⟩⟩ ↦
        Sigma.ext (Fin.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)))
          ((Fin.heq_ext_iff (congrArg (· + 1) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)))).mpr rfl)
      right_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦
        Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (Nat.add_sub_cancel_left i j))) }
  refine Fintype.sum_equiv e _ _ fun ⟨m, i⟩ ↦ ?_
  dsimp [e]
  have him : i.1 + (m.1 - i.1) = m.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)
  rw [List.drop_take, List.drop_drop, him, _root_.mul_assoc]

end PowerSeriesENat

/-- Ordered `SemiringSig`-algebra structure on formal power series `PowerSeriesENat X` over $X^*$
with coefficients in $\mathbb{N}_\infty$. -/
noncomputable instance instOrderedAlgebraPowerSeriesENat (X : Type u) :
    OrderedAlgebra SemiringSig (PowerSeriesENat X) where
  op
    | .zero, _ => 0
    | .one, _ => 1
    | .add, a => a 0 + a 1
    | .mul, a => a 0 * a 1
  op_mono f a b hab := by
    cases f with
    | zero => exact le_rfl
    | one => exact le_rfl
    | add => exact fun w ↦ add_le_add (hab 0 w) (hab 1 w)
    | mul =>
      intro w
      change (a 0 * a 1) w ≤ (b 0 * b 1) w
      rw [PowerSeriesENat.mul_apply, PowerSeriesENat.mul_apply]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul' (hab 0 (w.take k)) (hab 1 (w.drop k))

@[simp, grind =] theorem powerSeriesENat_op_zero (X : Type u) (a : Fin 0 → PowerSeriesENat X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.zero a = 0 := rfl
@[simp, grind =] theorem powerSeriesENat_op_one (X : Type u) (a : Fin 0 → PowerSeriesENat X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one a = 1 := rfl
@[simp, grind =] theorem powerSeriesENat_op_add (X : Type u) (a : Fin 2 → PowerSeriesENat X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add a = a 0 + a 1 := rfl
@[simp, grind =] theorem powerSeriesENat_op_mul (X : Type u) (a : Fin 2 → PowerSeriesENat X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul a = a 0 * a 1 := rfl

private theorem isLUB_powerSeriesENat {X : Type u} (S : Set (PowerSeriesENat X)) :
    IsLUB S ⟨fun w ↦ ⨆ s ∈ S, s w⟩ :=
  ⟨fun _ hs w ↦ le_biSup (fun s : PowerSeriesENat X ↦ s w) hs,
   fun _ hg w ↦ iSup₂_le fun _ hs ↦ hg hs w⟩

private theorem enat_sum_iSup {α ι : Type*} [Nonempty ι] (S : Finset α)
    (H : α → ι → ℕ∞) (hdir : ∀ i₁ i₂ : ι, ∃ i : ι, ∀ x ∈ S, H x i₁ ≤ H x i ∧ H x i₂ ≤ H x i) :
    ∑ x ∈ S, (⨆ i, H x i) = ⨆ i, ∑ x ∈ S, H x i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, ih fun i₁ i₂ ↦ by
      obtain ⟨i, hi⟩ := hdir i₁ i₂
      exact ⟨i, fun y hy ↦ hi y (Finset.mem_insert_of_mem hy)⟩]
    have hpair : ∀ i₁ i₂ : ι,
        ∃ i : ι, H x i₁ + ∑ y ∈ S, H y i₂ ≤ H x i + ∑ y ∈ S, H y i := fun i₁ i₂ ↦ by
      obtain ⟨i, hi⟩ := hdir i₁ i₂
      exact ⟨i, add_le_add (hi x (Finset.mem_insert_self x S)).1
        (Finset.sum_le_sum fun y hy ↦ (hi y (Finset.mem_insert_of_mem hy)).2)⟩
    rw [ENat.iSup_add_iSup hpair]
    exact iSup_congr fun i ↦ (Finset.sum_insert (f := fun y ↦ H y i) hx).symm

/-- `PowerSeriesENat X` is an $\omega$-continuous `SemiringSig`-algebra. -/
instance instIsOmegaContinuousAlgebraPowerSeriesENat (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (PowerSeriesENat X) where
  exists_isLUB_monotone c _ :=
    ⟨⟨fun w ↦ ⨆ n, c n w⟩,
      ⟨fun _ ⟨n, hn⟩ w ↦ hn ▸ le_iSup (fun m ↦ c m w) n,
       fun _ hg w ↦ iSup_le fun n ↦ hg ⟨n, rfl⟩ w⟩⟩
  map_op_isLUB f D hne _ hdir u hu := by
    refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (ha i),
      fun W hW w ↦ ?_⟩
    have hu_eq : ∀ i k, (u i) k = ⨆ s : ↥(D i), s.1 k := fun i k ↦ by
      rw [congrArg (fun f : PowerSeriesENat X ↦ f k) ((hu i).unique (isLUB_powerSeriesENat (D i)))]
      exact iSup_subtype'
    cases f with
    | zero => exact hW ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩ w
    | one => exact hW ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩ w
    | add =>
      have hne0 : Nonempty ↥(D 0) := (hne 0).to_subtype
      have hne1 : Nonempty ↥(D 1) := (hne 1).to_subtype
      change (u 0) w + (u 1) w ≤ W w
      rw [hu_eq 0 w, hu_eq 1 w, ENat.iSup_add]
      simp_rw [ENat.add_iSup]
      exact iSup_le fun s ↦ iSup_le fun t ↦
        hW ⟨fun i ↦ if i.val = 0 then s.1 else t.1, pair_mem s.2 t.2, rfl⟩ w
    | mul =>
      have hne0 : Nonempty ↥(D 0) := (hne 0).to_subtype
      have hne1 : Nonempty ↥(D 1) := (hne 1).to_subtype
      change (u 0 * u 1) w ≤ W w
      rw [PowerSeriesENat.mul_apply]
      have hterm : ∀ k : Fin (w.length + 1),
          (u 0) (w.take k) * (u 1) (w.drop k) =
            ⨆ p : ↥(D 0) × ↥(D 1), p.1.1 (w.take k) * p.2.1 (w.drop k) := fun k ↦ by
        rw [hu_eq 0 (w.take k), hu_eq 1 (w.drop k), ENat.iSup_mul]
        simp_rw [ENat.mul_iSup, iSup_prod']
      simp_rw [hterm]
      rw [enat_sum_iSup Finset.univ (fun (k : Fin (w.length + 1)) (p : ↥(D 0) × ↥(D 1)) ↦
          p.1.1 (w.take k) * p.2.1 (w.drop k)) (fun p₁ p₂ ↦ by
        obtain ⟨s, hs, h₁₁, h₂₁⟩ := hdir 0 p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2
        obtain ⟨t, ht, h₁₂, h₂₂⟩ := hdir 1 p₁.2.1 p₁.2.2 p₂.2.1 p₂.2.2
        exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), fun k _ ↦
          ⟨mul_le_mul' (h₁₁ _) (h₁₂ _), mul_le_mul' (h₂₁ _) (h₂₂ _)⟩⟩)]
      exact iSup_le fun p ↦
        hW ⟨fun i ↦ if i.val = 0 then p.1.1 else p.2.1, pair_mem p.1.2 p.2.2, rfl⟩ w

/-- `PowerSeriesENat X` satisfies every inequality in `semiringInequalities`. -/
theorem satisfiesInequalities_powerSeriesENat (X : Type u) :
    SatisfiesInequalities (PowerSeriesENat X) semiringInequalities := by
  intro e he ρ
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_of_eq (PowerSeriesENat.add_assoc _ _ _)
  · exact le_of_eq (PowerSeriesENat.add_assoc _ _ _).symm
  · exact le_of_eq (PowerSeriesENat.add_comm _ _)
  · exact le_of_eq (PowerSeriesENat.zero_add _)
  · exact le_of_eq (PowerSeriesENat.zero_add _).symm
  · exact le_of_eq (PowerSeriesENat.mul_assoc _ _ _)
  · exact le_of_eq (PowerSeriesENat.mul_assoc _ _ _).symm
  · exact le_of_eq (PowerSeriesENat.one_mul _)
  · exact le_of_eq (PowerSeriesENat.one_mul _).symm
  · exact le_of_eq (PowerSeriesENat.mul_one _)
  · exact le_of_eq (PowerSeriesENat.mul_one _).symm
  · exact le_of_eq (PowerSeriesENat.left_distrib _ _ _)
  · exact le_of_eq (PowerSeriesENat.left_distrib _ _ _).symm
  · exact le_of_eq (PowerSeriesENat.right_distrib _ _ _)
  · exact le_of_eq (PowerSeriesENat.right_distrib _ _ _).symm
  · exact le_of_eq (PowerSeriesENat.zero_mul _)
  · exact le_of_eq (PowerSeriesENat.zero_mul _).symm
  · exact le_of_eq (PowerSeriesENat.mul_zero _)
  · exact le_of_eq (PowerSeriesENat.mul_zero _).symm
  · exact le_rfl

end PowerSeriesENat

/-! ### Countable-Support Power Series $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ -/

section CountablePowerSeries

/-- The ordered subalgebra $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ of formal power
series with at-most-countable support (Example 6.1, `Regalg.tex`, lines 577–582). -/
noncomputable def countablePowerSeriesSubalgebra (X : Type u) :
    OrderedSubalgebra SemiringSig (PowerSeriesENat X) where
  carrier := { f : PowerSeriesENat X | (Function.support f).Countable }
  bot_mem' := by
    change (Function.support (⊥ : PowerSeriesENat X)).Countable
    have h0 : Function.support (⊥ : PowerSeriesENat X) = ∅ := by ext w; simp
    rw [h0]; exact Set.countable_empty
  op_mem' f a ha := by
    cases f with
    | zero =>
      rw [powerSeriesENat_op_zero]
      change (Function.support (0 : PowerSeriesENat X)).Countable
      have h0 : Function.support (0 : PowerSeriesENat X) = ∅ := by ext w; simp
      rw [h0]; exact Set.countable_empty
    | one =>
      refine (Set.countable_singleton ([] : List X)).mono fun w hw ↦ ?_
      change (1 : PowerSeriesENat X) w ≠ 0 at hw
      by_cases h : w = []
      · exact h
      · exact False.elim (hw (by rw [PowerSeriesENat.one_apply,
        ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]))
    | add =>
      refine ((ha 0).union (ha 1)).mono fun w hw ↦ ?_
      change (a 0) w + (a 1) w ≠ 0 at hw
      by_cases h0 : (a 0) w = 0
      · exact Or.inr fun h1 ↦ hw (by simp [h0, h1])
      · exact Or.inl h0
    | mul =>
      refine (Set.Countable.image2 (ha 0) (ha 1) (· ++ ·)).mono fun w hw ↦ ?_
      change (∑ k : Fin (w.length + 1), (a 0) (w.take k) * (a 1) (w.drop k)) ≠ 0 at hw
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact ⟨w.take k, left_ne_zero_of_mul hk, w.drop k, right_ne_zero_of_mul hk,
        List.take_append_drop k w⟩

/-- The semiring $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ of countable-support formal
power series over $X^*$ (Example 6.1, `Regalg.tex`, lines 577–582). -/
abbrev CountablePowerSeries (X : Type u) : Type u := ↥(countablePowerSeriesSubalgebra X)

namespace CountablePowerSeries

noncomputable instance (X : Type u) : Zero (CountablePowerSeries X) :=
  ⟨⟨0, (countablePowerSeriesSubalgebra X).op_mem
    (a := (Fin.elim0 : Fin 0 → PowerSeriesENat X)) SemiringOp.zero (fun i ↦ i.elim0)⟩⟩
noncomputable instance (X : Type u) : One (CountablePowerSeries X) :=
  ⟨⟨1, (countablePowerSeriesSubalgebra X).op_mem
    (a := (Fin.elim0 : Fin 0 → PowerSeriesENat X)) SemiringOp.one (fun i ↦ i.elim0)⟩⟩
noncomputable instance (X : Type u) : Add (CountablePowerSeries X) :=
  ⟨fun f g ↦ ⟨f.1 + g.1, (countablePowerSeriesSubalgebra X).op_mem
    (a := fun i : Fin 2 ↦ if i.val = 0 then f.1 else g.1)
    SemiringOp.add (fun i ↦ by fin_cases i <;> [exact f.2; exact g.2])⟩⟩
noncomputable instance (X : Type u) : Mul (CountablePowerSeries X) :=
  ⟨fun f g ↦ ⟨f.1 * g.1, (countablePowerSeriesSubalgebra X).op_mem
    (a := fun i : Fin 2 ↦ if i.val = 0 then f.1 else g.1)
    SemiringOp.mul (fun i ↦ by fin_cases i <;> [exact f.2; exact g.2])⟩⟩

@[simp] theorem coe_zero (X : Type u) :
    ((0 : CountablePowerSeries X) : PowerSeriesENat X) = 0 := rfl
@[simp] theorem coe_one (X : Type u) :
    ((1 : CountablePowerSeries X) : PowerSeriesENat X) = 1 := rfl
@[simp] theorem coe_add {X : Type u} (f g : CountablePowerSeries X) :
    ((f + g : CountablePowerSeries X) : PowerSeriesENat X) = f.1 + g.1 := rfl
@[simp] theorem coe_mul {X : Type u} (f g : CountablePowerSeries X) :
    ((f * g : CountablePowerSeries X) : PowerSeriesENat X) = f.1 * g.1 := rfl
theorem coe_bot (X : Type u) :
    ((⊥ : CountablePowerSeries X) : PowerSeriesENat X) = 0 := rfl

@[simp, grind =] theorem op_zero (X : Type u) (a : Fin 0 → CountablePowerSeries X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.zero a = 0 := rfl
@[simp, grind =] theorem op_one (X : Type u) (a : Fin 0 → CountablePowerSeries X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one a = 1 := rfl
@[simp, grind =] theorem op_add (X : Type u) (a : Fin 2 → CountablePowerSeries X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add a = a 0 + a 1 := rfl
@[simp, grind =] theorem op_mul (X : Type u) (a : Fin 2 → CountablePowerSeries X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul a = a 0 * a 1 := rfl

end CountablePowerSeries

private theorem countable_support_biUnion {X : Type u} {D : Set (CountablePowerSeries X)}
    (hcnt : D.Countable) :
    (Function.support (⟨fun w ↦ ⨆ f ∈ D,
      (f : PowerSeriesENat X) w⟩ : PowerSeriesENat X)).Countable := by
  refine (hcnt.biUnion fun f _ ↦ f.2).mono fun w hw ↦ ?_
  change (⨆ f ∈ D, (f : PowerSeriesENat X) w) ≠ 0 at hw
  by_contra hnot
  apply hw
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) bot_le
  by_contra hne
  exact hnot (Set.mem_iUnion₂.mpr ⟨f, hf, ne_of_gt (lt_of_not_ge hne)⟩)

/-- `CountablePowerSeries X` is an $\omega$-continuous `SemiringSig`-algebra. -/
instance instIsOmegaContinuousAlgebraCountablePowerSeries (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (CountablePowerSeries X) where
  exists_isLUB_monotone c _ := by
    let u : PowerSeriesENat X := ⟨fun w ↦ ⨆ n, (c n).1 w⟩
    have hu_supp : (Function.support u).Countable := by
      refine (Set.countable_iUnion fun n ↦ (c n).2).mono fun w hw ↦ ?_
      change (⨆ n, (c n).1 w) ≠ 0 at hw
      by_contra hnot
      apply hw
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      by_contra hne
      exact hnot (Set.mem_iUnion.mpr ⟨n, ne_of_gt (lt_of_not_ge hne)⟩)
    exact ⟨⟨u, hu_supp⟩,
      ⟨fun _ ⟨n, hn⟩ w ↦ hn ▸ le_iSup (fun m ↦ (c m).1 w) n,
       fun _ hU w ↦ iSup_le fun n ↦ hU ⟨n, rfl⟩ w⟩⟩
  map_op_isLUB f D hne hcnt hdir u hu := by
    have hu_coe :
        ∀ i, IsLUB ((countablePowerSeriesSubalgebra X).subtype '' D i) (u i).1 := fun i ↦ by
      let sup_i : CountablePowerSeries X :=
        ⟨⟨fun w ↦ ⨆ g ∈ D i, (g : PowerSeriesENat X) w⟩, countable_support_biUnion (hcnt i)⟩
      have hsup : IsLUB (D i) sup_i :=
        ⟨fun g hg w ↦ le_biSup (fun g' : CountablePowerSeries X ↦ g'.1 w) hg,
         fun _ hU w ↦ iSup₂_le fun g' hg' ↦ hU hg' w⟩
      rw [congrArg Subtype.val ((hu i).unique hsup)]
      refine ⟨?_, fun _ hU w ↦ iSup₂_le fun g' hg' ↦ hU ⟨g', hg', rfl⟩ w⟩
      rintro _ ⟨g, hg, rfl⟩ w
      exact le_biSup (fun g' : CountablePowerSeries X ↦ g'.1 w) hg
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB f
      (fun i ↦ (countablePowerSeriesSubalgebra X).subtype '' D i)
      (fun i ↦ (hne i).image _) (fun i ↦ (hcnt i).image _)
      (fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hxz, hyz⟩ := hdir i x hx y hy
        exact ⟨z.1, ⟨z, hz, rfl⟩, hxz, hyz⟩)
      (fun i ↦ (u i).1) hu_coe
    refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (ha i),
      fun W hW ↦ hop.2 fun _ h ↦ ?_⟩
    rcases h with ⟨b, hmem, rfl⟩
    choose a ha hba using hmem
    have hcongr : OrderedAlgebra.op f b = (OrderedAlgebra.op f a).1 := by
      change OrderedAlgebra.op f b = OrderedAlgebra.op f (fun i ↦ (a i).1)
      congr 1; funext i; exact (hba i).symm
    exact hcongr ▸ hW ⟨a, ha, rfl⟩

/-- `CountablePowerSeries X` satisfies every inequality in `semiringInequalities`. -/
theorem satisfiesInequalities_countablePowerSeries (X : Type u) :
    SatisfiesInequalities (CountablePowerSeries X) semiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_powerSeriesENat X)
    (countablePowerSeriesSubalgebra X)

/-- Singleton power series $1 \cdot [x]$ sending $[x]$ to $1$ and all other words to $0$. -/
noncomputable def singletonSeries {X : Type u} (x : X) : CountablePowerSeries X :=
  ⟨⟨fun w ↦ by classical exact if w = [x] then 1 else 0⟩,
    (Set.countable_singleton ([x] : List X)).mono fun w hw ↦ by
      classical
      by_cases h : w = [x]
      · exact h
      · exact False.elim (hw (ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')))⟩

@[simp]
theorem singletonSeries_apply_self {X : Type u} (x : X) :
    (singletonSeries x).1 [x] = 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

@[simp]
theorem singletonSeries_apply_ne {X : Type u} (x : X) {w : List X} (hw : w ≠ [x]) :
    (singletonSeries x).1 w = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hw h)

@[simp]
theorem singletonSeries_apply {X : Type u} [DecidableEq X] (x : X) (w : List X) :
    (singletonSeries x).1 w = if w = [x] then 1 else 0 := by
  split_ifs with h
  · subst h; exact singletonSeries_apply_self x
  · exact singletonSeries_apply_ne x h

end CountablePowerSeries

end Exposed

/-! ### Freeness of $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ (Example 6.1,
  `Regalg.tex`, lines 577–582, 589–591) -/

section FreeCountablePowerSeries

private def polyLe {X : Type u} (p : List X →₀ ℕ) (f : PowerSeriesENat X) : Prop :=
  ∀ w : List X, (p w : ℕ∞) ≤ f w

private noncomputable def polyToSeries {X : Type u} (p : List X →₀ ℕ) : CountablePowerSeries X :=
  ⟨⟨fun w ↦ (p w : ℕ∞)⟩, p.support.countable_toSet.mono fun w hw ↦ by
    by_contra hnot
    exact hw (Nat.cast_eq_zero.mpr (Finsupp.notMem_support_iff.mp hnot))⟩

@[simp]
private theorem polyToSeries_apply {X : Type u} (p : List X →₀ ℕ) (w : List X) :
    (polyToSeries p).1 w = (p w : ℕ∞) := rfl

private theorem polyToSeries_add {X : Type u} (p q : List X →₀ ℕ) :
    polyToSeries (p + q) = polyToSeries p + polyToSeries q := by
  apply Subtype.ext; ext w; exact Nat.cast_add (p w) (q w)

private noncomputable def mulPoly {X : Type u} (p q : List X →₀ ℕ) : List X →₀ ℕ :=
  p.sum fun u a ↦ q.sum fun v b ↦ Finsupp.single (u ++ v) (a * b)

private theorem polyToSeries_mul {X : Type u} (p q : List X →₀ ℕ) :
    polyToSeries (mulPoly p q) = polyToSeries p * polyToSeries q := by
  classical
  apply Subtype.ext; ext w
  rw [polyToSeries_apply, CountablePowerSeries.coe_mul, PowerSeriesENat.mul_apply]
  have hmul : (mulPoly p q) w = ∑ k : Fin (w.length + 1), p (w.take k) * q (w.drop k) := by
    simp only [mulPoly, Finsupp.sum_apply, Finsupp.single_apply]
    rw [Finsupp.sum]; simp_rw [Finsupp.sum]
    have hterm : ∀ u v : List X,
        (if u ++ v = w then p u * q v else 0) =
          ∑ k : Fin (w.length + 1),
            if u = w.take k then (if v = w.drop k then p u * q v else 0) else 0 := fun u v ↦ by
      by_cases huv : u ++ v = w
      · have hlen : u.length < w.length + 1 := by
          have := congrArg List.length huv; simp at this; omega
        let k₀ : Fin (w.length + 1) := ⟨u.length, hlen⟩
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h huv), Finset.sum_eq_single k₀]
        · have htk : u = w.take k₀ := by subst huv; simp [k₀]
          have hdk : v = w.drop k₀ := by subst huv; simp [k₀]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htk),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hdk)]
        · intro k _ hk
          by_cases htk : u = w.take k
          · exfalso; apply hk; apply Fin.ext
            have hl := congrArg List.length htk
            rw [List.length_take_of_le (Nat.lt_succ_iff.mp k.2)] at hl
            exact hl.symm
          · exact ite_eq_right_iff.mpr fun h ↦ False.elim (htk h)
        · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (huv h), Finset.sum_eq_zero]
        intro k _
        by_cases htk : u = w.take k
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htk)]
          refine ite_eq_right_iff.mpr fun hdk ↦ False.elim (huv ?_)
          rw [htk, hdk, List.take_append_drop]
        · exact ite_eq_right_iff.mpr fun h ↦ False.elim (htk h)
    simp_rw [hterm]
    simp_rw [Finset.sum_comm (s := q.support)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_v : ∀ u : List X,
        (∑ v ∈ q.support,
          if u = w.take k then (if v = w.drop k then p u * q v else 0) else 0) =
          if u = w.take k then p u * q (w.drop k) else 0 := fun u ↦ by
      by_cases htu : u = w.take k
      · simp only [htu, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        split_ifs with hq
        · rfl
        · simp [Finsupp.notMem_support_iff.mp hq]
      · simp only [htu, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hsum_v]
    rw [Finset.sum_ite_eq']
    split_ifs with hp
    · rfl
    · simp [Finsupp.notMem_support_iff.mp hp]
  rw [hmul, Nat.cast_sum]
  simp_rw [polyToSeries_apply, Nat.cast_mul]

private structure SemiringBox {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) : Type v where
  val : B

private instance instAddCommMonoidSemiringBox {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) :
    AddCommMonoid (SemiringBox hB) where
  zero := ⟨semiringZero B⟩
  add x y := ⟨semiringAdd x.val y.val⟩
  add_assoc x y z := congrArg SemiringBox.mk (semiringAdd_assoc hB x.val y.val z.val)
  zero_add x := congrArg SemiringBox.mk (semiringZero_add hB x.val)
  add_zero x := congrArg SemiringBox.mk (semiringAdd_zero hB x.val)
  nsmul n x := ⟨semiringNsmul n x.val⟩
  nsmul_zero _ := rfl
  nsmul_succ n x := congrArg SemiringBox.mk (semiringAdd_comm hB x.val (semiringNsmul n x.val))
  add_comm x y := congrArg SemiringBox.mk (semiringAdd_comm hB x.val y.val)

private def evalPoly {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (p : List X →₀ ℕ) : B :=
  (p.sum fun w n ↦ (⟨semiringNsmul n (semiringWordEval h w)⟩ : SemiringBox hB)).val

private theorem evalPoly_zero {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) :
    evalPoly hB h 0 = semiringZero B := by
  rw [evalPoly, Finsupp.sum_zero_index]
  rfl

private theorem evalPoly_single {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) (w : List X) (n : ℕ) :
    evalPoly hB h (Finsupp.single w n) = semiringNsmul n (semiringWordEval h w) := by
  rw [evalPoly, Finsupp.sum_single_index rfl]

private theorem evalPoly_add {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) (p q : List X →₀ ℕ) :
    evalPoly hB h (p + q) = semiringAdd (evalPoly hB h p) (evalPoly hB h q) := by
  let term : List X → ℕ → SemiringBox hB := fun w n ↦ ⟨semiringNsmul n (semiringWordEval h w)⟩
  have hsum : (p + q).sum term = p.sum term + q.sum term :=
    Finsupp.sum_add_index' (fun _ ↦ rfl)
      (fun w m n ↦ congrArg SemiringBox.mk (semiringNsmul_add hB m n (semiringWordEval h w)))
  exact congrArg SemiringBox.val hsum

private theorem evalPoly_mono {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) {p q : List X →₀ ℕ} (hpq : p ≤ q) :
    evalPoly hB h p ≤ evalPoly hB h q := by
  rw [← add_tsub_cancel_of_le hpq, evalPoly_add hB h]
  exact le_semiringAdd_left hB _ _

private theorem semiringMul_boxSum {ι : Type*} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (S : Finset ι) (a : B) (f : ι → SemiringBox hB) :
    semiringMul a (∑ i ∈ S, f i).val =
      (∑ i ∈ S, (⟨semiringMul a (f i).val⟩ : SemiringBox hB)).val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact semiringMul_zero hB a
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (semiringMul_add hB a (f i).val (∑ j ∈ S, f j).val).trans
      (congrArg (semiringAdd (semiringMul a (f i).val)) ih)

private theorem boxSum_semiringMul {ι : Type*} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (S : Finset ι) (f : ι → SemiringBox hB) (b : B) :
    semiringMul (∑ i ∈ S, f i).val b =
      (∑ i ∈ S, (⟨semiringMul (f i).val b⟩ : SemiringBox hB)).val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact semiringZero_mul hB b
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (semiringAdd_mul hB (f i).val (∑ j ∈ S, f j).val b).trans
      (congrArg (semiringAdd (semiringMul (f i).val b)) ih)

private theorem evalPoly_mulPoly {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) (p q : List X →₀ ℕ) :
    evalPoly hB h (mulPoly p q) = semiringMul (evalPoly hB h p) (evalPoly hB h q) := by
  classical
  let term : List X → ℕ → SemiringBox hB := fun w n ↦ ⟨semiringNsmul n (semiringWordEval h w)⟩
  have h0 : ∀ w, term w 0 = 0 := fun _ ↦ rfl
  have hadd : ∀ w m n, term w (m + n) = term w m + term w n :=
    fun w m n ↦ congrArg SemiringBox.mk (semiringNsmul_add hB m n (semiringWordEval h w))
  have hinner_sum : ∀ u a,
      (q.sum fun v b ↦ Finsupp.single (u ++ v) (a * b)).sum term =
        q.sum fun v b ↦ term (u ++ v) (a * b) := fun u a ↦ by
    have h1 : (q.sum fun v b ↦ Finsupp.single (u ++ v) (a * b)).sum term =
        q.sum fun v b ↦ (Finsupp.single (u ++ v) (a * b)).sum term :=
      Finsupp.sum_sum_index h0 hadd
    exact h1.trans (Finsupp.sum_congr fun v _ ↦ Finsupp.sum_single_index rfl)
  have hsum : (mulPoly p q).sum term =
      p.sum fun u a ↦ q.sum fun v b ↦ term (u ++ v) (a * b) := by
    have h1 : (p.sum fun u a ↦ q.sum fun v b ↦ Finsupp.single (u ++ v) (a * b)).sum term =
        p.sum fun u a ↦ (q.sum fun v b ↦ Finsupp.single (u ++ v) (a * b)).sum term :=
      Finsupp.sum_sum_index h0 hadd
    exact h1.trans (Finsupp.sum_congr fun u _ ↦ hinner_sum u (p u))
  have hinner : ∀ u : List X,
      (q.sum fun v b ↦ term (u ++ v) (p u * b)).val =
        semiringMul (semiringNsmul (p u) (semiringWordEval h u)) (evalPoly hB h q) := fun u ↦ by
    rw [evalPoly]
    simp_rw [Finsupp.sum]
    rw [semiringMul_boxSum hB]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ congrArg SemiringBox.mk ?_
    rw [semiringWordEval_append hB h, semiringNsmul_mul hB]
  rw [evalPoly, hsum, evalPoly]
  simp_rw [Finsupp.sum]
  rw [boxSum_semiringMul hB]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ congrArg SemiringBox.mk (hinner u)

private def polyApproxSet {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (f : PowerSeriesENat X) : Set B :=
  { b : B | ∃ p : List X →₀ ℕ, polyLe p f ∧ b = evalPoly hB h p }

private theorem polyApproxSet_directed {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (f : PowerSeriesENat X) : DirectedOn (· ≤ ·) (polyApproxSet hB h f) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  refine ⟨evalPoly hB h (p₁ ⊔ p₂), ⟨p₁ ⊔ p₂, fun w ↦ ?_, rfl⟩,
    evalPoly_mono hB h le_sup_left, evalPoly_mono hB h le_sup_right⟩
  simp only [Finsupp.sup_apply]
  exact max_le (hp₁ w) (hp₂ w)

private theorem countable_polyLe {X : Type u} (f : CountablePowerSeries X) :
    Countable { p : List X →₀ ℕ // polyLe p f.1 } := by
  classical
  have hSub : Countable (Function.support f.1) := Set.countable_coe_iff.mpr f.2
  let toGraph : { p : List X →₀ ℕ // polyLe p f.1 } → Finset (Function.support f.1 × ℕ) :=
    fun p ↦ p.1.support.attach.image fun w ↦
      (⟨w.1, fun h0 ↦ by
        have hpos : (0 : ℕ∞) < (p.1 w.1 : ℕ∞) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp w.2))
        have hle : (p.1 w.1 : ℕ∞) ≤ 0 := h0 ▸ p.2 w.1
        exact absurd (le_antisymm hle bot_le) hpos.ne'⟩, p.1 w.1)
  refine Function.Injective.countable (f :=
    toGraph) fun p₁ p₂ heq ↦ Subtype.ext (Finsupp.ext fun w ↦ ?_)
  by_cases hw₁ : w ∈ p₁.1.support
  · have hmem : (⟨w, _⟩, p₁.1 w) ∈ toGraph p₁ :=
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨w, hw₁⟩)
    rw [heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨w', _⟩, _, hpair⟩
    have hww' : w' = w := congrArg (fun x : Function.support f.1 × ℕ ↦ x.1.1) hpair
    subst hww'
    exact (congrArg Prod.snd hpair).symm
  · by_cases hw₂ : w ∈ p₂.1.support
    · have hmem : (⟨w, _⟩, p₂.1 w) ∈ toGraph p₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨w, hw₂⟩)
      rw [← heq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨w', hw'⟩, _, hpair⟩
      have hww' : w' = w := congrArg (fun x : Function.support f.1 × ℕ ↦ x.1.1) hpair
      exact False.elim (hw₁ (hww' ▸ hw'))
    · rw [Finsupp.notMem_support_iff.mp hw₁, Finsupp.notMem_support_iff.mp hw₂]

private theorem polyApproxSet_countable {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (f : CountablePowerSeries X) : (polyApproxSet hB h f.1).Countable := by
  have hSub : Countable { p : List X →₀ ℕ // polyLe p f.1 } := countable_polyLe f
  refine (Set.countable_range fun p : { p : List X →₀ ℕ // polyLe p f.1 } ↦
    evalPoly hB h p.1).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

private noncomputable def liftSeriesFun {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (f : CountablePowerSeries X) : B :=
  omegaDirSup (polyApproxSet hB h f.1)
    ⟨evalPoly hB h 0, 0, fun _ ↦ bot_le, rfl⟩
    (polyApproxSet_countable hB h f)
    (polyApproxSet_directed hB h f.1)

private theorem isLUB_liftSeriesFun {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (f : CountablePowerSeries X) :
    IsLUB (polyApproxSet hB h f.1) (liftSeriesFun hB h f) :=
  isLUB_omegaDirSup _ _ _

private theorem exists_polyLe_of_isLUB {X : Type u} {D : Set (PowerSeriesENat X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {u : PowerSeriesENat X} (hu : IsLUB D u)
    {p : List X →₀ ℕ} (hp : polyLe p u) : ∃ g ∈ D, polyLe p g := by
  classical
  have hsingle : ∀ (w : List X) (n : ℕ), (n : ℕ∞) ≤ u w → ∃ g ∈ D, (n : ℕ∞) ≤ g w := by
    intro w n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact hne.elim fun g hg ↦ ⟨g, hg, bot_le⟩
    · have hu_eq : u w = ⨆ g : ↥D, g.1 w := by
        rw [congrArg (fun f : PowerSeriesENat X ↦ f w) (hu.unique (isLUB_powerSeriesENat D))]
        exact iSup_subtype'
      have hne_sub : Nonempty ↥D := hne.to_subtype
      rcases lt_or_eq_of_le (le_top : u w ≤ ⊤) with hlt | htop
      · obtain ⟨g, hg⟩ := ENat.exists_eq_iSup_of_lt_top
          (f := fun g : ↥D ↦ g.1 w) (hu_eq ▸ hlt)
        exact ⟨g.1, g.2, hn.trans (by rw [hg, ← hu_eq])⟩
      · have hlt_top : (n : ℕ∞) < ⨆ g : ↥D, g.1 w := by
          rw [← hu_eq, htop]; exact ENat.natCast_lt_top n
        obtain ⟨g, hg⟩ := lt_iSup_iff.mp hlt_top
        exact ⟨g.1, g.2, hg.le⟩
  have hfin : ∀ S : Finset (List X), (∀ w ∈ S, (p w : ℕ∞) ≤ u w) →
      ∃ g ∈ D, ∀ w ∈ S, (p w : ℕ∞) ≤ g w := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact hne.elim fun g hg ↦ ⟨g, hg, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw)⟩
    | @insert w S _ ih =>
      intro hS
      obtain ⟨g₁, hg₁, hSg₁⟩ := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
      obtain ⟨g₂, hg₂, hwg₂⟩ := hsingle w (p w) (hS w (Finset.mem_insert_self w S))
      obtain ⟨g, hg, h₁, h₂⟩ := hdir g₁ hg₁ g₂ hg₂
      refine ⟨g, hg, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hwg₂.trans (h₂ x)
      · exact (hSg₁ x hxS).trans (h₁ x)
  obtain ⟨g, hg, hpg⟩ := hfin p.support fun w _ ↦ hp w
  refine ⟨g, hg, fun w ↦ ?_⟩
  by_cases hw : w ∈ p.support
  · exact hpg w hw
  · rw [Finsupp.notMem_support_iff.mp hw]; exact bot_le

private def polyToSeriesSet {X : Type u} (f : PowerSeriesENat X) :
    Set (CountablePowerSeries X) :=
  { g | ∃ p : List X →₀ ℕ, polyLe p f ∧ g = polyToSeries p }

private theorem polyToSeriesSet_directed {X : Type u} (f : PowerSeriesENat X) :
    DirectedOn (· ≤ ·) (polyToSeriesSet f) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  exact ⟨polyToSeries (p₁ ⊔ p₂), ⟨p₁ ⊔ p₂, fun w ↦ by
    simp only [Finsupp.sup_apply]; exact max_le (hp₁ w) (hp₂ w), rfl⟩,
    fun w ↦ Nat.cast_le.mpr le_sup_left, fun w ↦ Nat.cast_le.mpr le_sup_right⟩

private theorem polyToSeriesSet_countable {X : Type u} (f : CountablePowerSeries X) :
    (polyToSeriesSet f.1).Countable := by
  have hSub : Countable { p : List X →₀ ℕ // polyLe p f.1 } := countable_polyLe f
  exact (Set.countable_range fun p : { p : List X →₀ ℕ // polyLe p f.1 } ↦
    polyToSeries p.1).mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩)

private theorem isLUB_polyToSeriesSet {X : Type u} (f : CountablePowerSeries X) :
    IsLUB (polyToSeriesSet f.1) f := by
  classical
  refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact PowerSeriesENat.le_def.mpr fun w ↦ hp w,
    fun M hM ↦ PowerSeriesENat.le_def.mpr fun w ↦ ?_⟩
  rcases lt_or_eq_of_le (le_top : f.1 w ≤ ⊤) with hlt | htop
  · have hne_top : f.1 w ≠ ⊤ := hlt.ne
    let p := Finsupp.single w (f.1 w).toNat
    have hp : polyLe p f.1 := fun w' ↦ by
      by_cases hww' : w' = w
      · subst hww'; simp [p, ENat.natCast_toNat hne_top]
      · simp [p, hww']
    have hle := PowerSeriesENat.le_def.mp (hM ⟨p, hp, rfl⟩) w
    simpa [p, ENat.natCast_toNat hne_top] using hle
  · have hfw : f.1 w = ⊤ := htop
    rw [hfw, top_le_iff]
    have hnat : ∀ n : ℕ, (n : ℕ∞) ≤ M.1 w := fun n ↦ by
      let p := Finsupp.single w n
      have hp : polyLe p f.1 := fun w' ↦ by
        by_cases hww' : w' = w
        · subst hww'; simp [p, hfw]
        · simp [p, hww']
      have hle := PowerSeriesENat.le_def.mp (hM ⟨p, hp, rfl⟩) w
      simpa [p] using hle
    refine top_unique (le_of_not_gt fun hltM ↦ ?_)
    have hneM : M.1 w ≠ ⊤ := hltM.ne
    have hcontra := hnat ((M.1 w).toNat + 1)
    have hlt_cast : (M.1 w) < (((M.1 w).toNat + 1 : ℕ) : ℕ∞) := by
      conv_lhs => rw [← ENat.natCast_toNat hneM]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    exact absurd (lt_of_lt_of_le hlt_cast hcontra) (lt_irrefl _)

private theorem splitPoly_add {X : Type u} {f₁ f₂ : PowerSeriesENat X} {p : List X →₀ ℕ}
    (hp : polyLe p (f₁ + f₂)) :
    ∃ p₁ p₂ : List X →₀ ℕ, polyLe p₁ f₁ ∧ polyLe p₂ f₂ ∧ p = p₁ + p₂ := by
  classical
  let g₁ : List X → ℕ := fun w ↦ if f₁ w = ⊤ then p w else min (p w) (f₁ w).toNat
  let g₂ : List X → ℕ := fun w ↦ p w - g₁ w
  have hg₁_le : ∀ w, g₁ w ≤ p w := fun w ↦ by
    dsimp [g₁]; split_ifs
    · exact le_rfl
    · exact Nat.min_le_left _ _
  let p₁ : List X →₀ ℕ := Finsupp.onFinset p.support g₁ fun w hw ↦
    Finsupp.mem_support_iff.mpr fun hp0 ↦ hw (by simp [g₁, hp0])
  let p₂ : List X →₀ ℕ := Finsupp.onFinset p.support g₂ fun w hw ↦
    Finsupp.mem_support_iff.mpr fun hp0 ↦ hw (by simp [g₂, hp0])
  refine ⟨p₁, p₂, fun w ↦ ?_, fun w ↦ ?_, Finsupp.ext fun w ↦ ?_⟩
  · simp only [p₁, Finsupp.onFinset_apply, g₁]
    split_ifs with h1
    · rw [h1]; exact le_top
    · exact (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (le_of_eq (ENat.natCast_toNat h1))
  · simp only [p₂, Finsupp.onFinset_apply, g₂]
    by_cases h1 : f₁ w = ⊤
    · simp [g₁, h1]
    · dsimp [g₁]; rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h1 h')]
      by_cases hle : p w ≤ (f₁ w).toNat
      · simp [min_eq_left hle]
      · have hlt : (f₁ w).toNat < p w := Nat.lt_of_not_ge hle
        rw [min_eq_right hlt.le]
        have hsum : (f₁ w) + ((p w - (f₁ w).toNat : ℕ) : ℕ∞) ≤ f₁ w + f₂ w := by
          conv_lhs =>
            arg 1
            rw [← ENat.natCast_toNat h1]
          rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
          exact hp w
        exact (ENat.add_le_add_iff_left h1).mp hsum
  · simp only [Finsupp.add_apply, p₁, p₂, Finsupp.onFinset_apply, g₂]
    exact (Nat.add_sub_of_le (hg₁_le w)).symm

private theorem ps_op_zero {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 0 → B) :
    OrderedAlgebra.op SemiringOp.zero a = semiringZero B := by
  congr 1; funext i; exact i.elim0

private theorem ps_op_one {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 0 → B) :
    OrderedAlgebra.op SemiringOp.one a = semiringOne B := by
  congr 1; funext i; exact i.elim0

private theorem ps_op_add {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 2 → B) :
    OrderedAlgebra.op SemiringOp.add a = semiringAdd (a 0) (a 1) := by
  congr 1; funext i; fin_cases i <;> rfl

private theorem ps_op_mul {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 2 → B) :
    OrderedAlgebra.op SemiringOp.mul a = semiringMul (a 0) (a 1) := by
  congr 1; funext i; fin_cases i <;> rfl

private theorem liftSeriesFun_op {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) {n : ℕ} (f : SemiringOp n) (a : Fin n → CountablePowerSeries X) :
    liftSeriesFun hB h (OrderedAlgebra.op (Sig := SemiringSig) f a) =
      OrderedAlgebra.op (Sig := SemiringSig) f (fun i ↦ liftSeriesFun hB h (a i)) := by
  cases f with
  | zero =>
    rw [ps_op_zero (B := B)]
    refine (isLUB_liftSeriesFun hB h _).unique ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp0 : p = 0 := Finsupp.ext fun w ↦ by
        have hle : (p w : ℕ∞) ≤ 0 := hp w
        simpa using hle
      rw [hp0, evalPoly_zero hB h]
    · exact hb ⟨0, fun _ ↦ bot_le, (evalPoly_zero hB h).symm⟩
  | one =>
    rw [ps_op_one (B := B)]
    refine (isLUB_liftSeriesFun hB h _).unique ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hle1 : p ≤ Finsupp.single [] 1 := fun w ↦ by
        by_cases hw : w = []
        · subst hw
          have hpw : (p [] : ℕ∞) ≤ 1 := by simpa using hp []
          simpa using hpw
        · have hpw : (p w : ℕ∞) ≤ 0 := by simpa [hw] using hp w
          have hp0 : p w = 0 := by simpa using hpw
          simp [hp0]
      calc evalPoly hB h p ≤ evalPoly hB h (Finsupp.single [] 1) := evalPoly_mono hB h hle1
        _ = semiringOne B := by
          rw [evalPoly_single hB h, semiringNsmul_succ, semiringNsmul_zero,
            semiringAdd_zero hB, semiringWordEval_nil]
    · exact hb ⟨Finsupp.single [] 1, fun w ↦ by by_cases hw : w = [] <;> simp [hw], by
        rw [evalPoly_single hB h, semiringNsmul_succ, semiringNsmul_zero,
          semiringAdd_zero hB, semiringWordEval_nil]⟩
  | add =>
    rw [ps_op_add (B := B)]
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB (Sig := SemiringSig) SemiringOp.add
      (fun i ↦ polyApproxSet hB h (a i).1)
      (fun i ↦ ⟨evalPoly hB h 0, 0, fun _ ↦ bot_le, rfl⟩)
      (fun i ↦ polyApproxSet_countable hB h (a i))
      (fun i ↦ polyApproxSet_directed hB h (a i).1)
      (fun i ↦ liftSeriesFun hB h (a i)) (fun i ↦ isLUB_liftSeriesFun hB h (a i))
    rw [ps_op_add (B := B)] at hop
    refine (isLUB_liftSeriesFun hB h (a 0 + a 1)).unique ⟨?_, fun c hc ↦ hop.2 ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨p₀, p₁, hp₀, hp₁, rfl⟩ := splitPoly_add hp
      rw [evalPoly_add hB h]
      exact hop.1 ⟨fun i ↦ if i.val = 0 then evalPoly hB h p₀ else evalPoly hB h p₁,
        pair_mem ⟨p₀, hp₀, rfl⟩ ⟨p₁, hp₁, rfl⟩, ps_op_add _⟩
    · rintro _ ⟨b, hb, rfl⟩
      rcases hb 0 with ⟨p₀, hp₀, hb₀⟩; rcases hb 1 with ⟨p₁, hp₁, hb₁⟩
      rw [ps_op_add, hb₀, hb₁, ← evalPoly_add hB h]
      refine hc ⟨p₀ + p₁, fun w ↦ ?_, rfl⟩
      change (p₀ w : ℕ∞) + (p₁ w : ℕ∞) ≤ (a 0).1 w + (a 1).1 w
      exact add_le_add (hp₀ w) (hp₁ w)
  | mul =>
    rw [ps_op_mul (B := B)]
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB (Sig := SemiringSig) SemiringOp.mul
      (fun i ↦ polyApproxSet hB h (a i).1)
      (fun i ↦ ⟨evalPoly hB h 0, 0, fun _ ↦ bot_le, rfl⟩)
      (fun i ↦ polyApproxSet_countable hB h (a i))
      (fun i ↦ polyApproxSet_directed hB h (a i).1)
      (fun i ↦ liftSeriesFun hB h (a i)) (fun i ↦ isLUB_liftSeriesFun hB h (a i))
    rw [ps_op_mul (B := B)] at hop
    refine (isLUB_liftSeriesFun hB h (a 0 * a 1)).unique ⟨?_, fun c hc ↦ hop.2 ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hmul_lub := IsOmegaContinuousAlgebra.map_op_isLUB (Sig := SemiringSig) SemiringOp.mul
        (fun i : Fin 2 ↦ polyToSeriesSet (a i).1)
        (fun _ ↦ ⟨polyToSeries 0, 0, fun _ ↦ bot_le, rfl⟩)
        (fun i ↦ polyToSeriesSet_countable (a i))
        (fun i ↦ polyToSeriesSet_directed (a i).1)
        a (fun i ↦ isLUB_polyToSeriesSet (a i))
      let S_sub : Set (CountablePowerSeries X) :=
        { y | ∃ b : Fin 2 → CountablePowerSeries X,
          (∀ i, b i ∈ polyToSeriesSet (a i).1) ∧ y = b 0 * b 1 }
      let S_prod : Set (PowerSeriesENat X) := (countablePowerSeriesSubalgebra X).subtype '' S_sub
      have hS_lub : IsLUB S_prod (a 0 * a 1).1 := by
        let u₀ : PowerSeriesENat X := ⟨fun w ↦ ⨆ s ∈ S_prod, s w⟩
        have hu₀_lub : IsLUB S_prod u₀ := isLUB_powerSeriesENat S_prod
        have hu₀_le : u₀ ≤ (a 0 * a 1).1 :=
          hu₀_lub.2 (by rintro _ ⟨y, hy, rfl⟩; exact hmul_lub.1 hy)
        have hu₀_mem : u₀ ∈ countablePowerSeriesSubalgebra X :=
          (a 0 * a 1).2.mono fun w hw ↦ by
            by_contra h0
            have hle : u₀ w ≤ 0 := by
              calc u₀ w ≤ (a 0 * a 1).1 w := PowerSeriesENat.le_def.mp hu₀_le w
                _ = 0 := Function.notMem_support.mp h0
            exact hw (le_antisymm hle bot_le)
        have hle_u₀ : (a 0 * a 1) ≤ ⟨u₀, hu₀_mem⟩ :=
          hmul_lub.2 fun y hy ↦ hu₀_lub.1 ⟨y, hy, rfl⟩
        exact (le_antisymm hle_u₀ hu₀_le) ▸ hu₀_lub
      have hS_dir : DirectedOn (· ≤ ·) S_prod := by
        rintro _ ⟨_, ⟨b₁, hb₁, rfl⟩, rfl⟩ _ ⟨_, ⟨b₂, hb₂, rfl⟩, rfl⟩
        obtain ⟨z₀, hz₀, h₁₀, h₂₀⟩ := polyToSeriesSet_directed (a 0).1 (b₁ 0) (hb₁ 0) (b₂ 0) (hb₂ 0)
        obtain ⟨z₁, hz₁, h₁₁, h₂₁⟩ := polyToSeriesSet_directed (a 1).1 (b₁ 1) (hb₁ 1) (b₂ 1) (hb₂ 1)
        refine ⟨(z₀ * z₁).1, ⟨z₀ * z₁, ⟨fun i ↦ if i.val = 0 then z₀ else z₁,
          pair_mem hz₀ hz₁, rfl⟩, rfl⟩, ?_, ?_⟩
        · exact OrderedAlgebra.op_mono (Sig := SemiringSig) (A := PowerSeriesENat X)
            SemiringOp.mul
            (a := fun i : Fin 2 ↦ (b₁ i).1)
            (b := fun i : Fin 2 ↦ if i.val = 0 then z₀.1 else z₁.1)
            fun i ↦ by fin_cases i <;> [exact h₁₀; exact h₁₁]
        · exact OrderedAlgebra.op_mono (Sig := SemiringSig) (A := PowerSeriesENat X)
            SemiringOp.mul
            (a := fun i : Fin 2 ↦ (b₂ i).1)
            (b := fun i : Fin 2 ↦ if i.val = 0 then z₀.1 else z₁.1)
            fun i ↦ by fin_cases i <;> [exact h₂₀; exact h₂₁]
      obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hpb⟩ := exists_polyLe_of_isLUB (D := S_prod)
        ⟨(polyToSeries 0 * polyToSeries 0).1,
          ⟨polyToSeries 0 * polyToSeries 0, ⟨fun _ ↦ polyToSeries 0,
            fun _ ↦ ⟨0, fun _ ↦ bot_le, rfl⟩, rfl⟩, rfl⟩⟩
        hS_dir hS_lub hp
      rcases hb 0 with ⟨p₀, hp₀, hb₀⟩; rcases hb 1 with ⟨p₁, hp₁, hb₁⟩
      have hle_mul : p ≤ mulPoly p₀ p₁ := fun w ↦ by
        rw [← Nat.cast_le (α := ℕ∞)]
        simp_rw [← polyToSeries_apply]
        rw [polyToSeries_mul]
        have hb_eq : b 0 * b 1 = polyToSeries p₀ * polyToSeries p₁ := by rw [hb₀, hb₁]
        exact (hpb w).trans (le_of_eq (congrArg (fun f : CountablePowerSeries X ↦ f.1 w) hb_eq))
      calc evalPoly hB h p ≤ evalPoly hB h (mulPoly p₀ p₁) := evalPoly_mono hB h hle_mul
        _ = semiringMul (evalPoly hB h p₀) (evalPoly hB h p₁) := evalPoly_mulPoly hB h p₀ p₁
        _ ≤ semiringMul (liftSeriesFun hB h (a 0)) (liftSeriesFun hB h (a 1)) :=
            hop.1 ⟨fun i ↦ if i.val = 0 then evalPoly hB h p₀ else evalPoly hB h p₁,
              pair_mem ⟨p₀, hp₀, rfl⟩ ⟨p₁, hp₁, rfl⟩, ps_op_mul _⟩
    · rintro _ ⟨b, hb, rfl⟩
      rcases hb 0 with ⟨p₀, hp₀, hb₀⟩; rcases hb 1 with ⟨p₁, hp₁, hb₁⟩
      rw [ps_op_mul, hb₀, hb₁, ← evalPoly_mulPoly hB h]
      refine hc ⟨mulPoly p₀ p₁, fun w ↦ ?_, rfl⟩
      rw [← polyToSeries_apply, polyToSeries_mul, CountablePowerSeries.coe_mul,
        PowerSeriesENat.mul_apply, CountablePowerSeries.coe_mul, PowerSeriesENat.mul_apply]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul' (hp₀ _) (hp₁ _)

/-- Canonical $\omega$-continuous morphism `CountablePowerSeries X → B` extending $h : X \to B$
into any $\omega$-continuous ordered semiring $B$ (Example 6.1, `Regalg.tex`, lines 577–582,
589–591). -/
noncomputable def CountablePowerSeries.lift {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) : OmegaContinuousHom SemiringSig (CountablePowerSeries X) B where
  toOrderHom :=
    ⟨liftSeriesFun hB h, fun _ _ hle ↦ (isLUB_liftSeriesFun hB h _).2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact (isLUB_liftSeriesFun hB h _).1 ⟨p, fun w ↦ (hp w).trans (hle w), rfl⟩)⟩
  map_bot' := (liftSeriesFun_op hB h SemiringOp.zero Fin.elim0).trans
    ((ps_op_zero _).trans (semiringZero_eq_bot hB))
  map_op' := fun f a ↦ liftSeriesFun_op hB h f a
  map_isLUB' D hne hcnt hdir U hU := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      refine (isLUB_liftSeriesFun hB h _).2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (isLUB_liftSeriesFun hB h _).1 ⟨p, fun w ↦ (hp w).trans (hU.1 hf w), rfl⟩
    · intro b hb
      refine (isLUB_liftSeriesFun hB h U).2 ?_
      rintro _ ⟨p, hp, rfl⟩
      let supS : CountablePowerSeries X :=
        ⟨⟨fun w ↦ ⨆ f ∈ D, f.1 w⟩, countable_support_biUnion hcnt⟩
      have hsup : IsLUB D supS :=
        ⟨fun f hf w ↦ le_biSup (fun g : CountablePowerSeries X ↦ g.1 w) hf,
         fun _ hg w ↦ iSup₂_le fun g hg' ↦ hg hg' w⟩
      have hU_coe : IsLUB ((countablePowerSeriesSubalgebra X).subtype '' D) U.1 := by
        rw [congrArg Subtype.val (hU.unique hsup)]
        refine ⟨?_, fun _ hg w ↦ iSup₂_le fun g hg' ↦ hg ⟨g, hg', rfl⟩ w⟩
        rintro _ ⟨f, hf, rfl⟩ w
        exact le_biSup (fun g : CountablePowerSeries X ↦ g.1 w) hf
      have hdir_coe : DirectedOn (· ≤ ·) ((countablePowerSeriesSubalgebra X).subtype '' D) := by
        rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
        obtain ⟨f, hf, h₁, h₂⟩ := hdir f₁ hf₁ f₂ hf₂
        exact ⟨f.1, ⟨f, hf, rfl⟩, h₁, h₂⟩
      obtain ⟨g, ⟨f, hf, rfl⟩, hpf⟩ := exists_polyLe_of_isLUB (hne.image _) hdir_coe hU_coe hp
      exact ((isLUB_liftSeriesFun hB h f).1 ⟨p, hpf, rfl⟩).trans (hb ⟨f, hf, rfl⟩)

@[simp, grind =]
theorem CountablePowerSeries.lift_singletonSeries {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities)
    (h : X → B) (x : X) :
    CountablePowerSeries.lift hB h (singletonSeries x) = h x := by
  classical
  refine (isLUB_liftSeriesFun hB h (singletonSeries x)).unique ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hle1 : p ≤ Finsupp.single [x] 1 := fun w ↦ by
      by_cases hw : w = [x]
      · subst hw
        have hpw : (p [x] : ℕ∞) ≤ 1 := by simpa using hp [x]
        simpa using hpw
      · have hpw : (p w : ℕ∞) ≤ 0 := by simpa [hw] using hp w
        have hp0 : p w = 0 := by simpa using hpw
        simp [hp0]
    calc evalPoly hB h p ≤ evalPoly hB h (Finsupp.single [x] 1) := evalPoly_mono hB h hle1
      _ = h x := by
        rw [evalPoly_single hB h, semiringNsmul_succ, semiringNsmul_zero, semiringAdd_zero hB,
          semiringWordEval_cons, semiringWordEval_nil, semiringMul_one hB]
  · refine hb ⟨Finsupp.single [x] 1, fun w ↦ ?_, by
      rw [evalPoly_single hB h, semiringNsmul_succ, semiringNsmul_zero, semiringAdd_zero hB,
        semiringWordEval_cons, semiringWordEval_nil, semiringMul_one hB]⟩
    by_cases hw : w = [x]
    · subst hw; simp
    · simp [hw]

/-- Uniqueness of $\omega$-continuous morphisms out of `CountablePowerSeries X` determined on
singleton series `singletonSeries x`. -/
theorem CountablePowerSeries.hom_ext {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B]
    {g₁ g₂ : OmegaContinuousHom SemiringSig (CountablePowerSeries X) B}
    (h : ∀ x, g₁ (singletonSeries x) = g₂ (singletonSeries x)) : g₁ = g₂ := by
  classical
  have hmul_op : ∀ u v : CountablePowerSeries X,
      u * v = OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul
        (fun i : Fin 2 ↦ if i.val = 0 then u else v) := fun _ _ ↦ Subtype.ext rfl
  have hadd_op : ∀ u v : CountablePowerSeries X,
      u + v = OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add
        (fun i : Fin 2 ↦ if i.val = 0 then u else v) := fun _ _ ↦ Subtype.ext rfl
  have hword : ∀ w : List X, g₁ (polyToSeries (Finsupp.single w 1)) =
      g₂ (polyToSeries (Finsupp.single w 1)) := fun w ↦ by
    induction w with
    | nil =>
      have hone : polyToSeries (Finsupp.single ([] : List X) 1) =
          OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one Fin.elim0 := by
        apply Subtype.ext; ext u
        rw [CountablePowerSeries.op_one, CountablePowerSeries.coe_one,
          polyToSeries_apply, PowerSeriesENat.one_apply]
        by_cases hu : u = [] <;> simp [hu]
      rw [hone, g₁.map_op, g₂.map_op]
      congr 1; funext i; exact i.elim0
    | cons x xs ih =>
      have hcons : polyToSeries (Finsupp.single (x :: xs) 1) =
          OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul (fun i : Fin 2 ↦
            if i.val = 0 then singletonSeries x else polyToSeries (Finsupp.single xs 1)) := by
        have hmul := polyToSeries_mul (Finsupp.single [x] 1) (Finsupp.single xs 1)
        have hsx : polyToSeries (Finsupp.single [x] 1) = singletonSeries x := by
          apply Subtype.ext; ext u
          rw [polyToSeries_apply]
          by_cases hu : u = [x] <;> simp [hu]
        have hmp : mulPoly (Finsupp.single [x] 1) (Finsupp.single xs 1) =
            Finsupp.single (x :: xs) 1 := by
          ext u; simp [mulPoly]
        rw [← hmp, hmul, hsx, hmul_op]
      rw [hcons, g₁.map_op, g₂.map_op]
      congr 1; funext i; fin_cases i
      · exact h x
      · exact ih
  have hsingle : ∀ (w : List X) (n : ℕ), g₁ (polyToSeries (Finsupp.single w n)) =
      g₂ (polyToSeries (Finsupp.single w n)) := fun w n ↦ by
    induction n with
    | zero =>
      have hbot : polyToSeries (Finsupp.single w 0) = ⊥ := by apply Subtype.ext; ext u; simp
      rw [hbot, g₁.map_bot, g₂.map_bot]
    | succ n ih =>
      have hadd : polyToSeries (Finsupp.single w (n + 1)) =
          OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add (fun i : Fin 2 ↦
            if i.val = 0 then polyToSeries (Finsupp.single w 1)
            else polyToSeries (Finsupp.single w n)) := by
        rw [← hadd_op, ← polyToSeries_add, ← Finsupp.single_add, Nat.add_comm 1 n]
      rw [hadd, g₁.map_op, g₂.map_op]
      congr 1; funext i; fin_cases i
      · exact hword w
      · exact ih
  have hpoly : ∀ p : List X →₀ ℕ, g₁ (polyToSeries p) = g₂ (polyToSeries p) := fun p ↦ by
    induction p using Finsupp.induction with
    | zero =>
      have hbot : polyToSeries (0 : List X →₀ ℕ) = ⊥ := by apply Subtype.ext; ext u; simp
      rw [hbot, g₁.map_bot, g₂.map_bot]
    | single_add w n p _ _ ih =>
      rw [polyToSeries_add, hadd_op, g₁.map_op, g₂.map_op]
      congr 1; funext i; fin_cases i
      · exact hsingle w n
      · exact ih
  ext f
  have h1 := g₁.map_isLUB (D := polyToSeriesSet f.1) ⟨polyToSeries 0, 0, fun _ ↦ bot_le, rfl⟩
    (polyToSeriesSet_countable f) (polyToSeriesSet_directed f.1) (isLUB_polyToSeriesSet f)
  have h2 := g₂.map_isLUB (D := polyToSeriesSet f.1) ⟨polyToSeries 0, 0, fun _ ↦ bot_le, rfl⟩
    (polyToSeriesSet_countable f) (polyToSeriesSet_directed f.1) (isLUB_polyToSeriesSet f)
  have himg : (g₁ '' polyToSeriesSet f.1) = (g₂ '' polyToSeriesSet f.1) := by
    ext y
    simp only [Set.mem_image, polyToSeriesSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨polyToSeries p, ⟨p, hp, rfl⟩, (hpoly p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨polyToSeries p, ⟨p, hp, rfl⟩, hpoly p⟩
  rw [himg] at h1
  exact h1.unique h2

/-- **Universal property of $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ (Example 6.1,
`Regalg.tex`, lines 577–582, 589–591)**: `CountablePowerSeries X` is the free $\omega$-continuous
semiring on $X$. -/
@[expose] noncomputable def CountablePowerSeries.liftEquiv {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) :
    (X → B) ≃ OmegaContinuousHom SemiringSig (CountablePowerSeries X) B where
  toFun := CountablePowerSeries.lift hB
  invFun g x := g (singletonSeries x)
  left_inv h := funext (CountablePowerSeries.lift_singletonSeries hB h)
  right_inv g := CountablePowerSeries.hom_ext fun x ↦
    CountablePowerSeries.lift_singletonSeries hB (fun y ↦ g (singletonSeries y)) x

@[simp, grind =]
theorem CountablePowerSeries.liftEquiv_apply {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) :
    (CountablePowerSeries.liftEquiv hB h :
      OmegaContinuousHom SemiringSig (CountablePowerSeries X) B) =
      CountablePowerSeries.lift hB h := rfl

/-- Canonical $\omega$-continuous algebra isomorphism between the free $\omega$-continuous
semiring $F_\omega(X)$ and `CountablePowerSeries X` (Example 6.1, `Regalg.tex`, lines 577–582,
589–591). -/
noncomputable def freeOmegaSemiringIsoCountablePowerSeries (X : Type) :
    OmegaContinuousIso SemiringSig
      (FreeOmegaAlgebra SemiringSig semiringInequalities X)
      (CountablePowerSeries X) :=
  let f : OmegaContinuousHom SemiringSig
      (FreeOmegaAlgebra SemiringSig semiringInequalities X) (CountablePowerSeries X) :=
    FreeOmegaAlgebra.liftEquiv (satisfiesInequalities_countablePowerSeries X) singletonSeries
  let g : OmegaContinuousHom SemiringSig
      (CountablePowerSeries X) (FreeOmegaAlgebra SemiringSig semiringInequalities X) :=
    CountablePowerSeries.liftEquiv FreeOmegaAlgebra.satisfiesInequalities FreeOmegaAlgebra.var
  have hgf : g.comp f = OmegaContinuousHom.id SemiringSig _ := FreeOmegaAlgebra.hom_ext fun x ↦ by
    simp only [f, g, OmegaContinuousHom.comp_apply, FreeOmegaAlgebra.liftEquiv_apply_var,
      CountablePowerSeries.liftEquiv_apply, CountablePowerSeries.lift_singletonSeries,
      OmegaContinuousHom.id_apply]
  have hfg : f.comp g = OmegaContinuousHom.id SemiringSig _ :=
    CountablePowerSeries.hom_ext fun x ↦ by
      simp only [f, g, OmegaContinuousHom.comp_apply, CountablePowerSeries.liftEquiv_apply,
        CountablePowerSeries.lift_singletonSeries, FreeOmegaAlgebra.liftEquiv_apply_var,
        OmegaContinuousHom.id_apply]
  omegaContinuousIsoOfHom f g (fun r ↦ DFunLike.congr_fun hgf r)
    (fun s ↦ DFunLike.congr_fun hfg s)

@[simp, grind =]
theorem freeOmegaSemiringIsoCountablePowerSeries_var (X : Type) (x : X) :
    freeOmegaSemiringIsoCountablePowerSeries X (FreeOmegaAlgebra.var x) = singletonSeries x :=
  (omegaContinuousIsoOfHom_apply (Sig := SemiringSig) _ _ _ _
    (FreeOmegaAlgebra.var (E := semiringInequalities) x)).trans
    (FreeOmegaAlgebra.liftEquiv_apply_var
      (satisfiesInequalities_countablePowerSeries X) singletonSeries x)

end FreeCountablePowerSeries

/-! ### Algebraic Power Series
$\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ -/

section AlgebraicPowerSeries

/-- The ordered subalgebra $\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ of
algebraic power series in `CountablePowerSeries X` denoted by regular coterms
(Example 6.1, `Regalg.tex`, lines 583–584, 592–595). -/
@[expose] noncomputable def algebraicPowerSeriesSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountablePowerSeries X) :=
  deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig) (singletonSeries (X := X))

/-- The semiring $\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ of algebraic
elements of $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ (Example 6.1, `Regalg.tex`,
lines 583–584, 592–595). -/
abbrev AlgebraicPowerSeries (X : Type) : Type :=
  DeltaImageAlgebra (QuasiRegularFamily.regular SemiringSig) (singletonSeries (X := X))

/-- `AlgebraicPowerSeries X` satisfies every inequality in `semiringInequalities`. -/
theorem satisfiesInequalities_algebraicPowerSeries (X : Type) :
    SatisfiesInequalities (AlgebraicPowerSeries X) semiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_countablePowerSeries X)
    (algebraicPowerSeriesSubalgebra X)

/-- Generator embedding $X \to \mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$.
-/
@[expose] noncomputable def AlgebraicPowerSeries.var {X : Type} (x : X) :
    AlgebraicPowerSeries X :=
  deltaImageVar (QuasiRegularFamily.regular SemiringSig) singletonSeries x

@[simp, grind =]
theorem AlgebraicPowerSeries.coe_var {X : Type} (x : X) :
    ((AlgebraicPowerSeries.var x : AlgebraicPowerSeries X) : CountablePowerSeries X) =
      singletonSeries x :=
  coe_deltaImageVar (QuasiRegularFamily.regular SemiringSig) singletonSeries x

/-- **Free regular semiring isomorphism (Example 6.1, `Regalg.tex`, lines 583–584, 592–595)**:
the free regular semiring $F_\Delta(X)$ ($\Delta = \Delta_{\mathrm{reg}}$) is isomorphic as a
$\Delta_{\mathrm{reg}}$-algebra to
$\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ (`AlgebraicPowerSeries X`). -/
noncomputable def freeRegularSemiringIsoAlgebraicPowerSeries (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig) semiringInequalities X)
      (AlgebraicPowerSeries X) :=
  deltaImageIsoOfOmegaIso (QuasiRegularFamily.regular SemiringSig)
    (freeOmegaSemiringIsoCountablePowerSeries X)
    FreeOmegaAlgebra.var singletonSeries
    (freeOmegaSemiringIsoCountablePowerSeries_var X)

@[simp, grind =]
theorem freeRegularSemiringIsoAlgebraicPowerSeries_var (X : Type) (x : X) :
    freeRegularSemiringIsoAlgebraicPowerSeries X
      (FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x) =
      AlgebraicPowerSeries.var x := by
  apply Subtype.ext
  change (freeOmegaSemiringIsoCountablePowerSeries X)
    ((FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x :
      FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig) semiringInequalities X) :
      FreeOmegaAlgebra SemiringSig semiringInequalities X) =
    ((AlgebraicPowerSeries.var x : AlgebraicPowerSeries X) : CountablePowerSeries X)
  rw [FreeDeltaAlgebra.coe_var, AlgebraicPowerSeries.coe_var]
  exact freeOmegaSemiringIsoCountablePowerSeries_var X x

/-- Uniqueness of $\Delta_{\mathrm{reg}}$-algebra morphisms out of `AlgebraicPowerSeries X`
determined on generators `AlgebraicPowerSeries.var x`. -/
theorem AlgebraicPowerSeries.hom_ext {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B]
      [IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) B]
    {g₁ g₂ : DeltaRegularHom (QuasiRegularFamily.regular SemiringSig) (AlgebraicPowerSeries X) B}
    (h : ∀ x : X, g₁ (AlgebraicPowerSeries.var x) = g₂ (AlgebraicPowerSeries.var x)) :
    g₁ = g₂ :=
  deltaImage_hom_ext (QuasiRegularFamily.regular SemiringSig) h

/-- **Universal property of $\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$
(Example 6.1, `Regalg.tex`, lines 583–584, 592–595)**: `AlgebraicPowerSeries X` is the free
regular semiring on $X$. -/
noncomputable def AlgebraicPowerSeries.liftEquiv {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B]
      [IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) B]
    (hB : SatisfiesInequalities B semiringInequalities) :
    (X → B) ≃ DeltaRegularHom (QuasiRegularFamily.regular SemiringSig)
      (AlgebraicPowerSeries X) B where
  toFun h :=
    (FreeDeltaAlgebra.liftEquiv (QuasiRegularFamily.regular SemiringSig) hB h).comp
      (freeRegularSemiringIsoAlgebraicPowerSeries X).symm.toDeltaRegularHom
  invFun g x := g (AlgebraicPowerSeries.var x)
  left_inv h := funext fun x ↦ by
    have hsymm : (freeRegularSemiringIsoAlgebraicPowerSeries X).symm (AlgebraicPowerSeries.var x) =
        FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x := by
      rw [← freeRegularSemiringIsoAlgebraicPowerSeries_var X x]
      exact (freeRegularSemiringIsoAlgebraicPowerSeries X).symm_apply_apply _
    simp [hsymm]
  right_inv g := AlgebraicPowerSeries.hom_ext fun x ↦ by
    have hsymm : (freeRegularSemiringIsoAlgebraicPowerSeries X).symm (AlgebraicPowerSeries.var x) =
        FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x := by
      rw [← freeRegularSemiringIsoAlgebraicPowerSeries_var X x]
      exact (freeRegularSemiringIsoAlgebraicPowerSeries X).symm_apply_apply _
    simp [hsymm]

/-- Canonical $\Delta_{\mathrm{reg}}$-algebra isomorphism between the free completion
$I_{\Delta_{\mathrm{reg}}}(F(X))$ of the free ordered semiring and `AlgebraicPowerSeries X`. -/
noncomputable def deltaIdealFreeSemiringIsoAlgebraicPowerSeries (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (DeltaIdeal (QuasiRegularFamily.regular SemiringSig)
        (FreeOrderedAlgebra SemiringSig semiringInequalities X))
      (AlgebraicPowerSeries X) :=
  (freeDeltaAlgebraIsoDeltaIdeal (QuasiRegularFamily.regular SemiringSig)
    semiringInequalities X).symm.trans (freeRegularSemiringIsoAlgebraicPowerSeries X)

/-- Concrete intended-domain non-vacuity check for the free regular semiring
$\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ on `Bool`: the generators
`true` and `false` are distinct, the algebraic power series `var true` and `var false` have
distinct coefficients at `[true]`, and $F_\Delta(\mathrm{Bool}) \cong
\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle \mathrm{Bool}^* \rangle\rangle \cong
I_{\Delta_{\mathrm{reg}}}(F(\mathrm{Bool}))$ ($\Delta = \Delta_{\mathrm{reg}}$). -/
theorem freeRegularSemiring_nonvacuous :
    let Δ := QuasiRegularFamily.regular SemiringSig
    let E := semiringInequalities
    FreeDeltaAlgebra.var Δ (E := E) true ≠ FreeDeltaAlgebra.var Δ (E := E) false ∧
      (AlgebraicPowerSeries.var true).1.1 [true] = 1 ∧
      (AlgebraicPowerSeries.var false).1.1 [true] = 0 ∧
      Nonempty (DeltaRegularIso Δ (FreeDeltaAlgebra Δ E Bool) (AlgebraicPowerSeries Bool)) ∧
      Nonempty (DeltaRegularIso Δ (DeltaIdeal Δ (FreeOrderedAlgebra SemiringSig E Bool))
        (AlgebraicPowerSeries Bool)) := by
  intro Δ E
  have htrue : (AlgebraicPowerSeries.var true).1.1 [true] = 1 := by
    rw [AlgebraicPowerSeries.coe_var, singletonSeries_apply_self]
  have hfalse : (AlgebraicPowerSeries.var false).1.1 [true] = 0 := by
    rw [AlgebraicPowerSeries.coe_var, singletonSeries_apply_ne false (by decide)]
  refine ⟨fun hEq ↦ ?_, htrue, hfalse,
    ⟨freeRegularSemiringIsoAlgebraicPowerSeries Bool⟩,
    ⟨deltaIdealFreeSemiringIsoAlgebraicPowerSeries Bool⟩⟩
  have h1 := congrArg (fun r ↦ ((freeRegularSemiringIsoAlgebraicPowerSeries Bool r).1.1) [true]) hEq
  rw [freeRegularSemiringIsoAlgebraicPowerSeries_var,
    freeRegularSemiringIsoAlgebraicPowerSeries_var, htrue, hfalse] at h1
  exact one_ne_zero h1

end AlgebraicPowerSeries

end Papers.arxiv_1612_02106
