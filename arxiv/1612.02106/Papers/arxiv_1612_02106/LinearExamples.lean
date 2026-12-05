module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_1612_02106.LinearCoterms
public import Papers.arxiv_1612_02106.PowerSeriesExamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Linear Semiring Examples: Regular Languages and Rational Power Series

This module completes the formalization of Examples 6.1 and 6.3 from Section 6 of Zoltán Ésik and
Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
`Regalg.tex`, lines 585–602, 616–648), building on the linear
coterm family `linearSemiringFamily`, explicit unwindings, star-continuity, and $\{a^n b^n\}$
example in `Papers.arxiv_1612_02106.LinearCoterms`:

1. **Example 6.3 (`\label{ex:ex3}`, Regular Languages as the Free $\mathsf{LT}$-Idempotent
   Semiring, lines 616–648)**:
   bidirectional characterization `mem_linearLanguageSubalgebra_iff_exists_regularExpression`
   identifying `linearLanguageSubalgebra X` with languages denoted by Mathlib's
   `RegularExpression X` (using Kleene-star unwinding in one direction and stratified Arden /
   state elimination on finite right-linear systems in the other), canonical isomorphism
   `freeLinearIdempotentSemiringIsoRegularLang`, universal property `RegularLanguage.liftEquiv`,
   and ideal-completion isomorphism `deltaIdealFreeIdempotentSemiringIsoRegularLang`.
2. **Example 6.1 (Rational Power Series $\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^*
   \rangle\rangle$, lines 585–586, 596–601)**:
   independent characterization `CountablePowerSeries.evalRegExpr` / `IsRationalPowerSeries` of
   the $\mathsf{LT}$-subalgebra `RationalPowerSeries X` of `CountablePowerSeries X`, Kleene star
   laws `one_add_self_mul_kstar_eq_kstar_countablePowerSeries` and
   `countablePowerSeries_kstar_mul_le`, bidirectional linear-coterm equivalence
   `mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression`, canonical isomorphisms
   `linearPowerSeriesIsoRationalPowerSeries`, `freeLinearSemiringIsoRationalPowerSeries`, and
   `deltaIdealFreeSemiringIsoRationalPowerSeries`, universal property
   `RationalPowerSeries.liftEquiv`, and Kleene star realization via `Coterm.starTree`.
3. **Non-vacuity**: concrete intended-domain witnesses `freeLinearIdempotentSemiring_nonvacuous`
   and `freeLinearSemiring_nonvacuous` on `Bool`.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `linearLanguageSubalgebra`, `LinearLanguage`,
  `mem_linearLanguageSubalgebra_iff_exists_regularExpression`,
  `regularLanguageSubalgebra`, `RegularLanguage`,
  `linearLanguageSubalgebra_eq_regularLanguageSubalgebra`,
  `instIsDeltaRegularAlgebraRegularLanguage`, `satisfiesInequalities_regularLanguage`,
  `RegularLanguage.var`, `linearLanguageIsoRegularLanguage`,
  `freeLinearIdempotentSemiringIsoRegularLang`, `RegularLanguage.hom_ext`,
  `RegularLanguage.liftEquiv`, `deltaIdealFreeIdempotentSemiringIsoRegularLang`.
- `PowerSeriesENat.pow`, `PowerSeriesENat.partialStar`, `PowerSeriesENat.kstar`,
  `CountablePowerSeries.kstar`, `evalHom_starTree_countablePowerSeries`,
  `CountablePowerSeries.evalRegExpr`, `IsRationalPowerSeries`,
  `isRationalPowerSeries_iff_exists_regularExpression`, `linearPowerSeriesSubalgebra`,
  `LinearPowerSeries`, `one_add_self_mul_kstar_eq_kstar_countablePowerSeries`,
  `countablePowerSeries_kstar_mul_le`,
  `mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression`,
  `rationalPowerSeriesSubalgebra`, `RationalPowerSeries`,
  `linearPowerSeriesSubalgebra_eq_rationalPowerSeriesSubalgebra`,
  `instIsDeltaRegularAlgebraRationalPowerSeries`, `satisfiesInequalities_rationalPowerSeries`,
  `kstar_mem_rationalPowerSeriesSubalgebra`, `RationalPowerSeries.var`,
  `linearPowerSeriesIsoRationalPowerSeries`, `freeLinearSemiringIsoRationalPowerSeries`,
  `RationalPowerSeries.hom_ext`, `RationalPowerSeries.liftEquiv`,
  `deltaIdealFreeSemiringIsoRationalPowerSeries`.
- `freeLinearIdempotentSemiring_nonvacuous`, `freeLinearSemiring_nonvacuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

open scoped Computability

universe u v

private local instance instOrderedAlgebraCotermSemiringOpEx (X : Type u) :
    OrderedAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instOrderedAlgebra (Sig := SemiringSig)

private local instance instIsOmegaChainCompleteCotermSemiringOpEx (X : Type u) :
    Order.IsOmegaChainComplete (Coterm SemiringOp X) :=
  Coterm.instIsOmegaChainComplete (Sig := SemiringSig)

private local instance instIsOmegaContinuousAlgebraCotermSemiringOpEx (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instIsOmegaContinuousAlgebra (Sig := SemiringSig)

/-! ### Common Continuity and Supremum Helpers -/

section Helpers

private theorem evalHom_isLUB_of_monotoneTendsto {A : Type v}
    [OrderedAlgebra SemiringSig A] [IsOmegaContinuousAlgebra SemiringSig A]
    {X : Type u} (ρ : X → A) {c : ℕ → Coterm SemiringOp X} {t : Coterm SemiringOp X}
    (ht : Order.MonotoneTendsto c t) :
    IsLUB (Set.range (fun n ↦ Coterm.evalHom (Sig := SemiringSig) ρ (c n)))
      (Coterm.evalHom (Sig := SemiringSig) ρ t) := by
  have h := (Coterm.evalHom (Sig := SemiringSig) ρ).map_isLUB'
    (Set.range_nonempty c) (Set.countable_range c)
    (ht.monotone.directed_le.directedOn_range) ht.isLUB
  rwa [← Set.range_comp] at h

private theorem countableLanguage_coe_eq_iSup_of_isLUB {X : Type u}
    {c : ℕ → CountableLanguage X} {u : CountableLanguage X}
    (hu : IsLUB (Set.range c) u) : u.1 = ⨆ n : ℕ, (c n).1 := by
  apply le_antisymm _ (iSup_le fun n ↦ hu.1 ⟨n, rfl⟩)
  let L : Language X := ⨆ n : ℕ, (c n).1
  have hcnt : Set.Countable { w : List X | w ∈ L } := by
    rw [show { w : List X | w ∈ L } = ⋃ n : ℕ, { w : List X | w ∈ (c n).1 } from
      Set.ext fun _ ↦ by simp [L, Language.mem_iSup]]
    exact Set.countable_iUnion fun n ↦ (c n).2
  exact hu.2 (by rintro _ ⟨n, rfl⟩; exact le_iSup (fun m ↦ (c m).1) n :
    ⟨L, hcnt⟩ ∈ upperBounds (Set.range c))

private theorem countablePowerSeries_coe_eq_iSup_of_isLUB {X : Type u}
    {c : ℕ → CountablePowerSeries X} {u : CountablePowerSeries X}
    (hu : IsLUB (Set.range c) u) (w : List X) : u.1 w = ⨆ n : ℕ, (c n).1 w := by
  apply le_antisymm _ (iSup_le fun n ↦ hu.1 ⟨n, rfl⟩ w)
  let g : PowerSeriesENat X := ⟨fun v ↦ ⨆ n : ℕ, (c n).1 v⟩
  have hcnt : (Function.support g).Countable :=
    (Set.countable_iUnion fun n ↦ (c n).2).mono fun v hv ↦ by
      by_contra hnot
      exact hv (le_antisymm (iSup_le fun n ↦ by
        by_contra hne; exact hnot (Set.mem_iUnion.mpr ⟨n, ne_of_gt (lt_of_not_ge hne)⟩)) bot_le)
  exact hu.2 (by rintro _ ⟨n, rfl⟩ v; exact le_iSup (fun m ↦ (c m).1 v) n :
    ⟨g, hcnt⟩ ∈ upperBounds (Set.range c)) w

private theorem isLUB_trunc {X : Type u} (t : Coterm SemiringOp X) :
    IsLUB (Set.range fun d : ℕ ↦ t.trunc d) t := by
  refine ⟨by rintro _ ⟨d, rfl⟩; exact Coterm.trunc_le d t, fun u hu p l hp ↦ ?_⟩
  exact hu ⟨p.length + 1, rfl⟩ p l (by rw [Coterm.label_trunc]; simp [hp])

private theorem isDeltaRegularAlgebra_of_iso {Δ : QuasiRegularFamily SemiringSig}
    {A B : Type} [OrderedAlgebra SemiringSig A] [OrderedAlgebra SemiringSig B]
    [IsDeltaRegularAlgebra Δ A] (e : OrderedAlgebraIso SemiringSig A B) :
    IsDeltaRegularAlgebra Δ B where
  exists_isLUB_deltaSet := by
    rintro D ⟨t, ht, rfl⟩
    have hD : IsDeltaSet Δ A (e.symm '' Coterm.finApproxEval B t) :=
      ⟨t.map e.symm, Δ.map_mem e.symm ht,
        Coterm.image_finApproxEval_eq e.symm.toOrderedAlgebraHom t⟩
    obtain ⟨u, hu⟩ := IsDeltaRegularAlgebra.exists_isLUB_deltaSet hD
    refine ⟨e u, fun b hb ↦ by simpa using OrderHomClass.monotone e (hu.1 ⟨b, hb, rfl⟩),
      fun v hv ↦ ?_⟩
    have hle : u ≤ e.symm v :=
      hu.2 (by rintro _ ⟨b, hb, rfl⟩; exact OrderHomClass.monotone e.symm (hv hb))
    exact (e.apply_symm_apply v) ▸ OrderHomClass.monotone e hle
  map_op_isLUB_deltaSet := by
    intro n f D hD u hu
    have hDA : ∀ i, IsDeltaSet Δ A (e.symm '' D i) := fun i ↦ by
      rcases hD i with ⟨t, ht, hEq⟩
      exact ⟨t.map e.symm, Δ.map_mem e.symm ht,
        hEq ▸ Coterm.image_finApproxEval_eq e.symm.toOrderedAlgebraHom t⟩
    have huA : ∀ i, IsLUB (e.symm '' D i) (e.symm (u i)) := fun i ↦
      ⟨by rintro _ ⟨b, hb, rfl⟩; exact OrderHomClass.monotone e.symm ((hu i).1 hb),
       fun a ha ↦ by
         have hle : u i ≤ e a := (hu i).2 fun b hb ↦ by
           simpa using OrderHomClass.monotone e (ha ⟨b, hb, rfl⟩)
         simpa using OrderHomClass.monotone e.symm hle⟩
    have hop := IsDeltaRegularAlgebra.map_op_isLUB_deltaSet (Δ := Δ) f
      (fun i ↦ e.symm '' D i) hDA (fun i ↦ e.symm (u i)) huA
    refine ⟨by rintro _ ⟨b, hb, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (hb i),
      fun v hv ↦ ?_⟩
    have hle : OrderedAlgebra.op f (fun i ↦ e.symm (u i)) ≤ e.symm v := hop.2 fun _ h ↦ by
      rcases h with ⟨a, ha, rfl⟩
      have hb : ∀ i, e (a i) ∈ D i := fun i ↦ by
        rcases ha i with ⟨b, hbD, hab⟩; simpa [← hab] using hbD
      have h2 := OrderHomClass.monotone e.symm (hv ⟨fun i ↦ e (a i), hb, rfl⟩)
      rw [e.symm.map_op] at h2; simpa using h2
    have h3 := OrderHomClass.monotone e hle; rw [e.map_op] at h3; simpa using h3

private def regSum {X : Type} : ∀ {k : ℕ}, (Fin k → RegularExpression X) → RegularExpression X
  | 0, _ => 0
  | _ + 1, f => regSum (fun i ↦ f i.castSucc) + f (Fin.last _)

private def LeftMulReach {X : Type} (s₁ s₂ : Coterm SemiringOp X) : Prop :=
  ∃ p q : List ℕ, s₂.label p = some (.op 2 SemiringOp.mul) ∧ s₂.subtree (p ++ 0 :: q) = s₁

private theorem leftMulReach_irrefl {X : Type} {s : Coterm SemiringOp X} (hs : s.IsLinear) :
    ¬ LeftMulReach s s := by
  rintro ⟨p, q, hp, hsub⟩
  have hcyc : s.subtree (p ++ 0 :: (q ++ p)) = s.subtree p := by
    rw [show p ++ 0 :: (q ++ p) = (p ++ 0 :: q) ++ p by simp [List.append_assoc],
      ← Coterm.subtree_append, hsub]
  exact hs.2 p (q ++ p) hp hcyc

private theorem leftMulReach_trans {X : Type} {s₁ s₂ s₃ : Coterm SemiringOp X}
    (h₁₂ : LeftMulReach s₁ s₂) (h₂₃ : LeftMulReach s₂ s₃) : LeftMulReach s₁ s₃ := by
  rcases h₁₂ with ⟨p₂, q₂, _, hsub₂⟩
  rcases h₂₃ with ⟨p₃, q₃, hp₃, hsub₃⟩
  refine ⟨p₃, q₃ ++ p₂ ++ 0 :: q₂, hp₃, ?_⟩
  rw [show p₃ ++ 0 :: (q₃ ++ p₂ ++ 0 :: q₂) = (p₃ ++ 0 :: q₃) ++ (p₂ ++ 0 :: q₂) by
      simp [List.append_assoc],
    ← Coterm.subtree_append, hsub₃, hsub₂]

private theorem leftMulReach_of_subtree_right {X : Type} {s₁ s₂ s₃ : Coterm SemiringOp X}
    {r : List ℕ} (hr : s₃.subtree r = s₂) (h₁₂ : LeftMulReach s₁ s₂) :
    LeftMulReach s₁ s₃ := by
  rcases h₁₂ with ⟨p, q, hp, hsub⟩
  refine ⟨r ++ p, q, ?_, ?_⟩
  · rw [← Coterm.label_subtree, hr]; exact hp
  · rw [List.append_assoc, ← Coterm.subtree_append, hr]; exact hsub

private structure SemiringElimTarget (X A M : Type)
    [OrderedAlgebra SemiringSig A] [IsOmegaContinuousAlgebra SemiringSig A] [PartialOrder M] where
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  kstar : M → M
  eval : RegularExpression X → M
  eval_zero : eval 0 = zero
  eval_epsilon : eval 1 = one
  eval_add : ∀ p q, eval (p + q) = add (eval p) (eval q)
  eval_mul : ∀ p q, eval (p * q) = mul (eval p) (eval q)
  eval_star : ∀ p, eval p.star = kstar (eval p)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  zero_le : ∀ a, zero ≤ a
  add_le_add : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → add a₁ b₁ ≤ add a₂ b₂
  mul_le_mul : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → mul a₁ b₁ ≤ mul a₂ b₂
  one_add_kstar : ∀ a, add one (mul a (kstar a)) = kstar a
  kstar_mul_le : ∀ {a b y}, add (mul a y) b ≤ y → mul (kstar a) b ≤ y
  ρ : X → A
  toM : A → M
  toM_mono : Monotone toM
  toM_bot : toM ⊥ = zero
  toM_var : ∀ x : X, toM (ρ x) = eval (RegularExpression.char x)
  toM_op_zero : ∀ args : Fin 0 → A, toM (OrderedAlgebra.op SemiringOp.zero args) = zero
  toM_op_one : ∀ args : Fin 0 → A, toM (OrderedAlgebra.op SemiringOp.one args) = one
  toM_op_add : ∀ args : Fin 2 → A,
    toM (OrderedAlgebra.op SemiringOp.add args) = add (toM (args 0)) (toM (args 1))
  toM_op_mul : ∀ args : Fin 2 → A,
    toM (OrderedAlgebra.op SemiringOp.mul args) = mul (toM (args 0)) (toM (args 1))
  toM_le_of_trunc : ∀ (t : Coterm SemiringOp X) (y : M),
    (∀ d : ℕ, toM (Coterm.evalHom (Sig := SemiringSig) ρ (t.trunc d)) ≤ y) →
    toM (Coterm.evalHom (Sig := SemiringSig) ρ t) ≤ y

section ElimHelpers

variable {X A M : Type} [OrderedAlgebra SemiringSig A]
  [IsOmegaContinuousAlgebra SemiringSig A] [PartialOrder M]

private theorem target_add_right_comm (E : SemiringElimTarget X A M) (a b c : M) :
    E.add (E.add a b) c = E.add (E.add a c) b := by
  rw [E.add_assoc, E.add_comm b c, ← E.add_assoc]

private def mSum (E : SemiringElimTarget X A M) : ∀ {k : ℕ}, (Fin k → M) → M
  | 0, _ => E.zero
  | _ + 1, f => E.add (mSum E (fun i ↦ f i.castSucc)) (f (Fin.last _))

private theorem mSum_succ (E : SemiringElimTarget X A M) {k : ℕ} (f : Fin (k + 1) → M) :
    mSum E f = E.add (mSum E (fun i ↦ f i.castSucc)) (f (Fin.last k)) := rfl

private theorem mSum_const_zero (E : SemiringElimTarget X A M) :
    ∀ {k : ℕ}, mSum E (fun _ : Fin k ↦ E.zero) = E.zero
  | 0 => rfl
  | _ + 1 => by rw [mSum_succ, E.add_zero, mSum_const_zero]

private theorem mSum_add (E : SemiringElimTarget X A M) :
    ∀ {k : ℕ} (f g : Fin k → M), mSum E (fun i ↦ E.add (f i) (g i)) = E.add (mSum E f) (mSum E g)
  | 0, _, _ => (E.add_zero E.zero).symm
  | _ + 1, f, g => by
    rw [mSum_succ, mSum_succ, mSum_succ, mSum_add, E.add_assoc, E.add_assoc]
    congr 1
    rw [← E.add_assoc, E.add_comm (mSum E fun i ↦ g i.castSucc), E.add_assoc]

private theorem mul_mSum (E : SemiringElimTarget X A M) (a : M) :
    ∀ {k : ℕ} (f : Fin k → M), E.mul a (mSum E f) = mSum E (fun i ↦ E.mul a (f i))
  | 0, _ => E.mul_zero a
  | _ + 1, f => by rw [mSum_succ, E.left_distrib, mul_mSum, mSum_succ]

private theorem mSum_le (E : SemiringElimTarget X A M) :
    ∀ {k : ℕ} {f g : Fin k → M}, (∀ i, f i ≤ g i) → mSum E f ≤ mSum E g
  | 0, _, _, _ => le_rfl
  | _ + 1, _, _, h => E.add_le_add (mSum_le E fun i ↦ h i.castSucc) (h (Fin.last _))

private theorem mSum_single (E : SemiringElimTarget X A M) :
    ∀ {k : ℕ} (j₀ : Fin k) (f : Fin k → M), (∀ j, j ≠ j₀ → f j = E.zero) → mSum E f = f j₀
  | 0, j₀, _, _ => j₀.elim0
  | k + 1, j₀, f, hf => by
    rw [mSum_succ]
    refine Fin.lastCases (motive := fun j₀ ↦ (∀ j, j ≠ j₀ → f j = E.zero) →
        E.add (mSum E fun i ↦ f i.castSucc) (f (Fin.last k)) = f j₀)
      (fun hf ↦ ?_) (fun i hf ↦ ?_) j₀ hf
    · have h0 : (fun i : Fin k ↦ f i.castSucc) = fun _ ↦ E.zero := funext fun i ↦
        hf i.castSucc (Fin.castSucc_lt_last i).ne
      rw [h0, mSum_const_zero, E.zero_add]
    · rw [hf (Fin.last k) (Fin.castSucc_lt_last i).ne', E.add_zero]
      exact mSum_single E i (fun j ↦ f j.castSucc)
        fun j hj ↦ hf j.castSucc (fun hEq ↦ hj (Fin.castSucc_injective k hEq))

private theorem mSum_ite_eq (E : SemiringElimTarget X A M) {k : ℕ} (j₀ : Fin k) (f : Fin k → M) :
    mSum E (fun j : Fin k ↦ if j = j₀ then f j else E.zero) = f j₀ := by
  rw [mSum_single E j₀ _ fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hj h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private theorem eval_regSum (E : SemiringElimTarget X A M) :
    ∀ {k : ℕ} (f : Fin k → RegularExpression X), E.eval (regSum f) = mSum E (fun i ↦ E.eval (f i))
  | 0, _ => E.eval_zero
  | _ + 1, f => by rw [regSum, E.eval_add, eval_regSum, mSum_succ]

private theorem state_elimination_gen (E : SemiringElimTarget X A M) :
    ∀ (k : ℕ) (A : Fin k → Fin k → RegularExpression X) (B : Fin k → RegularExpression X),
      ∃ sol : Fin k → RegularExpression X,
        (∀ i : Fin k,
          E.add (mSum E (fun j : Fin k ↦ E.mul (E.eval (A i j)) (E.eval (sol j))))
            (E.eval (B i)) ≤ E.eval (sol i)) ∧
        (∀ Y : Fin k → M,
          (∀ i : Fin k, E.add (mSum E (fun j : Fin k ↦ E.mul (E.eval (A i j)) (Y j)))
            (E.eval (B i)) ≤ Y i) →
          ∀ i : Fin k, E.eval (sol i) ≤ Y i)
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  | k + 1, A, B => by
    let n : Fin (k + 1) := Fin.last k
    let A' : Fin k → Fin k → RegularExpression X := fun i j ↦
      A i.castSucc j.castSucc + A i.castSucc n * (A n n).star * A n j.castSucc
    let B' : Fin k → RegularExpression X := fun i ↦
      B i.castSucc + A i.castSucc n * (A n n).star * B n
    obtain ⟨sol', hsol'_pre, hsol'_least⟩ := state_elimination_gen E k A' B'
    let solLast : RegularExpression X :=
      (A n n).star * (regSum (fun j : Fin k ↦ A n j.castSucc * sol' j) + B n)
    let sol : Fin (k + 1) → RegularExpression X := Fin.snoc sol' solLast
    have hsol_cast : ∀ i : Fin k, sol i.castSucc = sol' i := fun i ↦ by simp [sol]
    have hsol_last : sol n = solLast := by simp [sol, n]
    have hsolLast_m : E.eval solLast =
        E.mul (E.kstar (E.eval (A n n)))
          (E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A n j.castSucc)) (E.eval (sol' j)))
            (E.eval (B n))) := by
      simp [solLast, E.eval_mul, E.eval_star, E.eval_add, eval_regSum]
    have hred_gen : ∀ (i : Fin k) (Z : Fin k → M) (CZ : M),
        CZ = E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A n j.castSucc)) (Z j))
          (E.eval (B n)) →
        E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A' i j)) (Z j)) (E.eval (B' i)) =
          E.add (E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A i.castSucc j.castSucc)) (Z j))
            (E.mul (E.eval (A i.castSucc n)) (E.mul (E.kstar (E.eval (A n n))) CZ)))
            (E.eval (B i.castSucc)) := by
      intro i Z CZ hCZ
      have hterm : ∀ j : Fin k, E.mul (E.eval (A' i j)) (Z j) =
          E.add (E.mul (E.eval (A i.castSucc j.castSucc)) (Z j))
            (E.mul (E.mul (E.eval (A i.castSucc n)) (E.kstar (E.eval (A n n))))
              (E.mul (E.eval (A n j.castSucc)) (Z j))) := fun j ↦ by
        simp only [A', E.eval_add, E.eval_mul, E.eval_star]; rw [E.right_distrib, E.mul_assoc]
      simp_rw [hterm, mSum_add, ← mul_mSum]
      simp only [B', E.eval_add, E.eval_mul, E.eval_star]
      rw [hCZ, E.left_distrib, E.left_distrib, ← E.mul_assoc, ← E.mul_assoc]
      set S₁ := mSum E fun j : Fin k ↦ E.mul (E.eval (A i.castSucc j.castSucc)) (Z j)
      set P := E.mul (E.eval (A i.castSucc n)) (E.kstar (E.eval (A n n)))
      set S₂ := mSum E fun j : Fin k ↦ E.mul (E.eval (A n j.castSucc)) (Z j)
      set b₁ := E.eval (B i.castSucc); set b₂ := E.eval (B n)
      rw [← E.add_assoc, target_add_right_comm E S₁ (E.mul P S₂) b₁, E.add_assoc, E.add_assoc,
        E.add_comm b₁ (E.add (E.mul P S₂) (E.mul P b₂)), ← E.add_assoc]
    refine ⟨sol, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [mSum_succ, hsol_last]; simp_rw [hsol_cast]
        set C := E.add (mSum E fun j : Fin k ↦
          E.mul (E.eval (A n j.castSucc)) (E.eval (sol' j))) (E.eval (B n))
        rw [target_add_right_comm E _ _ (E.eval (B n))]
        change E.add C (E.mul (E.eval (A n n)) (E.eval solLast)) ≤ E.eval solLast
        rw [hsolLast_m, ← E.mul_assoc, E.add_comm C _,
          show E.add (E.mul (E.mul (E.eval (A n n)) (E.kstar (E.eval (A n n)))) C) C =
              E.mul (E.add (E.mul (E.eval (A n n)) (E.kstar (E.eval (A n n)))) E.one) C by
            rw [E.right_distrib, E.one_mul],
          E.add_comm (E.mul _ _) E.one, E.one_add_kstar]
      · intro i
        rw [mSum_succ, hsol_cast, hsol_last, hsolLast_m]; simp_rw [hsol_cast]
        rw [← hred_gen i (fun j ↦ E.eval (sol' j)) _ rfl]; exact hsol'_pre i
    · intro Y hY
      set CY := E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A n j.castSucc)) (Y j.castSucc))
        (E.eval (B n))
      have hYn : E.mul (E.kstar (E.eval (A n n))) CY ≤ Y n := by
        apply E.kstar_mul_le
        have hlast := hY n; rw [mSum_succ] at hlast
        have hre : E.add (E.mul (E.eval (A n n)) (Y n)) CY =
            E.add (E.add (mSum E fun j : Fin k ↦
              E.mul (E.eval (A n j.castSucc)) (Y j.castSucc))
              (E.mul (E.eval (A n n)) (Y n))) (E.eval (B n)) := by
          dsimp only [CY]; rw [E.add_comm (E.mul (E.eval (A n n)) (Y n)), target_add_right_comm E]
        rwa [hre]
      have hY' : ∀ i : Fin k,
          E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (A' i j)) (Y j.castSucc))
            (E.eval (B' i)) ≤ Y i.castSucc := fun i ↦ by
        rw [hred_gen i (fun j ↦ Y j.castSucc) CY rfl]
        refine le_trans ?_ (hY i.castSucc)
        rw [mSum_succ]
        exact E.add_le_add (E.add_le_add le_rfl (E.mul_le_mul le_rfl hYn)) le_rfl
      have hsol'_le := hsol'_least (fun i ↦ Y i.castSucc) hY'
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [hsol_last, hsolLast_m]
        exact le_trans (E.mul_le_mul le_rfl
          (E.add_le_add (mSum_le E fun j ↦ E.mul_le_mul le_rfl (hsol'_le j)) le_rfl)) hYn
      · intro i; rw [hsol_cast]; exact hsol'_le i

private theorem exists_regularExpression_of_isLinear_gen (E : SemiringElimTarget X A M)
    {t : Coterm SemiringOp X} (ht : t.IsLinear) :
    ∃ r : RegularExpression X, E.eval r = E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ t) := by
  classical
  let evalM : Coterm SemiringOp X → M := fun s ↦ E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ s)
  let S : Finset (Coterm SemiringOp X) := ht.1.toFinset
  have hS_mem : ∀ s, s ∈ S ↔ ∃ p : List ℕ, t.subtree p = s := fun s ↦ ht.1.mem_toFinset
  have hS_lin : ∀ s ∈ S, s.IsLinear := fun s hs ↦ by
    obtain ⟨p, rfl⟩ := (hS_mem s).mp hs; exact Coterm.isLinear_subtree ht p
  have hS_sub : ∀ s ∈ S, ∀ r : List ℕ, s.subtree r ∈ S := fun s hs r ↦ by
    obtain ⟨p, rfl⟩ := (hS_mem s).mp hs
    exact (hS_mem _).mpr ⟨p ++ r, (Coterm.subtree_append t p r).symm⟩
  let rank : Coterm SemiringOp X → ℕ := fun s ↦ (S.filter fun u ↦ LeftMulReach u s).card
  have hrank_le : ∀ {s : Coterm SemiringOp X} (r : List ℕ), rank (s.subtree r) ≤ rank s :=
    fun {s} r ↦ Finset.card_le_card fun u hu ↦ by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, leftMulReach_of_subtree_right rfl hu.2⟩
  have hrank_lt : ∀ {u s : Coterm SemiringOp X},
      u ∈ S → s ∈ S → LeftMulReach u s → rank u < rank s := fun {u s} hu hs hreach ↦ by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun v hv ↦ by
        simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, leftMulReach_trans hv.2 hreach⟩,
      fun heq ↦ ?_⟩
    have humem : u ∈ S.filter (fun v ↦ LeftMulReach v s) := Finset.mem_filter.mpr ⟨hu, hreach⟩
    rw [← heq, Finset.mem_filter] at humem
    exact leftMulReach_irrefl (hS_lin u hu) humem.2
  have hbot_eval : evalM ⊥ = E.zero := by
    dsimp only [evalM]; rw [(Coterm.evalHom (Sig := SemiringSig) E.ρ).map_bot, E.toM_bot]
  have hmain : ∀ m : ℕ, ∀ s ∈ S, rank s ≤ m →
      ∃ r : RegularExpression X, E.eval r = evalM s := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let C : Finset (Coterm SemiringOp X) := S.filter fun s ↦ rank s ≤ m
      let k : ℕ := C.card
      let e : Fin k ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
      let node : Fin k → Coterm SemiringOp X := fun i ↦ (e i).1
      have hnode_C : ∀ i : Fin k, node i ∈ C := fun i ↦ (e i).2
      have hnode_S : ∀ i : Fin k, node i ∈ S := fun i ↦ (Finset.mem_filter.mp (hnode_C i)).1
      have hnode_rank : ∀ i : Fin k, rank (node i) ≤ m :=
        fun i ↦ (Finset.mem_filter.mp (hnode_C i)).2
      have hsub_C : ∀ (i : Fin k) (r : List ℕ), (node i).subtree r ∈ C := fun i r ↦
        Finset.mem_filter.mpr ⟨hS_sub _ (hnode_S i) r, le_trans (hrank_le r) (hnode_rank i)⟩
      let idx : ∀ {s : Coterm SemiringOp X}, s ∈ C → Fin k := fun hs ↦ e.symm ⟨_, hs⟩
      have hnode_idx : ∀ {s : Coterm SemiringOp X} (hs : s ∈ C), node (idx hs) = s := fun hs ↦ by
        simp [node, idx]
      have h0sum : ∀ Z : Fin k → M,
          E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (0 : RegularExpression X)) (Z j))
            (E.eval 0) = E.zero := fun _ ↦ by
        simp only [E.eval_zero, E.zero_mul, mSum_const_zero, E.add_zero]
      have hrow : ∀ i : Fin k,
          ∃ (rowA : Fin k → RegularExpression X) (b : RegularExpression X),
            (evalM (node i) =
              E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (rowA j)) (evalM (node j)))
                (E.eval b)) ∧
            (∀ (d : ℕ) (Z : Fin k → M), (∀ j : Fin k, evalM ((node j).trunc d) ≤ Z j) →
              evalM ((node i).trunc (d + 1)) ≤
                E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (rowA j)) (Z j)) (E.eval b)) := by
        intro i
        rcases Coterm.eq_bot_or_eq_var_or_eq_op (node i) with hbot | ⟨x, hvar⟩ | ⟨n, f, args, hop⟩
        · exact ⟨fun _ ↦ 0, 0, by rw [hbot, hbot_eval, h0sum],
            fun _ Z _ ↦ by rw [hbot, Coterm.trunc_bot, hbot_eval, h0sum]⟩
        · have hx : ∀ Z : Fin k → M,
              E.add (mSum E fun j : Fin k ↦ E.mul (E.eval 0) (Z j))
                (E.eval (RegularExpression.char x)) = E.eval (RegularExpression.char x) :=
            fun _ ↦ by simp only [E.eval_zero, E.zero_mul, mSum_const_zero, E.zero_add]
          have hv : evalM (.var x) = E.eval (RegularExpression.char x) := by
            dsimp only [evalM]; rw [Coterm.evalHom_var, E.toM_var]
          exact ⟨fun _ ↦ 0, RegularExpression.char x, by rw [hvar, hv, hx],
            fun _ Z _ ↦ by rw [hvar, Coterm.trunc_var_succ, hv, hx]⟩
        · cases f with
          | zero =>
            have hz : ∀ a : Fin 0 → Coterm SemiringOp X,
                evalM (Coterm.op SemiringOp.zero a) = E.zero := fun a ↦ by
              change E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ
                (OrderedAlgebra.op SemiringOp.zero a)) = E.zero
              rw [OmegaContinuousHom.map_op, E.toM_op_zero]
            exact ⟨fun _ ↦ 0, 0, by rw [hop, hz, h0sum],
              fun _ Z _ ↦ by rw [hop, Coterm.trunc_op_succ, hz, h0sum]⟩
          | one =>
            have h1 : ∀ Z : Fin k → M,
                E.add (mSum E fun j : Fin k ↦ E.mul (E.eval 0) (Z j)) (E.eval 1) = E.one :=
              fun _ ↦ by
                simp only [E.eval_zero, E.eval_epsilon, E.zero_mul, mSum_const_zero, E.zero_add]
            have ho : ∀ a : Fin 0 → Coterm SemiringOp X,
                evalM (Coterm.op SemiringOp.one a) = E.one := fun a ↦ by
              change E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ
                (OrderedAlgebra.op SemiringOp.one a)) = E.one
              rw [OmegaContinuousHom.map_op, E.toM_op_one]
            exact ⟨fun _ ↦ 0, 1, by rw [hop, ho, h1],
              fun _ Z _ ↦ by rw [hop, Coterm.trunc_op_succ, ho, h1]⟩
          | add =>
            have h0C : args 0 ∈ C :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.add args 0) ▸ hsub_C i [0]
            have h1C : args 1 ∈ C :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.add args 1) ▸ hsub_C i [1]
            let j₀ : Fin k := idx h0C; let j₁ : Fin k := idx h1C
            let rowA : Fin k → RegularExpression X :=
              fun j ↦ (if j = j₀ then 1 else 0) + (if j = j₁ then 1 else 0)
            have hsum : ∀ Z : Fin k → M,
                E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (rowA j)) (Z j)) (E.eval 0) =
                  E.add (Z j₀) (Z j₁) := fun Z ↦ by
              have hm : ∀ j : Fin k, E.mul (E.eval (rowA j)) (Z j) =
                  E.add (if j = j₀ then Z j else E.zero) (if j = j₁ then Z j else E.zero) :=
                fun j ↦ by
                  dsimp [rowA]; rw [E.eval_add, E.right_distrib]
                  congr 1 <;> split_ifs <;> simp [E.eval_epsilon, E.eval_zero, E.one_mul,
                    E.zero_mul]
              simp_rw [hm, mSum_add, mSum_ite_eq, E.eval_zero, E.add_zero]
            have ha : ∀ (a : Fin 2 → Coterm SemiringOp X),
                evalM (Coterm.op SemiringOp.add a) = E.add (evalM (a 0)) (evalM (a 1)) := fun a ↦ by
              change E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ
                (OrderedAlgebra.op SemiringOp.add a)) = _
              rw [OmegaContinuousHom.map_op, E.toM_op_add]
            refine ⟨rowA, 0, ?_, ?_⟩
            · rw [hsum, hnode_idx h0C, hnode_idx h1C, hop, ha]
            · intro d Z hZ
              rw [hsum, hop, Coterm.trunc_op_succ, ha]
              exact E.add_le_add (by simpa [j₀, hnode_idx h0C] using hZ j₀)
                (by simpa [j₁, hnode_idx h1C] using hZ j₁)
          | mul =>
            have h1C : args 1 ∈ C :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.mul args 1) ▸ hsub_C i [1]
            have ha0_S : args 0 ∈ S :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.mul args 0) ▸ hS_sub _ (hnode_S i) [0]
            have hreach : LeftMulReach (args 0) (node i) :=
              hop ▸ ⟨[], [], Coterm.label_op_nil SemiringOp.mul args,
                Coterm.subtree_op_cons SemiringOp.mul args 0⟩
            obtain ⟨r₀, hr₀⟩ := ih (rank (args 0))
              (lt_of_lt_of_le (hrank_lt ha0_S (hnode_S i) hreach) (hnode_rank i))
              (args 0) ha0_S le_rfl
            let j₁ : Fin k := idx h1C
            let rowA : Fin k → RegularExpression X := fun j ↦ if j = j₁ then r₀ else 0
            have hsum : ∀ Z : Fin k → M,
                E.add (mSum E fun j : Fin k ↦ E.mul (E.eval (rowA j)) (Z j)) (E.eval 0) =
                  E.mul (evalM (args 0)) (Z j₁) := fun Z ↦ by
              have hm : ∀ j : Fin k, E.mul (E.eval (rowA j)) (Z j) =
                  if j = j₁ then E.mul (evalM (args 0)) (Z j) else E.zero := fun j ↦ by
                dsimp [rowA]; split_ifs <;> simp [hr₀, E.eval_zero, E.zero_mul]
              simp_rw [hm, mSum_ite_eq, E.eval_zero, E.add_zero]
            have hm : ∀ (a : Fin 2 → Coterm SemiringOp X),
                evalM (Coterm.op SemiringOp.mul a) = E.mul (evalM (a 0)) (evalM (a 1)) := fun a ↦ by
              change E.toM (Coterm.evalHom (Sig := SemiringSig) E.ρ
                (OrderedAlgebra.op SemiringOp.mul a)) = _
              rw [OmegaContinuousHom.map_op, E.toM_op_mul]
            refine ⟨rowA, 0, ?_, ?_⟩
            · rw [hsum, hnode_idx h1C, hop, hm]
            · intro d Z hZ
              rw [hsum, hop, Coterm.trunc_op_succ, hm]
              exact E.mul_le_mul
                (E.toM_mono ((Coterm.evalHom (Sig := SemiringSig) E.ρ).monotone
                  (Coterm.trunc_le d (args 0))))
                (by simpa [j₁, hnode_idx h1C] using hZ j₁)
      choose A B hAB_eq hAB_trunc using hrow
      obtain ⟨sol, hsol_pre, hsol_least⟩ := state_elimination_gen E k A B
      have hsol_le_eval : ∀ i : Fin k, E.eval (sol i) ≤ evalM (node i) :=
        hsol_least (fun i ↦ evalM (node i)) fun i ↦ le_of_eq (hAB_eq i).symm
      have heval_trunc_le : ∀ d : ℕ, ∀ i : Fin k, evalM ((node i).trunc d) ≤ E.eval (sol i) := by
        intro d
        induction d with
        | zero => intro i; rw [Coterm.trunc_zero, hbot_eval]; exact E.zero_le _
        | succ d ihd =>
          intro i; exact le_trans (hAB_trunc i d (fun j ↦ E.eval (sol j)) ihd) (hsol_pre i)
      have heval_eq_sol : ∀ i : Fin k, E.eval (sol i) = evalM (node i) := fun i ↦
        le_antisymm (hsol_le_eval i) (E.toM_le_of_trunc (node i) _ fun d ↦ heval_trunc_le d i)
      intro s hs hrm
      have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hs, hrm⟩
      exact ⟨sol (idx hsC), by rw [heval_eq_sol, hnode_idx hsC]⟩
  exact hmain (rank t) t ((hS_mem t).mpr ⟨[], Coterm.subtree_nil t⟩) le_rfl

end ElimHelpers

private theorem language_kstar_mul_le {X : Type u} {a b y : Language X}
    (h : a * y + b ≤ y) : a∗ * b ≤ y := by
  rw [Language.kstar_eq_iSup_pow, Language.iSup_mul]
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => rw [pow_zero, one_mul]; exact le_trans (fun _ hw ↦ Or.inr hw) h
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact le_trans (mul_le_mul' le_rfl ih) (le_trans (fun _ hw ↦ Or.inl hw) h)

end Helpers

/-! ### Example 6.3: Regular Languages as the Free $\mathsf{LT}$-Idempotent Semiring -/

section RegularLanguages

/-- The ordered subalgebra of `CountableLanguage X` denoted by linear coterms in
`linearSemiringFamily` (`Regalg.tex`, lines 618–623). -/
@[expose] noncomputable def linearLanguageSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountableLanguage X) :=
  deltaImageSubalgebra linearSemiringFamily (singletonWordLang (X := X))

/-- The $\mathsf{LT}$-algebra of linear (regular) languages in `CountableLanguage X`. -/
abbrev LinearLanguage (X : Type) : Type :=
  DeltaImageAlgebra linearSemiringFamily (singletonWordLang (X := X))

private def languageRegElimTarget (X : Type) :
    SemiringElimTarget X (CountableLanguage X) (Language X) where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·); kstar := (·∗)
  eval := RegularExpression.matches'
  eval_zero := RegularExpression.matches'_zero
  eval_epsilon := RegularExpression.matches'_epsilon
  eval_add := RegularExpression.matches'_add
  eval_mul := RegularExpression.matches'_mul
  eval_star := RegularExpression.matches'_star
  add_assoc := fun _ _ _ ↦ add_assoc _ _ _; add_comm := fun _ _ ↦ add_comm _ _
  zero_add := fun _ ↦ zero_add _; add_zero := fun _ ↦ add_zero _
  zero_mul := fun _ ↦ zero_mul _; mul_zero := fun _ ↦ mul_zero _
  one_mul := fun _ ↦ one_mul _; left_distrib := fun _ _ _ ↦ left_distrib _ _ _
  right_distrib := fun _ _ _ ↦ right_distrib _ _ _; mul_assoc := fun _ _ _ ↦ mul_assoc _ _ _
  zero_le := fun _ ↦ bot_le; add_le_add := fun h₁ h₂ ↦ add_le_add h₁ h₂
  mul_le_mul := fun h₁ h₂ ↦ mul_le_mul' h₁ h₂
  one_add_kstar := Language.one_add_self_mul_kstar_eq_kstar
  kstar_mul_le := language_kstar_mul_le
  ρ := singletonWordLang; toM := Subtype.val; toM_mono _ _ h := h
  toM_bot := rfl; toM_var _ := rfl; toM_op_zero _ := rfl; toM_op_one _ := rfl
  toM_op_add _ := rfl; toM_op_mul _ := rfl
  toM_le_of_trunc t _ hd := by
    rw [countableLanguage_coe_eq_iSup_of_isLUB
      (evalHom_isLUB_of_monotoneTendsto _ ⟨Coterm.trunc_mono t, isLUB_trunc t⟩)]
    exact iSup_le hd

private theorem exists_regularExpression_of_isLinear {X : Type}
    {t : Coterm SemiringOp X} (ht : t.IsLinear) :
    ∃ r : RegularExpression X,
      r.matches' = (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t).1 :=
  exists_regularExpression_of_isLinear_gen (languageRegElimTarget X) ht

/-- **Example 6.3 (`Regalg.tex`, lines 616–623)**: a countable language $L \subseteq X^*$ belongs
to `linearLanguageSubalgebra X` if and only if $L$ is denoted by a `RegularExpression X`. -/
theorem mem_linearLanguageSubalgebra_iff_exists_regularExpression {X : Type}
    {L : CountableLanguage X} :
    L ∈ linearLanguageSubalgebra X ↔ ∃ r : RegularExpression X, r.matches' = L.1 := by
  rw [linearLanguageSubalgebra, mem_deltaImageSubalgebra_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩; exact exists_regularExpression_of_isLinear ht
  · rintro ⟨r, hr⟩
    suffices h : ∀ r : RegularExpression X,
        ∃ t : linearSemiringFamily.Obj X,
          (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t.1).1 = r.matches' by
      obtain ⟨t, ht⟩ := h r; exact ⟨t, Subtype.ext (ht.trans hr)⟩
    intro r
    induction r with
    | zero =>
      exact ⟨⟨Coterm.op SemiringOp.zero Fin.elim0,
        Coterm.isLinear_op SemiringOp.zero fun i ↦ i.elim0⟩,
        congrArg Subtype.val ((Coterm.evalHom (Sig := SemiringSig) singletonWordLang).map_op
          SemiringOp.zero Fin.elim0)⟩
    | epsilon =>
      exact ⟨⟨Coterm.op SemiringOp.one Fin.elim0,
        Coterm.isLinear_op SemiringOp.one fun i ↦ i.elim0⟩,
        congrArg Subtype.val ((Coterm.evalHom (Sig := SemiringSig) singletonWordLang).map_op
          SemiringOp.one Fin.elim0)⟩
    | char x =>
      exact ⟨linearSemiringFamily.var x,
        congrArg Subtype.val (Coterm.evalHom_var (Sig := SemiringSig) singletonWordLang x)⟩
    | plus p q ihp ihq =>
      obtain ⟨⟨tp, htp⟩, hp⟩ := ihp; obtain ⟨⟨tq, htq⟩, hq⟩ := ihq
      refine ⟨⟨Coterm.op SemiringOp.add ![tp, tq],
        Coterm.isLinear_op SemiringOp.add fun i ↦ by fin_cases i <;> assumption⟩, ?_⟩
      change (Coterm.evalHom (Sig := SemiringSig) singletonWordLang
        (OrderedAlgebra.op SemiringOp.add ![tp, tq])).1 = _
      rw [OmegaContinuousHom.map_op]
      change (Coterm.evalHom (Sig := SemiringSig) singletonWordLang tp).1 +
        (Coterm.evalHom (Sig := SemiringSig) singletonWordLang tq).1 = _
      rw [hp, hq]; rfl
    | comp p q ihp ihq =>
      obtain ⟨⟨tp, htp⟩, hp⟩ := ihp; obtain ⟨⟨tq, htq⟩, hq⟩ := ihq
      refine ⟨⟨Coterm.op SemiringOp.mul ![tp, tq],
        Coterm.isLinear_op SemiringOp.mul fun i ↦ by fin_cases i <;> assumption⟩, ?_⟩
      change (Coterm.evalHom (Sig := SemiringSig) singletonWordLang
        (OrderedAlgebra.op SemiringOp.mul ![tp, tq])).1 = _
      rw [OmegaContinuousHom.map_op]
      change (Coterm.evalHom (Sig := SemiringSig) singletonWordLang tp).1 *
        (Coterm.evalHom (Sig := SemiringSig) singletonWordLang tq).1 = _
      rw [hp, hq]; rfl
    | star p ihp =>
      obtain ⟨tp, htp⟩ := ihp
      exact ⟨⟨Coterm.starTree tp.1, Coterm.isLinear_starTree tp.2⟩, by
        rw [evalHom_starTree_countableLanguage, htp, RegularExpression.matches'_star]⟩

/-- The ordered subalgebra of regular languages in `CountableLanguage X` characterized by
`RegularExpression.matches'` (`Regalg.tex`, Example 6.3, lines 618–623). -/
@[expose] def regularLanguageSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountableLanguage X) where
  carrier := { L : CountableLanguage X | ∃ r : RegularExpression X, r.matches' = L.1 }
  bot_mem' := ⟨0, RegularExpression.matches'_zero⟩
  op_mem' f a ha := by
    cases f with
    | zero => exact ⟨0, RegularExpression.matches'_zero⟩
    | one => exact ⟨1, RegularExpression.matches'_epsilon⟩
    | add =>
      obtain ⟨r₀, hr₀⟩ := ha 0; obtain ⟨r₁, hr₁⟩ := ha 1
      exact ⟨r₀ + r₁, by rw [RegularExpression.matches'_add, hr₀, hr₁]; rfl⟩
    | mul =>
      obtain ⟨r₀, hr₀⟩ := ha 0; obtain ⟨r₁, hr₁⟩ := ha 1
      exact ⟨r₀ * r₁, by rw [RegularExpression.matches'_mul, hr₀, hr₁]; rfl⟩

/-- The algebra of regular languages over `X` (`{ L : CountableLanguage X // ∃ r, r.matches' = L.1
}`). -/
abbrev RegularLanguage (X : Type) : Type := ↥(regularLanguageSubalgebra X)

/-- `linearLanguageSubalgebra X` coincides with `regularLanguageSubalgebra X`. -/
theorem linearLanguageSubalgebra_eq_regularLanguageSubalgebra (X : Type) :
    linearLanguageSubalgebra X = regularLanguageSubalgebra X :=
  OrderedSubalgebra.ext fun _ ↦ mem_linearLanguageSubalgebra_iff_exists_regularExpression

private noncomputable def linearToRegularOrderedIso (X : Type) :
    OrderedAlgebraIso SemiringSig (LinearLanguage X) (RegularLanguage X) where
  toEquiv :=
    { toFun := fun L ↦ ⟨L.1, mem_linearLanguageSubalgebra_iff_exists_regularExpression.mp L.2⟩
      invFun := fun L ↦ ⟨L.1, mem_linearLanguageSubalgebra_iff_exists_regularExpression.mpr L.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl; map_bot' := rfl; map_op' _ _ := rfl

/-- `RegularLanguage X` is a `linearSemiringFamily`-regular ordered algebra. -/
instance instIsDeltaRegularAlgebraRegularLanguage (X : Type) :
    IsDeltaRegularAlgebra linearSemiringFamily (RegularLanguage X) :=
  isDeltaRegularAlgebra_of_iso (linearToRegularOrderedIso X)

/-- `RegularLanguage X` satisfies every inequality in `idempotentSemiringInequalities`. -/
theorem satisfiesInequalities_regularLanguage (X : Type) :
    SatisfiesInequalities (RegularLanguage X) idempotentSemiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_countableLanguage X)
    (regularLanguageSubalgebra X)

/-- Generator embedding $x \mapsto \{[x]\}$ into `RegularLanguage X`. -/
@[expose] def RegularLanguage.var {X : Type} (x : X) : RegularLanguage X :=
  ⟨singletonWordLang x, ⟨RegularExpression.char x, RegularExpression.matches'_char x⟩⟩

@[simp, grind =] theorem RegularLanguage.coe_var {X : Type} (x : X) :
    ((RegularLanguage.var x : RegularLanguage X) : CountableLanguage X) = singletonWordLang x :=
  rfl

/-- Canonical `linearSemiringFamily`-algebra isomorphism between `LinearLanguage X` and
`RegularLanguage X`. -/
noncomputable def linearLanguageIsoRegularLanguage (X : Type) :
    DeltaRegularIso linearSemiringFamily (LinearLanguage X) (RegularLanguage X) where
  toOrderedAlgebraIso := linearToRegularOrderedIso X

/-- **Example 6.3 (`Regalg.tex`, lines 618–623)**: the free $\mathsf{LT}$-idempotent semiring on
generators `X` is canonically isomorphic to `RegularLanguage X`. -/
noncomputable def freeLinearIdempotentSemiringIsoRegularLang (X : Type) :
    DeltaRegularIso linearSemiringFamily
      (FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X)
      (RegularLanguage X) :=
  (deltaImageIsoOfOmegaIso linearSemiringFamily
    (freeOmegaIdempotentSemiringIsoCountableLang X)
    FreeOmegaAlgebra.var singletonWordLang
    (freeOmegaIdempotentSemiringIsoCountableLang_var X)).trans
      (linearLanguageIsoRegularLanguage X)

@[simp, grind =]
theorem freeLinearIdempotentSemiringIsoRegularLang_var (X : Type) (x : X) :
    freeLinearIdempotentSemiringIsoRegularLang X
      (FreeDeltaAlgebra.var linearSemiringFamily x) = RegularLanguage.var x := by
  apply Subtype.ext
  change (freeOmegaIdempotentSemiringIsoCountableLang X)
    ((FreeDeltaAlgebra.var linearSemiringFamily x :
      FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X).1) =
    singletonWordLang x
  rw [FreeDeltaAlgebra.coe_var]; exact freeOmegaIdempotentSemiringIsoCountableLang_var X x

/-- Uniqueness of $\mathsf{LT}$-algebra morphisms out of `RegularLanguage X` determined on
generators `RegularLanguage.var x`. -/
theorem RegularLanguage.hom_ext {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    {g₁ g₂ : DeltaRegularHom linearSemiringFamily (RegularLanguage X) B}
    (h : ∀ x : X, g₁ (RegularLanguage.var x) = g₂ (RegularLanguage.var x)) :
    g₁ = g₂ := by
  let Φ := linearLanguageIsoRegularLanguage X
  have hcomp : g₁.comp Φ.toDeltaRegularHom = g₂.comp Φ.toDeltaRegularHom :=
    deltaImage_hom_ext linearSemiringFamily fun x ↦ by
      have hvar : Φ (deltaImageVar linearSemiringFamily singletonWordLang x) =
          RegularLanguage.var x := Subtype.ext (coe_deltaImageVar _ _ x)
      simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply, hvar] using h x
  ext L
  simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply] using
    DFunLike.congr_fun hcomp (Φ.symm L)

/-- **Universal property of `RegularLanguage X` (`Regalg.tex`, Example 6.3, lines 618–623)**:
`RegularLanguage X` is the free $\mathsf{LT}$-idempotent semiring on generators `X`. -/
noncomputable def RegularLanguage.liftEquiv {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) :
    (X → B) ≃ DeltaRegularHom linearSemiringFamily (RegularLanguage X) B where
  toFun h := (FreeDeltaAlgebra.liftEquiv linearSemiringFamily hB h).comp
    (freeLinearIdempotentSemiringIsoRegularLang X).symm.toDeltaRegularHom
  invFun g x := g (RegularLanguage.var x)
  left_inv h := funext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeLinearIdempotentSemiringIsoRegularLang_var X x,
      (freeLinearIdempotentSemiringIsoRegularLang X).symm_apply_apply, FreeDeltaAlgebra.lift_var]
  right_inv g := RegularLanguage.hom_ext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeLinearIdempotentSemiringIsoRegularLang_var X x,
      (freeLinearIdempotentSemiringIsoRegularLang X).symm_apply_apply, FreeDeltaAlgebra.lift_var,
      freeLinearIdempotentSemiringIsoRegularLang_var]

@[simp, grind =]
theorem RegularLanguage.liftEquiv_apply_var {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) (h : X → B) (x : X) :
    RegularLanguage.liftEquiv hB h (RegularLanguage.var x) = h x := by
  simp only [RegularLanguage.liftEquiv, Equiv.coe_fn_mk, DeltaRegularHom.comp_apply,
    DeltaRegularIso.toDeltaRegularHom_apply, FreeDeltaAlgebra.liftEquiv_apply]
  rw [← freeLinearIdempotentSemiringIsoRegularLang_var X x,
    (freeLinearIdempotentSemiringIsoRegularLang X).symm_apply_apply, FreeDeltaAlgebra.lift_var]

@[simp, grind =]
theorem RegularLanguage.liftEquiv_symm_apply {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (g : DeltaRegularHom linearSemiringFamily (RegularLanguage X) B) (x : X) :
    (RegularLanguage.liftEquiv hB).symm g x = g (RegularLanguage.var x) := by rfl

/-- Canonical $\mathsf{LT}$-algebra isomorphism between the $\mathsf{LT}$-ideal completion of the
free ordered idempotent semiring and `RegularLanguage X`. -/
noncomputable def deltaIdealFreeIdempotentSemiringIsoRegularLang (X : Type) :
    DeltaRegularIso linearSemiringFamily
      (DeltaIdeal linearSemiringFamily
        (FreeOrderedAlgebra SemiringSig idempotentSemiringInequalities X))
      (RegularLanguage X) :=
  (freeDeltaAlgebraIsoDeltaIdeal linearSemiringFamily
    idempotentSemiringInequalities X).symm.trans (freeLinearIdempotentSemiringIsoRegularLang X)

end RegularLanguages

/-! ### Example 6.1: Rational Power Series
$\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$ -/

section RationalPowerSeries

/-- Natural-number powers $f^n$ in `PowerSeriesENat X`. -/
@[expose] noncomputable def PowerSeriesENat.pow {X : Type u} (f : PowerSeriesENat X) :
    ℕ → PowerSeriesENat X
  | 0 => 1
  | n + 1 => f * PowerSeriesENat.pow f n

@[simp]
theorem PowerSeriesENat.pow_zero {X : Type u} (f : PowerSeriesENat X) :
    PowerSeriesENat.pow f 0 = 1 := rfl

@[simp]
theorem PowerSeriesENat.pow_succ {X : Type u} (f : PowerSeriesENat X) (n : ℕ) :
    PowerSeriesENat.pow f (n + 1) = f * PowerSeriesENat.pow f n := rfl

/-- Partial star iterates $s_0 = 0$, $s_{n+1} = 1 + f \cdot s_n$ in `PowerSeriesENat X`. -/
@[expose] noncomputable def PowerSeriesENat.partialStar {X : Type u} (f : PowerSeriesENat X) :
    ℕ → PowerSeriesENat X
  | 0 => 0
  | n + 1 => 1 + f * PowerSeriesENat.partialStar f n

theorem PowerSeriesENat.partialStar_apply_eq_sum {X : Type u} (f : PowerSeriesENat X) :
    ∀ (n : ℕ) (w : List X),
      PowerSeriesENat.partialStar f n w =
        ∑ k ∈ Finset.range n, PowerSeriesENat.pow f k w
  | 0, w => by simp [PowerSeriesENat.partialStar]
  | n + 1, w => by
    rw [PowerSeriesENat.partialStar, PowerSeriesENat.add_apply, Finset.sum_range_succ',
      _root_.add_comm, PowerSeriesENat.pow_zero]
    congr 1
    rw [PowerSeriesENat.mul_apply]
    simp_rw [PowerSeriesENat.pow_succ, PowerSeriesENat.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeriesENat.partialStar_apply_eq_sum f n (w.drop j), Finset.mul_sum]

/-- Kleene star $f^* = \bigvee_{n \ge 0} \sum_{k=0}^n f^k$ on `PowerSeriesENat X`. -/
@[expose] noncomputable def PowerSeriesENat.kstar {X : Type u} (f : PowerSeriesENat X) :
    PowerSeriesENat X :=
  ⟨fun w ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range (n + 1), PowerSeriesENat.pow f k w⟩

@[simp] theorem PowerSeriesENat.kstar_apply {X : Type u} (f : PowerSeriesENat X) (w : List X) :
    PowerSeriesENat.kstar f w =
      ⨆ n : ℕ, ∑ k ∈ Finset.range (n + 1), PowerSeriesENat.pow f k w := rfl

theorem PowerSeriesENat.kstar_apply_eq_iSup_partialStar {X : Type u} (f : PowerSeriesENat X)
    (w : List X) :
    PowerSeriesENat.kstar f w = ⨆ n : ℕ, PowerSeriesENat.partialStar f n w := by
  apply le_antisymm
  · refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    rw [PowerSeriesENat.partialStar_apply_eq_sum]
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => simp [PowerSeriesENat.partialStar]
    | succ n =>
      exact le_iSup_of_le n (le_of_eq (PowerSeriesENat.partialStar_apply_eq_sum f (n + 1) w))

/-- Kleene star $f^* = \bigvee_{n \ge 0} \sum_{k=0}^n f^k$ on `CountablePowerSeries X`. -/
@[expose] noncomputable def CountablePowerSeries.kstar {X : Type u} (f : CountablePowerSeries X) :
    CountablePowerSeries X := by
  let ps : ℕ → CountablePowerSeries X := fun n ↦ Nat.rec 0 (fun _ acc ↦ 1 + f * acc) n
  have hps : ∀ n, (ps n).1 = PowerSeriesENat.partialStar f.1 n := fun n ↦ by
    induction n with
    | zero => exact CountablePowerSeries.coe_zero X
    | succ n ih =>
      change (1 + f * ps n).1 = _
      rw [CountablePowerSeries.coe_add, CountablePowerSeries.coe_one,
        CountablePowerSeries.coe_mul, ih]; rfl
  refine ⟨PowerSeriesENat.kstar f.1, (Set.countable_iUnion fun n ↦ (ps n).2).mono fun w hw ↦ ?_⟩
  change PowerSeriesENat.kstar f.1 w ≠ 0 at hw
  rw [PowerSeriesENat.kstar_apply_eq_iSup_partialStar] at hw
  by_contra hnot
  exact hw (le_antisymm (iSup_le fun n ↦ by
    by_contra hne
    exact hnot (Set.mem_iUnion.mpr ⟨n, by rw [hps n]; exact ne_of_gt (lt_of_not_ge hne)⟩)) bot_le)

@[simp] theorem CountablePowerSeries.coe_kstar {X : Type u} (f : CountablePowerSeries X) :
    (CountablePowerSeries.kstar f : PowerSeriesENat X) = PowerSeriesENat.kstar f.1 := rfl

/-- Evaluation of `Coterm.starTree t` in `CountablePowerSeries` yields `CountablePowerSeries.kstar`
(`Regalg.tex`, Example 6.1, lines 585–601). -/
theorem evalHom_starTree_countablePowerSeries {X : Type u} {Y : Type v}
    (ρ : X → CountablePowerSeries Y) (t : Coterm SemiringOp X) :
    Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.starTree t) =
      CountablePowerSeries.kstar (Coterm.evalHom (Sig := SemiringSig) ρ t) := by
  let e := Coterm.evalHom (Sig := SemiringSig) ρ
  let f : PowerSeriesENat Y := (e t).1
  let c : ℕ → Coterm SemiringOp X := fun n ↦ (Coterm.starTreeStep t)^[n] ⊥
  have hchain : ∀ n : ℕ, (e (c n)).1 = PowerSeriesENat.partialStar f n := fun n ↦ by
    induction n with
    | zero => change (e ⊥).1 = 0; rw [e.map_bot]; rfl
    | succ n ih =>
      dsimp only [c]; rw [Function.iterate_succ_apply', Coterm.starTreeStep_apply]
      change (e (OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add _)).1 = _
      rw [e.map_op]
      simp only [CountablePowerSeries.op_add, CountablePowerSeries.coe_add, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change (e (OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one _)).1 +
        (e (OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul _)).1 = _
      rw [e.map_op, e.map_op]
      simp only [CountablePowerSeries.op_one, CountablePowerSeries.coe_one,
        CountablePowerSeries.op_mul, CountablePowerSeries.coe_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change 1 + f * (e (c n)).1 = PowerSeriesENat.partialStar f (n + 1)
      rw [ih]; rfl
  refine Subtype.ext (PowerSeriesENat.ext fun w ↦ ?_)
  rw [countablePowerSeries_coe_eq_iSup_of_isLUB
    (evalHom_isLUB_of_monotoneTendsto ρ (Coterm.monotoneTendsto_starTree t)) w,
    CountablePowerSeries.coe_kstar, PowerSeriesENat.kstar_apply_eq_iSup_partialStar]
  exact iSup_congr fun n ↦ congrArg (fun g : PowerSeriesENat Y ↦ g w) (hchain n)

/-- Evaluation of a Mathlib `RegularExpression X` into `CountablePowerSeries X` sending
`0 ↦ 0`, `1 ↦ 1`, `char x ↦ singletonSeries x`, `+ ↦ +`, `* ↦ *`, and `star p ↦ kstar`
(`Regalg.tex`, Example 6.1, lines 585–586, 596–601). -/
@[expose] noncomputable def CountablePowerSeries.evalRegExpr {X : Type u} :
    RegularExpression X → CountablePowerSeries X
  | .zero => 0
  | .epsilon => 1
  | .char x => singletonSeries x
  | .plus p q => CountablePowerSeries.evalRegExpr p + CountablePowerSeries.evalRegExpr q
  | .comp p q => CountablePowerSeries.evalRegExpr p * CountablePowerSeries.evalRegExpr q
  | .star p => CountablePowerSeries.kstar (CountablePowerSeries.evalRegExpr p)

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_zero {X : Type u} :
    CountablePowerSeries.evalRegExpr (0 : RegularExpression X) = 0 := rfl

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_epsilon {X : Type u} :
    CountablePowerSeries.evalRegExpr (1 : RegularExpression X) = 1 := rfl

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_char {X : Type u} (x : X) :
    CountablePowerSeries.evalRegExpr (RegularExpression.char x) = singletonSeries x := rfl

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_add {X : Type u}
    (p q : RegularExpression X) :
    CountablePowerSeries.evalRegExpr (p + q) =
      CountablePowerSeries.evalRegExpr p + CountablePowerSeries.evalRegExpr q := rfl

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_mul {X : Type u}
    (p q : RegularExpression X) :
    CountablePowerSeries.evalRegExpr (p * q) =
      CountablePowerSeries.evalRegExpr p * CountablePowerSeries.evalRegExpr q := rfl

@[simp, grind =] theorem CountablePowerSeries.evalRegExpr_star {X : Type u}
    (p : RegularExpression X) :
    CountablePowerSeries.evalRegExpr p.star =
      CountablePowerSeries.kstar (CountablePowerSeries.evalRegExpr p) := rfl

/-- A countable-support formal power series is *rational* if it belongs to the inductive closure
of `0`, `1`, and the singleton series `singletonSeries x` under `+`, `*`, and
`CountablePowerSeries.kstar` (`Regalg.tex`, Example 6.1, lines 585–586, 596–601). -/
inductive IsRationalPowerSeries {X : Type u} : CountablePowerSeries X → Prop
  /-- The zero power series is rational. -/
  | zero : IsRationalPowerSeries 0
  /-- The unit power series `1` is rational. -/
  | one : IsRationalPowerSeries 1
  /-- Every singleton series `singletonSeries x` is rational. -/
  | single (x : X) : IsRationalPowerSeries (singletonSeries x)
  /-- Rational power series are closed under addition. -/
  | add {f g : CountablePowerSeries X} :
      IsRationalPowerSeries f → IsRationalPowerSeries g → IsRationalPowerSeries (f + g)
  /-- Rational power series are closed under Cauchy product. -/
  | mul {f g : CountablePowerSeries X} :
      IsRationalPowerSeries f → IsRationalPowerSeries g → IsRationalPowerSeries (f * g)
  /-- Rational power series are closed under Kleene star. -/
  | kstar {f : CountablePowerSeries X} :
      IsRationalPowerSeries f → IsRationalPowerSeries (CountablePowerSeries.kstar f)

/-- A power series satisfies `IsRationalPowerSeries` if and only if it is denoted by a
`RegularExpression X` via `CountablePowerSeries.evalRegExpr`. -/
theorem isRationalPowerSeries_iff_exists_regularExpression {X : Type u}
    {f : CountablePowerSeries X} :
    IsRationalPowerSeries f ↔
      ∃ r : RegularExpression X, CountablePowerSeries.evalRegExpr r = f := by
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨0, rfl⟩ | one => exact ⟨1, rfl⟩
    | single x => exact ⟨RegularExpression.char x, rfl⟩
    | add _ _ ihf ihg => obtain ⟨rf, rfl⟩ := ihf; obtain ⟨rg, rfl⟩ := ihg; exact ⟨rf + rg, rfl⟩
    | mul _ _ ihf ihg => obtain ⟨rf, rfl⟩ := ihf; obtain ⟨rg, rfl⟩ := ihg; exact ⟨rf * rg, rfl⟩
    | kstar _ ihf => obtain ⟨rf, rfl⟩ := ihf; exact ⟨rf.star, rfl⟩
  · rintro ⟨r, rfl⟩
    induction r with
    | zero => exact IsRationalPowerSeries.zero
    | epsilon => exact IsRationalPowerSeries.one
    | char x => exact IsRationalPowerSeries.single x
    | plus p q ihp ihq => exact IsRationalPowerSeries.add ihp ihq
    | comp p q ihp ihq => exact IsRationalPowerSeries.mul ihp ihq
    | star p ihp => exact IsRationalPowerSeries.kstar ihp

/-- The ordered subalgebra of `CountablePowerSeries X` denoted by linear coterms in
`linearSemiringFamily` (`Regalg.tex`, Example 6.1, lines 585–586, 596–601). -/
@[expose] noncomputable def linearPowerSeriesSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountablePowerSeries X) :=
  deltaImageSubalgebra linearSemiringFamily (singletonSeries (X := X))

/-- The $\mathsf{LT}$-algebra of linear power series in `CountablePowerSeries X`. -/
abbrev LinearPowerSeries (X : Type) : Type :=
  DeltaImageAlgebra linearSemiringFamily (singletonSeries (X := X))

private theorem cps_add_le_add {X : Type u} {f₁ f₂ g₁ g₂ : CountablePowerSeries X}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ + g₁ ≤ f₂ + g₂ :=
  fun w ↦ add_le_add (hf w) (hg w)

private theorem cps_mul_le_mul {X : Type u} {f₁ f₂ g₁ g₂ : CountablePowerSeries X}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ * g₁ ≤ f₂ * g₂ := by
  simpa only [CountablePowerSeries.op_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using
    OrderedAlgebra.op_mono (Sig := SemiringSig) SemiringOp.mul (a := ![f₁, g₁]) (b := ![f₂, g₂])
      fun i ↦ by fin_cases i <;> assumption

private noncomputable def countablePartialStar {X : Type u} (f : CountablePowerSeries X) :
    ℕ → CountablePowerSeries X
  | 0 => 0
  | n + 1 => 1 + f * countablePartialStar f n

private theorem countablePartialStar_coe {X : Type u} (f : CountablePowerSeries X) :
    ∀ n : ℕ, (countablePartialStar f n).1 = PowerSeriesENat.partialStar f.1 n
  | 0 => rfl
  | n + 1 => by
    change (1 + f * countablePartialStar f n).1 = 1 + f.1 * PowerSeriesENat.partialStar f.1 n
    rw [CountablePowerSeries.coe_add, CountablePowerSeries.coe_one,
      CountablePowerSeries.coe_mul, countablePartialStar_coe f n]

private theorem countablePartialStar_mono {X : Type u} (f : CountablePowerSeries X) :
    Monotone (countablePartialStar f) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact fun _ ↦ bot_le
  | succ n ih => exact cps_add_le_add le_rfl (cps_mul_le_mul le_rfl ih)

private theorem isLUB_countablePartialStar {X : Type u} (f : CountablePowerSeries X) :
    IsLUB (Set.range (countablePartialStar f)) (CountablePowerSeries.kstar f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine PowerSeriesENat.le_def.mpr fun w ↦ ?_
    rw [CountablePowerSeries.coe_kstar, PowerSeriesENat.kstar_apply_eq_iSup_partialStar,
      countablePartialStar_coe f n]
    exact le_iSup (fun m ↦ PowerSeriesENat.partialStar f.1 m w) n
  · intro u hu
    refine PowerSeriesENat.le_def.mpr fun w ↦ ?_
    rw [CountablePowerSeries.coe_kstar, PowerSeriesENat.kstar_apply_eq_iSup_partialStar]
    refine iSup_le fun n ↦ ?_
    rw [← countablePartialStar_coe f n]
    exact PowerSeriesENat.le_def.mp (hu ⟨n, rfl⟩) w

private theorem isLUB_range_const {α : Type*} [Preorder α] (a : α) :
    IsLUB (Set.range fun _ : ℕ ↦ a) a :=
  ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun _ hU ↦ hU ⟨0, rfl⟩⟩

private theorem countablePowerSeries_op_range_isLUB {X : Type u}
    (op : SemiringOp 2) {c₀ c₁ : ℕ → CountablePowerSeries X}
    (h₀ : Monotone c₀) (h₁ : Monotone c₁) {u₀ u₁ : CountablePowerSeries X}
    (hu₀ : IsLUB (Set.range c₀) u₀) (hu₁ : IsLUB (Set.range c₁) u₁) :
    IsLUB (Set.range fun n ↦ OrderedAlgebra.op (Sig := SemiringSig) op ![c₀ n, c₁ n])
      (OrderedAlgebra.op (Sig := SemiringSig) op ![u₀, u₁]) := by
  refine ⟨by rintro _ ⟨n, rfl⟩
             exact OrderedAlgebra.op_mono op fun i ↦ by
               fin_cases i <;> [exact hu₀.1 ⟨n, rfl⟩; exact hu₁.1 ⟨n, rfl⟩],
    fun W hW ↦ ?_⟩
  let D : Fin 2 → Set (CountablePowerSeries X) := ![Set.range c₀, Set.range c₁]
  have hop := (instIsOmegaContinuousAlgebraCountablePowerSeries X).map_op_isLUB op D
    (fun i ↦ by fin_cases i <;> exact Set.range_nonempty _)
    (fun i ↦ by fin_cases i <;> exact Set.countable_range _)
    (fun i ↦ by fin_cases i <;> [exact h₀.directed_le.directedOn_range;
      exact h₁.directed_le.directedOn_range])
    ![u₀, u₁] (fun i ↦ by fin_cases i <;> [exact hu₀; exact hu₁])
  refine hop.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n, c₀ n = x 0 := hx 0
  obtain ⟨n₁, hn₁⟩ : ∃ n, c₁ n = x 1 := hx 1
  let N := max n₀ n₁
  have hle : OrderedAlgebra.op (Sig := SemiringSig) op x ≤
      OrderedAlgebra.op (Sig := SemiringSig) op ![c₀ N, c₁ N] :=
    OrderedAlgebra.op_mono op fun i ↦ by
      fin_cases i
      · dsimp; rw [← hn₀]; exact h₀ (le_max_left n₀ n₁)
      · dsimp; rw [← hn₁]; exact h₁ (le_max_right n₀ n₁)
  exact le_trans hle (hW ⟨N, rfl⟩)

/-- Kleene star unfolding identity $1 + f \cdot f^* = f^*$ in `CountablePowerSeries X`,
proved from the $\omega$-continuity of `CountablePowerSeries X`. -/
theorem one_add_self_mul_kstar_eq_kstar_countablePowerSeries {X : Type u}
    (f : CountablePowerSeries X) :
    1 + f * CountablePowerSeries.kstar f = CountablePowerSeries.kstar f := by
  have hmul : IsLUB (Set.range fun n ↦ f * countablePartialStar f n)
      (f * CountablePowerSeries.kstar f) := by
    simpa [CountablePowerSeries.op_mul] using
      countablePowerSeries_op_range_isLUB SemiringOp.mul monotone_const
        (countablePartialStar_mono f) (isLUB_range_const f) (isLUB_countablePartialStar f)
  have hadd : IsLUB (Set.range fun n ↦ 1 + f * countablePartialStar f n)
      (1 + f * CountablePowerSeries.kstar f) := by
    simpa [CountablePowerSeries.op_add] using
      countablePowerSeries_op_range_isLUB SemiringOp.add monotone_const
        (fun _ _ hmn ↦ cps_mul_le_mul le_rfl (countablePartialStar_mono f hmn))
        (isLUB_range_const 1) hmul
  have hshift : IsLUB (Set.range (countablePartialStar f))
      (1 + f * CountablePowerSeries.kstar f) :=
    ⟨by rintro _ ⟨n, rfl⟩
        exact le_trans (countablePartialStar_mono f (Nat.le_succ n)) (hadd.1 ⟨n, rfl⟩),
      fun _ hu ↦ hadd.2 (by rintro _ ⟨n, rfl⟩; exact hu ⟨n + 1, rfl⟩)⟩
  exact hshift.unique (isLUB_countablePartialStar f)

/-- Left Arden/Kleene induction inequality $a \cdot y + b \le y \implies a^* \cdot b \le y$ in
`CountablePowerSeries X`, proved from the $\omega$-continuity of `CountablePowerSeries X`. -/
theorem countablePowerSeries_kstar_mul_le {X : Type u} {a b y : CountablePowerSeries X}
    (h : a * y + b ≤ y) : CountablePowerSeries.kstar a * b ≤ y := by
  have hmul : IsLUB (Set.range fun n ↦ countablePartialStar a n * b)
      (CountablePowerSeries.kstar a * b) := by
    simpa [CountablePowerSeries.op_mul] using
      countablePowerSeries_op_range_isLUB SemiringOp.mul (countablePartialStar_mono a)
        monotone_const (isLUB_countablePartialStar a) (isLUB_range_const b)
  refine hmul.2 ?_
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero =>
    change (0 : CountablePowerSeries X) * b ≤ y
    rw [show (0 : CountablePowerSeries X) * b = 0 from Subtype.ext (PowerSeriesENat.zero_mul b.1)]
    exact fun _ ↦ bot_le
  | succ n ih =>
    have hstep : (1 + a * countablePartialStar a n) * b =
        a * (countablePartialStar a n * b) + b :=
      Subtype.ext (by
        change (1 + a.1 * (countablePartialStar a n).1) * b.1 =
          a.1 * ((countablePartialStar a n).1 * b.1) + b.1
        rw [PowerSeriesENat.right_distrib, PowerSeriesENat.one_mul, PowerSeriesENat.mul_assoc,
          PowerSeriesENat.add_comm])
    change (1 + a * countablePartialStar a n) * b ≤ y
    rw [hstep]
    exact le_trans (cps_add_le_add (cps_mul_le_mul le_rfl ih) le_rfl) h

private noncomputable def seriesRegElimTarget (X : Type) :
    SemiringElimTarget X (CountablePowerSeries X) (CountablePowerSeries X) where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·); kstar := CountablePowerSeries.kstar
  eval := CountablePowerSeries.evalRegExpr
  eval_zero := CountablePowerSeries.evalRegExpr_zero
  eval_epsilon := CountablePowerSeries.evalRegExpr_epsilon
  eval_add := CountablePowerSeries.evalRegExpr_add
  eval_mul := CountablePowerSeries.evalRegExpr_mul
  eval_star := CountablePowerSeries.evalRegExpr_star
  add_assoc f g h := Subtype.ext (PowerSeriesENat.add_assoc f.1 g.1 h.1)
  add_comm f g := Subtype.ext (PowerSeriesENat.add_comm f.1 g.1)
  zero_add f := Subtype.ext (PowerSeriesENat.zero_add f.1)
  add_zero f := Subtype.ext (PowerSeriesENat.add_zero f.1)
  zero_mul f := Subtype.ext (PowerSeriesENat.zero_mul f.1)
  mul_zero f := Subtype.ext (PowerSeriesENat.mul_zero f.1)
  one_mul f := Subtype.ext (PowerSeriesENat.one_mul f.1)
  left_distrib f g h := Subtype.ext (PowerSeriesENat.left_distrib f.1 g.1 h.1)
  right_distrib f g h := Subtype.ext (PowerSeriesENat.right_distrib f.1 g.1 h.1)
  mul_assoc f g h := Subtype.ext (PowerSeriesENat.mul_assoc f.1 g.1 h.1)
  zero_le _ _ := bot_le; add_le_add := cps_add_le_add; mul_le_mul := cps_mul_le_mul
  one_add_kstar := one_add_self_mul_kstar_eq_kstar_countablePowerSeries
  kstar_mul_le := countablePowerSeries_kstar_mul_le
  ρ := singletonSeries; toM := _root_.id; toM_mono _ _ h := h; toM_bot := Subtype.ext rfl
  toM_var _ := rfl; toM_op_zero _ := rfl; toM_op_one _ := rfl; toM_op_add _ := rfl
  toM_op_mul _ := rfl
  toM_le_of_trunc t _ hd := PowerSeriesENat.le_def.mpr fun w ↦ by
    dsimp only [id_eq]
    rw [countablePowerSeries_coe_eq_iSup_of_isLUB
      (evalHom_isLUB_of_monotoneTendsto _ ⟨Coterm.trunc_mono t, isLUB_trunc t⟩) w]
    exact iSup_le fun d ↦ PowerSeriesENat.le_def.mp (hd d) w

/-- **Example 6.1 (`Regalg.tex`, lines 585–586, 596–601)**: a countable-support power series
$L \in \mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ belongs to
`linearPowerSeriesSubalgebra X` if and only if $L$ is denoted by a `RegularExpression X` via
`CountablePowerSeries.evalRegExpr`. -/
theorem mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression {X : Type}
    {L : CountablePowerSeries X} :
    L ∈ linearPowerSeriesSubalgebra X ↔
      ∃ r : RegularExpression X, CountablePowerSeries.evalRegExpr r = L := by
  rw [linearPowerSeriesSubalgebra, mem_deltaImageSubalgebra_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩; exact exists_regularExpression_of_isLinear_gen (seriesRegElimTarget X) ht
  · rintro ⟨r, rfl⟩
    induction r with
    | zero =>
      exact ⟨⟨Coterm.op SemiringOp.zero Fin.elim0,
        Coterm.isLinear_op SemiringOp.zero fun i ↦ i.elim0⟩,
        (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_op SemiringOp.zero Fin.elim0⟩
    | epsilon =>
      exact ⟨⟨Coterm.op SemiringOp.one Fin.elim0,
        Coterm.isLinear_op SemiringOp.one fun i ↦ i.elim0⟩,
        (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_op SemiringOp.one Fin.elim0⟩
    | char x =>
      exact ⟨linearSemiringFamily.var x,
        Coterm.evalHom_var (Sig := SemiringSig) singletonSeries x⟩
    | plus p q ihp ihq =>
      obtain ⟨⟨tp, htp⟩, hp⟩ := ihp; obtain ⟨⟨tq, htq⟩, hq⟩ := ihq
      refine ⟨⟨Coterm.op SemiringOp.add ![tp, tq],
        Coterm.isLinear_op SemiringOp.add fun i ↦ by fin_cases i <;> assumption⟩, ?_⟩
      change Coterm.evalHom (Sig := SemiringSig) singletonSeries
        (OrderedAlgebra.op SemiringOp.add ![tp, tq]) = _
      rw [OmegaContinuousHom.map_op]
      simp only [CountablePowerSeries.op_add, Matrix.cons_val_zero, Matrix.cons_val_one, hp, hq]
      rfl
    | comp p q ihp ihq =>
      obtain ⟨⟨tp, htp⟩, hp⟩ := ihp; obtain ⟨⟨tq, htq⟩, hq⟩ := ihq
      refine ⟨⟨Coterm.op SemiringOp.mul ![tp, tq],
        Coterm.isLinear_op SemiringOp.mul fun i ↦ by fin_cases i <;> assumption⟩, ?_⟩
      change Coterm.evalHom (Sig := SemiringSig) singletonSeries
        (OrderedAlgebra.op SemiringOp.mul ![tp, tq]) = _
      rw [OmegaContinuousHom.map_op]
      simp only [CountablePowerSeries.op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hp, hq]
      rfl
    | star p ihp =>
      obtain ⟨tp, htp⟩ := ihp
      exact ⟨⟨Coterm.starTree tp.1, Coterm.isLinear_starTree tp.2⟩, by
        rw [evalHom_starTree_countablePowerSeries, htp, CountablePowerSeries.evalRegExpr_star]⟩

/-- The ordered subalgebra $\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$ of
rational power series in `CountablePowerSeries X` characterized by
`CountablePowerSeries.evalRegExpr` (`Regalg.tex`, Example 6.1, lines 585–586, 596–601). -/
@[expose] noncomputable def rationalPowerSeriesSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountablePowerSeries X) where
  carrier := { f : CountablePowerSeries X |
    ∃ r : RegularExpression X, CountablePowerSeries.evalRegExpr r = f }
  bot_mem' := ⟨0, Subtype.ext rfl⟩
  op_mem' f a ha := by
    cases f with
    | zero => exact ⟨0, rfl⟩
    | one => exact ⟨1, rfl⟩
    | add =>
      obtain ⟨r₀, hr₀⟩ := ha 0; obtain ⟨r₁, hr₁⟩ := ha 1
      exact ⟨r₀ + r₁, by rw [CountablePowerSeries.evalRegExpr_add, hr₀, hr₁]; rfl⟩
    | mul =>
      obtain ⟨r₀, hr₀⟩ := ha 0; obtain ⟨r₁, hr₁⟩ := ha 1
      exact ⟨r₀ * r₁, by rw [CountablePowerSeries.evalRegExpr_mul, hr₀, hr₁]; rfl⟩

/-- The semiring $\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$ of rational
elements of $\mathbb{N}_\infty\langle\langle X^* \rangle\rangle$ (`Regalg.tex`, lines 585–586,
596–601). -/
abbrev RationalPowerSeries (X : Type) : Type := ↥(rationalPowerSeriesSubalgebra X)

/-- `linearPowerSeriesSubalgebra X` coincides with `rationalPowerSeriesSubalgebra X`. -/
theorem linearPowerSeriesSubalgebra_eq_rationalPowerSeriesSubalgebra (X : Type) :
    linearPowerSeriesSubalgebra X = rationalPowerSeriesSubalgebra X :=
  OrderedSubalgebra.ext fun _ ↦ mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression

private noncomputable def linearToRationalOrderedIso (X : Type) :
    OrderedAlgebraIso SemiringSig (LinearPowerSeries X) (RationalPowerSeries X) where
  toEquiv :=
    { toFun := fun f ↦ ⟨f.1, mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression.mp f.2⟩
      invFun := fun f ↦ ⟨f.1, mem_linearPowerSeriesSubalgebra_iff_exists_regularExpression.mpr f.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl; map_bot' := rfl; map_op' _ _ := rfl

/-- `RationalPowerSeries X` is a `linearSemiringFamily`-regular ordered algebra. -/
instance instIsDeltaRegularAlgebraRationalPowerSeries (X : Type) :
    IsDeltaRegularAlgebra linearSemiringFamily (RationalPowerSeries X) :=
  isDeltaRegularAlgebra_of_iso (linearToRationalOrderedIso X)

/-- `RationalPowerSeries X` satisfies every inequality in `semiringInequalities`. -/
theorem satisfiesInequalities_rationalPowerSeries (X : Type) :
    SatisfiesInequalities (RationalPowerSeries X) semiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_countablePowerSeries X)
    (rationalPowerSeriesSubalgebra X)

/-- `rationalPowerSeriesSubalgebra X` is closed under the Kleene star `CountablePowerSeries.kstar`.
-/
theorem kstar_mem_rationalPowerSeriesSubalgebra {X : Type} {f : CountablePowerSeries X}
    (hf : f ∈ rationalPowerSeriesSubalgebra X) :
    CountablePowerSeries.kstar f ∈ rationalPowerSeriesSubalgebra X := by
  obtain ⟨r, rfl⟩ := hf; exact ⟨r.star, rfl⟩

/-- Generator embedding $X \to \mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$.
-/
@[expose] noncomputable def RationalPowerSeries.var {X : Type} (x : X) :
    RationalPowerSeries X :=
  ⟨singletonSeries x, ⟨RegularExpression.char x, rfl⟩⟩

@[simp, grind =] theorem RationalPowerSeries.coe_var {X : Type} (x : X) :
    ((RationalPowerSeries.var x : RationalPowerSeries X) : CountablePowerSeries X) =
      singletonSeries x := rfl

/-- Canonical `linearSemiringFamily`-algebra isomorphism between `LinearPowerSeries X` and
`RationalPowerSeries X`. -/
noncomputable def linearPowerSeriesIsoRationalPowerSeries (X : Type) :
    DeltaRegularIso linearSemiringFamily (LinearPowerSeries X) (RationalPowerSeries X) where
  toOrderedAlgebraIso := linearToRationalOrderedIso X

/-- **Example 6.1 (`Regalg.tex`, lines 585–586, 596–601)**: the free linear ($\mathsf{LT}$-)
semiring on generators `X` is isomorphic as an $\mathsf{LT}$-algebra to
$\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$ (`RationalPowerSeries X`). -/
noncomputable def freeLinearSemiringIsoRationalPowerSeries (X : Type) :
    DeltaRegularIso linearSemiringFamily
      (FreeDeltaAlgebra linearSemiringFamily semiringInequalities X)
      (RationalPowerSeries X) :=
  (deltaImageIsoOfOmegaIso linearSemiringFamily
    (freeOmegaSemiringIsoCountablePowerSeries X)
    FreeOmegaAlgebra.var singletonSeries
    (freeOmegaSemiringIsoCountablePowerSeries_var X)).trans
      (linearPowerSeriesIsoRationalPowerSeries X)

@[simp, grind =]
theorem freeLinearSemiringIsoRationalPowerSeries_var (X : Type) (x : X) :
    freeLinearSemiringIsoRationalPowerSeries X
      (FreeDeltaAlgebra.var linearSemiringFamily x) = RationalPowerSeries.var x := by
  apply Subtype.ext
  change (freeOmegaSemiringIsoCountablePowerSeries X)
    ((FreeDeltaAlgebra.var linearSemiringFamily x :
      FreeDeltaAlgebra linearSemiringFamily semiringInequalities X).1) =
    singletonSeries x
  rw [FreeDeltaAlgebra.coe_var]; exact freeOmegaSemiringIsoCountablePowerSeries_var X x

/-- Uniqueness of $\mathsf{LT}$-algebra morphisms out of `RationalPowerSeries X` determined on
generators `RationalPowerSeries.var x`. -/
theorem RationalPowerSeries.hom_ext {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    {g₁ g₂ : DeltaRegularHom linearSemiringFamily (RationalPowerSeries X) B}
    (h : ∀ x : X, g₁ (RationalPowerSeries.var x) = g₂ (RationalPowerSeries.var x)) :
    g₁ = g₂ := by
  let Φ := linearPowerSeriesIsoRationalPowerSeries X
  have hcomp : g₁.comp Φ.toDeltaRegularHom = g₂.comp Φ.toDeltaRegularHom :=
    deltaImage_hom_ext linearSemiringFamily fun x ↦ by
      have hvar : Φ (deltaImageVar linearSemiringFamily singletonSeries x) =
          RationalPowerSeries.var x := Subtype.ext (coe_deltaImageVar _ _ x)
      simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply, hvar] using h x
  ext f
  simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply] using
    DFunLike.congr_fun hcomp (Φ.symm f)

/-- **Universal property of $\mathbb{N}_\infty^{\mathrm{rat}}\langle\langle X^* \rangle\rangle$
(`Regalg.tex`, Example 6.1, lines 585–586, 596–601)**: `RationalPowerSeries X` is the free
$\mathsf{LT}$-semiring on generators `X`. -/
noncomputable def RationalPowerSeries.liftEquiv {X : Type} {B : Type}
    [OrderedAlgebra SemiringSig B] [IsDeltaRegularAlgebra linearSemiringFamily B]
    (hB : SatisfiesInequalities B semiringInequalities) :
    (X → B) ≃ DeltaRegularHom linearSemiringFamily (RationalPowerSeries X) B where
  toFun h := (FreeDeltaAlgebra.liftEquiv linearSemiringFamily hB h).comp
    (freeLinearSemiringIsoRationalPowerSeries X).symm.toDeltaRegularHom
  invFun g x := g (RationalPowerSeries.var x)
  left_inv h := funext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeLinearSemiringIsoRationalPowerSeries_var X x,
      (freeLinearSemiringIsoRationalPowerSeries X).symm_apply_apply, FreeDeltaAlgebra.lift_var]
  right_inv g := RationalPowerSeries.hom_ext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeLinearSemiringIsoRationalPowerSeries_var X x,
      (freeLinearSemiringIsoRationalPowerSeries X).symm_apply_apply, FreeDeltaAlgebra.lift_var,
      freeLinearSemiringIsoRationalPowerSeries_var]

/-- Canonical $\mathsf{LT}$-algebra isomorphism between the free $\mathsf{LT}$-ideal completion
of the free ordered semiring and `RationalPowerSeries X`. -/
noncomputable def deltaIdealFreeSemiringIsoRationalPowerSeries (X : Type) :
    DeltaRegularIso linearSemiringFamily
      (DeltaIdeal linearSemiringFamily (FreeOrderedAlgebra SemiringSig semiringInequalities X))
      (RationalPowerSeries X) :=
  (freeDeltaAlgebraIsoDeltaIdeal linearSemiringFamily semiringInequalities X).symm.trans
    (freeLinearSemiringIsoRationalPowerSeries X)

end RationalPowerSeries

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete intended-domain non-vacuity check for Example 6.3 (`RegularLanguage Bool`): the
generators `true` and `false` are distinct, evaluate to `{[true]}` and `{[false]}`, and the
canonical $\mathsf{LT}$-algebra isomorphisms are inhabited. -/
theorem freeLinearIdempotentSemiring_nonvacuous :
    let Δ := linearSemiringFamily
    let E := idempotentSemiringInequalities
    FreeDeltaAlgebra.var Δ (E := E) true ≠ FreeDeltaAlgebra.var Δ (E := E) false ∧
      (RegularLanguage.var true).1.1 = {[true]} ∧
      (RegularLanguage.var false).1.1 = {[false]} ∧
      Nonempty (DeltaRegularIso Δ (FreeDeltaAlgebra Δ E Bool) (RegularLanguage Bool)) ∧
      Nonempty (DeltaRegularIso Δ (DeltaIdeal Δ (FreeOrderedAlgebra SemiringSig E Bool))
        (RegularLanguage Bool)) := by
  intro Δ E
  have htrue : (RegularLanguage.var true).1.1 = {[true]} := rfl
  have hfalse : (RegularLanguage.var false).1.1 = {[false]} := rfl
  refine ⟨fun hEq ↦ ?_, htrue, hfalse,
    ⟨freeLinearIdempotentSemiringIsoRegularLang Bool⟩,
    ⟨deltaIdealFreeIdempotentSemiringIsoRegularLang Bool⟩⟩
  have h1 := congrArg (fun r ↦ (freeLinearIdempotentSemiringIsoRegularLang Bool r).1.1) hEq
  rw [freeLinearIdempotentSemiringIsoRegularLang_var,
    freeLinearIdempotentSemiringIsoRegularLang_var, htrue, hfalse] at h1
  have hmem : [true] ∈ ({[false]} : Language Bool) := h1 ▸ Set.mem_singleton [true]
  exact Bool.noConfusion (List.cons.inj (Set.mem_singleton_iff.mp hmem)).1

/-- Concrete intended-domain non-vacuity check for Example 6.1 (`RationalPowerSeries Bool`): the
generators `true` and `false` are distinct, have distinct coefficients at `[true]`, and the
canonical $\mathsf{LT}$-algebra isomorphisms are inhabited. -/
theorem freeLinearSemiring_nonvacuous :
    let Δ := linearSemiringFamily
    let E := semiringInequalities
    FreeDeltaAlgebra.var Δ (E := E) true ≠ FreeDeltaAlgebra.var Δ (E := E) false ∧
      (RationalPowerSeries.var true).1.1 [true] = 1 ∧
      (RationalPowerSeries.var false).1.1 [true] = 0 ∧
      Nonempty (DeltaRegularIso Δ (FreeDeltaAlgebra Δ E Bool) (RationalPowerSeries Bool)) ∧
      Nonempty (DeltaRegularIso Δ (DeltaIdeal Δ (FreeOrderedAlgebra SemiringSig E Bool))
        (RationalPowerSeries Bool)) := by
  intro Δ E
  have htrue : (RationalPowerSeries.var true).1.1 [true] = 1 := by
    rw [RationalPowerSeries.coe_var, singletonSeries_apply_self]
  have hfalse : (RationalPowerSeries.var false).1.1 [true] = 0 := by
    rw [RationalPowerSeries.coe_var, singletonSeries_apply_ne false (by decide)]
  refine ⟨fun hEq ↦ ?_, htrue, hfalse,
    ⟨freeLinearSemiringIsoRationalPowerSeries Bool⟩,
    ⟨deltaIdealFreeSemiringIsoRationalPowerSeries Bool⟩⟩
  have h1 := congrArg (fun r ↦ ((freeLinearSemiringIsoRationalPowerSeries Bool r).1.1) [true]) hEq
  rw [freeLinearSemiringIsoRationalPowerSeries_var,
    freeLinearSemiringIsoRationalPowerSeries_var, htrue, hfalse] at h1
  exact one_ne_zero h1

end NonVacuity

end Papers.arxiv_1612_02106
