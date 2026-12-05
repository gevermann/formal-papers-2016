module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_1612_02106.LinearExamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Star-Continuous Kleene Algebras and Linear-Coterm ($\mathsf{LT}$-) Idempotent Semirings

Formalizes Example 6.3 of Zoltán Ésik and Dexter Kozen, "On Free
$\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
`Regalg.tex`, lines 616–648): star-continuous Kleene algebras
coincide with $\mathsf{LT}$-idempotent semirings (`IsDeltaRegularAlgebra linearSemiringFamily K`
satisfying `idempotentSemiringInequalities`), with `FreeDeltaAlgebra` giving the free
star-continuous Kleene algebra and `Language` providing an intended-domain witness.

All results are proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

open scoped Computability

universe u v w

/-! ### Star-Continuous Kleene Algebras and Morphisms -/

section StarContinuousDefs

/-- A Kleene algebra `K` is *star-continuous* (`Regalg.tex`, Example 6.3, lines 624–627) if for
all `a b c : K`, `a * b∗ * c` is the least upper bound of `{a * b ^ n * c | n ≥ 0}`. -/
@[expose] def IsStarContinuous (K : Type u) [KleeneAlgebra K] : Prop :=
  ∀ a b c : K, IsLUB { y : K | ∃ n : ℕ, y = a * b ^ n * c } (a * b∗ * c)

theorem isStarContinuous_def (K : Type u) [KleeneAlgebra K] : IsStarContinuous K =
    (∀ a b c : K, IsLUB { y : K | ∃ n : ℕ, y = a * b ^ n * c } (a * b∗ * c)) := rfl
theorem isStarContinuous_iff (K : Type u) [KleeneAlgebra K] : IsStarContinuous K ↔
    ∀ a b c : K, IsLUB { y : K | ∃ n : ℕ, y = a * b ^ n * c } (a * b∗ * c) := Iff.rfl

private theorem bot_eq_zero {K : Type u} [IdemSemiring K] : (⊥ : K) = 0 :=
  le_antisymm bot_le zero_le
private theorem sum_le_iff {K : Type u} [IdemSemiring K] {ι : Type*} {s : Finset ι}
    {f : ι → K} {c : K} : (∑ i ∈ s, f i) ≤ c ↔ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_le]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_le_iff, ih]
    exact ⟨fun ⟨h₁, h₂⟩ j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ h₁) (h₂ j),
      fun h ↦ ⟨h i (Finset.mem_insert_self _ _), fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩⟩
private theorem le_sum_mem {K : Type u} [IdemSemiring K] {ι : Type*} {s : Finset ι}
    {f : ι → K} {i : ι} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := (sum_le_iff.mp le_rfl) i hi

/-- A homomorphism of Kleene algebras preserving `0`, `1`, `+`, `*`, and `∗`. -/
structure StarContinuousKleeneHom (K : Type u) (L : Type v)
    [KleeneAlgebra K] [KleeneAlgebra L] extends K →+* L where
  /-- Commutation with Kleene star. -/
  map_kstar' : ∀ a : K, toRingHom a∗ = (toRingHom a)∗

namespace StarContinuousKleeneHom
variable {K : Type u} {L : Type v} {M : Type w}
variable [KleeneAlgebra K] [KleeneAlgebra L] [KleeneAlgebra M]

instance instFunLike : FunLike (StarContinuousKleeneHom K L) K L where
  coe f := f.toRingHom; coe_injective f g h := by
    cases f; cases g; rename_i f₀ _ g₀ _; cases (DFunLike.coe_injective h : f₀ = g₀); rfl
instance instOrderHomClass : OrderHomClass (StarContinuousKleeneHom K L) K L where
  map_rel f a b hab := by
    rw [← add_eq_right_iff_le] at hab ⊢
    exact (f.toRingHom.map_add a b).symm.trans (congrArg f.toRingHom hab)
instance instBotHomClass : BotHomClass (StarContinuousKleeneHom K L) K L where
  map_bot f := by change f.toRingHom ⊥ = ⊥; rw [bot_eq_zero, bot_eq_zero, f.toRingHom.map_zero]

@[ext] theorem ext {f g : StarContinuousKleeneHom K L} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
section
variable (f : StarContinuousKleeneHom K L)
@[simp, grind =] theorem coe_toRingHom : (f.toRingHom : K → L) = f := rfl
theorem monotone : Monotone f := OrderHomClass.monotone f
@[grind =] theorem map_bot : f ⊥ = ⊥ := BotHomClass.map_bot f
@[simp, grind =] theorem map_zero : f 0 = 0 := f.toRingHom.map_zero
@[simp, grind =] theorem map_one : f 1 = 1 := f.toRingHom.map_one
@[simp, grind =] theorem map_add (a b : K) : f (a + b) = f a + f b := f.toRingHom.map_add a b
@[simp, grind =] theorem map_mul (a b : K) : f (a * b) = f a * f b := f.toRingHom.map_mul a b
@[simp, grind =] theorem map_pow (a : K) (n : ℕ) :
    f (a ^ n) = (f a) ^ n := f.toRingHom.map_pow a n
@[simp, grind =] theorem map_kstar (a : K) : f a∗ = (f a)∗ := f.map_kstar' a
end
variable (K) in
/-- Identity Kleene-algebra homomorphism. -/
@[expose] def id : StarContinuousKleeneHom K K := ⟨RingHom.id K, fun _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (a : K) : id K a = a := rfl
/-- Composition of Kleene-algebra homomorphisms. -/
@[expose] def comp (g : StarContinuousKleeneHom L M) (f : StarContinuousKleeneHom K L) :
    StarContinuousKleeneHom K M where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_kstar' a := by change g (f a∗) = (g (f a))∗; rw [f.map_kstar, g.map_kstar]
@[simp, grind =] theorem comp_apply (g : StarContinuousKleeneHom L M)
    (f : StarContinuousKleeneHom K L) (a : K) : (g.comp f) a = g (f a) := rfl
@[simp] theorem id_comp (f : StarContinuousKleeneHom K L) : (id L).comp f = f := by ext; rfl
@[simp] theorem comp_id (f : StarContinuousKleeneHom K L) : f.comp (id K) = f := by ext; rfl
theorem comp_assoc {N : Type*} [KleeneAlgebra N] (h : StarContinuousKleeneHom M N)
    (g : StarContinuousKleeneHom L M) (f : StarContinuousKleeneHom K L) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end StarContinuousKleeneHom
end StarContinuousDefs

/-! ### Direction 1: Star-Continuous Kleene Algebras as $\mathsf{LT}$-Idempotent Semirings -/

section StarContToLT

/-- Ordered `SemiringSig`-algebra structure induced by a `KleeneAlgebra K`. -/
@[expose, instance_reducible] def orderedAlgebraOfKleeneAlgebra (K : Type u) [KleeneAlgebra K] :
    OrderedAlgebra SemiringSig K where
  toPartialOrder := inferInstance; toOrderBot := inferInstance
  op | .zero, _ => 0 | .one, _ => 1 | .add, a => a 0 + a 1 | .mul, a => a 0 * a 1
  op_mono f _ _ hab := by cases f with
    | zero | one => exact le_rfl
    | add => exact add_le_add (hab 0) (hab 1) | mul => exact mul_le_mul' (hab 0) (hab 1)

private theorem oaK_op_add {K : Type u} [KleeneAlgebra K] (a : Fin 2 → K) :
    @OrderedAlgebra.op SemiringSig K (orderedAlgebraOfKleeneAlgebra K) 2 .add a = a 0 + a 1 := rfl
private theorem oaK_op_mul {K : Type u} [KleeneAlgebra K] (a : Fin 2 → K) :
    @OrderedAlgebra.op SemiringSig K (orderedAlgebraOfKleeneAlgebra K) 2 .mul a = a 0 * a 1 := rfl

/-- Every `KleeneAlgebra` satisfies all inequalities in `idempotentSemiringInequalities`. -/
theorem satisfiesInequalities_of_kleeneAlgebra (K : Type u) [KleeneAlgebra K] :
    @SatisfiesInequalities SemiringSig K (orderedAlgebraOfKleeneAlgebra K)
      idempotentSemiringInequalities := by
  let _ := orderedAlgebraOfKleeneAlgebra K; intro e he ρ
  have h0 : PartialTerm.eval ρ SemiringTerm.zero = (0 : K) := rfl
  have h1 : PartialTerm.eval ρ SemiringTerm.one = (1 : K) := rfl
  have ha (s t : PartialTerm SemiringSig ℕ) :
      PartialTerm.eval ρ (SemiringTerm.add s t) = PartialTerm.eval ρ s + PartialTerm.eval ρ t := rfl
  have hm (s t : PartialTerm SemiringSig ℕ) :
      PartialTerm.eval ρ (SemiringTerm.mul s t) = PartialTerm.eval ρ s * PartialTerm.eval ρ t := rfl
  rcases he with rfl | rfl | he
  · exact le_of_eq (add_idem _)
  · exact le_of_eq (add_idem _).symm
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, ha, hm, PartialTerm.eval_var, PartialTerm.eval_bot] <;>
      first | exact zero_le | exact le_of_eq (add_comm _ _) | exact le_of_eq (by
        simp only [add_assoc, zero_add, mul_assoc, one_mul, mul_one, left_distrib,
          right_distrib, zero_mul, mul_zero])

/-- Evaluate a `RegularExpression K` inside a `KleeneAlgebra K`. -/
@[expose] def evalK {K : Type u} [KleeneAlgebra K] : RegularExpression K → K
  | .zero => 0 | .epsilon => 1 | .char x => x
  | .plus p q => evalK p + evalK q | .comp p q => evalK p * evalK q | .star p => (evalK p)∗

/-- Finite-depth truncation of `evalK` replacing each star by the geometric sum below `n`. -/
@[expose] def truncEvalK {K : Type u} [KleeneAlgebra K] (n : ℕ) : RegularExpression K → K
  | .zero => 0 | .epsilon => 1 | .char x => x
  | .plus p q => truncEvalK n p + truncEvalK n q
  | .comp p q => truncEvalK n p * truncEvalK n q
  | .star p => ∑ k ∈ Finset.range n, (truncEvalK n p) ^ k

section
variable {K : Type u} [KleeneAlgebra K]
private theorem tr_mono (e : RegularExpression K) {m n : ℕ} (hmn : m ≤ n) :
    truncEvalK m e ≤ truncEvalK n e := by
  induction e generalizing m n with
  | zero | epsilon | char _ => exact le_rfl
  | plus _ _ ihp ihq => exact add_le_add (ihp hmn) (ihq hmn)
  | comp _ _ ihp ihq => exact mul_le_mul' (ihp hmn) (ihq hmn)
  | star _ ihp =>
    simp only [truncEvalK, sum_le_iff, Finset.mem_range]
    exact fun k hk ↦ le_trans (pow_le_pow_left' (ihp hmn) k)
      (le_sum_mem (Finset.mem_range.mpr (lt_of_lt_of_le hk hmn)))
private theorem tr_le_ev (n : ℕ) (e : RegularExpression K) : truncEvalK n e ≤ evalK e := by
  induction e with
  | zero | epsilon | char _ => exact le_rfl
  | plus _ _ ihp ihq => exact add_le_add ihp ihq
  | comp _ _ ihp ihq => exact mul_le_mul' ihp ihq
  | star _ ihp =>
    simp only [truncEvalK, evalK, sum_le_iff, Finset.mem_range]
    exact fun k _ ↦ le_trans (pow_le_pow_left' ihp k) pow_le_kstar
private theorem lub_mul_tr (hK : IsStarContinuous K) (e : RegularExpression K) (a c : K) :
    IsLUB { y : K | ∃ n : ℕ, y = a * truncEvalK n e * c } (a * evalK e * c) := by
  have hub (r : RegularExpression K) (x y : K) : ∀ z ∈ { z : K | ∃ n : ℕ,
      z = x * truncEvalK n r * y }, z ≤ x * evalK r * y := by
    rintro _ ⟨n, rfl⟩; exact mul_le_mul' (mul_le_mul' le_rfl (tr_le_ev n r)) le_rfl
  induction e generalizing a c with
  | zero | epsilon | char _ => exact ⟨hub _ a c, fun _ hu ↦ hu ⟨0, rfl⟩⟩
  | plus p q ihp ihq =>
    refine ⟨hub (p + q) a c, fun u hu ↦ ?_⟩; change a * (evalK p + evalK q) * c ≤ u
    rw [mul_add, add_mul]; refine add_le ((ihp a c).2 ?_) ((ihq a c).2 ?_) <;>
      rintro _ ⟨n, rfl⟩ <;> exact le_trans (mul_le_mul' (mul_le_mul' le_rfl
        (by first | exact le_self_add | exact le_add_self)) le_rfl) (hu ⟨n, rfl⟩)
  | comp p q ihp ihq =>
    refine ⟨hub (p * q) a c, fun u hu ↦ ?_⟩; change a * (evalK p * evalK q) * c ≤ u
    rw [mul_assoc, mul_assoc (evalK p), ← mul_assoc]
    refine (ihp a (evalK q * c)).2 ?_; rintro _ ⟨n, rfl⟩; rw [← mul_assoc]
    refine (ihq (a * truncEvalK n p) c).2 ?_; rintro _ ⟨m, rfl⟩
    exact le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (tr_mono p (le_max_left n m)))
      (tr_mono q (le_max_right n m))) le_rfl) (by rw [mul_assoc a]; exact hu ⟨max n m, rfl⟩)
  | star p ihp =>
    refine ⟨hub p.star a c, fun u hu ↦ (hK a (evalK p) c).2 ?_⟩; rintro _ ⟨k, rfl⟩
    have hpow (m : ℕ) (a₀ : K) :
        (∀ n, a₀ * (truncEvalK n p) ^ m * c ≤ u) → a₀ * (evalK p) ^ m * c ≤ u := by
      induction m generalizing a₀ with
      | zero => exact fun hm ↦ by simpa using hm 0
      | succ m ihm =>
        intro hm; rw [pow_succ', show a₀ * (evalK p * (evalK p) ^ m) * c =
          a₀ * evalK p * ((evalK p) ^ m * c) by simp only [mul_assoc]]
        refine (ihp a₀ _).2 ?_; rintro _ ⟨n, rfl⟩; rw [← mul_assoc]
        refine ihm _ fun r ↦ le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (tr_mono p
          (le_max_left n r))) (pow_le_pow_left' (tr_mono p (le_max_right n r)) m)) le_rfl) ?_
        rw [mul_assoc a₀, ← pow_succ']; exact hm (max n r)
    refine hpow k a fun n ↦ le_trans (mul_le_mul' (mul_le_mul' le_rfl (le_trans (pow_le_pow_left'
      (tr_mono p (le_max_left n (k + 1))) k) (le_sum_mem (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n _)))))) le_rfl) (hu ⟨max n _, rfl⟩)
private theorem lub_tr (hK : IsStarContinuous K) (e : RegularExpression K) :
    IsLUB { y : K | ∃ n : ℕ, y = truncEvalK n e } (evalK e) := by simpa using lub_mul_tr hK e 1 1
private def rSum {X : Type*} : ∀ {k : ℕ}, (Fin k → RegularExpression X) → RegularExpression X
  | 0, _ => 0 | _ + 1, f => rSum (fun i ↦ f i.castSucc) + f (Fin.last _)
private theorem ev_rSum :
    ∀ {k : ℕ} (f : Fin k → RegularExpression K), evalK (rSum f) = ∑ i : Fin k, evalK (f i)
  | 0, _ => by simp [rSum, evalK]
  | _ + 1, f => by simp only [rSum, evalK, ev_rSum, Fin.sum_univ_castSucc]
private theorem tr_rSum (n : ℕ) : ∀ {k : ℕ} (f : Fin k → RegularExpression K),
    truncEvalK n (rSum f) = ∑ i : Fin k, truncEvalK n (f i)
  | 0, _ => by simp [rSum, truncEvalK]
  | _ + 1, f => by simp only [rSum, truncEvalK, tr_rSum, Fin.sum_univ_castSucc]
private theorem stateElimK :
    ∀ (k : ℕ) (A : Fin k → Fin k → RegularExpression K) (B : Fin k → RegularExpression K),
      ∃ sol : Fin k → RegularExpression K,
        (∀ i : Fin k, (∑ j : Fin k, evalK (A i j) * evalK (sol j)) + evalK (B i) ≤ evalK (sol i))
          ∧ (∀ (n d₀ : ℕ) (Z : ℕ → Fin k → K), (∀ d₁ d₂, d₁ ≤ d₂ → ∀ i, Z d₁ i ≤ Z d₂ i) →
          (∀ d i, (∑ j : Fin k, truncEvalK n (A i j) * Z d j) + truncEvalK n (B i) ≤
            Z (d + d₀) i) → ∃ D : ℕ, ∀ i : Fin k, truncEvalK n (sol i) ≤ Z D i)
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ _ _ _ ↦ ⟨0, fun i ↦ i.elim0⟩⟩
  | k + 1, A, B => by
    let last := Fin.last k; let A' (i j : Fin k) :=
      A i.castSucc j.castSucc + A i.castSucc last * (A last last).star * A last j.castSucc
    let B' (i : Fin k) := B i.castSucc + A i.castSucc last * (A last last).star * B last
    obtain ⟨sol', hsol'_pre, hsol'_trunc⟩ := stateElimK k A' B'
    let solLast := (A last last).star * (rSum (fun j : Fin k ↦ A last j.castSucc * sol' j) + B last)
    let sol : Fin (k + 1) → RegularExpression K := Fin.snoc sol' solLast
    have hsolLast_ev : evalK solLast = (evalK (A last last))∗ *
        ((∑ j : Fin k, evalK (A last j.castSucc) * evalK (sol' j)) + evalK (B last)) := by
      simp [solLast, evalK, ev_rSum]
    refine ⟨sol, fun i ↦ ?_, fun n d₀ Z hZ_mono hZ_step ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [Fin.sum_univ_castSucc, sol, Fin.snoc_last, Fin.snoc_castSucc]
        set C := (∑ j : Fin k, evalK (A last j.castSucc) * evalK (sol' j)) + evalK (B last)
        rw [show (∑ j : Fin k, evalK (A (Fin.last k) j.castSucc) * evalK (sol' j)) + evalK
            (A (Fin.last k) (Fin.last k)) * evalK solLast + evalK (B (Fin.last k)) = (1 +
            evalK (A last last) * (evalK (A last last))∗) * C by
          rw [hsolLast_ev, add_mul, one_mul, mul_assoc]; dsimp only [C, last]
          rw [add_right_comm, add_comm], one_add_mul_kstar, ← hsolLast_ev]
      · simp only [Fin.sum_univ_castSucc, sol, Fin.snoc_castSucc, Fin.snoc_last]; rw [hsolLast_ev]
        refine le_trans (le_of_eq ?_) (hsol'_pre i); simp only [A', B', evalK, mul_add, add_mul,
          Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, last]
        rw [add_assoc, add_assoc, add_assoc, add_comm (evalK (B i.castSucc))]
    · let a := truncEvalK n (A last last); let Cseq (d : ℕ) :=
        (∑ j : Fin k, truncEvalK n (A last j.castSucc) * Z d j.castSucc) + truncEvalK n (B last)
      have hpow_bound (m d : ℕ) : a ^ m * Cseq d ≤ Z (d + (m + 1) * d₀) last := by
        induction m with
        | zero =>
          rw [pow_zero, one_mul, zero_add, one_mul]; have h := hZ_step d last
          rw [Fin.sum_univ_castSucc, add_right_comm] at h; exact le_trans le_self_add h
        | succ m ihm =>
          rw [pow_succ', mul_assoc, show d + (m + 1 + 1) * d₀ = d + (m + 1) * d₀ + d₀ by ring]
          have h := hZ_step (d + (m + 1) * d₀) last; rw [Fin.sum_univ_castSucc] at h
          exact le_trans (mul_le_mul' le_rfl ihm) (le_trans le_add_self (le_trans le_self_add h))
      have hstar_bound (d : ℕ) :
          truncEvalK n (A last last).star * Cseq d ≤ Z (d + (n + 1) * d₀) last := by
        change (∑ m ∈ Finset.range n, a ^ m) * Cseq d ≤ _; rw [Finset.sum_mul, sum_le_iff]
        exact fun m hm ↦ le_trans (hpow_bound m d) (hZ_mono _ _ (Nat.add_le_add_left
          (Nat.mul_le_mul_right d₀ (Nat.le_succ_of_le (Finset.mem_range.mp hm))) d) last)
      let Z' (d : ℕ) (i : Fin k) := Z d i.castSucc
      have hZ'_step (d : ℕ) (i : Fin k) : (∑ j : Fin k, truncEvalK n (A' i j) * Z' d j) +
          truncEvalK n (B' i) ≤ Z' (d + ((n + 1) * d₀ + d₀)) i := by
        have hta (p q : RegularExpression K) :
            truncEvalK n (p + q) = truncEvalK n p + truncEvalK n q := rfl
        have htm (p q : RegularExpression K) :
            truncEvalK n (p * q) = truncEvalK n p * truncEvalK n q := rfl
        simp only [A', B', Z', hta, htm, add_mul, Finset.sum_add_distrib, mul_assoc, last]
        rw [← Finset.mul_sum, ← Finset.mul_sum, add_assoc, add_comm (truncEvalK n (B i.castSucc)),
          ← add_assoc (truncEvalK n (A i.castSucc (Fin.last k)) * _),
          ← mul_add (truncEvalK n (A i.castSucc (Fin.last k))),
          ← mul_add (truncEvalK n (A (Fin.last k) (Fin.last k)).star), ← add_assoc,
          show d + (n * d₀ + 1 * d₀ + d₀) = d + (n + 1) * d₀ + d₀ by ring]
        refine le_trans (add_le_add (add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl
          (hZ_mono d (d + (n + 1) * d₀) (Nat.le_add_right d ((n + 1) * d₀)) j.castSucc))
          (mul_le_mul' le_rfl (hstar_bound d))) le_rfl) ?_
        rw [← Fin.sum_univ_castSucc (f := fun j ↦
          truncEvalK n (A i.castSucc j) * Z (d + (n + 1) * d₀) j)]
        exact hZ_step _ i.castSucc
      obtain ⟨D', hD'⟩ := hsol'_trunc n ((n + 1) * d₀ + d₀) Z'
        (fun _ _ hd i ↦ hZ_mono _ _ hd i.castSucc) hZ'_step
      refine ⟨D' + (n + 1) * d₀, Fin.lastCases ?_ fun i ↦ ?_⟩
      · simp only [sol, Fin.snoc_last, last, solLast, truncEvalK, tr_rSum]
        exact le_trans (mul_le_mul' le_rfl (add_le_add (Finset.sum_le_sum fun j _ ↦
          mul_le_mul' le_rfl (hD' j)) le_rfl)) (hstar_bound D')
      · simp only [sol, Fin.snoc_castSucc]; exact le_trans (hD' i) (hZ_mono D' _ (Nat.le_add_right
          D' _) i.castSucc)
end

private def LReach {X : Type u} (s₁ s₂ : Coterm SemiringOp X) : Prop :=
  ∃ p q : List ℕ, s₂.label p = some (.op 2 SemiringOp.mul) ∧ s₂.subtree (p ++ 0 :: q) = s₁
section
variable {X : Type u}
private theorem trPT_op (d : ℕ) {n : ℕ} (f : SemiringOp n) (args : Fin n → Coterm SemiringOp X) :
    (Coterm.op f args).truncPartialTerm (Sig := SemiringSig) (d + 1) =
      .op f (fun i ↦ (args i).truncPartialTerm (Sig := SemiringSig) d) :=
  PartialTerm.toCoterm_injective (by
    rw [PartialTerm.toCoterm_truncPartialTerm (Sig := SemiringSig), Coterm.trunc_op_succ,
      PartialTerm.toCoterm_op]; exact congrArg (Coterm.op f) (funext fun i ↦
        (PartialTerm.toCoterm_truncPartialTerm (Sig := SemiringSig) d (args i)).symm))
private theorem trPT_var (d : ℕ) (x : X) : (Coterm.var (ops := SemiringOp) x).truncPartialTerm
    (Sig := SemiringSig) (d + 1) = .var x := PartialTerm.toCoterm_injective (by
  rw [PartialTerm.toCoterm_truncPartialTerm (Sig := SemiringSig)]
  exact (Coterm.trunc_var_succ d x).trans (PartialTerm.toCoterm_var x).symm)
private theorem trPT_mono (t : Coterm SemiringOp X) :
    Monotone (fun d ↦ t.truncPartialTerm (Sig := SemiringSig) d) := fun _ _ h ↦ by
  rw [← PartialTerm.toCoterm_le_iff (Sig := SemiringSig),
    PartialTerm.toCoterm_truncPartialTerm (Sig := SemiringSig),
    PartialTerm.toCoterm_truncPartialTerm (Sig := SemiringSig)]; exact Coterm.trunc_mono t h
private theorem pt_bot {u : PartialTerm SemiringSig X}
    (hu : PartialTerm.toCoterm u ≤ ⊥) : u = .bot :=
  PartialTerm.toCoterm_inj.mp ((le_bot_iff.mp hu).trans PartialTerm.toCoterm_bot.symm)
private theorem pt_op {n : ℕ} {u : PartialTerm SemiringSig X} {f : SemiringOp n}
    {args : Fin n → Coterm SemiringOp X} (d : ℕ)
    (hu : PartialTerm.toCoterm u ≤ Coterm.op f (fun l ↦ (args l).trunc d)) :
    u = .bot ∨ ∃ c : Fin n → PartialTerm SemiringSig X,
      u = .op f c ∧ ∀ l, PartialTerm.toCoterm (c l) ≤ (args l).trunc d := by
  rcases Coterm.le_op_iff.mp hu with h0 | ⟨args', hargs', hsub⟩
  · exact Or.inl (pt_bot (le_of_eq h0))
  · choose c hc using fun l ↦ PartialTerm.exists_toCoterm_eq_of_isFinite
      (Coterm.isFinite_of_le (hsub l) (Coterm.isFinite_trunc d (args l)))
    refine Or.inr ⟨c, PartialTerm.toCoterm_inj.mp (hargs'.trans ?_), fun l ↦ hc l ▸ hsub l⟩
    rw [PartialTerm.toCoterm_op]; exact congrArg (Coterm.op f) (funext fun l ↦ (hc l).symm)
end
private theorem sum_ite0 {K : Type u} [IdemSemiring K] {k : ℕ} (f : RegularExpression K → K)
    (hf0 : f 0 = 0) (j₀ : Fin k) (r : RegularExpression K) (Y : Fin k → K) :
    (∑ j : Fin k, f (if j = j₀ then r else 0) * Y j) = f r * Y j₀ := by
  classical
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj, hf0])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp
private theorem ex_reg_approx {K : Type} [KleeneAlgebra K] (hK : IsStarContinuous K)
    {t : Coterm SemiringOp K} (ht : t.IsLinear) : ∃ r : RegularExpression K,
      IsLUB (@Coterm.finApproxEval SemiringSig K (orderedAlgebraOfKleeneAlgebra K) t) (evalK r) ∧
      ∀ n : ℕ, ∃ a ∈ @Coterm.finApproxEval SemiringSig K (orderedAlgebraOfKleeneAlgebra K) t,
        truncEvalK n r ≤ a := by
  classical
  let _ := orderedAlgebraOfKleeneAlgebra K
  let evalP : PartialTerm SemiringSig K → K := PartialTerm.eval _root_.id
  let S := ht.1.toFinset
  have hS_mem (s) : s ∈ S ↔ ∃ p : List ℕ, t.subtree p = s := ht.1.mem_toFinset
  have hS_sub {s} (hs : s ∈ S) (r : List ℕ) : s.subtree r ∈ S := by
    obtain ⟨p, rfl⟩ := (hS_mem s).mp hs
    exact (hS_mem _).mpr ⟨p ++ r, (Coterm.subtree_append t p r).symm⟩
  let rank (s : Coterm SemiringOp K) := (S.filter fun u ↦ LReach u s).card
  have hrank_le {s} (r : List ℕ) : rank (s.subtree r) ≤ rank s := Finset.card_le_card fun u hu ↦ by
    simp only [Finset.mem_filter] at hu ⊢; rcases hu.2 with ⟨p, q, hp, hsub⟩
    exact ⟨hu.1, r ++ p, q, (Coterm.label_subtree s r p).symm ▸ hp,
      by rw [List.append_assoc, ← Coterm.subtree_append]; exact hsub⟩
  have hrank_lt {u s} (hu : u ∈ S) (_ : s ∈ S) (hr : LReach u s) : rank u < rank s := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter] at hv ⊢
      rcases hv.2 with ⟨p₂, q₂, _, hsub₂⟩; rcases hr with ⟨p₃, q₃, hp₃, hsub₃⟩
      exact ⟨hv.1, p₃, q₃ ++ p₂ ++ 0 :: q₂, hp₃, by rw [show p₃ ++ 0 :: (q₃ ++ p₂ ++ 0 :: q₂) =
        (p₃ ++ 0 :: q₃) ++ (p₂ ++ 0 :: q₂) by simp [List.append_assoc], ← Coterm.subtree_append,
        hsub₃, hsub₂]⟩
    · have hm : u ∈ S.filter (fun v ↦ LReach v s) := Finset.mem_filter.mpr ⟨hu, hr⟩
      rw [← heq, Finset.mem_filter] at hm; rcases hm.2 with ⟨p, q, hp, hsub⟩
      obtain ⟨p₀, rfl⟩ := (hS_mem u).mp hu
      exact (Coterm.isLinear_subtree ht p₀).2 p (q ++ p) hp (by rw [show p ++ 0 :: (q ++ p) =
        (p ++ 0 :: q) ++ p by simp [List.append_assoc], ← Coterm.subtree_append, hsub])
  have hmain (m : ℕ) : ∀ s ∈ S, rank s ≤ m → ∃ r : RegularExpression K,
        (∀ u : PartialTerm SemiringSig K, PartialTerm.toCoterm u ≤ s → evalP u ≤ evalK r) ∧
        (∀ n : ℕ, ∃ d : ℕ, truncEvalK n r ≤ evalP (s.truncPartialTerm d)) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let C := S.filter fun s ↦ rank s ≤ m; let k := C.card
      let e : Fin k ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
      let node (i : Fin k) := (e i).1
      have hnode_S (i : Fin k) : node i ∈ S := (Finset.mem_filter.mp (e i).2).1
      have hnode_rank (i : Fin k) : rank (node i) ≤ m := (Finset.mem_filter.mp (e i).2).2
      have hsub_C (i : Fin k) (r : List ℕ) : (node i).subtree r ∈ C :=
        Finset.mem_filter.mpr ⟨hS_sub (hnode_S i) r, le_trans (hrank_le r) (hnode_rank i)⟩
      let idx {s} (hs : s ∈ C) : Fin k := e.symm ⟨_, hs⟩
      have hnode_idx {s} (hs : s ∈ C) : node (idx hs) = s := by simp [node, idx]
      have hrow (i : Fin k) : ∃ (rowA : Fin k → RegularExpression K) (b : RegularExpression K),
            (∀ (u : PartialTerm SemiringSig K) (d : ℕ) (Y : Fin k → K),
              (∀ j (u' : PartialTerm SemiringSig K), PartialTerm.toCoterm u' ≤ (node j).trunc d →
                evalP u' ≤ Y j) → PartialTerm.toCoterm u ≤ (node i).trunc (d + 1) →
              evalP u ≤ (∑ j : Fin k, evalK (rowA j) * Y j) + evalK b) ∧ ∀ n, ∃ d₀, ∀ d,
              (∑ j, truncEvalK n (rowA j) * evalP ((node j).truncPartialTerm d)) +
              truncEvalK n b ≤ evalP ((node i).truncPartialTerm (d + d₀)) := by
        rcases Coterm.eq_bot_or_eq_var_or_eq_op (node i) with hbot | ⟨x, hvar⟩ | ⟨n, f, args, hop⟩
        · refine ⟨fun _ ↦ 0, 0, fun u _ _ _ hu ↦ by
            rw [hbot, Coterm.trunc_bot] at hu; simp [pt_bot hu, evalP],
            fun _ ↦ ⟨0, fun _ ↦ by simp [evalP, truncEvalK]⟩⟩
        · refine ⟨fun _ ↦ 0, .char x, fun u _ _ _ hu ↦ ?_, fun _ ↦ ⟨1, fun d ↦ by
            rw [hvar, trPT_var]; simp [evalP, truncEvalK]⟩⟩
          rw [hvar, Coterm.trunc_var_succ] at hu; rcases Coterm.le_var_iff.mp hu with h0 | hx
          · simp [pt_bot (le_of_eq h0), evalP]
          · simp [PartialTerm.toCoterm_inj.mp (hx.trans (PartialTerm.toCoterm_var x).symm),
              evalP, evalK]
        · cases f with
          | zero =>
            refine ⟨fun _ ↦ 0, 0, fun u _ _ _ hu ↦ ?_, fun _ ↦ ⟨0, fun _ ↦ by
              simp [evalP, truncEvalK]⟩⟩
            rw [hop, Coterm.trunc_op_succ] at hu; rcases pt_op _ hu with rfl | ⟨_, rfl, _⟩
            · simp [evalP]
            · change (0 : K) ≤ _; simp [evalK]
          | one =>
            refine ⟨fun _ ↦ 0, 1, fun u _ _ _ hu ↦ ?_, fun _ ↦ ⟨1, fun _ ↦ by
              rw [hop, trPT_op]; simp only [truncEvalK, zero_mul, Finset.sum_const_zero, zero_add]
              exact le_rfl⟩⟩
            rw [hop, Coterm.trunc_op_succ] at hu; rcases pt_op _ hu with rfl | ⟨_, rfl, _⟩
            · simp [evalP]
            · change (1 : K) ≤ _; simp [evalK]
          | add =>
            have hC (l : Fin 2) : args l ∈ C :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.add args l) ▸ hsub_C i [l.1]
            refine ⟨fun j ↦ (if j = idx (hC 0) then 1 else 0) + (if j = idx (hC 1) then 1 else 0),
              0, fun u d Y hY hu ↦ ?_, fun n ↦ ⟨1, fun d ↦ ?_⟩⟩
            · simp only [evalK, add_mul, Finset.sum_add_distrib, sum_ite0 evalK rfl, one_mul,
                add_zero]; rw [hop, Coterm.trunc_op_succ] at hu
              rcases pt_op d hu with rfl | ⟨c, rfl, hsub⟩
              · simp [evalP]
              · exact le_trans (le_of_eq (oaK_op_add _)) (add_le_add (hY _ (c 0) (by
                  rw [hnode_idx (hC 0)]; exact hsub 0)) (hY _ (c 1) (by
                  rw [hnode_idx (hC 1)]; exact hsub 1)))
            · simp only [truncEvalK, add_mul, Finset.sum_add_distrib, sum_ite0 (truncEvalK n) rfl,
                one_mul, add_zero]; rw [hop, trPT_op]
              simp only [evalP, PartialTerm.eval_op, oaK_op_add, hnode_idx (hC 0), hnode_idx (hC 1),
                le_rfl]
          | mul =>
            have h1C : args 1 ∈ C :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.mul args 1) ▸ hsub_C i [1]
            have ha0 : args 0 ∈ S :=
              (hop ▸ Coterm.subtree_op_cons SemiringOp.mul args 0) ▸ hS_sub (hnode_S i) [0]
            obtain ⟨r₀, hr0, htr0⟩ := ih (rank (args 0)) (lt_of_lt_of_le (hrank_lt ha0 (hnode_S i)
              (hop ▸ ⟨[], [], Coterm.label_op_nil SemiringOp.mul args,
                Coterm.subtree_op_cons SemiringOp.mul args 0⟩)) (hnode_rank i)) (args 0) ha0 le_rfl
            refine ⟨fun j ↦ if j = idx h1C then r₀ else 0, 0, fun u d Y hY hu ↦ ?_, fun n ↦ ?_⟩
            · simp only [sum_ite0 evalK rfl, evalK, add_zero]; rw [hop, Coterm.trunc_op_succ] at hu
              rcases pt_op d hu with rfl | ⟨c, rfl, hsub⟩
              · simp [evalP]
              · exact le_trans (le_of_eq (oaK_op_mul _)) (mul_le_mul' (hr0 (c 0) (le_trans (hsub 0)
                  (Coterm.trunc_le d (args 0)))) (hY _ (c 1) (by rw [hnode_idx h1C]; exact hsub 1)))
            · obtain ⟨dᵢ, hdᵢ⟩ := htr0 n; refine ⟨dᵢ + 1, fun d ↦ ?_⟩
              simp only [sum_ite0 (truncEvalK n) rfl, truncEvalK, add_zero]
              rw [hop, show d + (dᵢ + 1) = (d + dᵢ) + 1 by omega, trPT_op]
              simp only [evalP, PartialTerm.eval_op, oaK_op_mul, hnode_idx h1C]
              exact mul_le_mul' (le_trans hdᵢ (PartialTerm.eval_mono _root_.id (trPT_mono (args 0)
                (Nat.le_add_left dᵢ d)))) (PartialTerm.eval_mono _root_.id (trPT_mono (args 1)
                (Nat.le_add_right d dᵢ)))
      choose A B hAB_ub hAB_trunc using hrow
      obtain ⟨sol, hsol_pre, hsol_trunc⟩ := stateElimK k A B
      have hsol_ub (d : ℕ) (i : Fin k) (u : PartialTerm SemiringSig K) :
          PartialTerm.toCoterm u ≤ (node i).trunc d → evalP u ≤ evalK (sol i) := by
        induction d generalizing i u with
        | zero => intro hu; rw [Coterm.trunc_zero] at hu; simp [pt_bot hu, evalP]
        | succ d ihd => intro hu; exact le_trans (hAB_ub i u d (fun j ↦ evalK (sol j))
            (fun j u' hu' ↦ ihd j u' hu') hu) (hsol_pre i)
      intro s hs hrm; have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hs, hrm⟩
      refine ⟨sol (idx hsC), fun u hu ↦ ?_, fun n ↦ ?_⟩
      · obtain ⟨d, hd⟩ := Coterm.exists_le_trunc_of_finApprox ⟨PartialTerm.isFinite_toCoterm u, hu⟩
        rw [← hnode_idx hsC] at hd; exact hsol_ub d (idx hsC) u hd
      · choose dᵢ hdᵢ using fun i : Fin k ↦ hAB_trunc i n
        obtain ⟨D, hD⟩ := hsol_trunc n (Finset.univ.sup dᵢ)
          (fun d i ↦ evalP ((node i).truncPartialTerm d))
          (fun _ _ hd i ↦ PartialTerm.eval_mono _root_.id (trPT_mono (node i) hd))
          fun d i ↦ le_trans (hdᵢ i d) (PartialTerm.eval_mono _root_.id
            (trPT_mono (node i) (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) d)))
        exact ⟨D, by simpa [hnode_idx hsC] using hD (idx hsC)⟩
  obtain ⟨r, hr_ub, hr_trunc⟩ := hmain (rank t) t ((hS_mem t).mpr ⟨[], Coterm.subtree_nil t⟩) le_rfl
  have hmem (d : ℕ) : evalP (t.truncPartialTerm d) ∈ Coterm.finApproxEval K t :=
    ⟨t.truncPartialTerm d, ⟨PartialTerm.isFinite_toCoterm _, (PartialTerm.toCoterm_truncPartialTerm
      (Sig := SemiringSig) d t).symm ▸ Coterm.trunc_le d t⟩, rfl⟩
  refine ⟨r, ⟨by rintro _ ⟨s, ⟨_, hs⟩, rfl⟩; exact hr_ub s hs, fun u hu ↦ ?_⟩, fun n ↦ ?_⟩
  · refine (lub_tr hK r).2 ?_; rintro _ ⟨n, rfl⟩
    obtain ⟨d, hd⟩ := hr_trunc n; exact le_trans hd (hu (hmem d))
  · obtain ⟨d, hd⟩ := hr_trunc n; exact ⟨evalP (t.truncPartialTerm d), hmem d, hd⟩

/-- **Direction 1 (`Regalg.tex`, Example 6.3, lines 624–645)**: every star-continuous Kleene algebra
is an $\mathsf{LT}$-idempotent semiring (`IsDeltaRegularAlgebra linearSemiringFamily K`). -/
theorem isDeltaRegularAlgebra_of_isStarContinuous (K : Type) [KleeneAlgebra K]
    (hK : IsStarContinuous K) :
    @IsDeltaRegularAlgebra SemiringSig linearSemiringFamily K (orderedAlgebraOfKleeneAlgebra K) :=
  let _ := orderedAlgebraOfKleeneAlgebra K
  { exists_isLUB_deltaSet := by
      rintro _ ⟨t, ht, rfl⟩; obtain ⟨r, hr, _⟩ := ex_reg_approx hK ht; exact ⟨evalK r, hr⟩
    map_op_isLUB_deltaSet := by
      intro n f D hD u hu
      have hnull (D₀ : Fin 0 → Set K) (c : K) :
          IsLUB { y : K | ∃ a : Fin 0 → K, (∀ i, a i ∈ D₀ i) ∧ y = c } c :=
        ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl, fun _ hw ↦ hw ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩⟩
      cases f with
      | zero => exact hnull D 0 | one => exact hnull D 1
      | add =>
        refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact add_le_add ((hu 0).1 (ha 0)) ((hu 1).1 (ha 1)),
          fun w hw ↦ ?_⟩
        obtain ⟨d₀, _⟩ := (hD 0).nonempty; obtain ⟨d₁, _⟩ := (hD 1).nonempty
        exact add_le ((hu 0).2 fun x _ ↦ le_trans le_self_add (hw ⟨![x, d₁], fun i ↦ by
          fin_cases i <;> assumption, rfl⟩)) ((hu 1).2 fun y _ ↦ le_trans le_add_self
          (hw ⟨![d₀, y], fun i ↦ by fin_cases i <;> assumption, rfl⟩))
      | mul =>
        refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact mul_le_mul' ((hu 0).1 (ha 0)) ((hu 1).1 (ha 1)),
          fun w hw ↦ ?_⟩
        obtain ⟨t₀, ht₀, hD₀⟩ := hD 0; obtain ⟨t₁, ht₁, hD₁⟩ := hD 1
        obtain ⟨r₀, hr0, ha0⟩ := ex_reg_approx hK ht₀; obtain ⟨r₁, hr1, ha1⟩ := ex_reg_approx hK ht₁
        change u 0 * u 1 ≤ w
        rw [(hu 0).unique (hD₀ ▸ hr0), (hu 1).unique (hD₁ ▸ hr1), ← one_mul (evalK r₀)]
        refine (lub_mul_tr hK r₀ 1 (evalK r₁)).2 ?_; rintro _ ⟨n₀, rfl⟩
        rw [← mul_one (1 * truncEvalK n₀ r₀ * evalK r₁), mul_assoc (1 * truncEvalK n₀ r₀),
          ← mul_assoc]
        refine (lub_mul_tr hK r₁ (1 * truncEvalK n₀ r₀) 1).2 ?_; rintro _ ⟨n₁, rfl⟩
        obtain ⟨a₀, ha₀, hna₀⟩ := ha0 n₀; obtain ⟨a₁, ha₁, hna₁⟩ := ha1 n₁
        rw [← hD₀] at ha₀; rw [← hD₁] at ha₁
        exact le_trans (by simpa [mul_assoc] using mul_le_mul' hna₀ hna₁) (le_trans
          (le_of_eq (oaK_op_mul ![a₀, a₁]).symm) (hw ⟨![a₀, a₁], fun i ↦ by
            fin_cases i <;> assumption, rfl⟩)) }

end StarContToLT

/-! ### Direction 2: $\mathsf{LT}$-Idempotent Semirings as Star-Continuous Kleene Algebras -/

section LTToStarCont

/-- Finite power in an ordered `SemiringSig`-algebra. -/
@[expose] def semiringPow {K : Type u} [OrderedAlgebra SemiringSig K] (a : K) : ℕ → K
  | 0 => semiringOne K | n + 1 => semiringMul (semiringPow a n) a

section
variable {K : Type u} [OrderedAlgebra SemiringSig K]
private theorem srPow_succ' (hS : SatisfiesInequalities K semiringInequalities) (a : K) :
    ∀ n : ℕ, semiringPow a (n + 1) = semiringMul a (semiringPow a n)
  | 0 => (semiringOne_mul hS a).trans (semiringMul_one hS a).symm
  | n + 1 => by nth_rw 1 [semiringPow, srPow_succ' hS a n]; rw [semiringMul_assoc hS]; rfl
private def srSum (f : ℕ → K) : ℕ → K
  | 0 => semiringZero K | n + 1 => semiringAdd (srSum f n) (f n)
private theorem srSum_le_iff (hK : SatisfiesInequalities K idempotentSemiringInequalities)
    (f : ℕ → K) (n : ℕ) (u : K) : srSum f n ≤ u ↔ ∀ k < n, f k ≤ u := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK
  induction n with
  | zero =>
    rw [srSum, semiringZero_eq_bot hS]
    exact ⟨fun _ k hk ↦ absurd hk (Nat.not_lt_zero k), fun _ ↦ bot_le⟩
  | succ n ih =>
    rw [srSum]; refine ⟨fun h k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun hk ↦ ih.mp (le_trans (le_semiringAdd_left hS _ _) h) k hk)
      (· ▸ le_trans (le_semiringAdd_right hS _ _) h), fun hall ↦ semiringAdd_le hK
      (ih.mpr fun k hk ↦ hall k (Nat.lt_succ_of_lt hk)) (hall n (Nat.lt_succ_self n))⟩
private theorem mul_srSum (hS : SatisfiesInequalities K semiringInequalities) (a : K)
    (f : ℕ → K) : ∀ n, semiringMul a (srSum f n) = srSum (fun k ↦ semiringMul a (f k)) n
  | 0 => semiringMul_zero hS a | n + 1 => by rw [srSum, semiringMul_add hS, mul_srSum hS a f n]; rfl
private theorem srSum_mul (hS : SatisfiesInequalities K semiringInequalities)
    (f : ℕ → K) (c : K) : ∀ n, semiringMul (srSum f n) c = srSum (fun k ↦ semiringMul (f k) c) n
  | 0 => semiringZero_mul hS c | n + 1 => by rw [srSum, semiringAdd_mul hS, srSum_mul hS f c n]; rfl
private theorem add_srSum_shift (hS : SatisfiesInequalities K semiringInequalities)
    (f : ℕ → K) : ∀ n, semiringAdd (srSum (fun k ↦ f (k + 1)) n) (f 0) = srSum f (n + 1)
  | 0 => by rw [srSum, srSum, srSum, semiringZero_add hS]
  | n + 1 => by
    rw [srSum, semiringAdd_assoc hS, semiringAdd_comm hS (f (n + 1)) (f 0),
      ← semiringAdd_assoc hS, add_srSum_shift hS f n]; rfl
private theorem op_mul₂ (a b : K) : OrderedAlgebra.op SemiringOp.mul ![a, b] = semiringMul a b :=
  congrArg (OrderedAlgebra.op SemiringOp.mul) (funext fun i ↦ by fin_cases i <;> rfl)
private theorem op_add₂ (a b : K) : OrderedAlgebra.op SemiringOp.add ![a, b] = semiringAdd a b :=
  congrArg (OrderedAlgebra.op SemiringOp.add) (funext fun i ↦ by fin_cases i <;> rfl)
end
private theorem coe_op₂ {X : Type} (f : SemiringOp 2) (x y : linearSemiringFamily.Obj X) :
    (@OrderedAlgebra.op SemiringSig (linearSemiringFamily.Obj X) _ 2 f ![x, y]).1 =
      Coterm.op f ![x.1, y.1] := by
  dsimp [OrderedAlgebra.op]
  exact congrArg (Coterm.op f) (funext fun i ↦ by fin_cases i <;> rfl)
private theorem loopFin {X : Type u} (b c : X) :
    ∀ n : ℕ, ((Coterm.starLoopStep (.var b) (.var c))^[n] ⊥).IsFinite
  | 0 => Coterm.isFinite_bot
  | n + 1 => by
    rw [Function.iterate_succ_apply', Coterm.starLoopStep_apply]
    refine Coterm.isFinite_op_iff.mpr fun i ↦ ?_; fin_cases i
    · exact Coterm.isFinite_op_iff.mpr fun j ↦ by
        fin_cases j <;> [exact Coterm.isFinite_var b; exact loopFin b c n]
    · exact Coterm.isFinite_var c
private theorem treeFin {X : Type u} (a : X) :
    ∀ n : ℕ, ((Coterm.starTreeStep (.var a))^[n] ⊥).IsFinite
  | 0 => Coterm.isFinite_bot
  | n + 1 => by
    rw [Function.iterate_succ_apply', Coterm.starTreeStep_apply]
    refine Coterm.isFinite_op_iff.mpr fun i ↦ ?_; fin_cases i
    · exact Coterm.isFinite_op_iff.mpr fun j ↦ j.elim0
    · exact Coterm.isFinite_op_iff.mpr fun j ↦ by
        fin_cases j <;> [exact Coterm.isFinite_var a; exact treeFin a n]
private noncomputable def loopObj {K : Type} (b c : K) (n : ℕ) : linearSemiringFamily.Obj K :=
  ⟨(Coterm.starLoopStep (.var b) (.var c))^[n] ⊥,
    linearSemiringFamily.mem_of_isFinite (loopFin b c n)⟩
private noncomputable def treeObj {K : Type} (a : K) (n : ℕ) : linearSemiringFamily.Obj K :=
  ⟨(Coterm.starTreeStep (.var a))^[n] ⊥, linearSemiringFamily.mem_of_isFinite (treeFin a n)⟩
section
variable {K : Type} [OrderedAlgebra SemiringSig K] [IsDeltaRegularAlgebra linearSemiringFamily K]
private theorem de_op₂ (f : SemiringOp 2) (x y : linearSemiringFamily.Obj K) :
    deltaEval linearSemiringFamily (OrderedAlgebra.op f ![x, y]) = OrderedAlgebra.op f
      ![deltaEval linearSemiringFamily x, deltaEval linearSemiringFamily y] := by
  rw [deltaEval_op]; exact congrArg (OrderedAlgebra.op f) (funext fun i ↦ by fin_cases i <;> rfl)
private theorem de_loop (hS : SatisfiesInequalities K semiringInequalities) (b c : K) : ∀ n : ℕ,
    deltaEval linearSemiringFamily (loopObj b c n) =
      srSum (fun k ↦ semiringMul (semiringPow b k) c) n
  | 0 => by
    rw [show loopObj b c 0 = ⊥ from Subtype.ext rfl, deltaEval_bot, srSum, semiringZero_eq_bot hS]
  | n + 1 => by
    have heq : loopObj b c (n + 1) = OrderedAlgebra.op SemiringOp.add ![OrderedAlgebra.op
        SemiringOp.mul ![linearSemiringFamily.var b, loopObj b c n], linearSemiringFamily.var c] :=
      Subtype.ext (by change (Coterm.starLoopStep (.var b) (.var c))^[n + 1] ⊥ = _; rw
        [Function.iterate_succ_apply', Coterm.starLoopStep_apply, coe_op₂, coe_op₂]; rfl)
    rw [heq, de_op₂, op_add₂, de_op₂, op_mul₂, deltaEval_var, deltaEval_var, de_loop hS b c n,
      mul_srSum hS, show (fun k ↦ semiringMul b (semiringMul (semiringPow b k) c)) =
        (fun k ↦ semiringMul (semiringPow b (k + 1)) c) from
        funext fun k ↦ by rw [srPow_succ' hS, semiringMul_assoc hS]]
    conv_lhs => arg 2; rw [← semiringOne_mul hS c]; change semiringMul (semiringPow b 0) c
    exact add_srSum_shift hS (fun k ↦ semiringMul (semiringPow b k) c) n
private theorem de_tree (hS : SatisfiesInequalities K semiringInequalities) (a : K) : ∀ n : ℕ,
    deltaEval linearSemiringFamily (treeObj a n) = srSum (fun k ↦ semiringPow a k) n
  | 0 => by
    rw [show treeObj a 0 = ⊥ from Subtype.ext rfl, deltaEval_bot, srSum, semiringZero_eq_bot hS]
  | n + 1 => by
    have heq : treeObj a (n + 1) = OrderedAlgebra.op SemiringOp.add ![OrderedAlgebra.op
        SemiringOp.one Fin.elim0, OrderedAlgebra.op SemiringOp.mul ![linearSemiringFamily.var a,
        treeObj a n]] := Subtype.ext (by
      change (Coterm.starTreeStep (.var a))^[n + 1] ⊥ = _
      rw [Function.iterate_succ_apply', Coterm.starTreeStep_apply, coe_op₂, coe_op₂]; congr 1)
    rw [heq, de_op₂, op_add₂, deltaEval_op, de_op₂, op_mul₂, deltaEval_var, de_tree hS a n,
      show OrderedAlgebra.op SemiringOp.one (fun i ↦ deltaEval linearSemiringFamily (Fin.elim0 i)) =
        semiringOne K from congrArg (OrderedAlgebra.op SemiringOp.one) (Subsingleton.elim _ _),
      semiringAdd_comm hS, mul_srSum hS, show (fun k ↦ semiringMul a (semiringPow a k)) =
        (fun k ↦ semiringPow a (k + 1)) from funext fun k ↦ (srPow_succ' hS a k).symm]
    conv_lhs => arg 2; change semiringPow a 0
    exact add_srSum_shift hS (semiringPow a) n
private theorem iter_le {ch : ℕ → Coterm SemiringOp K} {t : Coterm SemiringOp K}
    (ht : Order.MonotoneTendsto ch t) (hlin : ∀ n : ℕ, ch n ∈ linearSemiringFamily.subalg K)
    {s : PartialTerm SemiringSig K} (hs : PartialTerm.toCoterm s ≤ t) :
    ∃ n : ℕ, s.eval _root_.id ≤ deltaEval linearSemiringFamily ⟨ch n, hlin n⟩ := by
  have hdir := ht.monotone.directed_le.directedOn_range
  have hsup := ht.isLUB.unique (Coterm.isLUB_consistentSup (Coterm.isConsistent_of_directedOn hdir))
  obtain ⟨_, ⟨n, rfl⟩, hsn⟩ := Coterm.exists_mem_of_isFinite_le_consistentSup
    (Set.range_nonempty ch) hdir (PartialTerm.isFinite_toCoterm s) (hsup ▸ hs)
  exact ⟨n, by rw [← deltaEval_toCoterm linearSemiringFamily s]; exact deltaEval_mono _ hsn⟩
private theorem lub_sum (hK : SatisfiesInequalities K idempotentSemiringInequalities)
    {ch : ℕ → Coterm SemiringOp K} {t : Coterm SemiringOp K} (ht : Order.MonotoneTendsto ch t)
    (ht_lin : t ∈ linearSemiringFamily.subalg K)
    (hlin : ∀ n : ℕ, ch n ∈ linearSemiringFamily.subalg K) (g : ℕ → K)
    (hsum : ∀ n : ℕ, deltaEval linearSemiringFamily ⟨ch n, hlin n⟩ = srSum g n) :
    IsLUB { y : K | ∃ n : ℕ, y = g n } (deltaEval linearSemiringFamily ⟨t, ht_lin⟩) := by
  let M (n : ℕ) := deltaEval linearSemiringFamily ⟨ch n, hlin n⟩
  have hM : IsLUB (Set.range M) (deltaEval linearSemiringFamily ⟨t, ht_lin⟩) :=
    ⟨by rintro _ ⟨n, rfl⟩; exact deltaEval_mono linearSemiringFamily (ht.isLUB.1 ⟨n, rfl⟩),
      fun u hu ↦ (isLUB_deltaEval linearSemiringFamily _).2 <| by
        rintro _ ⟨s, ⟨_, hs⟩, rfl⟩; obtain ⟨n, hn⟩ := iter_le ht hlin hs
        exact le_trans hn (hu ⟨n, rfl⟩)⟩
  refine ⟨?_, fun u hu ↦ hM.2 ?_⟩
  · rintro _ ⟨k, rfl⟩; refine le_trans (by
      simpa only [M, hsum] using (srSum_le_iff hK g (k + 1) _).mp le_rfl k (Nat.lt_succ_self k))
      (hM.1 ⟨k + 1, rfl⟩)
  · rintro _ ⟨n, rfl⟩; change deltaEval linearSemiringFamily ⟨ch n, hlin n⟩ ≤ u
    rw [hsum n, srSum_le_iff hK]; exact fun k _ ↦ hu ⟨k, rfl⟩
private theorem lub_var (x : K) : IsLUB (Coterm.finApproxEval (Sig := SemiringSig) K (.var x)) x :=
  by simpa using isLUB_deltaEval linearSemiringFamily (linearSemiringFamily.var x)
private theorem lub_mul_sum (hK : SatisfiesInequalities K idempotentSemiringInequalities)
    {t₀ t₁ : Coterm SemiringOp K} (ht₀ : t₀ ∈ linearSemiringFamily.subalg K)
    (ht₁ : t₁ ∈ linearSemiringFamily.subalg K) {u₀ u₁ : K}
    (hu₀ : IsLUB (Coterm.finApproxEval (Sig := SemiringSig) K t₀) u₀)
    (hu₁ : IsLUB (Coterm.finApproxEval (Sig := SemiringSig) K t₁) u₁) (g : ℕ → K)
    (hlb : ∀ n : ℕ, g n ≤ semiringMul u₀ u₁) (hub : ∀ x : Fin 2 → K,
      (∀ i, x i ∈ ![Coterm.finApproxEval K t₀, Coterm.finApproxEval K t₁] i) →
      ∃ n : ℕ, OrderedAlgebra.op SemiringOp.mul x ≤ srSum g n) :
    IsLUB { y : K | ∃ n : ℕ, y = g n } (semiringMul u₀ u₁) := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hlb n, fun u hu ↦ ?_⟩
  have hmul : IsLUB { y : K | ∃ a : Fin 2 → K, (∀ i, a i ∈ ![Coterm.finApproxEval K t₀,
      Coterm.finApproxEval K t₁] i) ∧ y = OrderedAlgebra.op SemiringOp.mul a }
      (semiringMul u₀ u₁) := by
    rw [← op_mul₂]; exact IsDeltaRegularAlgebra.map_op_isLUB_deltaSet (Δ := linearSemiringFamily)
      SemiringOp.mul ![Coterm.finApproxEval K t₀, Coterm.finApproxEval K t₁] (fun i ↦ by
        fin_cases i <;> exact isDeltaSet_finApproxEval (by assumption)) ![u₀, u₁] (fun i ↦ by
          fin_cases i <;> assumption)
  refine hmul.2 ?_; rintro _ ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := hub x hx
  exact le_trans hn ((srSum_le_iff hK g n u).mpr fun k _ ↦ hu ⟨k, rfl⟩)
end

/-- Kleene star on an $\mathsf{LT}$-idempotent semiring defined via `Coterm.starTree`. -/
@[expose] noncomputable def ltStar (K : Type) [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K] (a : K) : K :=
  deltaEval linearSemiringFamily ⟨Coterm.starTree (.var a),
    Coterm.isLinear_starTree (Coterm.isLinear_var a)⟩

/-- `Coterm.starLoop (.var b) (.var c)` evaluates to the supremum of `b^n * c`. -/
theorem isLUB_starLoop_lt {K : Type} [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) (b c : K) :
    IsLUB { y : K | ∃ n : ℕ, y = semiringMul (semiringPow b n) c }
      (deltaEval linearSemiringFamily ⟨Coterm.starLoop (.var b) (.var c),
        Coterm.isLinear_starLoop (Coterm.isLinear_var b) (Coterm.isLinear_var c)⟩) :=
  lub_sum hK (Coterm.monotoneTendsto_starLoop (.var b) (.var c)) _ (fun n ↦ (loopObj b c n).2) _
    (de_loop (satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK) b c)

/-- `ltStar K a` is the least upper bound of `{semiringPow a n | n : ℕ}`. -/
theorem isLUB_starTree_lt {K : Type} [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) (a : K) :
    IsLUB { y : K | ∃ n : ℕ, y = semiringPow a n } (ltStar K a) :=
  lub_sum hK (Coterm.monotoneTendsto_starTree (.var a)) _ (fun n ↦ (treeObj a n).2) _
    (de_tree (satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK) a)

/-- Left star-continuity `(ltStar K b) * c = sup_n b^n * c` in an $\mathsf{LT}$-idempotent
semiring. -/
theorem isLUB_ltStar_mul {K : Type} [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) (b c : K) :
    IsLUB { y : K | ∃ n : ℕ, y = semiringMul (semiringPow b n) c }
      (semiringMul (ltStar K b) c) := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK
  have ht₁ := Coterm.isLinear_starTree (Coterm.isLinear_var b)
  refine lub_mul_sum hK ht₁ (Coterm.isLinear_var c) (isLUB_deltaEval linearSemiringFamily ⟨_, ht₁⟩)
    (lub_var c) _ (fun n ↦ semiringMul_mono ((isLUB_starTree_lt hK b).1 ⟨n, rfl⟩) le_rfl)
    fun x hx ↦ ?_
  rcases (hx 0 : x 0 ∈ Coterm.finApproxEval (Sig := SemiringSig) K (Coterm.starTree (.var b)))
    with ⟨s, ⟨_, hs⟩, hx0⟩
  obtain ⟨n, hn⟩ := iter_le (Coterm.monotoneTendsto_starTree (.var b)) (fun m ↦ (treeObj b m).2) hs
  rw [show deltaEval linearSemiringFamily ⟨_, _⟩ = srSum (semiringPow b) n from de_tree hS b n]
    at hn
  have hle := OrderedAlgebra.op_mono SemiringOp.mul (a := x) (b := ![srSum (semiringPow b) n, c])
    fun i ↦ by fin_cases i <;> [exact hx0.symm ▸ hn; exact (lub_var c).1 (hx 1)]
  rw [op_mul₂, srSum_mul hS] at hle; exact ⟨n, hle⟩

/-- `Coterm.starContTree` evaluates in `K` to `a * ltStar K b * c`. -/
theorem deltaEval_starContTree {K : Type} [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) (a b c : K) :
    deltaEval linearSemiringFamily ⟨Coterm.starContTree (.var a) (.var b) (.var c),
      Coterm.isLinear_starContTree (Coterm.isLinear_var a) (Coterm.isLinear_var b)
        (Coterm.isLinear_var c)⟩ = semiringMul (semiringMul a (ltStar K b)) c := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK
  have heq : (⟨Coterm.starContTree (.var a) (.var b) (.var c), Coterm.isLinear_starContTree
      (Coterm.isLinear_var a) (Coterm.isLinear_var b) (Coterm.isLinear_var c)⟩ :
      linearSemiringFamily.Obj K) = OrderedAlgebra.op SemiringOp.mul ![linearSemiringFamily.var a,
      ⟨Coterm.starLoop (.var b) (.var c), Coterm.isLinear_starLoop (Coterm.isLinear_var b)
        (Coterm.isLinear_var c)⟩] := Subtype.ext (by
    change Coterm.starContTree (.var a) (.var b) (.var c) = _
    rw [Coterm.starContTree_eq, coe_op₂]; rfl)
  rw [heq, de_op₂, op_mul₂, deltaEval_var,
    (isLUB_starLoop_lt hK b c).unique (isLUB_ltStar_mul hK b c), semiringMul_assoc hS]

/-- Two-sided star-continuity `a * (ltStar K b) * c = sup_n a * b^n * c` in an
$\mathsf{LT}$-idempotent semiring, realized via `Coterm.starContTree` and `Coterm.starLoop`. -/
theorem isLUB_starCont_lt {K : Type} [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) (a b c : K) :
    IsLUB { y : K | ∃ n : ℕ, y = semiringMul (semiringMul a (semiringPow b n)) c }
      (semiringMul (semiringMul a (ltStar K b)) c) := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK
  have ht₂ := Coterm.isLinear_starLoop (Coterm.isLinear_var b) (Coterm.isLinear_var c)
  have hu₁ : IsLUB (Coterm.finApproxEval (Sig := SemiringSig) K
      (Coterm.starLoop (.var b) (.var c))) (semiringMul (ltStar K b) c) := by
    rw [← (isLUB_starLoop_lt hK b c).unique (isLUB_ltStar_mul hK b c)]
    exact isLUB_deltaEval linearSemiringFamily ⟨_, ht₂⟩
  simpa only [← semiringMul_assoc hS] using lub_mul_sum hK (Coterm.isLinear_var a) ht₂ (lub_var a)
    hu₁ (fun k ↦ semiringMul a (semiringMul (semiringPow b k) c))
    (fun n ↦ semiringMul_mono le_rfl ((isLUB_ltStar_mul hK b c).1 ⟨n, rfl⟩)) fun x hx ↦ by
      rcases (hx 1 : x 1 ∈ Coterm.finApproxEval (Sig := SemiringSig) K
        (Coterm.starLoop (.var b) (.var c))) with ⟨s, ⟨_, hs⟩, hx1⟩
      obtain ⟨n, hn⟩ := iter_le (Coterm.monotoneTendsto_starLoop (.var b) (.var c))
        (fun m ↦ (loopObj b c m).2) hs
      rw [show deltaEval linearSemiringFamily ⟨_, _⟩ =
          srSum (fun k ↦ semiringMul (semiringPow b k) c) n from de_loop hS b c n] at hn
      have hle := OrderedAlgebra.op_mono SemiringOp.mul (a := x)
        (b := ![a, srSum (fun k ↦ semiringMul (semiringPow b k) c) n])
        fun i ↦ by fin_cases i <;> [exact (lub_var a).1 (hx 0); exact hx1.symm ▸ hn]
      rw [op_mul₂, mul_srSum hS] at hle; exact ⟨n, hle⟩

/-- **Direction 2 (`Regalg.tex`, Example 6.3, lines 624–645)**: every $\mathsf{LT}$-idempotent
semiring carries a canonical `KleeneAlgebra` structure with `kstar a = (starTree (var a))^K`. -/
@[expose, instance_reducible] noncomputable def kleeneAlgebraOfLTIdemSemiring (K : Type)
    [OrderedAlgebra SemiringSig K] [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) : KleeneAlgebra K :=
  let hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hK
  let hmul (x y : K) : IsLUB { z : K | ∃ n : ℕ, z = semiringMul x (semiringPow y n) }
      (semiringMul x (ltStar K y)) := by
    simpa only [semiringMul_one hS] using isLUB_starCont_lt hK x y (semiringOne K)
  { toPartialOrder := inferInstance, sup := semiringAdd, le_sup_left := le_semiringAdd_left hS
    le_sup_right := le_semiringAdd_right hS, sup_le := fun _ _ _ ↦ semiringAdd_le hK
    bot := semiringZero K, bot_le := fun a ↦ (semiringZero_eq_bot hS).symm ▸ (bot_le : ⊥ ≤ a)
    add := semiringAdd, add_assoc := semiringAdd_assoc hS, zero := semiringZero K
    zero_add := semiringZero_add hS, add_zero := semiringAdd_zero hS, nsmul := semiringNsmul
    nsmul_zero := semiringNsmul_zero, add_comm := semiringAdd_comm hS, mul := semiringMul
    nsmul_succ := fun n x ↦ (semiringNsmul_succ n x).trans (semiringAdd_comm hS _ _)
    left_distrib := semiringMul_add hS, right_distrib := semiringAdd_mul hS
    zero_mul := semiringZero_mul hS, mul_zero := semiringMul_zero hS
    mul_assoc := semiringMul_assoc hS, one := semiringOne K, one_mul := semiringOne_mul hS
    mul_one := semiringMul_one hS, natCast_zero := rfl, add_eq_sup := fun _ _ ↦ rfl
    natCast := fun n ↦ if n = 0 then semiringZero K else semiringOne K
    natCast_succ := fun n ↦ by cases n <;> [exact (semiringZero_add hS (semiringOne K)).symm;
      exact (semiringAdd_idem hK (semiringOne K)).symm]
    npow := fun n a ↦ semiringPow a n, npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
    kstar := ltStar K, one_le_kstar := fun a ↦ (isLUB_starTree_lt hK a).1 ⟨0, rfl⟩
    mul_kstar_le_kstar := fun a ↦ (hmul a a).2 <| by
      rintro _ ⟨n, rfl⟩; rw [← srPow_succ' hS]; exact (isLUB_starTree_lt hK a).1 ⟨_, rfl⟩
    kstar_mul_le_kstar := fun a ↦ (isLUB_ltStar_mul hK a a).2 <| by
      rintro _ ⟨n, rfl⟩; exact (isLUB_starTree_lt hK a).1 ⟨n + 1, rfl⟩
    mul_kstar_le_self := fun a b h ↦ (hmul b a).2 <| by
      rintro _ ⟨n, rfl⟩; induction n with
      | zero => rw [semiringPow, semiringMul_one hS]
      | succ _ ih =>
        rw [semiringPow, ← semiringMul_assoc hS]; exact le_trans (semiringMul_mono ih le_rfl) h
    kstar_mul_le_self := fun a b h ↦ (isLUB_ltStar_mul hK a b).2 <| by
      rintro _ ⟨n, rfl⟩; induction n with
      | zero => rw [semiringPow, semiringOne_mul hS]
      | succ _ ih =>
        rw [srPow_succ' hS, semiringMul_assoc hS]; exact le_trans (semiringMul_mono le_rfl ih) h }

/-- Every $\mathsf{LT}$-idempotent semiring equipped with `kleeneAlgebraOfLTIdemSemiring` is
star-continuous (`Regalg.tex`, Example 6.3, lines 624–645). -/
theorem isStarContinuous_of_ltIdemSemiring (K : Type) [OrderedAlgebra SemiringSig K]
    [IsDeltaRegularAlgebra linearSemiringFamily K]
    (hK : SatisfiesInequalities K idempotentSemiringInequalities) :
    @IsStarContinuous K (kleeneAlgebraOfLTIdemSemiring K hK) := by
  let _ : KleeneAlgebra K := kleeneAlgebraOfLTIdemSemiring K hK
  intro a b c; have _ := deltaEval_starContTree hK a b c; convert isLUB_starCont_lt hK a b c

end LTToStarCont

/-! ### Morphism Equivalence, Universal Property, and Non-Vacuity -/

section MorphismsAndUniversalProperty

private theorem map_starTree {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    (Coterm.starTree (.var (ops := SemiringOp) x)).map f = Coterm.starTree (.var (f x)) := by
  let c₁ (n : ℕ) := (Coterm.starTreeStep (.var (ops := SemiringOp) x))^[n] ⊥
  let c₂ (n : ℕ) := (Coterm.starTreeStep (.var (f x)))^[n] ⊥
  have hmap (n : ℕ) : (c₁ n).map f = c₂ n := by
    induction n with
    | zero => exact Coterm.map_bot f
    | succ n ih =>
      rw [show c₁ (n + 1) = Coterm.starTreeStep (.var x) (c₁ n) from
        Function.iterate_succ_apply' _ _ _, show c₂ (n + 1) = Coterm.starTreeStep (.var (f x))
        (c₂ n) from Function.iterate_succ_apply' _ _ _, Coterm.starTreeStep_apply,
        Coterm.starTreeStep_apply, Coterm.map_op]; congr 1; funext i; fin_cases i <;> dsimp
      · rw [Coterm.map_op]; congr 1; funext j; exact j.elim0
      · rw [Coterm.map_op]; congr 1; funext j
        fin_cases j <;> dsimp <;> [exact Coterm.map_var f x; exact ih]
  have hlub := Coterm.map_isLUB f (Coterm.monotoneTendsto_starTree (.var x)).isLUB
  rw [show Coterm.map f '' Set.range c₁ = Set.range c₂ by
    ext t; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact exists_congr fun n ↦ by rw [hmap n]] at hlub
  exact hlub.unique (Coterm.monotoneTendsto_starTree (.var (f x))).isLUB
private theorem de_starTree {K : Type} [KleeneAlgebra K] (hK : IsStarContinuous K) (a : K) :
    @deltaEval SemiringSig K (orderedAlgebraOfKleeneAlgebra K) linearSemiringFamily
      (isDeltaRegularAlgebra_of_isStarContinuous K hK)
      ⟨Coterm.starTree (.var a), Coterm.isLinear_starTree (Coterm.isLinear_var a)⟩ = a∗ := by
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  have hpow (n : ℕ) : semiringPow a n = a ^ n := by
    induction n with
    | zero => rw [semiringPow, pow_zero]; rfl | succ n ih => rw [semiringPow, ih, pow_succ]; rfl
  have hlub := isLUB_starTree_lt (satisfiesInequalities_of_kleeneAlgebra K) a
  rw [show { y : K | ∃ n : ℕ, y = semiringPow a n } = { y : K | ∃ n : ℕ, y = 1 * a ^ n * 1 }
    by ext y; simp [hpow]] at hlub; exact hlub.unique (by simpa using hK 1 a 1)
private theorem ev_map {K : Type u} {L : Type v} [KleeneAlgebra K] [KleeneAlgebra L]
    (φ : StarContinuousKleeneHom K L) : ∀ r : RegularExpression K, evalK (r.map φ) = φ (evalK r)
  | .zero => φ.map_zero.symm | .epsilon => φ.map_one.symm | .char _ => rfl
  | .plus p q => (congrArg₂ (· + ·) (ev_map φ p) (ev_map φ q)).trans (φ.map_add _ _).symm
  | .comp p q => (congrArg₂ (· * ·) (ev_map φ p) (ev_map φ q)).trans (φ.map_mul _ _).symm
  | .star p => (congrArg KStar.kstar (ev_map φ p)).trans (φ.map_kstar _).symm
private theorem tr_map {K : Type u} {L : Type v} [KleeneAlgebra K] [KleeneAlgebra L]
    (φ : StarContinuousKleeneHom K L) (n : ℕ) :
    ∀ r : RegularExpression K, truncEvalK n (r.map φ) = φ (truncEvalK n r)
  | .zero => φ.map_zero.symm | .epsilon => φ.map_one.symm | .char _ => rfl
  | .plus p q => (congrArg₂ (· + ·) (tr_map φ n p) (tr_map φ n q)).trans (φ.map_add _ _).symm
  | .comp p q => (congrArg₂ (· * ·) (tr_map φ n p) (tr_map φ n q)).trans (φ.map_mul _ _).symm
  | .star p => by
    change ∑ k ∈ Finset.range n, (truncEvalK n (p.map φ)) ^ k =
      φ.toRingHom (∑ k ∈ Finset.range n, (truncEvalK n p) ^ k)
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [tr_map φ n p]; exact (φ.toRingHom.map_pow _ k).symm

/-- Equivalence between `StarContinuousKleeneHom K L` and
`DeltaRegularHom linearSemiringFamily K L` for star-continuous Kleene algebras `K` and `L`
(`Regalg.tex`, Example 6.3, lines 618–648). -/
noncomputable def starContinuousKleeneHomEquivDeltaRegularHom (K L : Type)
    [KleeneAlgebra K] [KleeneAlgebra L] (hK : IsStarContinuous K) (hL : IsStarContinuous L) :
    StarContinuousKleeneHom K L ≃ @DeltaRegularHom SemiringSig linearSemiringFamily K L
        (orderedAlgebraOfKleeneAlgebra K) (orderedAlgebraOfKleeneAlgebra L)
        (isDeltaRegularAlgebra_of_isStarContinuous K hK)
        (isDeltaRegularAlgebra_of_isStarContinuous L hL) :=
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := orderedAlgebraOfKleeneAlgebra L
  let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  let _ := isDeltaRegularAlgebra_of_isStarContinuous L hL
  { toFun := fun φ ↦ DeltaRegularHom.ofOrderedAlgebraHom
      { toOrderHom := ⟨φ, φ.monotone⟩, map_bot' := φ.map_bot
        map_op' := fun f a ↦ by cases f with
          | zero => exact φ.map_zero | one => exact φ.map_one
          | add => exact φ.map_add (a 0) (a 1) | mul => exact φ.map_mul (a 0) (a 1) }
      fun D hD u hu ↦ by
        rcases hD with ⟨t, ht, rfl⟩; obtain ⟨r, hr_lub, hr_approx⟩ := ex_reg_approx hK ht
        obtain rfl : u = evalK r := hu.unique hr_lub
        refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact φ.monotone (hr_lub.1 hx), fun w hw ↦ ?_⟩
        change φ (evalK r) ≤ w; rw [← ev_map φ r]; refine (lub_tr hL (r.map φ)).2 ?_
        rintro _ ⟨n, rfl⟩; obtain ⟨a, ha, hna⟩ := hr_approx n; rw [tr_map]
        exact le_trans (φ.monotone hna) (hw ⟨a, ha, rfl⟩)
    invFun := fun g ↦
      { toFun := g, map_zero' := g.map_op SemiringOp.zero Fin.elim0
        map_one' := g.map_op SemiringOp.one Fin.elim0
        map_add' := fun a b ↦ g.map_op SemiringOp.add ![a, b]
        map_mul' := fun a b ↦ g.map_op SemiringOp.mul ![a, b]
        map_kstar' := fun a ↦ by
          let t : linearSemiringFamily.Obj K :=
            ⟨Coterm.starTree (.var a), Coterm.isLinear_starTree (Coterm.isLinear_var a)⟩
          change g a∗ = (g a)∗
          rw [← de_starTree hK a, g.map_deltaEval t, show linearSemiringFamily.map g t =
            ⟨Coterm.starTree (.var (g a)), Coterm.isLinear_starTree (Coterm.isLinear_var (g a))⟩
            from Subtype.ext (map_starTree g a)]; exact de_starTree hL (g a) }
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }

@[simp, grind =] theorem starContinuousKleeneHomEquivDeltaRegularHom_apply (K L : Type)
    [KleeneAlgebra K] [KleeneAlgebra L] (hK : IsStarContinuous K) (hL : IsStarContinuous L)
    (φ : StarContinuousKleeneHom K L) (a : K) :
    (starContinuousKleeneHomEquivDeltaRegularHom K L hK hL φ) a = φ a := by
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := orderedAlgebraOfKleeneAlgebra L
  let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  let _ := isDeltaRegularAlgebra_of_isStarContinuous L hL
  dsimp only [starContinuousKleeneHomEquivDeltaRegularHom, Equiv.coe_fn_mk]
  simp only [DeltaRegularHom.ofOrderedAlgebraHom_apply]; rfl

@[simp, grind =] theorem starContinuousKleeneHomEquivDeltaRegularHom_symm_apply (K L : Type)
    [KleeneAlgebra K] [KleeneAlgebra L] (hK : IsStarContinuous K) (hL : IsStarContinuous L)
    (g : @DeltaRegularHom SemiringSig linearSemiringFamily K L
        (orderedAlgebraOfKleeneAlgebra K) (orderedAlgebraOfKleeneAlgebra L)
        (isDeltaRegularAlgebra_of_isStarContinuous K hK)
        (isDeltaRegularAlgebra_of_isStarContinuous L hL)) (a : K) :
    ((starContinuousKleeneHomEquivDeltaRegularHom K L hK hL).symm g) a = g a := by
  dsimp only [starContinuousKleeneHomEquivDeltaRegularHom]; rfl

private theorem oa_ext {Sig : RankedAlphabet.{u}} {A : Type v} {o₁ o₂ : OrderedAlgebra Sig A}
    (hpo : o₁.toPartialOrder = o₂.toPartialOrder)
    (hbot : @Bot.bot A o₁.toOrderBot.toBot = @Bot.bot A o₂.toOrderBot.toBot)
    (hop : ∀ {n : ℕ} (f : Sig.ops n) (a : Fin n → A), o₁.op f a = o₂.op f a) : o₁ = o₂ := by
  cases o₁; cases o₂; rename_i po₁ ob₁ _ _ po₂ ob₂ _ _; dsimp only at hpo hbot hop
  subst hpo; cases ob₁; cases ob₂; rename_i tb₁ _ tb₂ _; cases tb₁; cases tb₂; subst hbot
  congr 1; funext n f a; exact hop f a
private theorem oaK_lt_eq {A : Type} [inst : OrderedAlgebra SemiringSig A]
    [IsDeltaRegularAlgebra linearSemiringFamily A]
    (hA : SatisfiesInequalities A idempotentSemiringInequalities) :
    @orderedAlgebraOfKleeneAlgebra A (kleeneAlgebraOfLTIdemSemiring A hA) = inst := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hA
  refine oa_ext rfl (by
    unfold orderedAlgebraOfKleeneAlgebra kleeneAlgebraOfLTIdemSemiring
    exact semiringZero_eq_bot hS) fun {n} f a ↦ ?_
  cases f
  · exact congrArg (inst.op .zero) (Subsingleton.elim _ _)
  · exact congrArg (inst.op .one) (Subsingleton.elim _ _)
  · exact congrArg (inst.op .add) (funext fun i ↦ by fin_cases i <;> rfl)
  · exact congrArg (inst.op .mul) (funext fun i ↦ by fin_cases i <;> rfl)
section
variable {A L : Type} {o₁ o₂ : OrderedAlgebra SemiringSig A} {instL : OrderedAlgebra SemiringSig L}
  (d₁ : @IsDeltaRegularAlgebra SemiringSig linearSemiringFamily A o₁)
  (d₂ : @IsDeltaRegularAlgebra SemiringSig linearSemiringFamily A o₂)
  (dL : @IsDeltaRegularAlgebra SemiringSig linearSemiringFamily L instL)
private noncomputable def homCast (ho : o₁ = o₂) :
    @DeltaRegularHom SemiringSig linearSemiringFamily A L o₁ instL d₁ dL ≃
      @DeltaRegularHom SemiringSig linearSemiringFamily A L o₂ instL d₂ dL := by
  subst ho; exact .refl _
private theorem homCast_apply (ho : o₁ = o₂) (g) (a : A) :
    (homCast d₁ d₂ dL ho g) a = g a := by subst ho; rfl
private theorem homCast_symm_apply (ho : o₁ = o₂) (g) (a : A) :
    ((homCast d₁ d₂ dL ho).symm g) a = g a := by subst ho; rfl
end

/-- Equivalence between `DeltaRegularHom linearSemiringFamily A L` and
`StarContinuousKleeneHom A L` when `A` is an $\mathsf{LT}$-idempotent semiring and `L` is a
star-continuous Kleene algebra. -/
noncomputable def deltaRegularHomEquivStarContinuousKleeneHom (A : Type)
    [instA : OrderedAlgebra SemiringSig A] [dInstA : IsDeltaRegularAlgebra linearSemiringFamily A]
    (hA : SatisfiesInequalities A idempotentSemiringInequalities)
    (L : Type) [KleeneAlgebra L] (hL : IsStarContinuous L) :
    @DeltaRegularHom SemiringSig linearSemiringFamily A L
        instA (orderedAlgebraOfKleeneAlgebra L)
        dInstA (isDeltaRegularAlgebra_of_isStarContinuous L hL) ≃
      @StarContinuousKleeneHom A L (kleeneAlgebraOfLTIdemSemiring A hA) inferInstance :=
  let _ := orderedAlgebraOfKleeneAlgebra L; let _ := isDeltaRegularAlgebra_of_isStarContinuous L hL
  (homCast dInstA (@isDeltaRegularAlgebra_of_isStarContinuous A
    (kleeneAlgebraOfLTIdemSemiring A hA) (isStarContinuous_of_ltIdemSemiring A hA))
    (isDeltaRegularAlgebra_of_isStarContinuous L hL) (oaK_lt_eq hA).symm).trans
    (@starContinuousKleeneHomEquivDeltaRegularHom A L (kleeneAlgebraOfLTIdemSemiring A hA)
      inferInstance (isStarContinuous_of_ltIdemSemiring A hA) hL).symm

@[simp, grind =] theorem deltaRegularHomEquivStarContinuousKleeneHom_apply (A : Type)
    [OrderedAlgebra SemiringSig A] [IsDeltaRegularAlgebra linearSemiringFamily A]
    (hA : SatisfiesInequalities A idempotentSemiringInequalities)
    (L : Type) [KleeneAlgebra L] (hL : IsStarContinuous L)
    (g : @DeltaRegularHom SemiringSig linearSemiringFamily A L
        inferInstance (orderedAlgebraOfKleeneAlgebra L)
        inferInstance (isDeltaRegularAlgebra_of_isStarContinuous L hL)) (a : A) :
    (deltaRegularHomEquivStarContinuousKleeneHom A hA L hL g) a = g a := by
  dsimp only [deltaRegularHomEquivStarContinuousKleeneHom, Equiv.trans_apply]
  rw [@starContinuousKleeneHomEquivDeltaRegularHom_symm_apply A L
    (kleeneAlgebraOfLTIdemSemiring A hA) inferInstance
    (isStarContinuous_of_ltIdemSemiring A hA) hL, homCast_apply]

@[simp, grind =] theorem deltaRegularHomEquivStarContinuousKleeneHom_symm_apply (A : Type)
    [OrderedAlgebra SemiringSig A] [IsDeltaRegularAlgebra linearSemiringFamily A]
    (hA : SatisfiesInequalities A idempotentSemiringInequalities)
    (L : Type) [KleeneAlgebra L] (hL : IsStarContinuous L)
    (φ : @StarContinuousKleeneHom A L (kleeneAlgebraOfLTIdemSemiring A hA) inferInstance)
    (a : A) : ((deltaRegularHomEquivStarContinuousKleeneHom A hA L hL).symm φ) a = φ a := by
  dsimp only [deltaRegularHomEquivStarContinuousKleeneHom, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [homCast_symm_apply, @starContinuousKleeneHomEquivDeltaRegularHom_apply A L
    (kleeneAlgebraOfLTIdemSemiring A hA) inferInstance (isStarContinuous_of_ltIdemSemiring A hA) hL]

namespace FreeDeltaAlgebra

/-- Canonical `KleeneAlgebra` structure on the free $\mathsf{LT}$-idempotent semiring
`FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X`. -/
@[expose, instance_reducible] noncomputable def kleeneAlgebra (X : Type) :
    KleeneAlgebra (FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X) :=
  kleeneAlgebraOfLTIdemSemiring _ (FreeDeltaAlgebra.satisfiesInequalities linearSemiringFamily)

/-- `FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X` is a
star-continuous Kleene algebra (`Regalg.tex`, Example 6.3, lines 618–627). -/
theorem isStarContinuous (X : Type) : @IsStarContinuous _ (FreeDeltaAlgebra.kleeneAlgebra X) :=
  isStarContinuous_of_ltIdemSemiring _ (FreeDeltaAlgebra.satisfiesInequalities linearSemiringFamily)

/-- **Universal property (`Regalg.tex`, Example 6.3, lines 618–627)**:
`FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X` is the free
star-continuous Kleene algebra on generators `X`. -/
noncomputable def kleeneLiftEquiv {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) : (X → K) ≃ @StarContinuousKleeneHom
        (FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X) K
        (FreeDeltaAlgebra.kleeneAlgebra X) inferInstance :=
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  (FreeDeltaAlgebra.liftEquiv linearSemiringFamily (satisfiesInequalities_of_kleeneAlgebra K)).trans
    (deltaRegularHomEquivStarContinuousKleeneHom
      (FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X)
      (FreeDeltaAlgebra.satisfiesInequalities linearSemiringFamily) K hK)

@[simp, grind =] theorem kleeneLiftEquiv_apply_var {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) (ρ : X → K) (x : X) :
    (kleeneLiftEquiv hK ρ) (FreeDeltaAlgebra.var linearSemiringFamily x) = ρ x := by
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  dsimp only [kleeneLiftEquiv, Equiv.trans_apply]
  rw [deltaRegularHomEquivStarContinuousKleeneHom_apply,
    FreeDeltaAlgebra.liftEquiv_apply, FreeDeltaAlgebra.lift_var]

@[simp, grind =] theorem kleeneLiftEquiv_symm_apply {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) (φ : @StarContinuousKleeneHom
      (FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities X) K
      (FreeDeltaAlgebra.kleeneAlgebra X) inferInstance) (x : X) :
    (kleeneLiftEquiv hK).symm φ x = φ (FreeDeltaAlgebra.var linearSemiringFamily x) := by
  let _ := orderedAlgebraOfKleeneAlgebra K; let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  dsimp only [kleeneLiftEquiv, Equiv.symm_trans_apply]
  rw [FreeDeltaAlgebra.liftEquiv_symm_apply, deltaRegularHomEquivStarContinuousKleeneHom_symm_apply]

end FreeDeltaAlgebra

namespace RegularLanguage

/-- Canonical `KleeneAlgebra` structure on the algebra of regular languages `RegularLanguage X`
(`Regalg.tex`, Example 6.3, lines 618–627). -/
@[expose, instance_reducible] noncomputable def kleeneAlgebra (X : Type) :
    KleeneAlgebra (RegularLanguage X) :=
  kleeneAlgebraOfLTIdemSemiring _ (satisfiesInequalities_regularLanguage X)

/-- `RegularLanguage X` is a star-continuous Kleene algebra
(`Regalg.tex`, Example 6.3, lines 618–627). -/
theorem isStarContinuous (X : Type) : @IsStarContinuous _ (RegularLanguage.kleeneAlgebra X) :=
  isStarContinuous_of_ltIdemSemiring _ (satisfiesInequalities_regularLanguage X)

/-- **Universal property (`Regalg.tex`, Example 6.3, lines 618–627)**:
`RegularLanguage X` is the free star-continuous Kleene algebra on generators `X`. -/
noncomputable def kleeneLiftEquiv {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) : (X → K) ≃ @StarContinuousKleeneHom
        (RegularLanguage X) K (RegularLanguage.kleeneAlgebra X) inferInstance :=
  let _ := orderedAlgebraOfKleeneAlgebra K
  let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  (RegularLanguage.liftEquiv (satisfiesInequalities_of_kleeneAlgebra K)).trans
    (deltaRegularHomEquivStarContinuousKleeneHom
      (RegularLanguage X) (satisfiesInequalities_regularLanguage X) K hK)

@[simp, grind =] theorem kleeneLiftEquiv_apply_var {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) (ρ : X → K) (x : X) :
    (kleeneLiftEquiv hK ρ) (RegularLanguage.var x) = ρ x := by
  let _ := orderedAlgebraOfKleeneAlgebra K
  let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  dsimp only [kleeneLiftEquiv, Equiv.trans_apply]
  rw [deltaRegularHomEquivStarContinuousKleeneHom_apply, RegularLanguage.liftEquiv_apply_var]

@[simp, grind =] theorem kleeneLiftEquiv_symm_apply {X : Type} {K : Type} [KleeneAlgebra K]
    (hK : IsStarContinuous K) (φ : @StarContinuousKleeneHom
      (RegularLanguage X) K (RegularLanguage.kleeneAlgebra X) inferInstance) (x : X) :
    (kleeneLiftEquiv hK).symm φ x = φ (RegularLanguage.var x) := by
  let _ := orderedAlgebraOfKleeneAlgebra K
  let _ := isDeltaRegularAlgebra_of_isStarContinuous K hK
  dsimp only [kleeneLiftEquiv, Equiv.symm_trans_apply]
  rw [RegularLanguage.liftEquiv_symm_apply, deltaRegularHomEquivStarContinuousKleeneHom_symm_apply]

end RegularLanguage

/-- Mathlib's `Language X` is a star-continuous Kleene algebra (`Regalg.tex`, lines 624–627). -/
theorem isStarContinuous_language (X : Type u) : IsStarContinuous (Language X) :=
  fun a b c ↦ isLUB_starCont_language a b c

/-- Intended-domain non-vacuity check on `Bool` for the equivalence between star-continuous
Kleene algebras and $\mathsf{LT}$-idempotent semirings, plus freeness of `FreeDeltaAlgebra` and
`RegularLanguage` into `Language Bool`. -/
theorem starContinuousKleene_nonvacuous :
    let F := FreeDeltaAlgebra linearSemiringFamily idempotentSemiringInequalities Bool
    let _ : KleeneAlgebra F := FreeDeltaAlgebra.kleeneAlgebra Bool
    let _ : KleeneAlgebra (RegularLanguage Bool) := RegularLanguage.kleeneAlgebra Bool
    let v : Bool → F := FreeDeltaAlgebra.var linearSemiringFamily
    let φ := FreeDeltaAlgebra.kleeneLiftEquiv (isStarContinuous_language Bool)
      (fun x : Bool ↦ ({[x]} : Language Bool))
    let ψ := RegularLanguage.kleeneLiftEquiv (isStarContinuous_language Bool)
      (fun x : Bool ↦ ({[x]} : Language Bool))
    IsStarContinuous (Language Bool) ∧
      @IsDeltaRegularAlgebra SemiringSig linearSemiringFamily (Language Bool)
        (orderedAlgebraOfKleeneAlgebra (Language Bool)) ∧
      @IsStarContinuous F (FreeDeltaAlgebra.kleeneAlgebra Bool) ∧
      @IsStarContinuous (RegularLanguage Bool) (RegularLanguage.kleeneAlgebra Bool) ∧
      v true ≠ v false ∧ φ (v true) = {[true]} ∧ φ (v false) = {[false]} ∧
      φ ((v true)∗) = ({[true]} : Language Bool)∗ ∧
      ψ (RegularLanguage.var true) = {[true]} ∧ ψ (RegularLanguage.var false) = {[false]} := by
  intro F _ _ v φ ψ
  have htrue : φ (v true) = {[true]} := FreeDeltaAlgebra.kleeneLiftEquiv_apply_var _ _ true
  have hfalse : φ (v false) = {[false]} := FreeDeltaAlgebra.kleeneLiftEquiv_apply_var _ _ false
  have hrt : ψ (RegularLanguage.var true) = {[true]} :=
    RegularLanguage.kleeneLiftEquiv_apply_var _ _ true
  have hrf : ψ (RegularLanguage.var false) = {[false]} :=
    RegularLanguage.kleeneLiftEquiv_apply_var _ _ false
  refine ⟨isStarContinuous_language Bool,
    isDeltaRegularAlgebra_of_isStarContinuous (Language Bool) (isStarContinuous_language Bool),
    FreeDeltaAlgebra.isStarContinuous Bool, RegularLanguage.isStarContinuous Bool,
    fun hEq ↦ ?_, htrue, hfalse, ?_, hrt, hrf⟩
  · have h1 := congrArg φ hEq; rw [htrue, hfalse] at h1
    exact Bool.noConfusion
      (List.cons.inj (Set.mem_singleton_iff.mp (h1 ▸ Set.mem_singleton [true]))).1
  · rw [φ.map_kstar, htrue]

end MorphismsAndUniversalProperty

end Papers.arxiv_1612_02106
