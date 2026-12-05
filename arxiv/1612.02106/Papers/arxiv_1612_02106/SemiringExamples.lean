module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Computability.Language
public import Papers.arxiv_1612_02106.MainResult

import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Fin

/-!
# Ordered Semirings and Countable-Language Models

This module formalizes the ordered-semiring signature, inequational axioms, and
countable-language examples from Section 6 of Zoltán Ésik and Dexter
Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
`Regalg.tex`, lines 573–688):

1. **Semiring signature and inequational varieties (`SemiringOp`, `SemiringSig`,
   `semiringInequalities`, `idempotentSemiringInequalities`)**:
   the ranked alphabet $\Sigma_{\mathrm{sr}}$ of semirings, the ordered-semiring inequalities
   (including $0 = \bot$, ruling out reversed-order models), and the ordered idempotent-semiring
   inequalities.
2. **Language and countable-language semirings (`Language X`, `CountableLanguage X`)**:
   $\omega$-continuous ordered idempotent semiring instances on Mathlib's `Language X` and its
   ordered subalgebra `CountableLanguage X` of at-most-countable languages in $X^*$.
3. **Freeness of `CountableLanguage X` (`CountableLanguage.liftEquiv`,
   `freeOmegaIdempotentSemiringIsoCountableLang`)**:
   universal property establishing that `CountableLanguage X` is the free $\omega$-continuous
   idempotent semiring on $X$ (Example 6.2, lines 604–614), together with the
   induced $\omega$-continuous isomorphism $F_\omega(X) \cong \mathrm{CountableLanguage}\,X$,
   the context-free-language subalgebra `ContextFreeLanguage X` (Example 6.4,
   lines 650–688), and non-vacuity on `Bool`.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `SemiringOp`, `SemiringSig`, `SemiringTerm.zero`, `SemiringTerm.one`, `SemiringTerm.add`,
  `SemiringTerm.mul`, `semiringInequalities`, `idempotentSemiringInequalities`,
  `semiringInequalities_subset_idempotent`, `satisfiesInequalities_of_subset`.
- `omegaContinuousIsoOfHom`, `deltaImageIsoOfOmegaIso`, `semiringZero`, `semiringOne`,
  `semiringAdd`, `semiringMul`, `semiringWordEval`, `semiringNsmul`.
- `instOrderedAlgebraLanguage`, `language_op_zero`, `language_op_one`, `language_op_add`,
  `language_op_mul`, `instIsOmegaContinuousAlgebraLanguage`, `satisfiesInequalities_language`.
- `countableLanguageSubalgebra`, `CountableLanguage`,
  `instIsOmegaContinuousAlgebraCountableLanguage`, `satisfiesInequalities_countableLanguage`,
  `singletonWordLang`, `CountableLanguage.lift`, `CountableLanguage.lift_singletonWord`,
  `CountableLanguage.hom_ext`, `CountableLanguage.liftEquiv`,
  `freeOmegaIdempotentSemiringIsoCountableLang`.
- `contextFreeLanguageSubalgebra`, `ContextFreeLanguage`,
  `freeRegularIdempotentSemiringIsoContextFreeLang`,
  `freeRegularIdempotentSemiringToCountableLang`, `freeRegularIdempotentSemiring_nonvacuous`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`, Section 6, lines 573–688):
- Ordered semiring and idempotent semiring signatures and axioms (Examples 6.1–6.2, lines
  588, 604–614): `SemiringOp`, `SemiringSig`, `semiringInequalities`,
  `idempotentSemiringInequalities`.
- Countable-language semiring as the free $\omega$-continuous idempotent semiring on $X$
  (Example 6.2, lines 604–614): `instOrderedAlgebraLanguage`,
  `instIsOmegaContinuousAlgebraLanguage`, `satisfiesInequalities_language`,
  `countableLanguageSubalgebra`, `CountableLanguage`, `CountableLanguage.liftEquiv`,
  `freeOmegaIdempotentSemiringIsoCountableLang`.
- Context-free (algebraic) languages as the free $\Delta_{\mathrm{reg}}$ idempotent semiring on
  $X$ (Example 6.4, lines 661–664): `contextFreeLanguageSubalgebra`,
  `ContextFreeLanguage`, `freeRegularIdempotentSemiringIsoContextFreeLang`,
  `freeRegularIdempotentSemiring_nonvacuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

universe u v w

@[expose] section Exposed

/-! ### Semiring Signature and Inequational Axioms -/

section Signature

/-- Operation symbols of the semiring signature: nullary constants `zero` ($0$) and `one` ($1$),
and binary operations `add` ($+$) and `mul` ($\cdot$). -/
inductive SemiringOp : ℕ → Type
  /-- Additive identity symbol $0$ of arity $0$. -/
  | zero : SemiringOp 0
  /-- Multiplicative identity symbol $1$ of arity $0$. -/
  | one : SemiringOp 0
  /-- Binary addition symbol $+$ of arity $2$. -/
  | add : SemiringOp 2
  /-- Binary multiplication symbol $\cdot$ of arity $2$. -/
  | mul : SemiringOp 2

/-- The ranked alphabet $\Sigma_{\mathrm{sr}}$ of semirings (Section 6, lines 588, 610). -/
abbrev SemiringSig : RankedAlphabet.{0} := ⟨SemiringOp⟩

namespace SemiringTerm

/-- Nullary constant term $0$ in `PartialTerm SemiringSig X`. -/
def zero {X : Type u} : PartialTerm SemiringSig X := .op SemiringOp.zero Fin.elim0

/-- Nullary constant term $1$ in `PartialTerm SemiringSig X`. -/
def one {X : Type u} : PartialTerm SemiringSig X := .op SemiringOp.one Fin.elim0

/-- Binary sum $s + t$ in `PartialTerm SemiringSig X`. -/
def add {X : Type u} (s t : PartialTerm SemiringSig X) : PartialTerm SemiringSig X :=
  .op SemiringOp.add (fun i : Fin 2 ↦ if i.val = 0 then s else t)

/-- Binary product $s \cdot t$ in `PartialTerm SemiringSig X`. -/
def mul {X : Type u} (s t : PartialTerm SemiringSig X) : PartialTerm SemiringSig X :=
  .op SemiringOp.mul (fun i : Fin 2 ↦ if i.val = 0 then s else t)

end SemiringTerm

/-- Equational and inequational axioms for the variety of ordered semirings
(Section 6, Example 6.1, lines 576–591): associativity and commutativity of $+$, additive identity
$0$, associativity of $\cdot$, multiplicative identity $1$, left/right distributivity of $\cdot$
over $+$, annihilation by $0$, and $0 \sqsubseteq \bot$ (forcing $0 = \bot$). -/
def semiringInequalities : Set (Inequality SemiringSig) :=
  let x₀ : PartialTerm SemiringSig ℕ := .var 0
  let x₁ : PartialTerm SemiringSig ℕ := .var 1
  let x₂ : PartialTerm SemiringSig ℕ := .var 2
  { ⟨SemiringTerm.add (SemiringTerm.add x₀ x₁) x₂,
      SemiringTerm.add x₀ (SemiringTerm.add x₁ x₂)⟩,
    ⟨SemiringTerm.add x₀ (SemiringTerm.add x₁ x₂),
      SemiringTerm.add (SemiringTerm.add x₀ x₁) x₂⟩,
    ⟨SemiringTerm.add x₀ x₁, SemiringTerm.add x₁ x₀⟩,
    ⟨SemiringTerm.add SemiringTerm.zero x₀, x₀⟩,
    ⟨x₀, SemiringTerm.add SemiringTerm.zero x₀⟩,
    ⟨SemiringTerm.mul (SemiringTerm.mul x₀ x₁) x₂,
      SemiringTerm.mul x₀ (SemiringTerm.mul x₁ x₂)⟩,
    ⟨SemiringTerm.mul x₀ (SemiringTerm.mul x₁ x₂),
      SemiringTerm.mul (SemiringTerm.mul x₀ x₁) x₂⟩,
    ⟨SemiringTerm.mul SemiringTerm.one x₀, x₀⟩,
    ⟨x₀, SemiringTerm.mul SemiringTerm.one x₀⟩,
    ⟨SemiringTerm.mul x₀ SemiringTerm.one, x₀⟩,
    ⟨x₀, SemiringTerm.mul x₀ SemiringTerm.one⟩,
    ⟨SemiringTerm.mul x₀ (SemiringTerm.add x₁ x₂),
      SemiringTerm.add (SemiringTerm.mul x₀ x₁) (SemiringTerm.mul x₀ x₂)⟩,
    ⟨SemiringTerm.add (SemiringTerm.mul x₀ x₁) (SemiringTerm.mul x₀ x₂),
      SemiringTerm.mul x₀ (SemiringTerm.add x₁ x₂)⟩,
    ⟨SemiringTerm.mul (SemiringTerm.add x₀ x₁) x₂,
      SemiringTerm.add (SemiringTerm.mul x₀ x₂) (SemiringTerm.mul x₁ x₂)⟩,
    ⟨SemiringTerm.add (SemiringTerm.mul x₀ x₂) (SemiringTerm.mul x₁ x₂),
      SemiringTerm.mul (SemiringTerm.add x₀ x₁) x₂⟩,
    ⟨SemiringTerm.mul SemiringTerm.zero x₀, SemiringTerm.zero⟩,
    ⟨SemiringTerm.zero, SemiringTerm.mul SemiringTerm.zero x₀⟩,
    ⟨SemiringTerm.mul x₀ SemiringTerm.zero, SemiringTerm.zero⟩,
    ⟨SemiringTerm.zero, SemiringTerm.mul x₀ SemiringTerm.zero⟩,
    ⟨SemiringTerm.zero, .bot⟩ }

/-- Equational and inequational axioms for the variety of ordered idempotent semirings
(Section 6, Example 6.2, lines 604–614): `semiringInequalities` together with idempotence
$x_0 + x_0 = x_0$. -/
def idempotentSemiringInequalities : Set (Inequality SemiringSig) :=
  insert ⟨SemiringTerm.add (.var 0) (.var 0), .var 0⟩
    (insert ⟨.var 0, SemiringTerm.add (.var 0) (.var 0)⟩ semiringInequalities)

/-- Every ordered semiring inequality belongs to `idempotentSemiringInequalities`. -/
theorem semiringInequalities_subset_idempotent :
    semiringInequalities ⊆ idempotentSemiringInequalities :=
  fun _ h ↦ Or.inr (Or.inr h)

/-- Inequality satisfaction is contravariant under inclusion of axiom sets. -/
theorem satisfiesInequalities_of_subset {Sig : RankedAlphabet.{u}} {A : Type v}
    [OrderedAlgebra Sig A] {E₁ E₂ : Set (Inequality Sig)} (hsub : E₁ ⊆ E₂)
    (hA : SatisfiesInequalities A E₂) : SatisfiesInequalities A E₁ :=
  fun e he ↦ hA e (hsub he)

end Signature

/-! ### General Isomorphism and Ordered-Semiring Evaluation Helpers -/

section Helpers

/-- Build an `OmegaContinuousIso` from two mutually-inverse `OmegaContinuousHom`s. -/
def omegaContinuousIsoOfHom {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (f : OmegaContinuousHom Sig A B) (g : OmegaContinuousHom Sig B A)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) :
    OmegaContinuousIso Sig A B where
  toEquiv := { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg }
  map_rel_iff' := ⟨fun h ↦ by simpa [hgf] using g.monotone h, fun h ↦ f.monotone h⟩
  map_bot' := f.map_bot
  map_op' := f.map_op

@[simp]
theorem omegaContinuousIsoOfHom_apply {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (f : OmegaContinuousHom Sig A B) (g : OmegaContinuousHom Sig B A)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) (a : A) :
    omegaContinuousIsoOfHom f g hgf hfg a = f a := rfl

private theorem omegaContinuousHom_evalHom {Sig : RankedAlphabet.{u}} {Y : Type u}
    {M N : Type u} [OrderedAlgebra Sig M] [IsOmegaContinuousAlgebra Sig M]
    [OrderedAlgebra Sig N] [IsOmegaContinuousAlgebra Sig N]
    (g : OmegaContinuousHom Sig M N) (ρ : Y → M) (t : Coterm Sig.ops Y) :
    g (Coterm.evalHom (Sig := Sig) ρ t) =
      Coterm.evalHom (Sig := Sig) (fun y ↦ g (ρ y)) t := by
  have h : g.comp (Coterm.evalHom (Sig := Sig) ρ) =
      Coterm.evalHom (Sig := Sig) (fun y ↦ g (ρ y)) :=
    Coterm.hom_ext fun y ↦ by simp only [OmegaContinuousHom.comp_apply, Coterm.evalHom_var]
  exact DFunLike.congr_fun h t

/-- Restrict an $\omega$-continuous isomorphism `Φ : M ≃ N` sending `ρ₁` to `ρ₂` to a
`DeltaRegularIso` between the $\Delta$-generated subalgebras `DeltaImageAlgebra Δ ρ₁` and
`DeltaImageAlgebra Δ ρ₂`. -/
noncomputable def deltaImageIsoOfOmegaIso {Sig : RankedAlphabet.{u}}
    (Δ : QuasiRegularFamily Sig) {Y M N : Type u}
    [OrderedAlgebra Sig M] [IsOmegaContinuousAlgebra Sig M]
    [OrderedAlgebra Sig N] [IsOmegaContinuousAlgebra Sig N]
    (Φ : OmegaContinuousIso Sig M N) (ρ₁ : Y → M) (ρ₂ : Y → N)
    (hρ : ∀ y, Φ (ρ₁ y) = ρ₂ y) :
    DeltaRegularIso Δ (DeltaImageAlgebra Δ ρ₁) (DeltaImageAlgebra Δ ρ₂) where
  toEquiv :=
    { toFun := fun m ↦ ⟨Φ m.1, by
        rcases m.2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        change (Coterm.evalHom ρ₂) t.1 = Φ.toOmegaContinuousHom m.1
        rw [← ht, omegaContinuousHom_evalHom Φ.toOmegaContinuousHom]
        exact congrArg (fun f : Y → N ↦ Coterm.evalHom (Sig := Sig) f t.1)
          (funext fun y ↦ (hρ y).symm)⟩
      invFun := fun n ↦ ⟨Φ.symm n.1, by
        rcases n.2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        change (Coterm.evalHom ρ₁) t.1 = Φ.symm.toOmegaContinuousHom n.1
        rw [← ht, omegaContinuousHom_evalHom Φ.symm.toOmegaContinuousHom]
        exact congrArg (fun f : Y → M ↦ Coterm.evalHom (Sig := Sig) f t.1)
          (funext fun y ↦ by simp [← hρ y])⟩
      left_inv := fun m ↦ Subtype.ext (Φ.symm_apply_apply m.1)
      right_inv := fun n ↦ Subtype.ext (Φ.apply_symm_apply n.1) }
  map_rel_iff' := fun {m₁ m₂} ↦ map_le_map_iff Φ.toOrderedAlgebraIso
  map_bot' := Subtype.ext Φ.map_bot
  map_op' := fun f a ↦ Subtype.ext (Φ.map_op f (fun i ↦ (a i).1))

/-- Interpreted additive identity $0_B$ in an ordered `SemiringSig`-algebra $B$. -/
def semiringZero (B : Type v) [OrderedAlgebra SemiringSig B] : B :=
  OrderedAlgebra.op SemiringOp.zero Fin.elim0

/-- Interpreted multiplicative identity $1_B$ in an ordered `SemiringSig`-algebra $B$. -/
def semiringOne (B : Type v) [OrderedAlgebra SemiringSig B] : B :=
  OrderedAlgebra.op SemiringOp.one Fin.elim0

/-- Interpreted binary addition $+_B$ in an ordered `SemiringSig`-algebra $B$. -/
def semiringAdd {B : Type v} [OrderedAlgebra SemiringSig B] (a b : B) : B :=
  OrderedAlgebra.op SemiringOp.add (fun i : Fin 2 ↦ if i.val = 0 then a else b)

/-- Interpreted binary multiplication $\cdot_B$ in an ordered `SemiringSig`-algebra $B$. -/
def semiringMul {B : Type v} [OrderedAlgebra SemiringSig B] (a b : B) : B :=
  OrderedAlgebra.op SemiringOp.mul (fun i : Fin 2 ↦ if i.val = 0 then a else b)

/-- Evaluation of a word $w \in X^*$ in an ordered `SemiringSig`-algebra $B$ under $h : X \to B$.
-/
def semiringWordEval {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (h : X → B) : List X → B
  | [] => semiringOne B
  | x :: xs => semiringMul (h x) (semiringWordEval h xs)

@[simp]
theorem semiringWordEval_nil {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (h : X → B) : semiringWordEval h [] = semiringOne B := rfl

@[simp]
theorem semiringWordEval_cons {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (h : X → B) (x : X) (xs : List X) :
    semiringWordEval h (x :: xs) = semiringMul (h x) (semiringWordEval h xs) := rfl

/-- Natural-number scalar multiplication $n \cdot b$ by repeated `semiringAdd` in $B$. -/
def semiringNsmul {B : Type v} [OrderedAlgebra SemiringSig B] : ℕ → B → B
  | 0, _ => semiringZero B
  | n + 1, b => semiringAdd b (semiringNsmul n b)

@[simp]
theorem semiringNsmul_zero {B : Type v} [OrderedAlgebra SemiringSig B] (b : B) :
    semiringNsmul 0 b = semiringZero B := rfl

@[simp]
theorem semiringNsmul_succ {B : Type v} [OrderedAlgebra SemiringSig B] (n : ℕ) (b : B) :
    semiringNsmul (n + 1) b = semiringAdd b (semiringNsmul n b) := rfl

section SemiringLaws
variable {B : Type v} [OrderedAlgebra SemiringSig B]

private def env3 (a b c : B) : ℕ → B
  | 0 => a
  | 1 => b
  | _ => c

private theorem eval_semiringAdd (ρ : ℕ → B) (s t : PartialTerm SemiringSig ℕ) :
    (SemiringTerm.add s t).eval ρ = semiringAdd (s.eval ρ) (t.eval ρ) := by
  simp only [SemiringTerm.add, semiringAdd, PartialTerm.eval_op]
  congr 1; funext i; fin_cases i <;> rfl

private theorem eval_semiringMul (ρ : ℕ → B) (s t : PartialTerm SemiringSig ℕ) :
    (SemiringTerm.mul s t).eval ρ = semiringMul (s.eval ρ) (t.eval ρ) := by
  simp only [SemiringTerm.mul, semiringMul, PartialTerm.eval_op]
  congr 1; funext i; fin_cases i <;> rfl

private theorem eval_semiringZero (ρ : ℕ → B) :
    (SemiringTerm.zero : PartialTerm SemiringSig ℕ).eval ρ = semiringZero B := by
  simp only [SemiringTerm.zero, semiringZero, PartialTerm.eval_op]
  congr 1; funext i; exact i.elim0

private theorem eval_semiringOne (ρ : ℕ → B) :
    (SemiringTerm.one : PartialTerm SemiringSig ℕ).eval ρ = semiringOne B := by
  simp only [SemiringTerm.one, semiringOne, PartialTerm.eval_op]
  congr 1; funext i; exact i.elim0

private def semiringAx (k : Fin 20) : Inequality SemiringSig :=
  match k.1 with
  | 0 => ⟨SemiringTerm.add (SemiringTerm.add (.var 0) (.var 1)) (.var 2),
      SemiringTerm.add (.var 0) (SemiringTerm.add (.var 1) (.var 2))⟩
  | 1 => ⟨SemiringTerm.add (.var 0) (SemiringTerm.add (.var 1) (.var 2)),
      SemiringTerm.add (SemiringTerm.add (.var 0) (.var 1)) (.var 2)⟩
  | 2 => ⟨SemiringTerm.add (.var 0) (.var 1), SemiringTerm.add (.var 1) (.var 0)⟩
  | 3 => ⟨SemiringTerm.add SemiringTerm.zero (.var 0), .var 0⟩
  | 4 => ⟨.var 0, SemiringTerm.add SemiringTerm.zero (.var 0)⟩
  | 5 => ⟨SemiringTerm.mul (SemiringTerm.mul (.var 0) (.var 1)) (.var 2),
      SemiringTerm.mul (.var 0) (SemiringTerm.mul (.var 1) (.var 2))⟩
  | 6 => ⟨SemiringTerm.mul (.var 0) (SemiringTerm.mul (.var 1) (.var 2)),
      SemiringTerm.mul (SemiringTerm.mul (.var 0) (.var 1)) (.var 2)⟩
  | 7 => ⟨SemiringTerm.mul SemiringTerm.one (.var 0), .var 0⟩
  | 8 => ⟨.var 0, SemiringTerm.mul SemiringTerm.one (.var 0)⟩
  | 9 => ⟨SemiringTerm.mul (.var 0) SemiringTerm.one, .var 0⟩
  | 10 => ⟨.var 0, SemiringTerm.mul (.var 0) SemiringTerm.one⟩
  | 11 => ⟨SemiringTerm.mul (.var 0) (SemiringTerm.add (.var 1) (.var 2)),
      SemiringTerm.add (SemiringTerm.mul (.var 0) (.var 1)) (SemiringTerm.mul (.var 0) (.var 2))⟩
  | 12 => ⟨SemiringTerm.add (SemiringTerm.mul (.var 0) (.var 1))
      (SemiringTerm.mul (.var 0) (.var 2)),
      SemiringTerm.mul (.var 0) (SemiringTerm.add (.var 1) (.var 2))⟩
  | 13 => ⟨SemiringTerm.mul (SemiringTerm.add (.var 0) (.var 1)) (.var 2),
      SemiringTerm.add (SemiringTerm.mul (.var 0) (.var 2)) (SemiringTerm.mul (.var 1) (.var 2))⟩
  | 14 => ⟨SemiringTerm.add (SemiringTerm.mul (.var 0) (.var 2))
      (SemiringTerm.mul (.var 1) (.var 2)),
      SemiringTerm.mul (SemiringTerm.add (.var 0) (.var 1)) (.var 2)⟩
  | 15 => ⟨SemiringTerm.mul SemiringTerm.zero (.var 0), SemiringTerm.zero⟩
  | 16 => ⟨SemiringTerm.zero, SemiringTerm.mul SemiringTerm.zero (.var 0)⟩
  | 17 => ⟨SemiringTerm.mul (.var 0) SemiringTerm.zero, SemiringTerm.zero⟩
  | 18 => ⟨SemiringTerm.zero, SemiringTerm.mul (.var 0) SemiringTerm.zero⟩
  | _ => ⟨SemiringTerm.zero, .bot⟩

private theorem semiringAx_mem (k : Fin 20) : semiringAx k ∈ semiringInequalities := by
  fin_cases k <;> simp [semiringAx, semiringInequalities]

private theorem ax_le (hB : SatisfiesInequalities B semiringInequalities)
    (k : ℕ) (hk : k < 20 := by decide) (a b c : B) :
    (semiringAx ⟨k, hk⟩).lhs.eval (env3 a b c) ≤ (semiringAx ⟨k, hk⟩).rhs.eval (env3 a b c) :=
  hB (semiringAx ⟨k, hk⟩) (semiringAx_mem ⟨k, hk⟩) (env3 a b c)

/-- In any ordered `SemiringSig`-algebra satisfying `semiringInequalities`, $0_B = \bot$. -/
theorem semiringZero_eq_bot (hB : SatisfiesInequalities B semiringInequalities) :
    semiringZero B = ⊥ := by
  have h := ax_le hB 19 (by decide) ⊥ ⊥ ⊥
  simp only [semiringAx, eval_semiringZero, PartialTerm.eval_bot] at h
  exact le_antisymm h bot_le

/-- Associativity of `semiringAdd`. -/
theorem semiringAdd_assoc (hB : SatisfiesInequalities B semiringInequalities) (a b c : B) :
    semiringAdd (semiringAdd a b) c = semiringAdd a (semiringAdd b c) := by
  have h1 := ax_le hB 0 (by decide) a b c; have h2 := ax_le hB 1 (by decide) a b c
  simp only [semiringAx, eval_semiringAdd, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Commutativity of `semiringAdd`. -/
theorem semiringAdd_comm (hB : SatisfiesInequalities B semiringInequalities) (a b : B) :
    semiringAdd a b = semiringAdd b a := by
  have h1 := ax_le hB 2 (by decide) a b ⊥; have h2 := ax_le hB 2 (by decide) b a ⊥
  simp only [semiringAx, eval_semiringAdd, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Left additive identity law for `semiringZero`. -/
theorem semiringZero_add (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringAdd (semiringZero B) a = a := by
  have h1 := ax_le hB 3 (by decide) a ⊥ ⊥; have h2 := ax_le hB 4 (by decide) a ⊥ ⊥
  simp only [semiringAx, eval_semiringAdd, eval_semiringZero, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Right additive identity law for `semiringZero`. -/
theorem semiringAdd_zero (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringAdd a (semiringZero B) = a :=
  (semiringAdd_comm hB a (semiringZero B)).trans (semiringZero_add hB a)

/-- Associativity of `semiringMul`. -/
theorem semiringMul_assoc (hB : SatisfiesInequalities B semiringInequalities) (a b c : B) :
    semiringMul (semiringMul a b) c = semiringMul a (semiringMul b c) := by
  have h1 := ax_le hB 5 (by decide) a b c; have h2 := ax_le hB 6 (by decide) a b c
  simp only [semiringAx, eval_semiringMul, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Left multiplicative identity law for `semiringOne`. -/
theorem semiringOne_mul (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringMul (semiringOne B) a = a := by
  have h1 := ax_le hB 7 (by decide) a ⊥ ⊥; have h2 := ax_le hB 8 (by decide) a ⊥ ⊥
  simp only [semiringAx, eval_semiringMul, eval_semiringOne, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Right multiplicative identity law for `semiringOne`. -/
theorem semiringMul_one (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringMul a (semiringOne B) = a := by
  have h1 := ax_le hB 9 (by decide) a ⊥ ⊥; have h2 := ax_le hB 10 (by decide) a ⊥ ⊥
  simp only [semiringAx, eval_semiringMul, eval_semiringOne, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Left distributivity of `semiringMul` over `semiringAdd`. -/
theorem semiringMul_add (hB : SatisfiesInequalities B semiringInequalities) (a b c : B) :
    semiringMul a (semiringAdd b c) = semiringAdd (semiringMul a b) (semiringMul a c) := by
  have h1 := ax_le hB 11 (by decide) a b c; have h2 := ax_le hB 12 (by decide) a b c
  simp only [semiringAx, eval_semiringMul, eval_semiringAdd, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Right distributivity of `semiringMul` over `semiringAdd`. -/
theorem semiringAdd_mul (hB : SatisfiesInequalities B semiringInequalities) (a b c : B) :
    semiringMul (semiringAdd a b) c = semiringAdd (semiringMul a c) (semiringMul b c) := by
  have h1 := ax_le hB 13 (by decide) a b c; have h2 := ax_le hB 14 (by decide) a b c
  simp only [semiringAx, eval_semiringMul, eval_semiringAdd, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Left multiplicative annihilation by `semiringZero`. -/
theorem semiringZero_mul (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringMul (semiringZero B) a = semiringZero B := by
  have h1 := ax_le hB 15 (by decide) a ⊥ ⊥; have h2 := ax_le hB 16 (by decide) a ⊥ ⊥
  simp only [semiringAx, eval_semiringMul, eval_semiringZero, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Right multiplicative annihilation by `semiringZero`. -/
theorem semiringMul_zero (hB : SatisfiesInequalities B semiringInequalities) (a : B) :
    semiringMul a (semiringZero B) = semiringZero B := by
  have h1 := ax_le hB 17 (by decide) a ⊥ ⊥; have h2 := ax_le hB 18 (by decide) a ⊥ ⊥
  simp only [semiringAx, eval_semiringMul, eval_semiringZero, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Monotonicity of `semiringAdd`. -/
theorem semiringAdd_mono {a₁ a₂ b₁ b₂ : B} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    semiringAdd a₁ b₁ ≤ semiringAdd a₂ b₂ :=
  OrderedAlgebra.op_mono SemiringOp.add fun i ↦ by fin_cases i <;> assumption

/-- Monotonicity of `semiringMul`. -/
theorem semiringMul_mono {a₁ a₂ b₁ b₂ : B} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    semiringMul a₁ b₁ ≤ semiringMul a₂ b₂ :=
  OrderedAlgebra.op_mono SemiringOp.mul fun i ↦ by fin_cases i <;> assumption

/-- Left summand inequality $a \le a +_B b$. -/
theorem le_semiringAdd_left (hB : SatisfiesInequalities B semiringInequalities) (a b : B) :
    a ≤ semiringAdd a b := by
  calc a = semiringAdd a (semiringZero B) := (semiringAdd_zero hB a).symm
    _ = semiringAdd a ⊥ := by rw [semiringZero_eq_bot hB]
    _ ≤ semiringAdd a b := semiringAdd_mono le_rfl bot_le

/-- Right summand inequality $b \le a +_B b$. -/
theorem le_semiringAdd_right (hB : SatisfiesInequalities B semiringInequalities) (a b : B) :
    b ≤ semiringAdd a b :=
  (semiringAdd_comm hB a b) ▸ le_semiringAdd_left hB b a

/-- Word evaluation turns list concatenation into `semiringMul`. -/
theorem semiringWordEval_append {X : Type u}
    (hB : SatisfiesInequalities B semiringInequalities) (h : X → B) (u v : List X) :
    semiringWordEval h (u ++ v) = semiringMul (semiringWordEval h u) (semiringWordEval h v) := by
  induction u with
  | nil => exact (semiringOne_mul hB (semiringWordEval h v)).symm
  | cons x xs ih =>
    simp only [List.cons_append, semiringWordEval_cons, ih]
    exact (semiringMul_assoc hB (h x) (semiringWordEval h xs) (semiringWordEval h v)).symm

/-- Additivity of `semiringNsmul` in the scalar argument. -/
theorem semiringNsmul_add (hB : SatisfiesInequalities B semiringInequalities)
    (m n : ℕ) (b : B) :
    semiringNsmul (m + n) b = semiringAdd (semiringNsmul m b) (semiringNsmul n b) := by
  induction m with
  | zero => simp [semiringZero_add hB]
  | succ m ih =>
    rw [Nat.succ_add, semiringNsmul_succ, ih, semiringNsmul_succ, semiringAdd_assoc hB]

/-- Monotonicity of `semiringNsmul` in the natural-number scalar. -/
theorem semiringNsmul_mono_left (hB : SatisfiesInequalities B semiringInequalities)
    {m n : ℕ} (hmn : m ≤ n) (b : B) :
    semiringNsmul m b ≤ semiringNsmul n b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [semiringNsmul_add hB m k b]
  exact le_semiringAdd_left hB _ _

/-- Bilinearity of `semiringMul` with respect to `semiringNsmul`. -/
theorem semiringNsmul_mul (hB : SatisfiesInequalities B semiringInequalities)
    (m n : ℕ) (a b : B) :
    semiringMul (semiringNsmul m a) (semiringNsmul n b) =
      semiringNsmul (m * n) (semiringMul a b) := by
  have hL : ∀ k : ℕ, ∀ x y : B,
      semiringMul (semiringNsmul k x) y = semiringNsmul k (semiringMul x y) := fun k x y ↦ by
    induction k with
    | zero => exact semiringZero_mul hB y
    | succ k ih => simp [semiringAdd_mul hB, ih]
  have hR : ∀ k : ℕ, ∀ x y : B,
      semiringMul x (semiringNsmul k y) = semiringNsmul k (semiringMul x y) := fun k x y ↦ by
    induction k with
    | zero => exact semiringMul_zero hB x
    | succ k ih => simp [semiringMul_add hB, ih]
  rw [hL, hR]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, semiringNsmul_add hB (m * n) n, ← ih, semiringAdd_comm hB]
    rfl

/-- Left distributivity of `semiringMul` over a finite `Finset.fold` of `semiringAdd`. -/
theorem semiringMul_fold {ι : Type*} (hB : SatisfiesInequalities B semiringInequalities)
    [Std.Commutative (semiringAdd (B := B))] [Std.Associative (semiringAdd (B := B))]
    (S : Finset ι) (a : B) (f : ι → B) :
    semiringMul a (S.fold (semiringAdd (B := B)) (semiringZero B) f) =
      S.fold (semiringAdd (B := B)) (semiringZero B) (fun i ↦ semiringMul a (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [semiringMul_zero hB]
  | @insert x S hx ih => rw [Finset.fold_insert hx, Finset.fold_insert hx, semiringMul_add hB, ih]

/-- Right distributivity of `semiringMul` over a finite `Finset.fold` of `semiringAdd`. -/
theorem fold_semiringMul {ι : Type*} (hB : SatisfiesInequalities B semiringInequalities)
    [Std.Commutative (semiringAdd (B := B))] [Std.Associative (semiringAdd (B := B))]
    (S : Finset ι) (f : ι → B) (b : B) :
    semiringMul (S.fold (semiringAdd (B := B)) (semiringZero B) f) b =
      S.fold (semiringAdd (B := B)) (semiringZero B) (fun i ↦ semiringMul (f i) b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [semiringZero_mul hB]
  | @insert x S hx ih => rw [Finset.fold_insert hx, Finset.fold_insert hx, semiringAdd_mul hB, ih]

/-- Idempotence of `semiringAdd` under `idempotentSemiringInequalities`. -/
theorem semiringAdd_idem (hB : SatisfiesInequalities B idempotentSemiringInequalities) (a : B) :
    semiringAdd a a = a := by
  have h1 := hB _ (Or.inl rfl) (env3 a a ⊥)
  have h2 := hB _ (Or.inr (Or.inl rfl)) (env3 a a ⊥)
  simp only [eval_semiringAdd, PartialTerm.eval_var, env3] at h1 h2
  exact le_antisymm h1 h2

/-- Join upper-bound property of `semiringAdd` under `idempotentSemiringInequalities`. -/
theorem semiringAdd_le (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    {a b c : B} (hac : a ≤ c) (hbc : b ≤ c) : semiringAdd a b ≤ c :=
  (semiringAdd_mono hac hbc).trans (semiringAdd_idem hB c).le

end SemiringLaws

end Helpers

/-! ### Formal Languages and Countable Languages -/

section Languages

/-- Ordered `SemiringSig`-algebra structure on Mathlib's `Language X` over an alphabet $X$,
with $\bot = 0 = \emptyset$, $1 = \{[]\}$, $L_1 + L_2 = L_1 \cup L_2$, and
$L_1 \cdot L_2 = \{u ++ v \mid u \in L_1,\; v \in L_2\}$. -/
instance instOrderedAlgebraLanguage (X : Type u) : OrderedAlgebra SemiringSig (Language X) where
  op
    | .zero, _ => 0
    | .one, _ => 1
    | .add, a => a 0 + a 1
    | .mul, a => a 0 * a 1
  op_mono f _ _ hab := by
    cases f with
    | zero => exact le_rfl
    | one => exact le_rfl
    | add => exact add_le_add (hab 0) (hab 1)
    | mul => exact mul_le_mul' (hab 0) (hab 1)

/-- Evaluation of `SemiringOp.zero` in `Language X` is `0`. -/
@[simp, grind =]
theorem language_op_zero (X : Type u) (a : Fin 0 → Language X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.zero a = 0 := rfl

/-- Evaluation of `SemiringOp.one` in `Language X` is `1`. -/
@[simp, grind =]
theorem language_op_one (X : Type u) (a : Fin 0 → Language X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one a = 1 := rfl

/-- Evaluation of `SemiringOp.add` in `Language X` is `a 0 + a 1`. -/
@[simp, grind =]
theorem language_op_add (X : Type u) (a : Fin 2 → Language X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add a = a 0 + a 1 := rfl

/-- Evaluation of `SemiringOp.mul` in `Language X` is `a 0 * a 1`. -/
@[simp, grind =]
theorem language_op_mul (X : Type u) (a : Fin 2 → Language X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul a = a 0 * a 1 := rfl

private theorem fin2_pair_mem {α : Type*} {D : Fin 2 → Set α} {S₀ S₁ : α}
    (h₀ : S₀ ∈ D 0) (h₁ : S₁ ∈ D 1) (i : Fin 2) :
    (if i.val = 0 then S₀ else S₁) ∈ D i := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h₀
  · exact h₁
  · omega

private theorem mem_of_isLUB_language {X : Type u} {D : Set (Language X)} {u : Language X}
    (hu : IsLUB D u) {w : List X} : w ∈ u ↔ ∃ L ∈ D, w ∈ L := by
  refine ⟨fun hw ↦ ?_, fun ⟨L, hL, hw⟩ ↦ hu.1 hL hw⟩
  have hle : u ≤ ({ w' : List X | ∃ L ∈ D, w' ∈ L } : Set (List X)) :=
    hu.2 fun L hL _ hw' ↦ ⟨L, hL, hw'⟩
  exact hle hw

/-- The language algebra `Language X` is an $\omega$-continuous `SemiringSig`-algebra. -/
instance instIsOmegaContinuousAlgebraLanguage (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (Language X) where
  map_op_isLUB f D hne _ _ u hu := by
    refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (ha i),
      fun W hW w hw ↦ ?_⟩
    cases f with
    | zero => cases hw
    | one => exact hW ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩ hw
    | add =>
      rcases hw with hw₀ | hw₁
      · obtain ⟨S₀, hS₀, hwS₀⟩ := (mem_of_isLUB_language (hu 0)).mp hw₀
        obtain ⟨S₁, hS₁⟩ := hne 1
        exact hW ⟨fun i ↦ if i.val = 0 then S₀ else S₁,
          fin2_pair_mem hS₀ hS₁, rfl⟩ (Or.inl hwS₀)
      · obtain ⟨S₁, hS₁, hwS₁⟩ := (mem_of_isLUB_language (hu 1)).mp hw₁
        obtain ⟨S₀, hS₀⟩ := hne 0
        exact hW ⟨fun i ↦ if i.val = 0 then S₀ else S₁,
          fin2_pair_mem hS₀ hS₁, rfl⟩ (Or.inr hwS₁)
    | mul =>
      rcases Language.mem_mul.mp hw with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
      obtain ⟨S₀, hS₀, hwS₀⟩ := (mem_of_isLUB_language (hu 0)).mp hw₀
      obtain ⟨S₁, hS₁, hwS₁⟩ := (mem_of_isLUB_language (hu 1)).mp hw₁
      exact hW ⟨fun i ↦ if i.val = 0 then S₀ else S₁,
        fin2_pair_mem hS₀ hS₁, rfl⟩ (Language.append_mem_mul hwS₀ hwS₁)

/-- `Language X` satisfies every inequality in `idempotentSemiringInequalities`. -/
theorem satisfiesInequalities_language (X : Type u) :
    SatisfiesInequalities (Language X) idempotentSemiringInequalities := by
  intro e he ρ
  rcases he with rfl | rfl | he
  · exact le_of_eq (Language.add_self _)
  · exact le_of_eq (Language.add_self _).symm
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_of_eq (add_assoc _ _ _)
    · exact le_of_eq (add_assoc _ _ _).symm
    · exact le_of_eq (add_comm _ _)
    · exact le_of_eq (zero_add _)
    · exact le_of_eq (zero_add _).symm
    · exact le_of_eq (mul_assoc _ _ _)
    · exact le_of_eq (mul_assoc _ _ _).symm
    · exact le_of_eq (one_mul _)
    · exact le_of_eq (one_mul _).symm
    · exact le_of_eq (mul_one _)
    · exact le_of_eq (mul_one _).symm
    · exact le_of_eq (left_distrib _ _ _)
    · exact le_of_eq (left_distrib _ _ _).symm
    · exact le_of_eq (right_distrib _ _ _)
    · exact le_of_eq (right_distrib _ _ _).symm
    · exact le_of_eq (zero_mul _)
    · exact le_of_eq (zero_mul _).symm
    · exact le_of_eq (mul_zero _)
    · exact le_of_eq (mul_zero _).symm
    · exact le_rfl

/-- The ordered subalgebra of at-most-countable languages in $X^*$ (Section 6, Example 6.2,
lines 606–607). -/
def countableLanguageSubalgebra (X : Type u) :
    OrderedSubalgebra SemiringSig (Language X) where
  carrier := { L : Language X | Set.Countable { w : List X | w ∈ L } }
  bot_mem' := Set.countable_empty
  op_mem' f a ha := by
    cases f with
    | zero => exact Set.countable_empty
    | one =>
      change Set.Countable { w : List X | w ∈ (1 : Language X) }
      simp
    | add => exact (ha 0).union (ha 1)
    | mul => exact Set.Countable.image2 (ha 0) (ha 1) (· ++ ·)

/-- The semiring of at-most-countably-infinite languages over $X$ (Section 6, Example 6.2,
lines 606–607). -/
abbrev CountableLanguage (X : Type u) : Type u := ↥(countableLanguageSubalgebra X)

namespace CountableLanguage

instance (X : Type u) : Zero (CountableLanguage X) := ⟨⟨0, Set.countable_empty⟩⟩
instance (X : Type u) : One (CountableLanguage X) :=
  ⟨⟨1, by change Set.Countable { w : List X | w ∈ (1 : Language X) }; simp⟩⟩
instance (X : Type u) : Add (CountableLanguage X) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.1 + L₂.1, L₁.2.union L₂.2⟩⟩
instance (X : Type u) : Mul (CountableLanguage X) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.1 * L₂.1, Set.Countable.image2 L₁.2 L₂.2 (· ++ ·)⟩⟩

@[simp] theorem coe_zero (X : Type u) : ((0 : CountableLanguage X) : Language X) = 0 := rfl
@[simp] theorem coe_one (X : Type u) : ((1 : CountableLanguage X) : Language X) = 1 := rfl
@[simp] theorem coe_add {X : Type u} (L₁ L₂ : CountableLanguage X) :
    ((L₁ + L₂ : CountableLanguage X) : Language X) = L₁.1 + L₂.1 := rfl
@[simp] theorem coe_mul {X : Type u} (L₁ L₂ : CountableLanguage X) :
    ((L₁ * L₂ : CountableLanguage X) : Language X) = L₁.1 * L₂.1 := rfl
theorem coe_bot (X : Type u) : ((⊥ : CountableLanguage X) : Language X) = 0 := rfl

@[simp, grind =] theorem op_zero (X : Type u) (a : Fin 0 → CountableLanguage X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.zero a = 0 := rfl
@[simp, grind =] theorem op_one (X : Type u) (a : Fin 0 → CountableLanguage X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.one a = 1 := rfl
@[simp, grind =] theorem op_add (X : Type u) (a : Fin 2 → CountableLanguage X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.add a = a 0 + a 1 := rfl
@[simp, grind =] theorem op_mul (X : Type u) (a : Fin 2 → CountableLanguage X) :
    OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.mul a = a 0 * a 1 := rfl

end CountableLanguage

/-- `CountableLanguage X` is an $\omega$-continuous `SemiringSig`-algebra. -/
instance instIsOmegaContinuousAlgebraCountableLanguage (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (CountableLanguage X) where
  exists_isLUB_monotone c _ := by
    let supL : Language X := ({ w : List X | ∃ n : ℕ, w ∈ (c n).1 } : Set (List X))
    have hsup : Set.Countable { w : List X | w ∈ supL } := by
      have hset : { w : List X | w ∈ supL } = ⋃ n : ℕ, { w : List X | w ∈ (c n).1 } :=
        Set.ext fun _ ↦ Set.mem_iUnion.symm
      rw [hset]
      exact Set.countable_iUnion fun n ↦ (c n).2
    exact ⟨⟨supL, hsup⟩,
      ⟨fun _ ⟨n, hn⟩ _ hw ↦ by subst hn; exact ⟨n, hw⟩,
       fun _ hU _ ⟨n, hw⟩ ↦ hU ⟨n, rfl⟩ hw⟩⟩
  map_op_isLUB f D hne hcnt hdir u hu := by
    have hu_coe :
        ∀ i, IsLUB ((countableLanguageSubalgebra X).subtype '' D i) (u i).1 := fun i ↦ by
      let supL : Language X := ({ w : List X | ∃ L ∈ D i, w ∈ L.1 } : Set (List X))
      have hsup : Set.Countable { w : List X | w ∈ supL } :=
        ((hcnt i).biUnion fun L _ ↦ L.2).mono (by rintro w ⟨L, hL, hw⟩; exact Set.mem_biUnion hL hw)
      have hunion : IsLUB (D i) ⟨supL, hsup⟩ :=
        ⟨fun L hL _ hw ↦ ⟨L, hL, hw⟩, fun _ hU _ ⟨L, hL, hw⟩ ↦ hU hL hw⟩
      rw [congrArg Subtype.val ((hu i).unique hunion)]
      exact ⟨by rintro _ ⟨L, hL, rfl⟩ _ hw; exact ⟨L, hL, hw⟩,
        fun _ hU _ ⟨L, hL, hw⟩ ↦ hU ⟨L, hL, rfl⟩ hw⟩
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB f
      (fun i ↦ (countableLanguageSubalgebra X).subtype '' D i)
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

/-- `CountableLanguage X` satisfies every inequality in `idempotentSemiringInequalities`. -/
theorem satisfiesInequalities_countableLanguage (X : Type u) :
    SatisfiesInequalities (CountableLanguage X) idempotentSemiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_language X)
    (countableLanguageSubalgebra X)

/-- Singleton-word generator map $x \mapsto \{[x]\}$ into `CountableLanguage X`. -/
def singletonWordLang {X : Type u} (x : X) : CountableLanguage X :=
  ⟨{[x]}, Set.countable_singleton ([x] : List X)⟩

end Languages

end Exposed

/-! ### Freeness of `CountableLanguage X` (Example 6.2, `Regalg.tex`, lines 604–614) -/

section FreeCountableLanguage

private theorem op_zero_eq {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 0 → B) :
    OrderedAlgebra.op SemiringOp.zero a = semiringZero B := by
  congr 1; funext i; exact i.elim0

private theorem op_one_eq {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 0 → B) :
    OrderedAlgebra.op SemiringOp.one a = semiringOne B := by
  congr 1; funext i; exact i.elim0

private theorem op_add_eq {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 2 → B) :
    OrderedAlgebra.op SemiringOp.add a = semiringAdd (a 0) (a 1) := by
  congr 1; funext i; fin_cases i <;> rfl

private theorem op_mul_eq {B : Type v} [OrderedAlgebra SemiringSig B] (a : Fin 2 → B) :
    OrderedAlgebra.op SemiringOp.mul a = semiringMul (a 0) (a 1) := by
  congr 1; funext i; fin_cases i <;> rfl

private def evalFinset {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (F : Finset (List X)) : B :=
  let hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  let _ : Std.Commutative (semiringAdd (B := B)) := ⟨semiringAdd_comm hS⟩
  let _ : Std.Associative (semiringAdd (B := B)) := ⟨semiringAdd_assoc hS⟩
  F.fold (semiringAdd (B := B)) (semiringZero B) (semiringWordEval h)

private theorem isLUB_evalFinset {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (F : Finset (List X)) :
    IsLUB (semiringWordEval h '' (F : Set (List X))) (evalFinset hB h F) := by
  classical
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  let _ : Std.Commutative (semiringAdd (B := B)) := ⟨semiringAdd_comm hS⟩
  let _ : Std.Associative (semiringAdd (B := B)) := ⟨semiringAdd_assoc hS⟩
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun _ hmem ↦ ?_, fun _ _ ↦ ?_⟩
    · simp at hmem
    · rw [evalFinset, Finset.fold_empty, semiringZero_eq_bot hS]; exact bot_le
  | @insert w F hw ih =>
    have hfold : evalFinset hB h (insert w F) =
        semiringAdd (semiringWordEval h w) (evalFinset hB h F) := Finset.fold_insert hw
    rw [hfold, Finset.coe_insert, Set.image_insert_eq]
    refine ⟨?_, fun c hc ↦ semiringAdd_le hB (hc (Or.inl rfl)) (ih.2 fun _ hy ↦ hc (Or.inr hy))⟩
    rintro _ (rfl | hmem)
    · exact le_semiringAdd_left hS _ _
    · exact (ih.1 hmem).trans (le_semiringAdd_right hS _ _)

private theorem evalFinset_mono {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) {F₁ F₂ : Finset (List X)} (hsub : F₁ ⊆ F₂) :
    evalFinset hB h F₁ ≤ evalFinset hB h F₂ := by
  refine (isLUB_evalFinset hB h F₁).2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (isLUB_evalFinset hB h F₂).1 ⟨w, hsub hw, rfl⟩

private theorem evalFinset_union {X : Type u} [DecidableEq (List X)] {B : Type v}
    [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (F₁ F₂ : Finset (List X)) :
    evalFinset hB h (F₁ ∪ F₂) = semiringAdd (evalFinset hB h F₁) (evalFinset hB h F₂) := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  refine le_antisymm ((isLUB_evalFinset hB h _).2 ?_) (semiringAdd_le hB
    (evalFinset_mono hB h Finset.subset_union_left)
    (evalFinset_mono hB h Finset.subset_union_right))
  rintro _ ⟨w, hw, rfl⟩
  rcases Finset.mem_union.mp hw with h₁ | h₂
  · exact ((isLUB_evalFinset hB h F₁).1 ⟨w, h₁, rfl⟩).trans (le_semiringAdd_left hS _ _)
  · exact ((isLUB_evalFinset hB h F₂).1 ⟨w, h₂, rfl⟩).trans (le_semiringAdd_right hS _ _)

private theorem fold_le_of_forall {ι : Type*} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    [Std.Commutative (semiringAdd (B := B))] [Std.Associative (semiringAdd (B := B))]
    (S : Finset ι) (f : ι → B) (c : B) (hc : ∀ x ∈ S, f x ≤ c) :
    S.fold (semiringAdd (B := B)) (semiringZero B) f ≤ c := by
  classical
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  induction S using Finset.induction_on with
  | empty => rw [Finset.fold_empty, semiringZero_eq_bot hS]; exact bot_le
  | @insert x S hx ih =>
    rw [Finset.fold_insert hx]
    exact semiringAdd_le hB (hc x (Finset.mem_insert_self x S))
      (ih fun y hy ↦ hc y (Finset.mem_insert_of_mem hy))

private theorem evalFinset_prod {X : Type u} [DecidableEq (List X)] {B : Type v}
    [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (F₀ F₁ : Finset (List X)) :
    semiringMul (evalFinset hB h F₀) (evalFinset hB h F₁) =
      evalFinset hB h ((F₀ ×ˢ F₁).image fun x : List X × List X ↦ x.1 ++ x.2) := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  let _ : Std.Commutative (semiringAdd (B := B)) := ⟨semiringAdd_comm hS⟩
  let _ : Std.Associative (semiringAdd (B := B)) := ⟨semiringAdd_assoc hS⟩
  refine le_antisymm ?_ ((isLUB_evalFinset hB h _).2 ?_)
  · change semiringMul (F₀.fold (semiringAdd (B := B)) (semiringZero B) (semiringWordEval h))
      (F₁.fold (semiringAdd (B := B)) (semiringZero B) (semiringWordEval h)) ≤ _
    rw [fold_semiringMul hS]
    refine fold_le_of_forall hB F₀ _ _ fun w₀ hw₀ ↦ ?_
    rw [semiringMul_fold hS]
    refine fold_le_of_forall hB F₁ _ _ fun w₁ hw₁ ↦ ?_
    rw [← semiringWordEval_append hS]
    exact (isLUB_evalFinset hB h _).1
      ⟨w₀ ++ w₁, Finset.mem_image.mpr ⟨(w₀, w₁), Finset.mem_product.mpr ⟨hw₀, hw₁⟩, rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨⟨w₀, w₁⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hw₀, hw₁⟩
    rw [semiringWordEval_append hS]
    exact semiringMul_mono
      ((isLUB_evalFinset hB h F₀).1 ⟨w₀, hw₀, rfl⟩) ((isLUB_evalFinset hB h F₁).1 ⟨w₁, hw₁, rfl⟩)

private def finApproxLangSet {X : Type u} {B : Type v} [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : Language X) : Set B :=
  { b : B | ∃ F : Finset (List X), (∀ w ∈ F, w ∈ L) ∧ b = evalFinset hB h F }

private theorem finApproxLangSet_directed {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : Language X) : DirectedOn (· ≤ ·) (finApproxLangSet hB h L) := by
  classical
  rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
  exact ⟨evalFinset hB h (F₁ ∪ F₂), ⟨F₁ ∪ F₂, fun w hw ↦
    (Finset.mem_union.mp hw).elim (hF₁ w) (hF₂ w), rfl⟩,
    evalFinset_mono hB h Finset.subset_union_left,
    evalFinset_mono hB h Finset.subset_union_right⟩

private theorem finApproxLangSet_countable {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : CountableLanguage X) : (finApproxLangSet hB h L.1).Countable := by
  classical
  have hSub : Countable { w : List X // w ∈ L.1 } := Set.countable_coe_iff.mpr L.2
  let f : Finset { w : List X // w ∈ L.1 } → B :=
    fun F₀ ↦ evalFinset hB h (F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨F.subtype (fun w ↦ w ∈ L.1), ?_⟩
  dsimp [f]; congr 1
  ext w
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨a, haF, haw⟩ ↦ haw ▸ haF, fun hwF ↦ ⟨⟨w, hF w hwF⟩, hwF, rfl⟩⟩

private noncomputable def liftLangFun {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : CountableLanguage X) : B :=
  omegaDirSup (finApproxLangSet hB h L.1)
    ⟨evalFinset hB h ∅, ∅, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw), rfl⟩
    (finApproxLangSet_countable hB h L)
    (finApproxLangSet_directed hB h L.1)

private theorem isLUB_liftLangFun {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : CountableLanguage X) :
    IsLUB (finApproxLangSet hB h L.1) (liftLangFun hB h L) :=
  isLUB_omegaDirSup _ _ _

private theorem isLUB_words_liftLangFun {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (L : CountableLanguage X) :
    IsLUB (semiringWordEval h '' { w : List X | w ∈ L.1 }) (liftLangFun hB h L) := by
  have hlub := isLUB_liftLangFun hB h L
  refine ⟨?_, fun b hb ↦ hlub.2 ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((isLUB_evalFinset hB h {w}).1 ⟨w, Finset.mem_singleton_self w, rfl⟩).trans
      (hlub.1 ⟨{w}, fun w' hw' ↦ (Finset.mem_singleton.mp hw') ▸ hw, rfl⟩)
  · rintro _ ⟨F, hF, rfl⟩
    refine (isLUB_evalFinset hB h F).2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hb ⟨w, hF w hw, rfl⟩

private theorem liftLangFun_op {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) {n : ℕ} (f : SemiringOp n) (a : Fin n → CountableLanguage X) :
    liftLangFun hB h (OrderedAlgebra.op f a) =
      OrderedAlgebra.op f (fun i ↦ liftLangFun hB h (a i)) := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  cases f with
  | zero =>
    rw [op_zero_eq (B := B)]
    refine (isLUB_words_liftLangFun hB h _).unique ?_
    have himg : (semiringWordEval h '' { w : List X |
        w ∈ (OrderedAlgebra.op SemiringOp.zero a).1 }) = ∅ := by
      ext y; simp
    rw [himg]
    refine ⟨fun _ hmem ↦ False.elim hmem, fun _ _ ↦ ?_⟩
    rw [semiringZero_eq_bot hS]; exact bot_le
  | one =>
    rw [op_one_eq (B := B)]
    refine (isLUB_words_liftLangFun hB h _).unique ?_
    have himg : (semiringWordEval h '' { w : List X |
        w ∈ (OrderedAlgebra.op SemiringOp.one a).1 }) = {semiringOne B} := by
      ext y
      simp only [CountableLanguage.op_one, CountableLanguage.coe_one, Language.mem_one,
        Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨w, hw, hy⟩ ↦ by subst hw; exact hy.symm, fun hy ↦ ⟨[], rfl, hy.symm⟩⟩
    rw [himg]; exact isLUB_singleton
  | add =>
    rw [op_add_eq (B := B)]
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB SemiringOp.add
      (fun i ↦ finApproxLangSet hB h (a i).1)
      (fun i ↦ ⟨evalFinset hB h ∅, ∅, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw), rfl⟩)
      (fun i ↦ finApproxLangSet_countable hB h (a i))
      (fun i ↦ finApproxLangSet_directed hB h (a i).1)
      (fun i ↦ liftLangFun hB h (a i)) (fun i ↦ isLUB_liftLangFun hB h (a i))
    rw [op_add_eq (B := B)] at hop
    refine (isLUB_liftLangFun hB h (a 0 + a 1)).unique ⟨?_, fun c hc ↦ hop.2 ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      classical
      let F₀ := F.filter (· ∈ (a 0).1)
      let F₁ := F.filter (· ∈ (a 1).1)
      have hF_eq : F = F₀ ∪ F₁ := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, F₀, F₁]
        exact ⟨fun hw ↦ (hF w hw).elim (fun h₀ ↦ Or.inl ⟨hw, h₀⟩) (fun h₁ ↦ Or.inr ⟨hw, h₁⟩),
          fun hw ↦ hw.elim And.left And.left⟩
      rw [hF_eq, evalFinset_union hB h F₀ F₁]
      exact hop.1 ⟨fun i ↦ if i.val = 0 then evalFinset hB h F₀ else evalFinset hB h F₁,
        fin2_pair_mem ⟨F₀, fun _ hw ↦ (Finset.mem_filter.mp hw).2, rfl⟩
          ⟨F₁, fun _ hw ↦ (Finset.mem_filter.mp hw).2, rfl⟩, op_add_eq _⟩
    · rintro _ ⟨b, hb, rfl⟩
      rcases hb 0 with ⟨F₀, hF₀, hb₀⟩; rcases hb 1 with ⟨F₁, hF₁, hb₁⟩
      classical
      rw [op_add_eq, hb₀, hb₁, ← evalFinset_union hB h F₀ F₁]
      exact hc ⟨F₀ ∪ F₁, fun w hw ↦ (Finset.mem_union.mp hw).elim (Or.inl ∘ hF₀ w) (Or.inr ∘ hF₁ w),
        rfl⟩
  | mul =>
    rw [op_mul_eq (B := B)]
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB SemiringOp.mul
      (fun i ↦ finApproxLangSet hB h (a i).1)
      (fun i ↦ ⟨evalFinset hB h ∅, ∅, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw), rfl⟩)
      (fun i ↦ finApproxLangSet_countable hB h (a i))
      (fun i ↦ finApproxLangSet_directed hB h (a i).1)
      (fun i ↦ liftLangFun hB h (a i)) (fun i ↦ isLUB_liftLangFun hB h (a i))
    rw [op_mul_eq (B := B)] at hop
    refine (isLUB_liftLangFun hB h (a 0 * a 1)).unique ⟨?_, fun c hc ↦ hop.2 ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      classical
      have hsplit : ∀ w : List X, w ∈ F → ∃ u ∈ (a 0).1, ∃ v ∈ (a 1).1, u ++ v = w :=
        fun w hw ↦ Language.mem_mul.mp (hF w hw)
      let u : List X → List X := fun w ↦ if hw : w ∈ F then (hsplit w hw).choose else []
      let v : List X → List X :=
        fun w ↦ if hw : w ∈ F then (hsplit w hw).choose_spec.2.choose else []
      let F₀ := F.image u; let F₁ := F.image v
      have hFsub : F ⊆ (F₀ ×ˢ F₁).image fun x : List X × List X ↦ x.1 ++ x.2 := by
        intro w hw
        refine Finset.mem_image.mpr ⟨(u w, v w),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem u hw, Finset.mem_image_of_mem v hw⟩, ?_⟩
        simp only [u, v, hw, ↓reduceDIte]
        exact (hsplit w hw).choose_spec.2.choose_spec.2
      calc evalFinset hB h F ≤ evalFinset hB h ((F₀ ×ˢ F₁).image fun x ↦ x.1 ++ x.2) :=
            evalFinset_mono hB h hFsub
        _ = semiringMul (evalFinset hB h F₀) (evalFinset hB h F₁) :=
            (evalFinset_prod hB h F₀ F₁).symm
        _ ≤ semiringMul (liftLangFun hB h (a 0)) (liftLangFun hB h (a 1)) :=
            hop.1 ⟨fun i ↦ if i.val = 0 then evalFinset hB h F₀ else evalFinset hB h F₁,
              fin2_pair_mem
                ⟨F₀, by rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
                        simp only [u, hw, ↓reduceDIte]; exact (hsplit w hw).choose_spec.1, rfl⟩
                ⟨F₁, by rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
                        simp only [v, hw, ↓reduceDIte]
                        exact (hsplit w hw).choose_spec.2.choose_spec.1, rfl⟩, op_mul_eq _⟩
    · rintro _ ⟨b, hb, rfl⟩
      classical
      rcases hb 0 with ⟨F₀, hF₀, hb₀⟩; rcases hb 1 with ⟨F₁, hF₁, hb₁⟩
      rw [op_mul_eq, hb₀, hb₁, evalFinset_prod hB h F₀ F₁]
      refine hc ⟨(F₀ ×ˢ F₁).image fun x : List X × List X ↦ x.1 ++ x.2, fun w hw ↦ ?_, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨⟨w₀, w₁⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hw₀, hw₁⟩
      exact Language.append_mem_mul (hF₀ w₀ hw₀) (hF₁ w₁ hw₁)

/-- Canonical $\omega$-continuous morphism `CountableLanguage X → B` extending $h : X \to B$
into any $\omega$-continuous ordered idempotent semiring $B$ (Example 6.2, `Regalg.tex`,
lines 604–614). -/
noncomputable def CountableLanguage.lift {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) : OmegaContinuousHom SemiringSig (CountableLanguage X) B where
  toOrderHom :=
    ⟨liftLangFun hB h, fun _ _ hL ↦ (isLUB_liftLangFun hB h _).2 (by
      rintro _ ⟨F, hF, rfl⟩
      exact (isLUB_liftLangFun hB h _).1 ⟨F, fun w hw ↦ hL (hF w hw), rfl⟩)⟩
  map_bot' := by
    have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
    exact (liftLangFun_op hB h SemiringOp.zero Fin.elim0).trans
      ((op_zero_eq _).trans (semiringZero_eq_bot hS))
  map_op' := fun f a ↦ liftLangFun_op hB h f a
  map_isLUB' D hne hcnt hdir U hU := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨L, hL, rfl⟩
      refine (isLUB_liftLangFun hB h _).2 ?_
      rintro _ ⟨F, hF, rfl⟩
      exact (isLUB_liftLangFun hB h _).1 ⟨F, fun w hw ↦ hU.1 hL (hF w hw), rfl⟩
    · intro b hb
      refine (isLUB_liftLangFun hB h U).2 ?_
      rintro _ ⟨F, hF, rfl⟩
      let supL : Language X := ({ w : List X | ∃ L ∈ D, w ∈ L.1 } : Set (List X))
      have hsup : Set.Countable { w : List X | w ∈ supL } :=
        (hcnt.biUnion fun L _ ↦ L.2).mono (by rintro w ⟨L, hL, hw⟩; exact Set.mem_biUnion hL hw)
      have hU_sub : U ≤ ⟨supL, hsup⟩ := hU.2 fun L hL _ hw ↦ ⟨L, hL, hw⟩
      have hfin_mem : ∀ F₀ : Finset (List X), (∀ w ∈ F₀, w ∈ U.1) →
          ∃ L ∈ D, ∀ w ∈ F₀, w ∈ L.1 := fun F₀ ↦ by
        classical
        induction F₀ using Finset.induction_on with
        | empty =>
          intro _
          exact hne.elim fun L₀ hL₀ ↦ ⟨L₀, hL₀, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw)⟩
        | @insert w F₀ _ ih =>
          intro hsub
          obtain ⟨L₁, hL₁, hF₀⟩ := ih fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)
          obtain ⟨L₂, hL₂, hwL₂⟩ := hU_sub (hsub w (Finset.mem_insert_self w F₀))
          obtain ⟨L, hL, h₁, h₂⟩ := hdir L₁ hL₁ L₂ hL₂
          refine ⟨L, hL, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxF₀
          · exact h₂ hwL₂
          · exact h₁ (hF₀ x hxF₀)
      obtain ⟨L, hL, hFL⟩ := hfin_mem F hF
      exact ((isLUB_liftLangFun hB h L).1 ⟨F, hFL, rfl⟩).trans (hb ⟨L, hL, rfl⟩)

@[simp, grind =]
theorem CountableLanguage.lift_singletonWord {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities)
    (h : X → B) (x : X) :
    CountableLanguage.lift hB h (singletonWordLang x) = h x := by
  have hS := satisfiesInequalities_of_subset semiringInequalities_subset_idempotent hB
  change liftLangFun hB h (singletonWordLang x) = h x
  refine (isLUB_words_liftLangFun hB h (singletonWordLang x)).unique ?_
  have himg : (semiringWordEval h '' { w : List X | w ∈ (singletonWordLang x).1 }) = {h x} := by
    ext y
    simp only [singletonWordLang, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw, hy⟩ ↦ by subst hw; exact hy.symm.trans (semiringMul_one hS (h x)),
      fun hy ↦ ⟨[x], rfl, (semiringMul_one hS (h x)).trans hy.symm⟩⟩
  rw [himg]; exact isLUB_singleton

private def wordLang {X : Type u} (w : List X) : CountableLanguage X :=
  ⟨{w}, Set.countable_singleton w⟩

private def finsetLang {X : Type u} (F : Finset (List X)) : CountableLanguage X :=
  ⟨(F : Set (List X)), F.countable_toSet⟩

/-- Uniqueness of $\omega$-continuous morphisms out of `CountableLanguage X` determined on
singleton-word generators `singletonWordLang x`. -/
theorem CountableLanguage.hom_ext {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B]
    {g₁ g₂ : OmegaContinuousHom SemiringSig (CountableLanguage X) B}
    (h : ∀ x, g₁ (singletonWordLang x) = g₂ (singletonWordLang x)) : g₁ = g₂ := by
  classical
  have hword : ∀ w : List X, g₁ (wordLang w) = g₂ (wordLang w) := fun w ↦ by
    induction w with
    | nil =>
      have hone : wordLang ([] : List X) = OrderedAlgebra.op SemiringOp.one Fin.elim0 :=
        Subtype.ext rfl
      rw [hone, g₁.map_op, g₂.map_op]
      congr 1; funext i; exact i.elim0
    | cons x xs ih =>
      have hcons : wordLang (x :: xs) = OrderedAlgebra.op SemiringOp.mul
          (fun i : Fin 2 ↦ if i.val = 0 then singletonWordLang x else wordLang xs) := by
        apply Subtype.ext; apply Language.ext; intro u
        change u ∈ (wordLang (x :: xs) : Language X) ↔
          u ∈ (singletonWordLang x : Language X) * (wordLang xs : Language X)
        rw [Language.mem_mul]
        simp only [wordLang, singletonWordLang]
        exact ⟨fun hu ↦ ⟨[x], rfl, xs, rfl, hu.symm⟩, fun ⟨a, ha, b, hb, hab⟩ ↦ hab ▸ ha ▸ hb ▸ rfl⟩
      rw [hcons, g₁.map_op, g₂.map_op]
      congr 1; funext i; fin_cases i
      · exact h x
      · exact ih
  have hfin : ∀ F : Finset (List X), g₁ (finsetLang F) = g₂ (finsetLang F) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty =>
      have hbot : finsetLang (∅ : Finset (List X)) = ⊥ := Subtype.ext Finset.coe_empty
      rw [hbot, g₁.map_bot, g₂.map_bot]
    | @insert w F _ ih =>
      have hins : finsetLang (insert w F) = OrderedAlgebra.op SemiringOp.add
          (fun i : Fin 2 ↦ if i.val = 0 then wordLang w else finsetLang F) :=
        Subtype.ext ((Finset.coe_insert w F).trans Set.singleton_union.symm)
      rw [hins, g₁.map_op, g₂.map_op]
      congr 1; funext i; fin_cases i
      · exact hword w
      · exact ih
  ext L
  have hSub : Countable { w : List X // w ∈ L.1 } := Set.countable_coe_iff.mpr L.2
  let emb : { w : List X // w ∈ L.1 } ↪ List X := ⟨Subtype.val, Subtype.val_injective⟩
  let D : Set (CountableLanguage X) := Set.range fun F₀ : Finset { w : List X // w ∈ L.1 } ↦
    finsetLang (F₀.map emb)
  have hne : D.Nonempty := ⟨finsetLang ((∅ : Finset { w : List X // w ∈ L.1 }).map emb), ∅, rfl⟩
  have hcnt : D.Countable := Set.countable_range _
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    refine ⟨finsetLang ((F₁ ∪ F₂).map emb), ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
    · intro w hw; rcases Finset.mem_map.mp hw with ⟨a, ha, rfl⟩
      exact Finset.mem_map_of_mem emb (Finset.subset_union_left ha)
    · intro w hw; rcases Finset.mem_map.mp hw with ⟨a, ha, rfl⟩
      exact Finset.mem_map_of_mem emb (Finset.subset_union_right ha)
  have hL_lub : IsLUB D L :=
    ⟨by rintro _ ⟨F₀, rfl⟩ w hw; rcases Finset.mem_map.mp hw with ⟨a, _, rfl⟩; exact a.2,
     fun M hM w hw ↦ hM ⟨{(⟨w, hw⟩ : { w : List X // w ∈ L.1 })}, rfl⟩
       (Finset.mem_map_of_mem emb (Finset.mem_singleton_self _))⟩
  have h1 := g₁.map_isLUB hne hcnt hdir hL_lub
  have h2 := g₂.map_isLUB hne hcnt hdir hL_lub
  have himg : (g₁ '' D) = (g₂ '' D) := by
    ext y; simp only [Set.mem_image, D, Set.mem_range, exists_exists_eq_and]
    exact exists_congr fun F₀ ↦ by rw [hfin]
  rw [himg] at h1; exact h1.unique h2

/-- **Universal property of `CountableLanguage X` (Example 6.2, `Regalg.tex`, lines 604–614)**:
the semiring of at-most-countable languages over $X$ is the free $\omega$-continuous idempotent
semiring on $X$. -/
@[expose] noncomputable def CountableLanguage.liftEquiv {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) :
    (X → B) ≃ OmegaContinuousHom SemiringSig (CountableLanguage X) B where
  toFun := CountableLanguage.lift hB
  invFun g x := g (singletonWordLang x)
  left_inv h := funext (CountableLanguage.lift_singletonWord hB h)
  right_inv g := CountableLanguage.hom_ext fun x ↦
    CountableLanguage.lift_singletonWord hB (fun y ↦ g (singletonWordLang y)) x

@[simp, grind =]
theorem CountableLanguage.liftEquiv_apply {X : Type u} {B : Type v}
    [OrderedAlgebra SemiringSig B] [IsOmegaContinuousAlgebra SemiringSig B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) (h : X → B) :
    (CountableLanguage.liftEquiv hB h : OmegaContinuousHom SemiringSig (CountableLanguage X) B) =
      CountableLanguage.lift hB h := rfl

/-- Canonical $\omega$-continuous algebra isomorphism between the free $\omega$-continuous
idempotent semiring $F_\omega(X)$ and `CountableLanguage X` (Example 6.2, `Regalg.tex`,
lines 604–614). -/
noncomputable def freeOmegaIdempotentSemiringIsoCountableLang (X : Type) :
    OmegaContinuousIso SemiringSig
      (FreeOmegaAlgebra SemiringSig idempotentSemiringInequalities X)
      (CountableLanguage X) :=
  let f : OmegaContinuousHom SemiringSig
      (FreeOmegaAlgebra SemiringSig idempotentSemiringInequalities X) (CountableLanguage X) :=
    FreeOmegaAlgebra.liftEquiv (satisfiesInequalities_countableLanguage X) singletonWordLang
  let g : OmegaContinuousHom SemiringSig
      (CountableLanguage X) (FreeOmegaAlgebra SemiringSig idempotentSemiringInequalities X) :=
    CountableLanguage.liftEquiv FreeOmegaAlgebra.satisfiesInequalities FreeOmegaAlgebra.var
  have hgf : g.comp f = OmegaContinuousHom.id SemiringSig _ := FreeOmegaAlgebra.hom_ext fun x ↦ by
    simp only [f, g, OmegaContinuousHom.comp_apply, FreeOmegaAlgebra.liftEquiv_apply_var,
      CountableLanguage.liftEquiv_apply, CountableLanguage.lift_singletonWord,
      OmegaContinuousHom.id_apply]
  have hfg : f.comp g = OmegaContinuousHom.id SemiringSig _ := CountableLanguage.hom_ext fun x ↦ by
    simp only [f, g, OmegaContinuousHom.comp_apply, CountableLanguage.liftEquiv_apply,
      CountableLanguage.lift_singletonWord, FreeOmegaAlgebra.liftEquiv_apply_var,
      OmegaContinuousHom.id_apply]
  omegaContinuousIsoOfHom f g (fun r ↦ DFunLike.congr_fun hgf r)
    (fun L ↦ DFunLike.congr_fun hfg L)

@[simp, grind =]
theorem freeOmegaIdempotentSemiringIsoCountableLang_var (X : Type) (x : X) :
    freeOmegaIdempotentSemiringIsoCountableLang X (FreeOmegaAlgebra.var x) =
      singletonWordLang x := by
  dsimp [freeOmegaIdempotentSemiringIsoCountableLang, omegaContinuousIsoOfHom]
  exact FreeOmegaAlgebra.liftEquiv_apply_var
    (satisfiesInequalities_countableLanguage X) singletonWordLang x

end FreeCountableLanguage

/-! ### Context-Free Languages and Intended-Domain Non-Vacuity -/

section ContextFreeLanguage

/-- The ordered subalgebra of context-free (algebraic) languages in `CountableLanguage X` denoted
by regular coterms over `{0, 1, +, ·}` generated by `singletonWordLang` (Example 6.4, `Regalg.tex`,
lines 661–664). -/
@[expose] noncomputable def contextFreeLanguageSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountableLanguage X) :=
  deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig) (singletonWordLang (X := X))

/-- The subalgebra of `CountableLanguage X` consisting of context-free (algebraic) languages
denoted by regular coterms over `{0, 1, +, ·}` (Example 6.4, `Regalg.tex`, lines 661–664). -/
abbrev ContextFreeLanguage (X : Type) : Type :=
  DeltaImageAlgebra (QuasiRegularFamily.regular SemiringSig) (singletonWordLang (X := X))

/-- Canonical $\Delta_{\mathrm{reg}}$-algebra isomorphism between the free regular idempotent
semiring $F_\Delta(X)$ ($\Delta = \Delta_{\mathrm{reg}}$) and `ContextFreeLanguage X`
(Example 6.4, `Regalg.tex`, lines 661–664). -/
noncomputable def freeRegularIdempotentSemiringIsoContextFreeLang (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig)
        idempotentSemiringInequalities X)
      (ContextFreeLanguage X) :=
  deltaImageIsoOfOmegaIso (QuasiRegularFamily.regular SemiringSig)
    (freeOmegaIdempotentSemiringIsoCountableLang X)
    FreeOmegaAlgebra.var singletonWordLang
    (freeOmegaIdempotentSemiringIsoCountableLang_var X)

/-- Canonical $\Delta_{\mathrm{reg}}$-algebra morphism from the free regular idempotent semiring
$F_\Delta(X)$ ($\Delta = \Delta_{\mathrm{reg}}$) into `CountableLanguage X` induced by Theorem 5.1
(`FreeDeltaAlgebra.liftEquiv`). -/
noncomputable def freeRegularIdempotentSemiringToCountableLang (X : Type) :
    DeltaRegularHom (QuasiRegularFamily.regular SemiringSig)
      (FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig)
        idempotentSemiringInequalities X)
      (CountableLanguage X) :=
  FreeDeltaAlgebra.liftEquiv (QuasiRegularFamily.regular SemiringSig)
    (satisfiesInequalities_countableLanguage X) singletonWordLang

/-- Concrete intended-domain non-vacuity check for Theorem 5.1 on the variety of ordered
idempotent semirings and the quasi-regular family of regular coterms: the free regular idempotent
semiring on `Bool` separates its generators and is isomorphic to the $\Delta_{\mathrm{reg}}$-ideal
completion of the free ordered idempotent semiring. -/
theorem freeRegularIdempotentSemiring_nonvacuous :
    let Δ := QuasiRegularFamily.regular SemiringSig
    let E := idempotentSemiringInequalities
    FreeDeltaAlgebra.var Δ (E := E) true ≠ FreeDeltaAlgebra.var Δ (E := E) false ∧
      (freeRegularIdempotentSemiringToCountableLang Bool
        (FreeDeltaAlgebra.var Δ (E := E) true)).1 = {[true]} ∧
      (freeRegularIdempotentSemiringToCountableLang Bool
        (FreeDeltaAlgebra.var Δ (E := E) false)).1 = {[false]} ∧
      Nonempty (DeltaRegularIso Δ (FreeDeltaAlgebra Δ E Bool)
        (DeltaIdeal Δ (FreeOrderedAlgebra SemiringSig E Bool))) := by
  intro Δ E
  have htrue : (freeRegularIdempotentSemiringToCountableLang Bool
      (FreeDeltaAlgebra.var Δ (E := E) true)).1 = {[true]} := by
    change (FreeDeltaAlgebra.lift Δ (satisfiesInequalities_countableLanguage Bool)
      singletonWordLang (FreeDeltaAlgebra.var Δ (E := E) true)).1 = {[true]}
    rw [FreeDeltaAlgebra.lift_var]; rfl
  have hfalse : (freeRegularIdempotentSemiringToCountableLang Bool
      (FreeDeltaAlgebra.var Δ (E := E) false)).1 = {[false]} := by
    change (FreeDeltaAlgebra.lift Δ (satisfiesInequalities_countableLanguage Bool)
      singletonWordLang (FreeDeltaAlgebra.var Δ (E := E) false)).1 = {[false]}
    rw [FreeDeltaAlgebra.lift_var]; rfl
  refine ⟨fun hEq ↦ ?_, htrue, hfalse, ⟨freeDeltaAlgebraIsoDeltaIdeal Δ E Bool⟩⟩
  have h1 := congrArg (fun r ↦ (freeRegularIdempotentSemiringToCountableLang Bool r).1) hEq
  rw [htrue, hfalse] at h1
  have hmem : [true] ∈ ({[false]} : Language Bool) := h1 ▸ Set.mem_singleton [true]
  exact Bool.noConfusion (List.cons.inj (Set.mem_singleton_iff.mp hmem)).1

end ContextFreeLanguage

end Papers.arxiv_1612_02106
