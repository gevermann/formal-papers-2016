module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.OmegaIdeal

import Mathlib.Data.Fintype.Fin

/-!
# Varieties of Ordered and ω-Continuous Algebras and Free Algebras

This module formalizes inequalities between finite partial $\Sigma$-terms, varieties $\mathcal{V}$
of ordered $\Sigma$-algebras and $\mathcal{V}_\omega$ of $\omega$-continuous $\Sigma$-algebras
defined by a set of inequalities $E$, closure of inequality satisfaction under subalgebras,
surjective homomorphic images, and $\omega$-ideal completion, syntactic inequational derivability,
and the free algebras $F(X)$ and $F_\omega(X) = I_\omega(F(X))$ together with their universal
properties. All results are proved under standard Lean axioms.

## Main declarations

- `Inequality`, `SatisfiesInequality`, `SatisfiesInequalities`: inequalities between finite
  partial $\Sigma$-terms and satisfaction in an ordered $\Sigma$-algebra.
- `satisfiesInequalities_subalgebra`, `satisfiesInequalities_of_surjective`,
  `satisfiesInequalities_omegaIdeal`: preservation of inequality satisfaction under ordered
  subalgebras, surjective homomorphisms, and $\omega$-ideal completion $I_\omega(A)$.
- `IneqDerives`: syntactic inequational derivability $s \preceq_E t$ on finite partial terms,
  with soundness (`IneqDerives.sound`) and substitution congruence (`IneqDerives.bind_congr`).
- `FreeOrderedAlgebra`: the free ordered algebra $F(X)$ in the variety defined by $E$, with its
  ordered $\Sigma$-algebra structure and universal property `FreeOrderedAlgebra.liftEquiv`.
- `FreeOmegaAlgebra`: the free $\omega$-continuous algebra $F_\omega(X) = I_\omega(F(X))$ in
  $\mathcal{V}_\omega$, with its universal property `FreeOmegaAlgebra.liftEquiv` and
  `FreeOmegaAlgebra.range_principalHom_eq_closure`.

## Source correspondence

- `Regalg.tex` (`arXiv:1612.02106v5`), Section 2
  ($\omega$-Continuous Algebras, lines 113–136) and Section 5 (Main Result, lines 510–571,
  Theorem 5.1 `\label{thm:main}`):
  - Varieties $\mathcal{V}$ and $\mathcal{V}_\omega$ defined by inequalities between finite
    partial terms: `Inequality`, `SatisfiesInequality`, `SatisfiesInequalities`.
  - Preservation under subalgebras, homomorphic images, and completion by $\omega$-ideals:
    `satisfiesInequalities_subalgebra`, `satisfiesInequalities_of_surjective`,
    `satisfiesInequalities_omegaIdeal`.
  - Free ordered algebra $F(X)$ and free $\omega$-continuous algebra
    $F_\omega(X) = I_\omega(F(X))$ on generators $X$: `FreeOrderedAlgebra`, `FreeOmegaAlgebra`,
    `FreeOmegaAlgebra.range_principalHom_eq_closure`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w z

namespace Papers.arxiv_1612_02106

/-! ### Inequalities, Varieties, and Free Algebras -/

section Varieties
variable {Sig : RankedAlphabet.{u}}

/-- An inequality $t \sqsubseteq t'$ between finite partial $\Sigma$-terms over $\mathbb{N}$. -/
structure Inequality (Sig : RankedAlphabet.{u}) : Type u where
  /-- Left-hand side term. -/
  lhs : PartialTerm Sig ℕ
  /-- Right-hand side term. -/
  rhs : PartialTerm Sig ℕ

/-- An ordered algebra $A$ satisfies $t \sqsubseteq t'$ iff $t^A(\rho) \le t'^A(\rho)$ for all
$\rho : \mathbb{N} \to A$. -/
def SatisfiesInequality (A : Type v) [OrderedAlgebra Sig A] (e : Inequality Sig) : Prop :=
  ∀ ρ : ℕ → A, e.lhs.eval ρ ≤ e.rhs.eval ρ

/-- Definitional equation for `SatisfiesInequality`. -/
theorem satisfiesInequality_def (A : Type v) [OrderedAlgebra Sig A] (e : Inequality Sig) :
    SatisfiesInequality A e = (∀ ρ : ℕ → A, e.lhs.eval ρ ≤ e.rhs.eval ρ) := rfl

@[simp, grind =] theorem satisfiesInequality_iff {A : Type v} [OrderedAlgebra Sig A]
    {e : Inequality Sig} :
    SatisfiesInequality A e ↔ ∀ ρ : ℕ → A, e.lhs.eval ρ ≤ e.rhs.eval ρ := Iff.rfl

/-- An ordered algebra $A$ satisfies a set of inequalities $E$ iff it satisfies every $e \in E$. -/
def SatisfiesInequalities (A : Type v) [OrderedAlgebra Sig A] (E : Set (Inequality Sig)) : Prop :=
  ∀ e ∈ E, SatisfiesInequality A e

/-- Definitional equation for `SatisfiesInequalities`. -/
theorem satisfiesInequalities_def (A : Type v) [OrderedAlgebra Sig A] (E : Set (Inequality Sig)) :
    SatisfiesInequalities A E = (∀ e ∈ E, SatisfiesInequality A e) := rfl

@[simp, grind =] theorem satisfiesInequalities_iff {A : Type v} [OrderedAlgebra Sig A]
    {E : Set (Inequality Sig)} :
    SatisfiesInequalities A E ↔ ∀ e ∈ E, SatisfiesInequality A e := Iff.rfl

/-- Satisfaction of inequalities passes to ordered subalgebras. -/
theorem satisfiesInequalities_subalgebra {A : Type v} [OrderedAlgebra Sig A]
    {E : Set (Inequality Sig)} (hA : SatisfiesInequalities A E) (S : OrderedSubalgebra Sig A) :
    SatisfiesInequalities S E := by
  intro e he ρ; change S.subtype (e.lhs.eval ρ) ≤ S.subtype (e.rhs.eval ρ)
  rw [PartialTerm.map_eval S.subtype, PartialTerm.map_eval S.subtype]
  exact hA e he (fun n ↦ (ρ n : A))

/-- Satisfaction of inequalities passes to surjective homomorphic images. -/
theorem satisfiesInequalities_of_surjective {A : Type v} {B : Type w}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] {E : Set (Inequality Sig)}
    (hA : SatisfiesInequalities A E) (h : OrderedAlgebraHom Sig A B)
    (hsurj : Function.Surjective h) : SatisfiesInequalities B E := by
  intro e he ρ; choose σ hσ using fun n ↦ hsurj (ρ n)
  have h1 : e.lhs.eval ρ = h (e.lhs.eval σ) := by
    rw [PartialTerm.map_eval h]; congr 1; funext n; exact (hσ n).symm
  have h2 : e.rhs.eval ρ = h (e.rhs.eval σ) := by
    rw [PartialTerm.map_eval h]; congr 1; funext n; exact (hσ n).symm
  rw [h1, h2]; exact h.monotone (hA e he σ)

private theorem mem_eval_omegaIdeal {A : Type v} [OrderedAlgebra Sig A]
    (ρ : ℕ → OmegaIdeal A) (t : PartialTerm Sig ℕ) {x : A} (hx : x ∈ t.eval ρ) :
    ∃ a : ℕ → A, (∀ n, a n ∈ ρ n) ∧ x ≤ t.eval a := by
  induction t generalizing x with
  | bot =>
    choose d hd using fun n ↦ (ρ n).nonempty
    have hbot : x ∈ (⊥ : OmegaIdeal A) := hx
    exact ⟨d, hd, OmegaIdeal.mem_principal.mp hbot⟩
  | var k =>
    classical
    choose d hd using fun n ↦ (ρ n).nonempty
    refine ⟨Function.update d k x, fun n ↦ ?_, by simp⟩
    by_cases hnk : n = k
    · subst hnk; simpa using hx
    · simpa [hnk] using hd n
  | op f s ih =>
    rcases (OmegaIdeal.mem_op f (fun i ↦ (s i).eval ρ)).mp hx with ⟨y, hy, hxy⟩
    choose A_i hA_mem hA_le using fun i ↦ ih i (hy i)
    have hfin_ub : ∀ n : ℕ, ∃ c ∈ ρ n, ∀ i, A_i i n ≤ c := by
      intro n; classical
      have hfin : ∀ (S : Finset (Fin _)), ∃ c ∈ ρ n, ∀ i ∈ S, A_i i n ≤ c := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => obtain ⟨c, hc⟩ := (ρ n).nonempty; exact ⟨c, hc, fun _ hi ↦ by simp at hi⟩
        | @insert i S _ ihS =>
          obtain ⟨c₁, hc₁, hS⟩ := ihS
          obtain ⟨c₂, hc₂, h₁, h₂⟩ := (ρ n).directed (A_i i n) (hA_mem i n) c₁ hc₁
          exact ⟨c₂, hc₂, fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ h₁)
            (fun hjS ↦ (hS j hjS).trans h₂)⟩
      obtain ⟨c, hc, hall⟩ := hfin Finset.univ
      exact ⟨c, hc, fun i ↦ hall i (Finset.mem_univ i)⟩
    choose c hc hAc using hfin_ub
    exact ⟨c, hc, hxy.trans (OrderedAlgebra.op_mono f fun i ↦
      (hA_le i).trans (PartialTerm.eval_mono_env (fun n ↦ hAc n i) (s i)))⟩

private theorem eval_le_eval_omegaIdeal {A : Type v} [OrderedAlgebra Sig A]
    (ρ : ℕ → OmegaIdeal A) {a : ℕ → A} (ha : ∀ n, a n ∈ ρ n) (t : PartialTerm Sig ℕ) :
    t.eval a ∈ t.eval ρ := by
  have hle : OmegaIdeal.principal (t.eval a) ≤ t.eval ρ := by
    have h1 : OmegaIdeal.principal (t.eval a) =
        t.eval (fun n ↦ OmegaIdeal.principal (a n)) :=
      PartialTerm.map_eval (OmegaIdeal.principalHom Sig A) a t
    rw [h1]; exact PartialTerm.eval_mono_env (fun n ↦ OmegaIdeal.principal_le_iff.mpr (ha n)) t
  exact OmegaIdeal.principal_le_iff.mp hle

/-- Satisfaction of inequalities between finite partial terms passes to $I_\omega(A)$. -/
theorem satisfiesInequalities_omegaIdeal {A : Type v} [OrderedAlgebra Sig A]
    {E : Set (Inequality Sig)} (hA : SatisfiesInequalities A E) :
    SatisfiesInequalities (OmegaIdeal A) E := by
  intro e he ρ x hx
  obtain ⟨a, ha, hxa⟩ := mem_eval_omegaIdeal ρ e.lhs hx
  exact (e.rhs.eval ρ).lower (hxa.trans (hA e he a)) (eval_le_eval_omegaIdeal ρ ha e.rhs)

/-- Syntactic inequational derivability $s \preceq_E t$ on `PartialTerm Sig X`. -/
inductive IneqDerives (Sig : RankedAlphabet.{u}) (E : Set (Inequality Sig)) (X : Type v) :
    PartialTerm Sig X → PartialTerm Sig X → Prop
  /-- Every term inequality in `PartialTerm Sig X` is derivable. -/
  | of_le {s t : PartialTerm Sig X} : s ≤ t → IneqDerives Sig E X s t
  /-- Every substitution instance of an axiom in $E$ is derivable. -/
  | of_ax {e : Inequality Sig} : e ∈ E → ∀ σ : ℕ → PartialTerm Sig X,
      IneqDerives Sig E X (e.lhs.bind σ) (e.rhs.bind σ)
  /-- Operations preserve derivable inequalities componentwise. -/
  | op_mono {n : ℕ} (f : Sig.ops n) {a b : Fin n → PartialTerm Sig X} :
      (∀ i, IneqDerives Sig E X (a i) (b i)) → IneqDerives Sig E X (.op f a) (.op f b)
  /-- Transitivity of inequational derivability. -/
  | trans {s t u : PartialTerm Sig X} :
      IneqDerives Sig E X s t → IneqDerives Sig E X t u → IneqDerives Sig E X s u

namespace IneqDerives
variable {E : Set (Inequality Sig)} {X : Type v} {Y : Type w}

/-- Reflexivity of `IneqDerives`. -/
theorem refl (t : PartialTerm Sig X) : IneqDerives Sig E X t t := .of_le le_rfl

/-- Soundness of `IneqDerives` in any ordered algebra satisfying $E$. -/
theorem sound {A : Type w} [OrderedAlgebra Sig A] (hA : SatisfiesInequalities A E)
    (ρ : X → A) {s t : PartialTerm Sig X} (h : IneqDerives Sig E X s t) :
    s.eval ρ ≤ t.eval ρ := by
  induction h with
  | of_le hst => exact PartialTerm.eval_mono ρ hst
  | of_ax he σ =>
    rw [PartialTerm.eval_bind, PartialTerm.eval_bind]; exact hA _ he (fun n ↦ (σ n).eval ρ)
  | op_mono f _ ih => exact OrderedAlgebra.op_mono f ih
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Substitutions preserve `IneqDerives`. -/
theorem bind_congr (σ : X → PartialTerm Sig Y) {s t : PartialTerm Sig X}
    (h : IneqDerives Sig E X s t) : IneqDerives Sig E Y (s.bind σ) (t.bind σ) := by
  induction h with
  | of_le hst => exact .of_le (PartialTerm.bind_mono σ hst)
  | of_ax he τ =>
    rw [PartialTerm.bind_bind, PartialTerm.bind_bind]; exact .of_ax he (fun n ↦ (τ n).bind σ)
  | op_mono f _ ih => simpa only [PartialTerm.bind_op] using .op_mono f ih
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The mutual derivability equivalence relation on `PartialTerm Sig X`. -/
def setoid (Sig : RankedAlphabet.{u}) (E : Set (Inequality Sig)) (X : Type v) :
    Setoid (PartialTerm Sig X) where
  r s t := IneqDerives Sig E X s t ∧ IneqDerives Sig E X t s
  iseqv :=
    ⟨fun s ↦ ⟨refl s, refl s⟩, fun h ↦ ⟨h.2, h.1⟩,
     fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

end IneqDerives

/-- The free ordered algebra $F(X)$ generated by $X$ in the variety of ordered $\Sigma$-algebras
satisfying $E$. -/
def FreeOrderedAlgebra (Sig : RankedAlphabet.{u}) (E : Set (Inequality Sig)) (X : Type v) :
    Type (max u v) := Quotient (IneqDerives.setoid Sig E X)

namespace FreeOrderedAlgebra
variable {E : Set (Inequality Sig)} {X : Type v}

/-- Quotient projection from partial terms to `FreeOrderedAlgebra Sig E X`. -/
def mk (t : PartialTerm Sig X) : FreeOrderedAlgebra Sig E X :=
  Quotient.mk (IneqDerives.setoid Sig E X) t

/-- The canonical generator map $X \to F(X)$. -/
def var (x : X) : FreeOrderedAlgebra Sig E X := mk (.var x)

/-- Partial order on `FreeOrderedAlgebra Sig E X` induced by `IneqDerives`. -/
instance instPartialOrder : PartialOrder (FreeOrderedAlgebra Sig E X) where
  le := Quotient.lift₂ (IneqDerives Sig E X) fun _ _ _ _ hs ht ↦
    propext ⟨fun h ↦ hs.2.trans (h.trans ht.1), fun h ↦ hs.1.trans (h.trans ht.2)⟩
  le_refl := Quotient.ind fun s ↦ IneqDerives.refl s
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

@[simp, grind =] theorem mk_le_mk_iff {s t : PartialTerm Sig X} :
    mk (E := E) s ≤ mk (E := E) t ↔ IneqDerives Sig E X s t := Iff.rfl

@[simp, grind =] theorem mk_eq_mk_iff {s t : PartialTerm Sig X} :
    mk (E := E) s = mk (E := E) t ↔ IneqDerives Sig E X s t ∧ IneqDerives Sig E X t s :=
  Quotient.eq (r := IneqDerives.setoid Sig E X)

/-- Least element of `FreeOrderedAlgebra Sig E X`. -/
instance instOrderBot : OrderBot (FreeOrderedAlgebra Sig E X) where
  bot := mk .bot; bot_le := Quotient.ind fun _ ↦ IneqDerives.of_le bot_le

/-- Lifting an $n$-ary operation on `FreeOrderedAlgebra Sig E X`. -/
noncomputable def opFun {n : ℕ} (f : Sig.ops n)
    (a : Fin n → FreeOrderedAlgebra Sig E X) : FreeOrderedAlgebra Sig E X :=
  mk (.op f (fun i ↦ Quotient.out (a i)))

private theorem opFun_mk {n : ℕ} (f : Sig.ops n) (a : Fin n → PartialTerm Sig X) :
    opFun (E := E) f (fun i ↦ mk (a i)) = mk (.op f a) := by
  apply mk_eq_mk_iff.mpr
  have hrep : ∀ i, IneqDerives Sig E X (Quotient.out (mk (E := E) (a i))) (a i) ∧
      IneqDerives Sig E X (a i) (Quotient.out (mk (E := E) (a i))) := fun i ↦
    mk_eq_mk_iff.mp (Quotient.out_eq (mk (E := E) (a i)))
  exact ⟨.op_mono f (fun i ↦ (hrep i).1), .op_mono f (fun i ↦ (hrep i).2)⟩

/-- Ordered $\Sigma$-algebra structure on `FreeOrderedAlgebra Sig E X`. -/
noncomputable instance instOrderedAlgebra : OrderedAlgebra Sig (FreeOrderedAlgebra Sig E X) where
  op := opFun
  op_mono f a b hab := IneqDerives.op_mono f fun i ↦ by
    have h1 : mk (E := E) (Quotient.out (a i)) = a i := Quotient.out_eq (a i)
    have h2 : mk (E := E) (Quotient.out (b i)) = b i := Quotient.out_eq (b i)
    exact mk_le_mk_iff.mp (h1.symm ▸ h2.symm ▸ hab i)

@[simp, grind =] theorem mk_bot : mk (E := E) (.bot : PartialTerm Sig X) = ⊥ := rfl

@[simp, grind =] theorem mk_op {n : ℕ} (f : Sig.ops n) (a : Fin n → PartialTerm Sig X) :
    mk (E := E) (.op f a) = OrderedAlgebra.op f (fun i ↦ mk (a i)) := (opFun_mk f a).symm

/-- The quotient projection `PartialTerm Sig X → FreeOrderedAlgebra Sig E X` as an ordered
algebra morphism. -/
noncomputable def mkHom :
    OrderedAlgebraHom Sig (PartialTerm Sig X) (FreeOrderedAlgebra Sig E X) where
  toOrderHom := ⟨mk, fun _ _ h ↦ IneqDerives.of_le h⟩; map_bot' := rfl; map_op' f a := mk_op f a

@[simp, grind =] theorem mkHom_apply (t : PartialTerm Sig X) : mkHom (E := E) t = mk t := rfl

/-- Evaluation of a partial term via `mk` equals `mk` of the substituted term. -/
theorem eval_mk (σ : ℕ → PartialTerm Sig X) (t : PartialTerm Sig ℕ) :
    t.eval (fun n ↦ mk (E := E) (σ n)) = mk (t.bind σ) :=
  (PartialTerm.map_eval (mkHom (E := E)) σ t).symm

/-- `FreeOrderedAlgebra Sig E X` satisfies every inequality in $E$. -/
theorem satisfiesInequalities : SatisfiesInequalities (FreeOrderedAlgebra Sig E X) E := by
  intro e he ρ; let σ : ℕ → PartialTerm Sig X := fun n ↦ Quotient.out (ρ n)
  have hρ : ρ = fun n ↦ mk (E := E) (σ n) := by funext n; exact (Quotient.out_eq (ρ n)).symm
  rw [hρ, eval_mk, eval_mk]; exact mk_le_mk_iff.mpr (IneqDerives.of_ax he σ)

/-- Canonical lift of a map $ρ : X \to A$ into an ordered algebra $A$ satisfying $E$. -/
noncomputable def lift {A : Type w} [OrderedAlgebra Sig A] (hA : SatisfiesInequalities A E)
    (ρ : X → A) : OrderedAlgebraHom Sig (FreeOrderedAlgebra Sig E X) A where
  toOrderHom :=
    ⟨Quotient.lift (PartialTerm.eval ρ) (fun _ _ h ↦
        le_antisymm (IneqDerives.sound hA ρ h.1) (IneqDerives.sound hA ρ h.2)),
     Quotient.ind fun _ ↦ Quotient.ind fun _ h ↦ IneqDerives.sound hA ρ h⟩
  map_bot' := rfl
  map_op' f a := by
    change Quotient.lift (PartialTerm.eval ρ) _ (mk (.op f (fun i ↦ Quotient.out (a i)))) =
      OrderedAlgebra.op f (fun i ↦ Quotient.lift (PartialTerm.eval ρ) _ (a i))
    change PartialTerm.eval ρ (.op f (fun i ↦ Quotient.out (a i))) = _
    rw [PartialTerm.eval_op]; congr 1; funext i
    have hq : mk (E := E) (Quotient.out (a i)) = a i := Quotient.out_eq (a i)
    conv_rhs => rw [← hq]
    rfl

@[simp, grind =] theorem lift_mk {A : Type w} [OrderedAlgebra Sig A]
    (hA : SatisfiesInequalities A E) (ρ : X → A) (t : PartialTerm Sig X) :
    lift hA ρ (mk t) = t.eval ρ := rfl

@[simp, grind =] theorem lift_var {A : Type w} [OrderedAlgebra Sig A]
    (hA : SatisfiesInequalities A E) (ρ : X → A) (x : X) : lift hA ρ (var x) = ρ x := rfl

/-- Uniqueness of ordered algebra morphisms out of `FreeOrderedAlgebra Sig E X` determined on
generators. -/
theorem hom_ext {A : Type w} [OrderedAlgebra Sig A]
    {h₁ h₂ : OrderedAlgebraHom Sig (FreeOrderedAlgebra Sig E X) A}
    (h : ∀ x, h₁ (var x) = h₂ (var x)) : h₁ = h₂ := by
  ext q; induction q using Quotient.ind with
  | _ t =>
    change h₁ (mkHom t) = h₂ (mkHom t)
    exact DFunLike.congr_fun (PartialTerm.hom_ext h :
      h₁.comp (mkHom (E := E)) = h₂.comp (mkHom (E := E))) t

/-- Universal property of `FreeOrderedAlgebra Sig E X` ($F(X)$). -/
noncomputable def liftEquiv {A : Type w} [OrderedAlgebra Sig A] (hA : SatisfiesInequalities A E) :
    (X → A) ≃ OrderedAlgebraHom Sig (FreeOrderedAlgebra Sig E X) A where
  toFun := lift hA; invFun h x := h (var x)
  left_inv _ := rfl; right_inv _ := hom_ext (fun _ ↦ rfl)

@[simp, grind =] theorem liftEquiv_apply {A : Type w} [OrderedAlgebra Sig A]
    (hA : SatisfiesInequalities A E) (ρ : X → A) (q : FreeOrderedAlgebra Sig E X) :
    liftEquiv hA ρ q = lift hA ρ q := rfl

@[simp, grind =] theorem liftEquiv_symm_apply {A : Type w} [OrderedAlgebra Sig A]
    (hA : SatisfiesInequalities A E) (h : OrderedAlgebraHom Sig (FreeOrderedAlgebra Sig E X) A)
    (x : X) : (liftEquiv hA).symm h x = h (var x) := rfl

end FreeOrderedAlgebra

/-- The free $\omega$-continuous algebra $F_\omega(X) = I_\omega(F(X))$ generated by $X$ in the
variety $\mathcal{V}_\omega$ of $\omega$-continuous $\Sigma$-algebras satisfying $E$. -/
abbrev FreeOmegaAlgebra (Sig : RankedAlphabet.{u}) (E : Set (Inequality Sig)) (X : Type v) :
    Type (max u v) := OmegaIdeal (FreeOrderedAlgebra Sig E X)

namespace FreeOmegaAlgebra
variable {E : Set (Inequality Sig)} {X : Type v}

/-- The canonical generator map $X \to F_\omega(X)$. -/
def var (x : X) : FreeOmegaAlgebra Sig E X := OmegaIdeal.principal (FreeOrderedAlgebra.var x)

/-- `FreeOmegaAlgebra Sig E X` satisfies every inequality in $E$. -/
theorem satisfiesInequalities : SatisfiesInequalities (FreeOmegaAlgebra Sig E X) E :=
  satisfiesInequalities_omegaIdeal
    (FreeOrderedAlgebra.satisfiesInequalities (Sig := Sig) (E := E))

/-- Universal property of `FreeOmegaAlgebra Sig E X` ($F_\omega(X)$). -/
noncomputable def liftEquiv {A : Type w} [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A]
    (hA : SatisfiesInequalities A E) :
    (X → A) ≃ OmegaContinuousHom Sig (FreeOmegaAlgebra Sig E X) A :=
  (FreeOrderedAlgebra.liftEquiv hA).trans OmegaIdeal.liftEquiv

@[simp, grind =] theorem liftEquiv_apply_var {A : Type w} [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (hA : SatisfiesInequalities A E) (ρ : X → A) (x : X) :
    liftEquiv hA ρ (var x) = ρ x := by simp [liftEquiv, var]

@[simp, grind =] theorem liftEquiv_symm_apply {A : Type w} [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (hA : SatisfiesInequalities A E)
    (g : OmegaContinuousHom Sig (FreeOmegaAlgebra Sig E X) A) (x : X) :
    (liftEquiv hA).symm g x = g (var x) := rfl

/-- Uniqueness of $\omega$-continuous morphisms out of `FreeOmegaAlgebra Sig E X`. -/
theorem hom_ext {A : Type w} [OrderedAlgebra Sig A]
    {g₁ g₂ : OmegaContinuousHom Sig (FreeOmegaAlgebra Sig E X) A}
    (h : ∀ x, g₁ (var x) = g₂ (var x)) : g₁ = g₂ := by
  apply OmegaIdeal.hom_ext; intro q
  exact DFunLike.congr_fun (FreeOrderedAlgebra.hom_ext h :
    g₁.toOrderedAlgebraHom.comp (OmegaIdeal.principalHom Sig _) =
      g₂.toOrderedAlgebraHom.comp (OmegaIdeal.principalHom Sig _)) q

/-- The image of $F(X)$ under the principal embedding into $F_\omega(X) = I_\omega(F(X))$ is
precisely the ordered subalgebra of $F_\omega(X)$ generated by the variables $X$. -/
theorem range_principalHom_eq_closure :
    OrderedSubalgebra.range (OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X)) =
      OrderedSubalgebra.closure (Sig := Sig)
        (Set.range (var (Sig := Sig) (E := E) (X := X))) := by
  ext I; constructor
  · rintro ⟨q, rfl⟩; rw [OrderedSubalgebra.mem_closure]; intro T hT
    induction q using Quotient.ind with
    | _ t =>
      induction t with
      | bot =>
        change OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X) ⊥ ∈ T
        rw [(OmegaIdeal.principalHom Sig _).map_bot]; exact T.bot_mem
      | var x => exact hT ⟨x, rfl⟩
      | op f a ih =>
        change OmegaIdeal.principalHom Sig _ (FreeOrderedAlgebra.mk (.op f a)) ∈ T
        rw [FreeOrderedAlgebra.mk_op, (OmegaIdeal.principalHom Sig _).map_op]; exact T.op_mem f ih
  · exact fun hI ↦ OrderedSubalgebra.closure_le (Sig := Sig)
      (by rintro _ ⟨x, rfl⟩; exact ⟨FreeOrderedAlgebra.var x, rfl⟩) hI

end FreeOmegaAlgebra

end Varieties

end Papers.arxiv_1612_02106
