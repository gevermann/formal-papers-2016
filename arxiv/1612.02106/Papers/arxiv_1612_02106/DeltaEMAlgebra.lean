module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.DeltaAlgebra

/-!
# Eilenberg–Moore Δ-Algebras and Equivalence with Δ-Regular Algebras

This module formalizes Definition 4.6 and the converse equivalence in Section 4 of Zoltán Ésik and
Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
lines 430–432 and 465–473):
- Eilenberg–Moore $\Delta$-algebras (`DeltaEMAlg`) on an ordered set with $\bot$, their morphisms
  (`DeltaEMAlgHom`), and the equivalence between preserving suprema of finite-approximation sets
  $\{s \mid s \ll t\}$ and preserving suprema of all $\Delta$-sets in $\Delta A$.
- The induced ordered $\Sigma$-algebra structure (`DeltaEMAlg.toOrderedAlgebra`), the proof that
  every $\Delta$-algebra is $\Delta$-regular (`DeltaEMAlg.isDeltaRegularAlgebra`) with canonical
  evaluation `DeltaEMAlg.deltaEval_eq`, and the inverse construction from a $\Delta$-regular
  algebra (`DeltaEMAlg.ofDeltaRegular`).
- Explicit bijections between `DeltaEMAlg Δ A` structures and $\Delta$-regular ordered algebra
  structures on $(A, \le, \bot)$ (`deltaEMAlgEquivDeltaRegular`), and between `DeltaEMAlgHom`,
  `DeltaRegularHom`, and strict $\Delta$-continuous ordered algebra morphisms.
- A standing-hypothesis non-vacuity witness (`deltaEMAlg_equiv_nonvacuous`) on a nontrivial
  algebra.

All results are proved under standard Lean axioms.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`, Section 4):
- Definition 4.6 (lines 430–432): `DeltaEMAlg`, `DeltaEMAlg.toOrderedAlgebra`,
  `DeltaEMAlg.toOrderedAlgebraHom`, `DeltaEMAlg.toEMAlgebra`, `DeltaEMAlgHom`,
  `eval_isLUB_finApprox_iff_map_isLUB_deltaSet`.
- Converse equivalence (lines 465–473): `DeltaEMAlg.isDeltaRegularAlgebra`,
  `DeltaEMAlg.deltaEval_eq`, `DeltaEMAlg.ofDeltaRegular`, `deltaEMAlgEquivDeltaRegular`,
  `DeltaEMAlgHom.equivDeltaRegularHom`, `DeltaEMAlgHom.equivDeltaRegularHomInduced`,
  `DeltaRegularHom.equivDeltaContinuousHom`, `DeltaEMAlgHom.equivDeltaContinuousHom`.

## Formalization notes

In Definition 4.6 (`Regalg.tex`, lines 430–432), requiring $\varepsilon_A : \Delta A \to A$ to be
a $\Delta$-continuous ordered $\Sigma$-algebra morphism includes monotonicity of the induced
algebraic operations on $A$ (`eval_op_mono`), since the monad $\Delta$ operates on the underlying
set of $A$ with the tree approximation order on $\Delta A$.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u

section DeltaEMAlgebraDef

variable {Sig : RankedAlphabet.{u}}

/-- A $\Delta$-algebra is an Eilenberg–Moore algebra for the monad $\Delta$ on a poset with $\bot$
whose evaluation map $\varepsilon_A : \Delta A \to A$ is strict, monotone, induces monotone
$\Sigma$-algebra operations on $A$, and preserves suprema of finite-approximation sets
$\{u \in \Delta A \mid u \ll t\}$. -/
structure DeltaEMAlg (Δ : QuasiRegularFamily Sig) (A : Type u)
    [PartialOrder A] [OrderBot A] where
  /-- The evaluation map $\varepsilon_A : \Delta A \to A$. -/
  eval : Δ.Obj A → A
  /-- Monotonicity of $\varepsilon_A$. -/
  eval_mono : Monotone eval
  /-- Strictness of $\varepsilon_A$. -/
  eval_bot : eval ⊥ = ⊥
  /-- Eilenberg–Moore unit law $\varepsilon_A \circ \eta_A = \mathrm{id}_A$. -/
  eval_var : ∀ a : A, eval (Δ.var a) = a
  /-- Eilenberg–Moore associativity law
  $\varepsilon_A \circ \mu_A = \varepsilon_A \circ \Delta\varepsilon_A$. -/
  eval_join : ∀ T : Δ.Obj (Δ.Obj A), eval (Δ.join T) = eval (Δ.map eval T)
  /-- Monotonicity of the induced $\Sigma$-algebra operations on $A$. -/
  eval_op_mono : ∀ {n : ℕ} (f : Sig.ops n) {a b : Fin n → A}, (∀ i, a i ≤ b i) →
    eval (OrderedAlgebra.op f (fun i ↦ Δ.var (a i))) ≤
      eval (OrderedAlgebra.op f (fun i ↦ Δ.var (b i)))
  /-- Preservation of suprema of finite-approximation sets in $\Delta A$. -/
  eval_isLUB_finApprox : ∀ t : Δ.Obj A,
    IsLUB (eval '' { u : Δ.Obj A | u.1.FinApprox t.1 }) (eval t)

namespace DeltaEMAlg

variable {Δ : QuasiRegularFamily Sig} {A : Type u} [PartialOrder A] [OrderBot A]

/-- Two `DeltaEMAlg` structures on the same poset with $\bot$ are equal iff their evaluation maps
agree. -/
@[ext]
theorem ext {ε₁ ε₂ : DeltaEMAlg Δ A} (h : ∀ t, ε₁.eval t = ε₂.eval t) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; congr; funext t; exact h t

/-- Induced ordered $\Sigma$-algebra structure on a $\Delta$-algebra. -/
@[instance_reducible]
def toOrderedAlgebra (ε : DeltaEMAlg Δ A) : OrderedAlgebra Sig A where
  op f a := ε.eval (OrderedAlgebra.op f (fun i ↦ Δ.var (a i)))
  op_mono := fun f _ _ hab ↦ ε.eval_op_mono f hab

/-- Definitional equation for the operations of `DeltaEMAlg.toOrderedAlgebra`. -/
theorem toOrderedAlgebra_op (ε : DeltaEMAlg Δ A) {n : ℕ} (f : Sig.ops n) (a : Fin n → A) :
    @OrderedAlgebra.op Sig A ε.toOrderedAlgebra n f a =
      ε.eval (OrderedAlgebra.op f (fun i ↦ Δ.var (a i))) := rfl

/-- The evaluation map commutes with all $\Sigma$-operations via the Eilenberg–Moore associativity
law. -/
@[simp, grind =]
theorem eval_op (ε : DeltaEMAlg Δ A) {n : ℕ} (f : Sig.ops n) (t : Fin n → Δ.Obj A) :
    ε.eval (OrderedAlgebra.op f t) =
      @OrderedAlgebra.op Sig A ε.toOrderedAlgebra n f (fun i ↦ ε.eval (t i)) := by
  let T : Δ.Obj (Δ.Obj A) := OrderedAlgebra.op f (fun i ↦ Δ.var (t i))
  have hjoin : Δ.join T = OrderedAlgebra.op f t := Subtype.ext <| by
    change (Coterm.op f (fun i ↦ Coterm.var (t i))).bind Subtype.val =
      Coterm.op f (fun i ↦ (t i).1)
    rw [Coterm.bind_op]; congr 1; funext i; exact Coterm.bind_var (t i) Subtype.val
  have hmap : Δ.map ε.eval T = OrderedAlgebra.op f (fun i ↦ Δ.var (ε.eval (t i))) :=
    Subtype.ext <| by
      change (Coterm.op f (fun i ↦ Coterm.var (t i))).map ε.eval =
        Coterm.op f (fun i ↦ Coterm.var (ε.eval (t i)))
      rw [Coterm.map_op]; congr 1; funext i; exact Coterm.map_var ε.eval (t i)
  rw [← hjoin, ε.eval_join T, hmap, toOrderedAlgebra_op]

/-- The evaluation map bundled as an ordered $\Sigma$-algebra morphism $\Delta A \to A$. -/
def toOrderedAlgebraHom (ε : DeltaEMAlg Δ A) :
    @OrderedAlgebraHom Sig (Δ.Obj A) A _ ε.toOrderedAlgebra := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  exact
    { toOrderHom := ⟨ε.eval, ε.eval_mono⟩
      map_bot' := ε.eval_bot
      map_op' := fun f t ↦ ε.eval_op f t }

/-- Application lemma for `DeltaEMAlg.toOrderedAlgebraHom`. -/
@[simp, grind =]
theorem toOrderedAlgebraHom_apply (ε : DeltaEMAlg Δ A) (t : Δ.Obj A) :
    ε.toOrderedAlgebraHom t = ε.eval t := rfl

/-- Underlying Eilenberg–Moore algebra for the monad `Δ.toMonad`. -/
def toEMAlgebra (ε : DeltaEMAlg Δ A) : Δ.toMonad.Algebra where
  A := A
  a := (↾(ε.eval : Δ.Obj A → A) : Δ.Obj A ⟶ A)
  unit := by ext1; ext1; funext (a : A); exact ε.eval_var a
  assoc := by ext1; ext1; funext (T : Δ.Obj (Δ.Obj A)); exact ε.eval_join T

/-- Carrier of `DeltaEMAlg.toEMAlgebra`. -/
@[simp, grind =]
theorem toEMAlgebra_A (ε : DeltaEMAlg Δ A) : ε.toEMAlgebra.A = A := rfl

/-- Structure map of `DeltaEMAlg.toEMAlgebra`. -/
@[simp, grind =]
theorem toEMAlgebra_a_apply (ε : DeltaEMAlg Δ A) (t : Δ.Obj A) :
    (dsimp% ε.toEMAlgebra.a t) = ε.eval t := rfl

/-- Evaluation of finite partial terms agrees with term interpretation in `ε.toOrderedAlgebra`. -/
@[simp, grind =]
theorem eval_toCoterm (ε : DeltaEMAlg Δ A) (s : PartialTerm Sig A) :
    ε.eval ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ =
      @PartialTerm.eval Sig A A ε.toOrderedAlgebra _root_.id s := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  induction s with
  | bot => exact ε.eval_bot
  | var a => exact ε.eval_var a
  | op f args ih =>
    have hop : (⟨PartialTerm.toCoterm (.op f args), Δ.toCoterm_mem (.op f args)⟩ : Δ.Obj A) =
        OrderedAlgebra.op f (fun i ↦ ⟨PartialTerm.toCoterm (args i), Δ.toCoterm_mem (args i)⟩) :=
      Subtype.ext (PartialTerm.toCoterm_op f args)
    rw [hop, ε.eval_op, PartialTerm.eval_op]
    congr 1; funext i; exact ih i

/-- The image of `{ u : Δ.Obj A | u.1.FinApprox t.1 }` under `ε.eval` coincides with
`Coterm.finApproxEval A t.1` for the induced ordered algebra. -/
theorem image_finApprox_eq_finApproxEval (ε : DeltaEMAlg Δ A) (t : Δ.Obj A) :
    ε.eval '' { u : Δ.Obj A | u.1.FinApprox t.1 } =
      @Coterm.finApproxEval Sig A ε.toOrderedAlgebra t.1 := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, Coterm.mem_finApproxEval]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hu.1
    have hu_eq : u = ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ := Subtype.ext hs.symm
    exact ⟨s, hs ▸ hu, by rw [hu_eq, ε.eval_toCoterm s]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩, hs, ε.eval_toCoterm s⟩

/-- `ε.eval t` is the least upper bound of `Coterm.finApproxEval A t.1` in `ε.toOrderedAlgebra`. -/
theorem isLUB_finApproxEval (ε : DeltaEMAlg Δ A) (t : Δ.Obj A) :
    IsLUB (@Coterm.finApproxEval Sig A ε.toOrderedAlgebra t.1) (ε.eval t) := by
  rw [← ε.image_finApprox_eq_finApproxEval t]
  exact ε.eval_isLUB_finApprox t

private theorem isLUB_insert_bot_iff {P : Type*} [PartialOrder P] [OrderBot P] {S : Set P}
    {u : P} : IsLUB (insert ⊥ S) u ↔ IsLUB S u := by
  have hub : upperBounds (insert ⊥ S) = upperBounds S := by ext x; simp [upperBounds, bot_le]
  simp [IsLUB, hub]

/-- Every $\Delta$-algebra is $\Delta$-regular: suprema of all $\Delta$-sets exist and are
preserved by the algebraic operations. -/
theorem isDeltaRegularAlgebra (ε : DeltaEMAlg Δ A) :
    @IsDeltaRegularAlgebra Sig Δ A ε.toOrderedAlgebra := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ε.eval ⟨t, ht⟩, ε.isLUB_finApproxEval ⟨t, ht⟩⟩
  · intro n f D hD u hu
    choose t ht hDt using hD
    let tObj : Fin n → Δ.Obj A := fun i ↦ ⟨t i, ht i⟩
    have hu_eq : ∀ i, u i = ε.eval (tObj i) := fun i ↦
      (hu i).unique (hDt i ▸ ε.isLUB_finApproxEval (tObj i))
    let S : Set A := { y | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a }
    have hset : Coterm.finApproxEval A (OrderedAlgebra.op f tObj : Δ.Obj A).1 = insert ⊥ S := by
      ext y; simp only [OrderedSubalgebra.coe_op, Coterm.op_eq_op, Coterm.mem_finApproxEval,
        Coterm.finApprox_op_iff, Set.mem_insert_iff, S, Set.mem_ofPred_eq]; constructor
      · rintro ⟨s, hs_bot | ⟨args', hs, hargs⟩, rfl⟩
        · have hs' := PartialTerm.toCoterm_inj.mp (hs_bot.trans PartialTerm.toCoterm_bot.symm)
          exact Or.inl (by simp [hs'])
        · choose b hb using fun i ↦ PartialTerm.exists_toCoterm_eq_of_isFinite (hargs i).1
          have hseq : s = .op f b := PartialTerm.toCoterm_inj.mp <|
            hs.trans (by simp [PartialTerm.toCoterm_op, hb])
          subst hseq; exact Or.inr ⟨fun i ↦ (b i).eval _root_.id,
            fun i ↦ by rw [hDt i]; exact ⟨b i, by simpa [hb i] using hargs i, rfl⟩, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨.bot, Or.inl rfl, rfl⟩
        · have hx' : ∀ i, x i ∈ Coterm.finApproxEval A (t i) := fun i ↦ hDt i ▸ hx i
          choose b hb hbx using hx'
          exact ⟨.op f b, Or.inr ⟨fun i ↦ PartialTerm.toCoterm (b i), rfl, hb⟩, by simp [← hbx]⟩
    have hlub := ε.isLUB_finApproxEval (OrderedAlgebra.op f tObj)
    rw [hset, isLUB_insert_bot_iff, ε.eval_op] at hlub
    have hop_eq : OrderedAlgebra.op f (fun i ↦ ε.eval (tObj i)) = OrderedAlgebra.op f u := by
      congr 1; funext i; exact (hu_eq i).symm
    rwa [hop_eq] at hlub

/-- The canonical evaluation `deltaEval Δ` induced by `ε.isDeltaRegularAlgebra` coincides with
`ε.eval`. -/
@[simp]
theorem deltaEval_eq (ε : DeltaEMAlg Δ A) (t : Δ.Obj A) :
    @deltaEval Sig A ε.toOrderedAlgebra Δ ε.isDeltaRegularAlgebra t = ε.eval t := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  let _ : IsDeltaRegularAlgebra Δ A := ε.isDeltaRegularAlgebra
  exact deltaEval_eq_of_isLUB (ε.isLUB_finApproxEval t)

/-- `ε.eval` preserves least upper bounds of all $\Delta$-sets in $\Delta A$. -/
theorem map_isLUB_deltaSet (ε : DeltaEMAlg Δ A) {D : Set (Δ.Obj A)}
    (hD : IsDeltaSet Δ (Δ.Obj A) D) {u : Δ.Obj A} (hu : IsLUB D u) :
    IsLUB (ε.eval '' D) (ε.eval u) := by
  let _ : OrderedAlgebra Sig A := ε.toOrderedAlgebra
  obtain ⟨T, hT, rfl⟩ := hD
  let TObj : Δ.Obj (Δ.Obj A) := ⟨T, hT⟩
  have hu_eq : u = Δ.join TObj :=
    hu.unique (Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval TObj))
  rw [hu_eq, ε.eval_join TObj]
  have himg := Coterm.image_finApproxEval_eq ε.toOrderedAlgebraHom T
  change ε.eval '' Coterm.finApproxEval (Δ.Obj A) T =
    Coterm.finApproxEval A (Δ.map ε.eval TObj).1 at himg
  rw [himg]
  exact ε.isLUB_finApproxEval (Δ.map ε.eval TObj)

end DeltaEMAlg

private theorem finApproxEval_map_var_eq (Δ : QuasiRegularFamily Sig) {A : Type u}
    (t : Δ.Obj A) :
    Coterm.finApproxEval (Δ.Obj A) (Δ.map Δ.var t).1 =
      { u : Δ.Obj A | u.1.FinApprox t.1 } := by
  ext u; simp only [Coterm.mem_finApproxEval, Set.mem_ofPred_eq]
  have heval_var : ∀ p : PartialTerm Sig A,
      (p.eval (A := Δ.Obj A) Δ.var).1 = PartialTerm.toCoterm p := fun p ↦ by
    induction p with
    | bot => rfl
    | var a => rfl
    | op f args ih =>
      rw [PartialTerm.eval_op, OrderedSubalgebra.coe_op, Coterm.op_eq_op, PartialTerm.toCoterm_op]
      congr 1; funext i; exact ih i
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, hr, hrmap⟩ := Coterm.finApprox_map_iff.mp hs
    obtain ⟨p, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hr.1
    have hs_eq : s = p.map Δ.var := PartialTerm.toCoterm_inj.mp <|
      hrmap.symm.trans (PartialTerm.toCoterm_map Δ.var p).symm
    rw [hs_eq, PartialTerm.eval_map]
    change (p.eval (A := Δ.Obj A) Δ.var).1.FinApprox t.1
    rwa [heval_var p]
  · intro hu
    obtain ⟨p, hp⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hu.1
    refine ⟨p.map Δ.var, ?_, ?_⟩
    · rw [PartialTerm.toCoterm_map, hp]
      exact Coterm.finApprox_map_iff.mpr ⟨u.1, hu, rfl⟩
    · apply Subtype.ext
      rw [PartialTerm.eval_map]
      change u.1 = (p.eval (A := Δ.Obj A) Δ.var).1
      rw [heval_var p, hp]

/-- For an ordered algebra morphism `ev : Δ A → A` satisfying the Eilenberg–Moore unit and
associativity laws, preserving suprema of finite-approximation sets `{ u | u ≪ t }` is equivalent
to preserving suprema of all $\Delta$-sets in $\Delta A$. -/
theorem eval_isLUB_finApprox_iff_map_isLUB_deltaSet (Δ : QuasiRegularFamily Sig) {A : Type u}
    [OrderedAlgebra Sig A] (ev : OrderedAlgebraHom Sig (Δ.Obj A) A)
    (hvar : ∀ a : A, ev (Δ.var a) = a)
    (hjoin : ∀ T : Δ.Obj (Δ.Obj A), ev (Δ.join T) = ev (Δ.map ev T)) :
    (∀ t : Δ.Obj A, IsLUB (ev '' { u : Δ.Obj A | u.1.FinApprox t.1 }) (ev t)) ↔
      (∀ ⦃D : Set (Δ.Obj A)⦄, IsDeltaSet Δ (Δ.Obj A) D →
        ∀ ⦃u : Δ.Obj A⦄, IsLUB D u → IsLUB (ev '' D) (ev u)) := by
  constructor
  · intro hfin D hD u hu
    obtain ⟨T, hT, rfl⟩ := hD
    let TObj : Δ.Obj (Δ.Obj A) := ⟨T, hT⟩
    have hu_eq : u = Δ.join TObj :=
      hu.unique (Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval TObj))
    rw [hu_eq, hjoin TObj]
    have himg : ev '' Coterm.finApproxEval (Δ.Obj A) T =
        ev '' { w : Δ.Obj A | w.1.FinApprox (Δ.map ev TObj).1 } := by
      rw [Coterm.image_finApproxEval_eq ev T]
      ext a; simp only [Coterm.mem_finApproxEval, Set.mem_image, Set.mem_ofPred_eq]
      have hev_toCoterm : ∀ s : PartialTerm Sig A,
          ev ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ = s.eval _root_.id := fun s ↦ by
        induction s with
        | bot => exact ev.map_bot
        | var x => exact hvar x
        | op f args ih =>
          have hop : (⟨PartialTerm.toCoterm (.op f args),
              Δ.toCoterm_mem (.op f args)⟩ : Δ.Obj A) =
              OrderedAlgebra.op f
                (fun i ↦ ⟨PartialTerm.toCoterm (args i), Δ.toCoterm_mem (args i)⟩) :=
            Subtype.ext (PartialTerm.toCoterm_op f args)
          rw [hop, ev.map_op, PartialTerm.eval_op]
          congr 1; funext i; exact ih i
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩, hs, hev_toCoterm s⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨s, hs⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hw.1
        have hw_eq : w = ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ := Subtype.ext hs.symm
        exact ⟨s, hs ▸ hw, by rw [hw_eq, hev_toCoterm s]⟩
    rw [himg]
    exact hfin (Δ.map ev TObj)
  · intro hdelta t
    have hD : IsDeltaSet Δ (Δ.Obj A) { u : Δ.Obj A | u.1.FinApprox t.1 } := by
      rw [← finApproxEval_map_var_eq Δ t]
      exact isDeltaSet_finApproxEval (Δ.map Δ.var t).2
    have hlub : IsLUB { u : Δ.Obj A | u.1.FinApprox t.1 } t := by
      have h := Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval (Δ.map Δ.var t))
      rwa [finApproxEval_map_var_eq Δ t, Δ.join_map_var t] at h
    exact hdelta hD hlub

end DeltaEMAlgebraDef

section EquivalenceWithDeltaRegular

variable {Sig : RankedAlphabet.{u}}

/-- Construct a `DeltaEMAlg Δ A` from any $\Delta$-regular algebra `A`. -/
noncomputable def DeltaEMAlg.ofDeltaRegular (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] : DeltaEMAlg Δ A where
  eval := deltaEval Δ
  eval_mono := deltaEval_mono Δ
  eval_bot := deltaEval_bot Δ
  eval_var := deltaEval_var Δ
  eval_join := deltaEval_join Δ
  eval_op_mono := fun f _ _ hab ↦ by
    simp only [deltaEval_op, deltaEval_var]
    exact OrderedAlgebra.op_mono f hab
  eval_isLUB_finApprox t := by
    have hset : deltaEval Δ '' { u : Δ.Obj A | u.1.FinApprox t.1 } =
        Coterm.finApproxEval A t.1 := by
      ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, Coterm.mem_finApproxEval]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨s, hs⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hu.1
        have hu_eq : u = ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ := Subtype.ext hs.symm
        exact ⟨s, hs ▸ hu, by rw [hu_eq, deltaEval_toCoterm Δ s]⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩, hs, deltaEval_toCoterm Δ s⟩
    rw [hset]
    exact isLUB_deltaEval Δ t

/-- The evaluation map of `DeltaEMAlg.ofDeltaRegular Δ A` is `deltaEval Δ`. -/
@[simp, grind =]
theorem DeltaEMAlg.ofDeltaRegular_eval (Δ : QuasiRegularFamily Sig) {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] (t : Δ.Obj A) :
    (DeltaEMAlg.ofDeltaRegular Δ A).eval t = deltaEval Δ t := rfl

private theorem orderedAlgebra_ext {A : Type u} {inst₁ inst₂ : OrderedAlgebra Sig A}
    (hpo : inst₁.toPartialOrder = inst₂.toPartialOrder)
    (hop : ∀ {n : ℕ} (f : Sig.ops n) (a : Fin n → A),
      @OrderedAlgebra.op Sig A inst₁ n f a = @OrderedAlgebra.op Sig A inst₂ n f a) :
    inst₁ = inst₂ := by
  cases inst₁ with
  | @mk po₁ ob₁ op₁ opm₁ =>
    cases inst₂ with
    | @mk po₂ ob₂ op₂ opm₂ =>
      dsimp only at hpo hop
      subst hpo
      have hob : ob₁ = ob₂ := Subsingleton.elim ob₁ ob₂
      subst hob
      have hop_eq : @op₁ = @op₂ := by funext n f a; exact hop f a
      subst hop_eq
      rfl

/-- The ordered $\Sigma$-algebra induced by `DeltaEMAlg.ofDeltaRegular Δ A` coincides with the
original `OrderedAlgebra Sig A`. -/
theorem DeltaEMAlg.ofDeltaRegular_toOrderedAlgebra (Δ : QuasiRegularFamily Sig) (A : Type u)
    [inst : OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] :
    (DeltaEMAlg.ofDeltaRegular Δ A).toOrderedAlgebra = inst := by
  refine orderedAlgebra_ext rfl fun f a ↦ ?_
  simp only [DeltaEMAlg.toOrderedAlgebra_op, DeltaEMAlg.ofDeltaRegular_eval,
    deltaEval_op, deltaEval_var]

/-- The Eilenberg–Moore algebra underlying `DeltaEMAlg.ofDeltaRegular Δ A` coincides with
`deltaEMAlgebra Δ A`. -/
theorem DeltaEMAlg.ofDeltaRegular_toEMAlgebra (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] :
    (DeltaEMAlg.ofDeltaRegular Δ A).toEMAlgebra = deltaEMAlgebra Δ A := rfl

/-- Bijection between Eilenberg–Moore $\Delta$-algebra structures (`DeltaEMAlg Δ A`) and
$\Delta$-regular ordered $\Sigma$-algebra structures on a fixed poset `(A, ≤, ⊥)`. -/
noncomputable def deltaEMAlgEquivDeltaRegular (Δ : QuasiRegularFamily Sig) (A : Type u)
    [po : PartialOrder A] [ob : OrderBot A] :
    DeltaEMAlg Δ A ≃
      { inst : OrderedAlgebra Sig A //
          inst.toPartialOrder = po ∧ @IsDeltaRegularAlgebra Sig Δ A inst } where
  toFun ε := ⟨ε.toOrderedAlgebra, rfl, ε.isDeltaRegularAlgebra⟩
  invFun p :=
    match p with
    | ⟨@OrderedAlgebra.mk _ _ po' ob' op' opm', hpo, hreg⟩ => by
      dsimp only at hpo
      subst hpo
      have hob : ob' = ob := Subsingleton.elim ob' ob
      subst hob
      exact @DeltaEMAlg.ofDeltaRegular Sig Δ A ⟨op', opm'⟩ hreg
  left_inv ε := by
    ext t
    exact ε.deltaEval_eq t
  right_inv p := by
    cases p with
    | mk inst hp =>
      cases inst with
      | @mk po' ob' op' opm' =>
        rcases hp with ⟨hpo, hreg⟩
        dsimp only at hpo
        subst hpo
        have hob : ob' = ob := Subsingleton.elim ob' ob
        subst hob
        apply Subtype.ext
        exact @DeltaEMAlg.ofDeltaRegular_toOrderedAlgebra Sig Δ A ⟨op', opm'⟩ hreg

/-- Forward map of `deltaEMAlgEquivDeltaRegular`. -/
@[simp, grind =]
theorem deltaEMAlgEquivDeltaRegular_apply_val (Δ : QuasiRegularFamily Sig) {A : Type u}
    [PartialOrder A] [OrderBot A] (ε : DeltaEMAlg Δ A) :
    (deltaEMAlgEquivDeltaRegular Δ A ε).1 = ε.toOrderedAlgebra := rfl

/-- Evaluation map of the inverse of `deltaEMAlgEquivDeltaRegular`. -/
@[simp, grind =]
theorem deltaEMAlgEquivDeltaRegular_symm_eval (Δ : QuasiRegularFamily Sig) {A : Type u}
    [po : PartialOrder A] [ob : OrderBot A]
    (p : { inst : OrderedAlgebra Sig A //
      inst.toPartialOrder = po ∧ @IsDeltaRegularAlgebra Sig Δ A inst })
    (t : Δ.Obj A) :
    ((deltaEMAlgEquivDeltaRegular Δ A).symm p).eval t =
      @deltaEval Sig A p.1 Δ p.2.2 t := by
  cases p with
  | mk inst hp =>
    cases inst with
    | @mk po' ob' op' opm' =>
      rcases hp with ⟨hpo, hreg⟩
      dsimp only at hpo
      subst hpo
      have hob : ob' = ob := Subsingleton.elim ob' ob
      subst hob
      rfl

end EquivalenceWithDeltaRegular

section DeltaEMAlgMorphisms

variable {Sig : RankedAlphabet.{u}}

/-- A morphism of $\Delta$-algebras $(A, \varepsilon_A) \to (B, \varepsilon_B)$ is a strict
monotone map commuting with the evaluation maps $\varepsilon_A$ and $\varepsilon_B$. -/
structure DeltaEMAlgHom {Δ : QuasiRegularFamily Sig} {A B : Type u}
    [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B]
    (ε₁ : DeltaEMAlg Δ A) (ε₂ : DeltaEMAlg Δ B) extends OrderHom A B where
  /-- Preservation of $\bot$. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Commutation with the evaluation maps. -/
  map_eval' : ∀ t : Δ.Obj A, toFun (ε₁.eval t) = ε₂.eval (Δ.map toFun t)

namespace DeltaEMAlgHom

variable {Δ : QuasiRegularFamily Sig} {A B C : Type u}
  [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B] [PartialOrder C] [OrderBot C]
  {ε₁ : DeltaEMAlg Δ A} {ε₂ : DeltaEMAlg Δ B} {ε₃ : DeltaEMAlg Δ C}

/-- Function coercion for `DeltaEMAlgHom`. -/
instance instFunLike : FunLike (DeltaEMAlgHom ε₁ ε₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₀ _ _ => cases g with | mk g₀ _ _ => cases f₀; cases g₀; cases h; rfl

/-- `DeltaEMAlgHom` morphisms are monotone. -/
instance instOrderHomClass : OrderHomClass (DeltaEMAlgHom ε₁ ε₂) A B where
  map_rel f _ _ h := f.monotone' h

/-- `DeltaEMAlgHom` morphisms preserve $\bot$. -/
instance instBotHomClass : BotHomClass (DeltaEMAlgHom ε₁ ε₂) A B where
  map_bot f := f.map_bot'

/-- Extensionality for `DeltaEMAlgHom`. -/
@[ext]
theorem ext {f g : DeltaEMAlgHom ε₁ ε₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Monotonicity of a `DeltaEMAlgHom`. -/
theorem monotone (f : DeltaEMAlgHom ε₁ ε₂) : Monotone f := f.monotone'

/-- Strictness of a `DeltaEMAlgHom`. -/
@[grind =]
theorem map_bot (f : DeltaEMAlgHom ε₁ ε₂) : f ⊥ = ⊥ := f.map_bot'

/-- Commutation of a `DeltaEMAlgHom` with the evaluation maps. -/
@[simp, grind =]
theorem map_eval (f : DeltaEMAlgHom ε₁ ε₂) (t : Δ.Obj A) :
    f (ε₁.eval t) = ε₂.eval (Δ.map f t) := f.map_eval' t

/-- Underlying Eilenberg–Moore morphism `ε₁.toEMAlgebra ⟶ ε₂.toEMAlgebra`. -/
def toEMHom (h : DeltaEMAlgHom ε₁ ε₂) : ε₁.toEMAlgebra ⟶ ε₂.toEMAlgebra where
  f := (↾(h : A → B) : A ⟶ B)
  h := by ext1; ext1; funext t; exact (h.map_eval t).symm

/-- Identity morphism of $\Delta$-algebras. -/
def id (ε : DeltaEMAlg Δ A) : DeltaEMAlgHom ε ε where
  toOrderHom := OrderHom.id
  map_bot' := rfl
  map_eval' t := by
    have hid : Δ.map (_root_.id : A → A) t = t := Subtype.ext (Coterm.map_id t.1)
    change ε.eval t = ε.eval (Δ.map _root_.id t); rw [hid]

/-- Application lemma for `DeltaEMAlgHom.id`. -/
@[simp, grind =]
theorem id_apply (ε : DeltaEMAlg Δ A) (a : A) : id ε a = a := rfl

/-- Composition of morphisms of $\Delta$-algebras. -/
def comp (g : DeltaEMAlgHom ε₂ ε₃) (f : DeltaEMAlgHom ε₁ ε₂) : DeltaEMAlgHom ε₁ ε₃ where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_bot' := by change g (f ⊥) = ⊥; simp
  map_eval' t := by
    change g (f (ε₁.eval t)) = ε₃.eval (Δ.map (g ∘ f) t)
    have hcomp : Δ.map (g ∘ f) t = Δ.map g (Δ.map f t) :=
      Subtype.ext (Coterm.map_comp f g t.1).symm
    rw [f.map_eval, g.map_eval, hcomp]

/-- Application lemma for `DeltaEMAlgHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : DeltaEMAlgHom ε₂ ε₃) (f : DeltaEMAlgHom ε₁ ε₂) (a : A) :
    (g.comp f) a = g (f a) := rfl

/-- Left identity law for `DeltaEMAlgHom.comp`. -/
@[simp]
theorem id_comp (f : DeltaEMAlgHom ε₁ ε₂) : (id ε₂).comp f = f := by ext; rfl

/-- Right identity law for `DeltaEMAlgHom.comp`. -/
@[simp]
theorem comp_id (f : DeltaEMAlgHom ε₁ ε₂) : f.comp (id ε₁) = f := by ext; rfl

/-- Associativity of `DeltaEMAlgHom.comp`. -/
theorem comp_assoc {D : Type u} [PartialOrder D] [OrderBot D] {ε₄ : DeltaEMAlg Δ D}
    (k : DeltaEMAlgHom ε₃ ε₄) (g : DeltaEMAlgHom ε₂ ε₃) (f : DeltaEMAlgHom ε₁ ε₂) :
    (k.comp g).comp f = k.comp (g.comp f) := by ext; rfl

/-- Equivalence between `DeltaEMAlgHom ε₁ ε₂` and `DeltaRegularHom` on the induced
$\Delta$-regular algebra structures. -/
def equivDeltaRegularHomInduced (ε₁ : DeltaEMAlg Δ A) (ε₂ : DeltaEMAlg Δ B) :
    DeltaEMAlgHom ε₁ ε₂ ≃
      @DeltaRegularHom Sig Δ A B ε₁.toOrderedAlgebra ε₂.toOrderedAlgebra
        ε₁.isDeltaRegularAlgebra ε₂.isDeltaRegularAlgebra := by
  let _ : OrderedAlgebra Sig A := ε₁.toOrderedAlgebra
  let _ : OrderedAlgebra Sig B := ε₂.toOrderedAlgebra
  let _ : IsDeltaRegularAlgebra Δ A := ε₁.isDeltaRegularAlgebra
  let _ : IsDeltaRegularAlgebra Δ B := ε₂.isDeltaRegularAlgebra
  exact
    { toFun := fun h ↦
        { toOrderHom := h.toOrderHom
          map_bot' := h.map_bot'
          map_deltaEval' := fun t ↦ by
            rw [ε₁.deltaEval_eq t, ε₂.deltaEval_eq (Δ.map h.toFun t)]
            exact h.map_eval' t }
      invFun := fun h ↦
        { toOrderHom := h.toOrderHom
          map_bot' := h.map_bot'
          map_eval' := fun t ↦ by
            rw [← ε₁.deltaEval_eq t, ← ε₂.deltaEval_eq (Δ.map h.toFun t)]
            exact h.map_deltaEval' t }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

/-- Application lemma for `DeltaEMAlgHom.equivDeltaRegularHomInduced`. -/
@[simp, grind =]
theorem equivDeltaRegularHomInduced_apply (ε₁ : DeltaEMAlg Δ A) (ε₂ : DeltaEMAlg Δ B)
    (h : DeltaEMAlgHom ε₁ ε₂) (a : A) :
    equivDeltaRegularHomInduced ε₁ ε₂ h a = h a := rfl

/-- Inverse application lemma for `DeltaEMAlgHom.equivDeltaRegularHomInduced`. -/
@[simp, grind =]
theorem equivDeltaRegularHomInduced_symm_apply (ε₁ : DeltaEMAlg Δ A) (ε₂ : DeltaEMAlg Δ B)
    (h : @DeltaRegularHom Sig Δ A B ε₁.toOrderedAlgebra ε₂.toOrderedAlgebra
      ε₁.isDeltaRegularAlgebra ε₂.isDeltaRegularAlgebra) (a : A) :
    (equivDeltaRegularHomInduced ε₁ ε₂).symm h a = h a := rfl

/-- Equivalence between `DeltaEMAlgHom` on `ofDeltaRegular` structures and `DeltaRegularHom`. -/
def equivDeltaRegularHom (Δ : QuasiRegularFamily Sig) (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] :
    DeltaEMAlgHom (DeltaEMAlg.ofDeltaRegular Δ A) (DeltaEMAlg.ofDeltaRegular Δ B) ≃
      DeltaRegularHom Δ A B where
  toFun h := ⟨h.toOrderHom, h.map_bot', h.map_eval'⟩
  invFun h := ⟨h.toOrderHom, h.map_bot', h.map_deltaEval'⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Application lemma for `DeltaEMAlgHom.equivDeltaRegularHom`. -/
@[simp, grind =]
theorem equivDeltaRegularHom_apply (Δ : QuasiRegularFamily Sig) {A B : Type u}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]
    (h : DeltaEMAlgHom (DeltaEMAlg.ofDeltaRegular Δ A) (DeltaEMAlg.ofDeltaRegular Δ B)) (a : A) :
    equivDeltaRegularHom Δ A B h a = h a := rfl

/-- Inverse application lemma for `DeltaEMAlgHom.equivDeltaRegularHom`. -/
@[simp, grind =]
theorem equivDeltaRegularHom_symm_apply (Δ : QuasiRegularFamily Sig) {A B : Type u}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]
    (h : DeltaRegularHom Δ A B) (a : A) :
    (equivDeltaRegularHom Δ A B).symm h a = h a := rfl

end DeltaEMAlgHom

/-- Bijection between `DeltaRegularHom Δ A B` and strict $\Delta$-continuous ordered algebra
morphisms $A \to B$. -/
def DeltaRegularHom.equivDeltaContinuousHom (Δ : QuasiRegularFamily Sig) (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] :
    DeltaRegularHom Δ A B ≃
      { h : OrderedAlgebraHom Sig A B //
          ∀ ⦃D : Set A⦄, IsDeltaSet Δ A D → ∀ ⦃u : A⦄, IsLUB D u → IsLUB (h '' D) (h u) } where
  toFun h := ⟨h.toOrderedAlgebraHom, fun _ hD _ hu ↦ h.map_isLUB_deltaSet hD hu⟩
  invFun p := DeltaRegularHom.ofOrderedAlgebraHom p.1 p.2
  left_inv _ := by ext; rfl
  right_inv _ := by apply Subtype.ext; ext; rfl

/-- Application lemma for `DeltaRegularHom.equivDeltaContinuousHom`. -/
@[simp, grind =]
theorem DeltaRegularHom.equivDeltaContinuousHom_apply (Δ : QuasiRegularFamily Sig) {A B : Type u}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]
    (h : DeltaRegularHom Δ A B) (a : A) :
    (DeltaRegularHom.equivDeltaContinuousHom Δ A B h).1 a = h a := rfl

/-- Bijection between `DeltaEMAlgHom` on `ofDeltaRegular` structures and strict $\Delta$-continuous
ordered algebra morphisms $A \to B$. -/
def DeltaEMAlgHom.equivDeltaContinuousHom (Δ : QuasiRegularFamily Sig) (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] :
    DeltaEMAlgHom (DeltaEMAlg.ofDeltaRegular Δ A) (DeltaEMAlg.ofDeltaRegular Δ B) ≃
      { h : OrderedAlgebraHom Sig A B //
          ∀ ⦃D : Set A⦄, IsDeltaSet Δ A D → ∀ ⦃u : A⦄, IsLUB D u → IsLUB (h '' D) (h u) } :=
  (DeltaEMAlgHom.equivDeltaRegularHom Δ A B).trans
    (DeltaRegularHom.equivDeltaContinuousHom Δ A B)

/-- Application lemma for `DeltaEMAlgHom.equivDeltaContinuousHom`. -/
@[simp, grind =]
theorem DeltaEMAlgHom.equivDeltaContinuousHom_apply (Δ : QuasiRegularFamily Sig) {A B : Type u}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]
    (h : DeltaEMAlgHom (DeltaEMAlg.ofDeltaRegular Δ A) (DeltaEMAlg.ofDeltaRegular Δ B)) (a : A) :
    (DeltaEMAlgHom.equivDeltaContinuousHom Δ A B h).1 a = h a := rfl

/-- The image of a $\Delta$-set under a `DeltaEMAlgHom` is a $\Delta$-set in the codomain
(`thm:Delalg2`). -/
theorem DeltaEMAlgHom.isDeltaSet_image {Δ : QuasiRegularFamily Sig} {A B : Type u}
    [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B]
    {ε₁ : DeltaEMAlg Δ A} {ε₂ : DeltaEMAlg Δ B} (h : DeltaEMAlgHom ε₁ ε₂)
    {D : Set A} (hD : @IsDeltaSet Sig Δ A ε₁.toOrderedAlgebra D) :
    @IsDeltaSet Sig Δ B ε₂.toOrderedAlgebra (h '' D) := by
  let _ : OrderedAlgebra Sig A := ε₁.toOrderedAlgebra
  let _ : OrderedAlgebra Sig B := ε₂.toOrderedAlgebra
  let _ : IsDeltaRegularAlgebra Δ A := ε₁.isDeltaRegularAlgebra
  let _ : IsDeltaRegularAlgebra Δ B := ε₂.isDeltaRegularAlgebra
  exact (DeltaEMAlgHom.equivDeltaRegularHomInduced ε₁ ε₂ h).isDeltaSet_image hD

/-- Every `DeltaEMAlgHom` preserves least upper bounds of $\Delta$-sets (`thm:Delalg2`). -/
theorem DeltaEMAlgHom.map_isLUB_deltaSet {Δ : QuasiRegularFamily Sig} {A B : Type u}
    [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B]
    {ε₁ : DeltaEMAlg Δ A} {ε₂ : DeltaEMAlg Δ B} (h : DeltaEMAlgHom ε₁ ε₂)
    {D : Set A} (hD : @IsDeltaSet Sig Δ A ε₁.toOrderedAlgebra D) {u : A} (hu : IsLUB D u) :
    IsLUB (h '' D) (h u) := by
  let _ : OrderedAlgebra Sig A := ε₁.toOrderedAlgebra
  let _ : OrderedAlgebra Sig B := ε₂.toOrderedAlgebra
  let _ : IsDeltaRegularAlgebra Δ A := ε₁.isDeltaRegularAlgebra
  let _ : IsDeltaRegularAlgebra Δ B := ε₂.isDeltaRegularAlgebra
  exact (DeltaEMAlgHom.equivDeltaRegularHomInduced ε₁ ε₂ h).map_isLUB_deltaSet hD hu

end DeltaEMAlgMorphisms

section NonVacuity

/-- Standing-hypothesis non-vacuity witness for the equivalence between Eilenberg–Moore
$\Delta$-algebras and $\Delta$-regular ordered algebras, instantiated on the nontrivial regular
coterm algebra `(QuasiRegularFamily.regular ⟨fun _ ↦ Unit⟩).Obj Bool`. -/
theorem deltaEMAlg_equiv_nonvacuous :
    let Δ : QuasiRegularFamily ⟨fun _ ↦ Unit⟩ := QuasiRegularFamily.regular ⟨fun _ ↦ Unit⟩
    let _ : OrderBot (Δ.Obj Bool) := OrderedAlgebra.toOrderBot (Sig := ⟨fun _ ↦ Unit⟩)
    let _ : IsDeltaRegularAlgebra Δ (Δ.Obj Bool) := Δ.instIsDeltaRegularAlgebraObj Bool
    Nontrivial (Δ.Obj Bool) ∧
      ∃ (ε : DeltaEMAlg Δ (Δ.Obj Bool)) (h : DeltaEMAlgHom ε ε),
        (deltaEMAlgEquivDeltaRegular Δ (Δ.Obj Bool)).symm
            (deltaEMAlgEquivDeltaRegular Δ (Δ.Obj Bool) ε) = ε ∧
        (DeltaEMAlgHom.equivDeltaRegularHom Δ (Δ.Obj Bool) (Δ.Obj Bool)).symm
            (DeltaEMAlgHom.equivDeltaRegularHom Δ (Δ.Obj Bool) (Δ.Obj Bool)
              (DeltaEMAlgHom.id (DeltaEMAlg.ofDeltaRegular Δ (Δ.Obj Bool)))) =
          DeltaEMAlgHom.id (DeltaEMAlg.ofDeltaRegular Δ (Δ.Obj Bool)) ∧
        h (Δ.var true) ≠ h (Δ.var false) := by
  intro Δ _ _
  have hne : Δ.var true ≠ Δ.var false := fun h ↦ by
    have hv := congrArg (fun t : Δ.Obj Bool ↦ t.1.label []) h
    simp [QuasiRegularFamily.coe_var] at hv
  let ε : DeltaEMAlg Δ (Δ.Obj Bool) := DeltaEMAlg.ofDeltaRegular Δ (Δ.Obj Bool)
  exact ⟨⟨⟨Δ.var true, Δ.var false, hne⟩⟩, ε, DeltaEMAlgHom.id ε,
    (deltaEMAlgEquivDeltaRegular Δ (Δ.Obj Bool)).symm_apply_apply ε,
    (DeltaEMAlgHom.equivDeltaRegularHom Δ (Δ.Obj Bool) (Δ.Obj Bool)).symm_apply_apply _, hne⟩

end NonVacuity

end Papers.arxiv_1612_02106
