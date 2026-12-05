module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.QuasiRegular

/-!
# Canonical Eilenberg–Moore Δ-Algebra Structure and Δ-Algebra Morphisms

This module formalizes the middle portion of Section 4 of Zoltán Ésik and Dexter Kozen, "On Free
$\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`): the canonical
Eilenberg–Moore $\Delta$-algebra structure map $\varepsilon_A : \Delta A \to A$ on every
$\Delta$-regular algebra (Theorem 4.5), its uniqueness and determination
by term operations $t_\omega^A$, morphisms and isomorphisms of $\Delta$-algebras (Theorem 4.7),
and the instantiation $\Delta = \mathsf{FT}$
(`QuasiRegularFamily.partialTerm`). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `deltaEval`, `isLUB_deltaEval`, `deltaEval_eq_of_isLUB`, `deltaEval_mono`, `deltaEval_op`,
  `deltaEval_join`, `deltaEval_mu`, `deltaEMAlgebra`, `eq_deltaEval_of_isLUB_finApproxEval`,
  `omegaTermEval`, `deltaEval_eq_omegaTermEval`: canonical Eilenberg–Moore $\Delta$-algebra
  structure map $\varepsilon_A : \Delta A \to A$ (`thm:Delalg1`).
- `deltaEvalHom`, `DeltaRegularHom`, `DeltaRegularHom.isDeltaSet_image`,
  `DeltaRegularHom.map_isLUB_deltaSet`, `deltaEvalDeltaHom`, `DeltaRegularIso`: $\Delta$-algebra
  morphisms, preservation of $\Delta$-sets and their suprema (`thm:Delalg2`), and isomorphisms.
- `instIsDeltaRegularAlgebraPartialTerm`,
  `DeltaRegularHom.partialTermEquivOrderedAlgebraHom`: equivalence between $\mathsf{FT}$-regular
  algebras/morphisms and arbitrary ordered $\Sigma$-algebras/morphisms.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`, Section 4):
- Theorem 4.5 (`\label{thm:Delalg1}`, `\eqref{eq:EMdef}`, `\eqref{eq:EM}`, lines 338–428):
  `deltaEval`, `deltaEval_join`, `deltaEval_mu`, `deltaEMAlgebra`,
  `eq_deltaEval_of_isLUB_finApproxEval`, `omegaTermEval`, `deltaEval_eq_omegaTermEval`.
- Definition 4.6, Theorem 4.7, and Example 4.8 (lines 430–482):
  `deltaEvalHom`, `DeltaRegularHom`, `DeltaRegularHom.isDeltaSet_image`,
  `DeltaRegularHom.map_isLUB_deltaSet`, `deltaEvalDeltaHom`, `DeltaRegularIso`,
  `instIsDeltaRegularAlgebraPartialTerm`, `DeltaRegularHom.partialTermEquivOrderedAlgebraHom`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u

/-! #### Theorem 4.5 (`thm:Delalg1`): Canonical Eilenberg–Moore $\Delta$-Algebra Structure -/

section DeltaEvalTheory
variable {Sig : RankedAlphabet.{u}} {A : Type u} [OrderedAlgebra Sig A]

/-- Extended structure map $\varepsilon_A : \Delta A \to A$ of a $\Delta$-regular algebra $A$. -/
noncomputable def deltaEval (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (t : Δ.Obj A) : A :=
  (IsDeltaRegularAlgebra.exists_isLUB_deltaSet (isDeltaSet_finApproxEval t.2)).choose
/-- Definitional equation for `deltaEval`. -/
theorem deltaEval_def (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A] (t : Δ.Obj A) :
    deltaEval Δ t =
      (IsDeltaRegularAlgebra.exists_isLUB_deltaSet (isDeltaSet_finApproxEval t.2)).choose := rfl
/-- `deltaEval Δ t` is the least upper bound of `Coterm.finApproxEval A t.1`. -/
theorem isLUB_deltaEval (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A] (t : Δ.Obj A) :
    IsLUB (Coterm.finApproxEval A t.1) (deltaEval Δ t) :=
  (IsDeltaRegularAlgebra.exists_isLUB_deltaSet (isDeltaSet_finApproxEval t.2)).choose_spec
/-- Uniqueness characterization of `deltaEval Δ t` via `IsLUB`. -/
theorem deltaEval_eq_of_isLUB {Δ : QuasiRegularFamily Sig} [IsDeltaRegularAlgebra Δ A]
    {t : Δ.Obj A} {u : A} (hu : IsLUB (Coterm.finApproxEval A t.1) u) : deltaEval Δ t = u :=
  (isLUB_deltaEval Δ t).unique hu
@[simp, grind =] theorem deltaEval_toCoterm (Δ : QuasiRegularFamily Sig)
    [IsDeltaRegularAlgebra Δ A] (s : PartialTerm Sig A) :
    deltaEval Δ ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ = s.eval _root_.id :=
  deltaEval_eq_of_isLUB (Coterm.isLUB_finApproxEval_toCoterm s)
@[simp, grind =] theorem deltaEval_bot (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A] :
    deltaEval Δ (⊥ : Δ.Obj A) = ⊥ := deltaEval_toCoterm Δ .bot
@[simp, grind =] theorem deltaEval_var (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (a : A) : deltaEval Δ (Δ.var a) = a := deltaEval_toCoterm Δ (.var a)
/-- `deltaEval Δ` is monotone. -/
theorem deltaEval_mono (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A] :
    Monotone (deltaEval Δ (A := A)) := fun t₁ t₂ h ↦
  (isLUB_deltaEval Δ t₁).2 fun _ ha ↦ (isLUB_deltaEval Δ t₂).1 (Coterm.finApproxEval_mono h ha)

private theorem isLUB_insert_bot_iff {P : Type*} [PartialOrder P] [OrderBot P] {S : Set P}
    {u : P} : IsLUB (insert ⊥ S) u ↔ IsLUB S u := by
  have hub : upperBounds (insert ⊥ S) = upperBounds S := by ext x; simp [upperBounds, bot_le]
  simp [IsLUB, hub]

@[simp, grind =] theorem deltaEval_op (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    {n : ℕ} (f : Sig.ops n) (a : Fin n → Δ.Obj A) :
    deltaEval Δ (OrderedAlgebra.op f a) = OrderedAlgebra.op f (fun i ↦ deltaEval Δ (a i)) := by
  let S : Set A := { y | ∃ x : Fin n → A,
    (∀ i, x i ∈ Coterm.finApproxEval A (a i).1) ∧ y = OrderedAlgebra.op f x }
  have hS_lub : IsLUB S (OrderedAlgebra.op f (fun i ↦ deltaEval Δ (a i))) :=
    IsDeltaRegularAlgebra.map_op_isLUB_deltaSet f (fun i ↦ Coterm.finApproxEval A (a i).1)
      (fun i ↦ isDeltaSet_finApproxEval (a i).2) _ (fun i ↦ isLUB_deltaEval Δ (a i))
  have hset : Coterm.finApproxEval A (OrderedAlgebra.op f a : Δ.Obj A).1 = insert ⊥ S := by
    ext y; simp only [OrderedSubalgebra.coe_op, Coterm.op_eq_op, Coterm.mem_finApproxEval,
      Coterm.finApprox_op_iff, Set.mem_insert_iff, S, Set.mem_ofPred_eq]; constructor
    · rintro ⟨s, hs_bot | ⟨args', hs, hargs⟩, rfl⟩
      · have hs' := PartialTerm.toCoterm_inj.mp (hs_bot.trans PartialTerm.toCoterm_bot.symm)
        exact Or.inl (by simp [hs'])
      · choose b hb using fun i ↦ PartialTerm.exists_toCoterm_eq_of_isFinite (hargs i).1
        have hseq : s = .op f b := PartialTerm.toCoterm_inj.mp <|
          hs.trans (by simp [PartialTerm.toCoterm_op, hb])
        subst hseq; exact Or.inr ⟨fun i ↦ (b i).eval _root_.id,
          fun i ↦ ⟨b i, by simpa [hb i] using hargs i, rfl⟩, rfl⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨.bot, Or.inl rfl, rfl⟩
      · choose b hb hbx using hx
        exact ⟨.op f b, Or.inr ⟨fun i ↦ PartialTerm.toCoterm (b i), rfl, hb⟩, by simp [← hbx]⟩
  exact deltaEval_eq_of_isLUB (hset ▸ isLUB_insert_bot_iff.mpr hS_lub)

private theorem deltaEval_toCoterm_bind (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    {X : Type u} (S : PartialTerm Sig X) (σ : X → Δ.Obj A) :
    deltaEval Δ (Δ.bind ⟨PartialTerm.toCoterm S, Δ.toCoterm_mem S⟩ σ) =
      S.eval (fun x ↦ deltaEval Δ (σ x)) := by
  induction S with
  | bot =>
    have hb : Δ.bind ⟨PartialTerm.toCoterm (.bot : PartialTerm Sig X), Δ.toCoterm_mem .bot⟩ σ =
        ⊥ := Subtype.ext (Coterm.bind_bot _)
    rw [hb, deltaEval_bot, PartialTerm.eval_bot]
  | var x =>
    have hv : Δ.bind ⟨PartialTerm.toCoterm (.var x), Δ.toCoterm_mem (.var x)⟩ σ = σ x :=
      Subtype.ext (Coterm.bind_var x _)
    rw [hv, PartialTerm.eval_var]
  | op f args ih =>
    have hop : Δ.bind ⟨PartialTerm.toCoterm (.op f args), Δ.toCoterm_mem (.op f args)⟩ σ =
        OrderedAlgebra.op f (fun i ↦
          Δ.bind ⟨PartialTerm.toCoterm (args i), Δ.toCoterm_mem (args i)⟩ σ) := by
      apply Subtype.ext
      change (Coterm.op f (fun i ↦ PartialTerm.toCoterm (args i))).bind (fun x ↦ (σ x).1) =
        Coterm.op f (fun i ↦ (PartialTerm.toCoterm (args i)).bind (fun x ↦ (σ x).1))
      exact Coterm.bind_op f _ _
    rw [hop, deltaEval_op, PartialTerm.eval_op]; congr 1; funext i; exact ih i

/-- Eilenberg–Moore associativity law (`\eqref{eq:EM}`, Theorem 4.5 `thm:Delalg1`) for
`deltaEval Δ`. -/
theorem deltaEval_join (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (T : Δ.Obj (Δ.Obj A)) :
    deltaEval Δ (Δ.join T) = deltaEval Δ (Δ.map (deltaEval Δ) T) := by
  apply le_antisymm
  · refine (isLUB_deltaEval Δ (Δ.join T)).2 ?_; rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s₀, τ', hs₀, hτ', hle⟩ := Coterm.exists_le_bind_of_finApprox hr
    obtain ⟨S, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hs₀.1
    have hr_fin : (PartialTerm.toCoterm r).FinApprox
        (Δ.bind ⟨PartialTerm.toCoterm S, Δ.toCoterm_mem S⟩ (fun x ↦ x)).1 :=
      ⟨PartialTerm.isFinite_toCoterm r, hle.trans (Coterm.bind_mono le_rfl fun x ↦ (hτ' x).2)⟩
    have h1 : r.eval _root_.id ≤ S.eval (fun x ↦ deltaEval Δ x) := by
      rw [← deltaEval_toCoterm_bind Δ S (fun x ↦ x)]
      exact (isLUB_deltaEval Δ _).1 ⟨r, hr_fin, rfl⟩
    have hev : S.eval (fun x ↦ deltaEval Δ x) = (S.map (deltaEval Δ)).eval _root_.id := by
      rw [PartialTerm.eval_map]; rfl
    refine h1.trans
      (hev ▸ (isLUB_deltaEval Δ (Δ.map (deltaEval Δ) T)).1 ⟨S.map (deltaEval Δ), ?_, rfl⟩)
    rw [PartialTerm.toCoterm_map]
    exact ⟨(Coterm.isFinite_map_iff _ _).mpr (PartialTerm.isFinite_toCoterm S),
      Coterm.map_mono _ hs₀.2⟩
  · refine (isLUB_deltaEval Δ (Δ.map (deltaEval Δ) T)).2 ?_; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s₀, hs₀, hs₀_map⟩ := Coterm.finApprox_map_iff.mp hu
    obtain ⟨S, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hs₀.1
    have hu_eq : u = S.map (deltaEval Δ) :=
      PartialTerm.toCoterm_inj.mp (hs₀_map.symm.trans (PartialTerm.toCoterm_map _ S).symm)
    rw [hu_eq, PartialTerm.eval_map _root_.id (deltaEval Δ) S]
    change S.eval (fun x ↦ deltaEval Δ x) ≤ deltaEval Δ (Δ.join T)
    rw [← deltaEval_toCoterm_bind Δ S (fun x ↦ x)]
    exact deltaEval_mono Δ (Coterm.bind_mono hs₀.2 fun _ ↦ le_rfl)

/-- Categorical Eilenberg–Moore associativity law for `Δ.toMonad` and `deltaEval Δ`. -/
theorem deltaEval_mu (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (T : Δ.Obj (Δ.Obj A)) :
    deltaEval Δ (dsimp% Δ.toMonad.μ.app A T) =
      deltaEval Δ (dsimp% Δ.toMonad.map (↾(deltaEval Δ : Δ.Obj A → A) : Δ.Obj A ⟶ A) T) :=
  deltaEval_join Δ T

@[simp, grind =] theorem deltaEval_eq_evalHom (Δ : QuasiRegularFamily Sig)
    [IsOmegaContinuousAlgebra Sig A] (t : Δ.Obj A) :
    deltaEval Δ t = Coterm.evalHom (Sig := Sig) _root_.id t.1 :=
  deltaEval_eq_of_isLUB (Coterm.isLUB_evalHom _root_.id t.1)

/-- Uniqueness of `deltaEval Δ`: any map extending `PartialTerm.eval id` that preserves suprema of
finite-approximation sets equals `deltaEval Δ` (Theorem 4.5 `thm:Delalg1`, lines 380–384). -/
theorem eq_deltaEval_of_isLUB_finApproxEval {Δ : QuasiRegularFamily Sig}
    [IsDeltaRegularAlgebra Δ A] (β : Δ.Obj A → A)
    (hfin : ∀ s : PartialTerm Sig A, β ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ =
      s.eval _root_.id)
    (hlub : ∀ t : Δ.Obj A, IsLUB
      ((fun s : PartialTerm Sig A ↦ β ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩) ''
        { s | (PartialTerm.toCoterm s).FinApprox t.1 }) (β t)) :
    β = deltaEval Δ := by
  funext t; refine (deltaEval_eq_of_isLUB ?_).symm
  have ht := hlub t
  have hset : ((fun s : PartialTerm Sig A ↦ β ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩) ''
      { s | (PartialTerm.toCoterm s).FinApprox t.1 }) = Coterm.finApproxEval A t.1 := by
    ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, hfin, Coterm.mem_finApproxEval]
    exact ⟨fun ⟨s, hs, ha⟩ ↦ ⟨s, hs, ha.symm⟩, fun ⟨s, hs, ha⟩ ↦ ⟨s, hs, ha.symm⟩⟩
  rwa [hset] at ht

/-- Term operation $t_\omega^A : A^{X_\omega} \to A$ induced by `t_ω : Δ.Obj (ULift.{u} ℕ)`. -/
noncomputable def omegaTermEval (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (t_ω : Δ.Obj (ULift.{u} ℕ)) (ρ : ULift.{u} ℕ → A) : A := deltaEval Δ (Δ.map ρ t_ω)
/-- Definitional equation for `omegaTermEval`. -/
theorem omegaTermEval_def (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (t_ω : Δ.Obj (ULift.{u} ℕ)) (ρ : ULift.{u} ℕ → A) :
    omegaTermEval Δ t_ω ρ = deltaEval Δ (Δ.map ρ t_ω) := rfl
/-- Every evaluation `deltaEval Δ t` is determined by evaluating a term in `Δ.Obj (ULift.{u} ℕ)`.
-/
theorem deltaEval_eq_omegaTermEval (Δ : QuasiRegularFamily Sig) [IsDeltaRegularAlgebra Δ A]
    (t : Δ.Obj A) :
    ∃ (t_ω : Δ.Obj (ULift.{u} ℕ)) (ρ : ULift.{u} ℕ → A),
      Δ.map ρ t_ω = t ∧ deltaEval Δ t = omegaTermEval Δ t_ω ρ :=
  let ⟨t_ω, ρ, hmap⟩ := Δ.exists_omega_map_eq t; ⟨t_ω, ρ, hmap, by rw [omegaTermEval_def, hmap]⟩
end DeltaEvalTheory

section BundledDeltaEval
variable {Sig : RankedAlphabet.{u}}
/-- `deltaEval Δ` bundled as an ordered algebra morphism $\Delta A \to A$. -/
noncomputable def deltaEvalHom (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] : OrderedAlgebraHom Sig (Δ.Obj A) A where
  toOrderHom := ⟨deltaEval Δ, deltaEval_mono Δ⟩
  map_bot' := deltaEval_bot Δ; map_op' := deltaEval_op Δ
@[simp, grind =] theorem deltaEvalHom_apply (Δ : QuasiRegularFamily Sig) {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] (t : Δ.Obj A) :
    deltaEvalHom Δ A t = deltaEval Δ t := rfl
/-- Every $\Delta$-regular algebra $A$ equipped with `deltaEval Δ` forms an Eilenberg–Moore algebra
for `Δ.toMonad` (Theorem 4.5 `thm:Delalg1`). -/
noncomputable def deltaEMAlgebra (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] : Δ.toMonad.Algebra where
  A := A; a := (↾(deltaEval Δ : Δ.Obj A → A) : Δ.Obj A ⟶ A)
  unit := by ext1; ext1; funext (a : A); exact deltaEval_var Δ a
  assoc := by ext1; ext1; funext (T : Δ.Obj (Δ.Obj A)); exact deltaEval_join Δ T
@[simp, grind =] theorem deltaEval_obj (Δ : QuasiRegularFamily Sig) {X : Type u}
    (T : Δ.Obj (Δ.Obj X)) : deltaEval Δ T = Δ.join T :=
  deltaEval_eq_of_isLUB (Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval T))
end BundledDeltaEval

/-! #### Morphisms of $\Delta$-Algebras and Theorem 4.7 (`thm:Delalg2`) -/

section Morphisms
variable {Sig : RankedAlphabet.{u}}

/-- A morphism of $\Delta$-algebras $(A, \varepsilon_A) \to (B, \varepsilon_B)$ is a strict
monotone map commuting with `deltaEval Δ`. -/
structure DeltaRegularHom (Δ : QuasiRegularFamily Sig) (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] extends OrderHom A B where
  /-- Preservation of $\bot$. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Commutation with `deltaEval Δ`. -/
  map_deltaEval' : ∀ (t : Δ.Obj A), toFun (deltaEval Δ t) = deltaEval Δ (Δ.map toFun t)

namespace DeltaRegularHom
variable {Δ : QuasiRegularFamily Sig} {A B C : Type u}
  [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [OrderedAlgebra Sig C]
  [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] [IsDeltaRegularAlgebra Δ C]

/-- Function coercion for $\Delta$-algebra morphisms. -/
instance instFunLike : FunLike (DeltaRegularHom Δ A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₀ _ _ => cases g with | mk g₀ _ _ => cases f₀; cases g₀; cases h; rfl
/-- $\Delta$-algebra morphisms are monotone. -/
instance instOrderHomClass : OrderHomClass (DeltaRegularHom Δ A B) A B where
  map_rel f _ _ h := f.monotone' h
/-- $\Delta$-algebra morphisms preserve $\bot$. -/
instance instBotHomClass : BotHomClass (DeltaRegularHom Δ A B) A B where
  map_bot f := f.map_bot'
@[ext] theorem ext {f g : DeltaRegularHom Δ A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Monotonicity of a $\Delta$-algebra morphism. -/
theorem monotone (f : DeltaRegularHom Δ A B) : Monotone f := f.monotone'
/-- Preservation of $\bot$ by a $\Delta$-algebra morphism. -/
@[grind =] theorem map_bot (f : DeltaRegularHom Δ A B) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_deltaEval (f : DeltaRegularHom Δ A B) (t : Δ.Obj A) :
    f (deltaEval Δ t) = deltaEval Δ (Δ.map f t) := f.map_deltaEval' t

/-- Every $\Delta$-algebra morphism is an `OrderedAlgebraHom`. -/
def toOrderedAlgebraHom (h : DeltaRegularHom Δ A B) : OrderedAlgebraHom Sig A B where
  toOrderHom := h.toOrderHom; map_bot' := h.map_bot'
  map_op' f a := by
    let t : Δ.Obj A := OrderedAlgebra.op f (fun i ↦ Δ.var (a i))
    have ht : deltaEval Δ t = OrderedAlgebra.op f a := by simp [t]
    have hmap : Δ.map h.toFun t = OrderedAlgebra.op f (fun i ↦ Δ.var (h.toFun (a i))) :=
      Subtype.ext (by simp [t])
    rw [← ht, h.map_deltaEval' t, hmap]; simp
@[simp, grind =] theorem coe_toOrderedAlgebraHom (h : DeltaRegularHom Δ A B) :
    (h.toOrderedAlgebraHom : A → B) = h := rfl
@[simp, grind =] theorem map_op (h : DeltaRegularHom Δ A B) {n : ℕ} (f : Sig.ops n)
    (a : Fin n → A) : h (OrderedAlgebra.op f a) = OrderedAlgebra.op f (fun i ↦ h (a i)) :=
  h.toOrderedAlgebraHom.map_op f a
/-- Underlying Eilenberg–Moore algebra morphism `(deltaEMAlgebra Δ A) ⟶ (deltaEMAlgebra Δ B)`. -/
noncomputable def toEMHom (h : DeltaRegularHom Δ A B) :
    deltaEMAlgebra Δ A ⟶ deltaEMAlgebra Δ B where
  f := (↾(h : A → B) : A ⟶ B); h := by ext1; ext1; funext t; exact (h.map_deltaEval t).symm

variable (Δ A) in
/-- Identity $\Delta$-algebra morphism. -/
def id : DeltaRegularHom Δ A A where
  toOrderHom := OrderHom.id; map_bot' := rfl
  map_deltaEval' t := by
    have hid : Δ.map (_root_.id : A → A) t = t := Subtype.ext (Coterm.map_id t.1)
    change deltaEval Δ t = deltaEval Δ (Δ.map _root_.id t); rw [hid]
@[simp, grind =] theorem id_apply (a : A) : id Δ A a = a := rfl
/-- Composition of $\Delta$-algebra morphisms. -/
def comp (g : DeltaRegularHom Δ B C) (f : DeltaRegularHom Δ A B) : DeltaRegularHom Δ A C where
  toOrderHom := g.toOrderHom.comp f.toOrderHom; map_bot' := by change g (f ⊥) = ⊥; simp
  map_deltaEval' t := by
    change g (f (deltaEval Δ t)) = deltaEval Δ (Δ.map (g ∘ f) t)
    have hcomp : Δ.map (g ∘ f) t = Δ.map g (Δ.map f t) :=
      Subtype.ext (Coterm.map_comp f g t.1).symm
    rw [f.map_deltaEval, g.map_deltaEval, hcomp]
@[simp, grind =] theorem comp_apply (g : DeltaRegularHom Δ B C) (f : DeltaRegularHom Δ A B)
    (a : A) : (g.comp f) a = g (f a) := rfl
@[simp] theorem id_comp (f : DeltaRegularHom Δ A B) : (id Δ B).comp f = f := by ext; rfl
@[simp] theorem comp_id (f : DeltaRegularHom Δ A B) : f.comp (id Δ A) = f := by ext; rfl
/-- Associativity of composition of $\Delta$-algebra morphisms. -/
theorem comp_assoc {D : Type u} [OrderedAlgebra Sig D] [IsDeltaRegularAlgebra Δ D]
    (k : DeltaRegularHom Δ C D) (g : DeltaRegularHom Δ B C) (f : DeltaRegularHom Δ A B) :
    (k.comp g).comp f = k.comp (g.comp f) := by ext; rfl

/-- **Theorem 4.7 (`thm:Delalg2`, part 1)**: the image of any $\Delta$-set under a $\Delta$-algebra
morphism is a $\Delta$-set. -/
theorem isDeltaSet_image (h : DeltaRegularHom Δ A B) {D : Set A} (hD : IsDeltaSet Δ A D) :
    IsDeltaSet Δ B (h '' D) :=
  let ⟨t, ht, hDt⟩ := hD
  ⟨t.map h, Δ.map_mem h ht, hDt ▸ Coterm.image_finApproxEval_eq h.toOrderedAlgebraHom t⟩

/-- **Theorem 4.7 (`thm:Delalg2`, part 2)**: every $\Delta$-algebra morphism preserves least upper
bounds of $\Delta$-sets. -/
theorem map_isLUB_deltaSet (h : DeltaRegularHom Δ A B) {D : Set A} (hD : IsDeltaSet Δ A D)
    {u : A} (hu : IsLUB D u) : IsLUB (h '' D) (h u) := by
  obtain ⟨t, ht, rfl⟩ := hD
  have hu_eq : u = deltaEval Δ ⟨t, ht⟩ := (deltaEval_eq_of_isLUB (Δ := Δ) hu).symm
  rw [hu_eq, h.map_deltaEval ⟨t, ht⟩]
  have hlub := isLUB_deltaEval Δ (Δ.map h ⟨t, ht⟩)
  have himg := Coterm.image_finApproxEval_eq h.toOrderedAlgebraHom t
  change ⇑h '' Coterm.finApproxEval A t = Coterm.finApproxEval B (Δ.map ⇑h ⟨t, ht⟩).1 at himg
  rwa [← himg] at hlub

/-- Construct a `DeltaRegularHom` from an `OrderedAlgebraHom` preserving suprema of $\Delta$-sets.
-/
def ofOrderedAlgebraHom (h : OrderedAlgebraHom Sig A B)
    (hlub : ∀ ⦃D : Set A⦄, IsDeltaSet Δ A D → ∀ ⦃u : A⦄, IsLUB D u → IsLUB (h '' D) (h u)) :
    DeltaRegularHom Δ A B where
  toOrderHom := h.toOrderHom; map_bot' := h.map_bot
  map_deltaEval' t := by
    have h1 := hlub (isDeltaSet_finApproxEval t.2) (isLUB_deltaEval Δ t)
    rw [Coterm.image_finApproxEval_eq h t.1] at h1
    exact (deltaEval_eq_of_isLUB (t := Δ.map h t) h1).symm
@[simp, grind =] theorem ofOrderedAlgebraHom_apply (h : OrderedAlgebraHom Sig A B)
    (hlub : ∀ ⦃D : Set A⦄, IsDeltaSet Δ A D → ∀ ⦃u : A⦄, IsLUB D u → IsLUB (h '' D) (h u))
    (a : A) : ofOrderedAlgebraHom h hlub a = h a := rfl
end DeltaRegularHom

/-- The structure map `deltaEval Δ : Δ.Obj A → A` as a $\Delta$-algebra morphism. -/
noncomputable def deltaEvalDeltaHom (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] : DeltaRegularHom Δ (Δ.Obj A) A where
  toOrderHom := ⟨deltaEval Δ, deltaEval_mono Δ⟩; map_bot' := deltaEval_bot Δ
  map_deltaEval' T := by rw [deltaEval_obj Δ T, deltaEval_join Δ T]
@[simp, grind =] theorem deltaEvalDeltaHom_apply (Δ : QuasiRegularFamily Sig) {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] (t : Δ.Obj A) :
    deltaEvalDeltaHom Δ A t = deltaEval Δ t := rfl

/-- An isomorphism of $\Delta$-algebras is an ordered algebra isomorphism between $\Delta$-regular
algebras (which automatically commutes with `deltaEval Δ`). -/
structure DeltaRegularIso (Δ : QuasiRegularFamily Sig) (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] extends OrderedAlgebraIso Sig A B

namespace DeltaRegularIso
variable {Δ : QuasiRegularFamily Sig} {A B C : Type u}
  [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [OrderedAlgebra Sig C]
  [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B] [IsDeltaRegularAlgebra Δ C]

/-- Equivalence coercion for $\Delta$-algebra isomorphisms. -/
instance instEquivLike : EquivLike (DeltaRegularIso Δ A B) A B where
  coe f := f.toOrderedAlgebraIso; inv f := f.toOrderedAlgebraIso.symm
  left_inv f := f.toOrderedAlgebraIso.symm_apply_apply
  right_inv f := f.toOrderedAlgebraIso.apply_symm_apply
  coe_injective' f g h₁ _ := by
    cases f with | mk f₀ => cases g with | mk g₀ =>
    have : f₀ = g₀ := DFunLike.coe_injective h₁; cases this; rfl
/-- $\Delta$-algebra isomorphisms are order isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (DeltaRegularIso Δ A B) A B where
  map_le_map_iff f _ _ := map_le_map_iff f.toOrderedAlgebraIso
@[ext] theorem ext {f g : DeltaRegularIso Δ A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Underlying `DeltaRegularHom` of a `DeltaRegularIso`. -/
def toDeltaRegularHom (f : DeltaRegularIso Δ A B) : DeltaRegularHom Δ A B :=
  DeltaRegularHom.ofOrderedAlgebraHom f.toOrderedAlgebraIso.toOrderedAlgebraHom fun D _ u hu ↦
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.monotone f (hu.1 hx), fun b hb ↦ by
      have hub : f.toOrderedAlgebraIso.symm b ∈ upperBounds D := fun x hx ↦
        (map_le_map_iff f.toOrderedAlgebraIso).mp (by simpa using hb ⟨x, hx, rfl⟩)
      simpa using OrderHomClass.monotone f.toOrderedAlgebraIso (hu.2 hub)⟩
@[simp, grind =] theorem toDeltaRegularHom_apply (f : DeltaRegularIso Δ A B) (a : A) :
    f.toDeltaRegularHom a = f a := rfl
@[simp, grind =] theorem map_deltaEval (f : DeltaRegularIso Δ A B) (t : Δ.Obj A) :
    f (deltaEval Δ t) = deltaEval Δ (Δ.map f t) := f.toDeltaRegularHom.map_deltaEval t
variable (Δ A) in
/-- Identity $\Delta$-algebra isomorphism. -/
def refl : DeltaRegularIso Δ A A := ⟨OrderedAlgebraIso.refl Sig A⟩
@[simp, grind =] theorem refl_apply (a : A) : refl Δ A a = a := rfl
/-- Inverse of a $\Delta$-algebra isomorphism. -/
def symm (f : DeltaRegularIso Δ A B) : DeltaRegularIso Δ B A := ⟨f.toOrderedAlgebraIso.symm⟩
@[simp, grind =] theorem symm_apply_apply (f : DeltaRegularIso Δ A B) (a : A) :
    f.symm (f a) = a := f.toOrderedAlgebraIso.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (f : DeltaRegularIso Δ A B) (b : B) :
    f (f.symm b) = b := f.toOrderedAlgebraIso.apply_symm_apply b
/-- Composition of $\Delta$-algebra isomorphisms. -/
def trans (f : DeltaRegularIso Δ A B) (g : DeltaRegularIso Δ B C) : DeltaRegularIso Δ A C :=
  ⟨f.toOrderedAlgebraIso.trans g.toOrderedAlgebraIso⟩
@[simp, grind =] theorem trans_apply (f : DeltaRegularIso Δ A B) (g : DeltaRegularIso Δ B C)
    (a : A) : (f.trans g) a = g (f a) := rfl
end DeltaRegularIso

/-- When $\Delta = \mathsf{FT}$ (`QuasiRegularFamily.partialTerm Sig`, Example 4.8, line 476),
every ordered $\Sigma$-algebra is a $\Delta$-regular algebra. -/
instance instIsDeltaRegularAlgebraPartialTerm (A : Type u) [OrderedAlgebra Sig A] :
    IsDeltaRegularAlgebra (QuasiRegularFamily.partialTerm Sig) A where
  exists_isLUB_deltaSet := by
    rintro _ ⟨t, ht, rfl⟩; obtain ⟨s, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite ht
    exact ⟨s.eval _root_.id, Coterm.isLUB_finApproxEval_toCoterm s⟩
  map_op_isLUB_deltaSet f D hD u hu := by
    have hmem : ∀ i, u i ∈ D i := fun i ↦ by
      obtain ⟨t, ht, hDi⟩ := hD i
      obtain ⟨s, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite ht
      have heq : u i = s.eval _root_.id :=
        (hDi ▸ hu i).unique (Coterm.isLUB_finApproxEval_toCoterm s)
      rw [heq, hDi]; exact ⟨s, PartialTerm.finApprox_toCoterm_iff.mpr le_rfl, rfl⟩
    exact ⟨fun _ ⟨a, ha, hy⟩ ↦ hy ▸ OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (ha i),
      fun _ hw ↦ hw ⟨u, hmem, rfl⟩⟩

/-- When $\Delta = \mathsf{FT}$ (Example 4.8), $\Delta$-algebra morphisms coincide with
`OrderedAlgebraHom`s. -/
def DeltaRegularHom.partialTermEquivOrderedAlgebraHom (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] :
    DeltaRegularHom (QuasiRegularFamily.partialTerm Sig) A B ≃ OrderedAlgebraHom Sig A B where
  toFun := DeltaRegularHom.toOrderedAlgebraHom
  invFun h := DeltaRegularHom.ofOrderedAlgebraHom h fun D hD u hu ↦ by
    obtain ⟨t, ht, rfl⟩ := hD; obtain ⟨s, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite ht
    have hu_eq : u = s.eval _root_.id := hu.unique (Coterm.isLUB_finApproxEval_toCoterm s)
    subst hu_eq
    refine ⟨?_, fun _ hw ↦ hw ⟨_, ⟨s, PartialTerm.finApprox_toCoterm_iff.mpr le_rfl, rfl⟩, rfl⟩⟩
    rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    exact h.monotone (PartialTerm.eval_mono _root_.id (PartialTerm.finApprox_toCoterm_iff.mp hs'))
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
end Morphisms

end Papers.arxiv_1612_02106
