module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_1612_02106.CotermAlgebra

/-!
# Quasi-Regular Families, Submonad Δ, and Δ-Regular Algebras

This module formalizes the first part of Section 4 of Zoltán Ésik and Dexter Kozen, "On Free
$\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`): quasi-regular families
$\Delta = (\Delta X)_X$ of partial coterms, their induced submonads $(\Delta, \mu^\Delta,
\eta^\Delta)$ of the partial coterm monad, fundamental examples (`partialTerm`, `coterm`,
`regular`), determination of $\Delta$ by $\Delta(X_\omega)$, $\Delta$-sets, and $\Delta$-regular
algebras. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `QuasiRegularFamily`, `QuasiRegularFamily.Obj`, `QuasiRegularFamily.toMonad`,
  `QuasiRegularFamily.submonadHom`: quasi-regular families $\Delta$, their submonad
  $(\Delta, \mu^\Delta, \eta^\Delta)$ on `Type u`, and the canonical monad inclusion into
  `Coterm.typeMonad Sig`.
- `QuasiRegularFamily.partialTerm`, `QuasiRegularFamily.coterm`, `QuasiRegularFamily.regular`:
  the minimum, maximum, and regular-coterm quasi-regular families.
- `QuasiRegularFamily.map_mem_iff_of_injective`,
  `QuasiRegularFamily.mem_subalg_iff_exists_omega`, `QuasiRegularFamily.ext_omega`,
  `QuasiRegularFamily.exists_omega_map_eq`: determination of a quasi-regular family by its
  action on $X_\omega = \mathsf{ULift}\,\mathbb{N}$.
- `Coterm.finApproxEval`, `IsDeltaSet`, `IsDeltaRegularAlgebra`,
  `instIsDeltaRegularAlgebraOfIsOmegaContinuous`,
  `QuasiRegularFamily.instIsDeltaRegularAlgebraObj`: finite-approximation evaluation sets,
  $\Delta$-sets, $\Delta$-regular algebras, and the instances for $\omega$-continuous algebras and
  free $\Delta$-algebras $\Delta X$.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`):
- Section 4 (Quasi-Regular Families, Example 4.1, Lemma 4.2, lines 271–318):
  `QuasiRegularFamily`, `QuasiRegularFamily.toMonad`, `QuasiRegularFamily.submonadHom`,
  `QuasiRegularFamily.partialTerm`, `QuasiRegularFamily.coterm`, `QuasiRegularFamily.regular`,
  `QuasiRegularFamily.mem_subalg_iff_exists_omega`, `QuasiRegularFamily.ext_omega`,
  `QuasiRegularFamily.exists_omega_map_eq`.
- Definitions 4.3–4.4 (`\label{def:quasireg}`, lines 320–338): `Coterm.finApproxEval`,
  `IsDeltaSet`, `IsDeltaRegularAlgebra`, `instIsDeltaRegularAlgebraOfIsOmegaContinuous`,
  `QuasiRegularFamily.instIsDeltaRegularAlgebraObj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u v w

/-! ### Quasi-Regular Families and the Submonad $\Delta$ -/

/-- A *quasi-regular family* $\Delta = (\Delta X)_X$ assigns to each `X : Type u` an ordered
subalgebra `Δ.subalg X` of `Coterm Sig.ops X` containing `X` and closed under $\omega$-continuous
morphisms $h : \mathsf{CT} X \to \mathsf{CT} Y$ mapping $X$ into $\Delta Y$. -/
structure QuasiRegularFamily (Sig : RankedAlphabet.{u}) : Type (u + 1) where
  /-- The ordered subalgebra $\Delta X \subseteq \mathsf{CT} X$ for each generator set $X$. -/
  subalg : ∀ (X : Type u), OrderedSubalgebra Sig (Coterm Sig.ops X)
  /-- Every generator variable $x \in X$ belongs to $\Delta X$. -/
  var_mem' : ∀ {X : Type u} (x : X), Coterm.var x ∈ subalg X
  /-- Closure under $\omega$-continuous coterm morphisms sending variables into $\Delta$. -/
  map_omegaHom_mem' : ∀ {X Y : Type u}
    (h : OmegaContinuousHom Sig (Coterm Sig.ops X) (Coterm Sig.ops Y)),
    (∀ x : X, h (.var x) ∈ subalg Y) → ∀ {t : Coterm Sig.ops X}, t ∈ subalg X → h t ∈ subalg Y

namespace QuasiRegularFamily
variable {Sig : RankedAlphabet.{u}}

@[ext] theorem ext {Δ₁ Δ₂ : QuasiRegularFamily Sig}
    (h : ∀ (X : Type u) (t : Coterm Sig.ops X), t ∈ Δ₁.subalg X ↔ t ∈ Δ₂.subalg X) :
    Δ₁ = Δ₂ := by cases Δ₁; cases Δ₂; congr; funext X; exact OrderedSubalgebra.ext (h X)

/-- Carrier type $\Delta X$ of coterms in `Δ.subalg X`. -/
abbrev Obj (Δ : QuasiRegularFamily Sig) (X : Type u) : Type u := ↥(Δ.subalg X)

section Ops
variable (Δ : QuasiRegularFamily Sig) {X Y : Type u}

/-- Every `Δ.subalg X` contains the least coterm `⊥`. -/
theorem bot_mem (X : Type u) : (⊥ : Coterm Sig.ops X) ∈ Δ.subalg X :=
  (Δ.subalg X).bot_mem
@[simp] theorem var_mem (x : X) : Coterm.var x ∈ Δ.subalg X := Δ.var_mem' x

/-- Closure of `Δ.subalg X` under operation symbols `f : Sig.ops n`. -/
theorem op_mem {n : ℕ} (f : Sig.ops n) {a : Fin n → Coterm Sig.ops X}
    (ha : ∀ i, a i ∈ Δ.subalg X) : Coterm.op f a ∈ Δ.subalg X := (Δ.subalg X).op_mem f ha

/-- Closure of `Δ` under $\omega$-continuous coterm morphisms mapping variables into `Δ`. -/
theorem map_omegaHom_mem (h : OmegaContinuousHom Sig (Coterm Sig.ops X) (Coterm Sig.ops Y))
    (hvar : ∀ x : X, h (.var x) ∈ Δ.subalg Y) {t : Coterm Sig.ops X} (ht : t ∈ Δ.subalg X) :
    h t ∈ Δ.subalg Y := Δ.map_omegaHom_mem' h hvar ht

@[simp] theorem toCoterm_mem (s : PartialTerm Sig X) : PartialTerm.toCoterm s ∈ Δ.subalg X := by
  induction s with
  | bot => exact Δ.bot_mem X | var x => exact Δ.var_mem x | op f _ ih => exact Δ.op_mem f ih

/-- Every finite partial coterm belongs to `Δ.subalg X`. -/
theorem mem_of_isFinite {t : Coterm Sig.ops X} (ht : t.IsFinite) : t ∈ Δ.subalg X :=
  let ⟨s, hs⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite ht; hs ▸ Δ.toCoterm_mem s

/-- Closure of `Δ` under simultaneous coterm substitution `Coterm.bind`. -/
theorem bind_mem {t : Coterm Sig.ops X} (ht : t ∈ Δ.subalg X) {σ : X → Coterm Sig.ops Y}
    (hσ : ∀ x, σ x ∈ Δ.subalg Y) : t.bind σ ∈ Δ.subalg Y :=
  Δ.map_omegaHom_mem (Coterm.bindHom σ) (fun x ↦ by simp [hσ x]) ht

/-- Closure of `Δ` under variable relabeling `Coterm.map`. -/
theorem map_mem (f : X → Y) {t : Coterm Sig.ops X} (ht : t ∈ Δ.subalg X) : t.map f ∈ Δ.subalg Y :=
  Δ.map_omegaHom_mem (Coterm.mapHom f) (fun x ↦ by simp [Δ.var_mem (f x)]) ht

/-- Monad unit $\eta^\Delta_X : X \to \Delta X$ sending `x` to `.var x`. -/
def var (x : X) : Δ.Obj X := ⟨Coterm.var x, Δ.var_mem x⟩
@[simp, grind =] theorem coe_var (x : X) :
    ((Δ.var x : Δ.Obj X) : Coterm Sig.ops X) = Coterm.var x := rfl

/-- Functorial action $\Delta f : \Delta X \to \Delta Y$ of `Δ` on `f : X → Y`. -/
noncomputable def map (f : X → Y) (t : Δ.Obj X) : Δ.Obj Y := ⟨t.1.map f, Δ.map_mem f t.2⟩
@[simp, grind =] theorem coe_map (f : X → Y) (t : Δ.Obj X) :
    ((Δ.map f t : Δ.Obj Y) : Coterm Sig.ops Y) = t.1.map f := rfl
/-- Monotonicity of `Δ.map f`. -/
theorem map_mono (f : X → Y) : Monotone (Δ.map f) := fun _ _ h ↦ Coterm.map_mono f h

/-- Simultaneous substitution on `Δ.Obj`. -/
noncomputable def bind (t : Δ.Obj X) (σ : X → Δ.Obj Y) : Δ.Obj Y :=
  ⟨t.1.bind (fun x ↦ (σ x).1), Δ.bind_mem t.2 (fun x ↦ (σ x).2)⟩
@[simp, grind =] theorem coe_bind (t : Δ.Obj X) (σ : X → Δ.Obj Y) :
    ((Δ.bind t σ : Δ.Obj Y) : Coterm Sig.ops Y) = t.1.bind (fun x ↦ (σ x).1) := rfl

/-- Monad multiplication $\mu^\Delta_X : \Delta(\Delta X) \to \Delta X$. -/
noncomputable def join (T : Δ.Obj (Δ.Obj X)) : Δ.Obj X :=
  ⟨T.1.bind Subtype.val, Δ.bind_mem T.2 (fun u ↦ u.2)⟩
@[simp, grind =] theorem coe_join (T : Δ.Obj (Δ.Obj X)) :
    ((Δ.join T : Δ.Obj X) : Coterm Sig.ops X) = T.1.bind Subtype.val := rfl
@[simp, grind =] theorem join_var (t : Δ.Obj X) : Δ.join (Δ.var t) = t :=
  Subtype.ext (Coterm.bind_var t Subtype.val)
@[simp, grind =] theorem join_map_var (t : Δ.Obj X) : Δ.join (Δ.map Δ.var t) = t := by
  apply Subtype.ext; change (t.1.map Δ.var).bind Subtype.val = t.1
  rw [Coterm.map_eq_bind_var Δ.var t.1, Coterm.bind_assoc]
  exact (Coterm.bind_congr fun _ _ ↦ Coterm.bind_var _ _).trans (Coterm.bind_var_self t.1)

end Ops

/-- The submonad $(\Delta, \mu^\Delta, \eta^\Delta)$ on `Type u` determined by `Δ`. -/
noncomputable def toMonad (Δ : QuasiRegularFamily Sig) : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj X := Δ.Obj X, map f := ↾(Δ.map f),
      map_id _ := by ext1; ext1; funext t; exact Subtype.ext (Coterm.map_id t.1),
      map_comp f g := by ext1; ext1; funext t; exact Subtype.ext (Coterm.map_comp f g t.1).symm }
  η := { app _ := ↾Δ.var,
         naturality _ _ f := by ext1; ext1; funext x; exact Subtype.ext (Coterm.map_var f x).symm }
  μ :=
    { app _ := ↾Δ.join
      naturality _ _ f := by
        ext1; ext1; funext T; apply Subtype.ext
        change (T.1.map (Δ.map f)).bind Subtype.val = (T.1.bind Subtype.val).map f
        rw [Coterm.map_eq_bind_var, Coterm.map_eq_bind_var f, Coterm.bind_assoc, Coterm.bind_assoc]
        exact Coterm.bind_congr fun u _ ↦
          (Coterm.bind_var _ _).trans (Coterm.map_eq_bind_var f u.1) }
  assoc _ := by
    ext1; ext1; funext T; apply Subtype.ext
    change (T.1.map Δ.join).bind Subtype.val = (T.1.bind Subtype.val).bind Subtype.val
    rw [Coterm.map_eq_bind_var, Coterm.bind_assoc, Coterm.bind_assoc]
    exact Coterm.bind_congr fun _ _ ↦ Coterm.bind_var _ _
  left_unit _ := by ext1; ext1; funext t; exact Δ.join_var t
  right_unit _ := by ext1; ext1; funext t; exact Δ.join_map_var t

@[simp, grind =] theorem toMonad_obj (Δ : QuasiRegularFamily Sig) (X : Type u) :
    Δ.toMonad.obj X = Δ.Obj X := rfl
@[simp, grind =] theorem toMonad_map_apply (Δ : QuasiRegularFamily Sig) {X Y : Type u}
    (f : X ⟶ Y) (t : Δ.Obj X) : (dsimp% Δ.toMonad.map f t) = Δ.map f t := rfl
@[simp, grind =] theorem toMonad_η_app_apply (Δ : QuasiRegularFamily Sig) (X : Type u) (x : X) :
    (dsimp% Δ.toMonad.η.app X x) = Δ.var x := rfl
@[simp, grind =] theorem toMonad_μ_app_apply (Δ : QuasiRegularFamily Sig) (X : Type u)
    (T : Δ.Obj (Δ.Obj X)) : (dsimp% Δ.toMonad.μ.app X T) = Δ.join T := rfl

/-- Canonical monad inclusion `Δ.toMonad ⟶ Coterm.typeMonad Sig`. -/
noncomputable def submonadHom (Δ : QuasiRegularFamily Sig) :
    Δ.toMonad ⟶ Coterm.typeMonad Sig where
  app X := ↾(Subtype.val : Δ.Obj X → Coterm Sig.ops X)
  naturality _ _ _ := rfl; app_η _ := rfl
  app_μ _ := by ext1; ext1; funext T; exact Coterm.bind_eq_join_map T.1 Subtype.val

/-- Pointwise inclusion ordering on `QuasiRegularFamily Sig`. -/
instance instPartialOrder : PartialOrder (QuasiRegularFamily Sig) where
  le Δ₁ Δ₂ := ∀ (X : Type u) ⦃t : Coterm Sig.ops X⦄, t ∈ Δ₁.subalg X → t ∈ Δ₂.subalg X
  le_refl _ _ _ h := h; le_trans _ _ _ h₁₂ h₂₃ X _ ht := h₂₃ X (h₁₂ X ht)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun X t ↦ ⟨fun h ↦ h₁₂ X h, fun h ↦ h₂₁ X h⟩
/-- Definitional characterization of the order on `QuasiRegularFamily Sig`. -/
theorem le_def {Δ₁ Δ₂ : QuasiRegularFamily Sig} :
    Δ₁ ≤ Δ₂ ↔ ∀ (X : Type u) ⦃t : Coterm Sig.ops X⦄, t ∈ Δ₁.subalg X → t ∈ Δ₂.subalg X := Iff.rfl
@[simp, grind =] theorem le_iff {Δ₁ Δ₂ : QuasiRegularFamily Sig} :
    Δ₁ ≤ Δ₂ ↔ ∀ (X : Type u) ⦃t : Coterm Sig.ops X⦄, t ∈ Δ₁.subalg X → t ∈ Δ₂.subalg X := Iff.rfl

/-- The minimum quasi-regular family $\Delta X = \mathsf{FT} X$ of finite partial coterms. -/
def partialTerm (Sig : RankedAlphabet.{u}) : QuasiRegularFamily Sig where
  subalg X := { carrier := { t | t.IsFinite }, bot_mem' := Coterm.isFinite_bot,
                op_mem' := fun _ _ ha ↦ Coterm.isFinite_op_iff.mpr ha }
  var_mem' := Coterm.isFinite_var
  map_omegaHom_mem' := fun {_ _} h hvar {_} ht ↦
    Coterm.isFinite_induction (P := fun u ↦ (h u).IsFinite)
      (by rw [h.map_bot]; exact Coterm.isFinite_bot) hvar
      (fun _ f args _ ih ↦ by
        change (h (OrderedAlgebra.op f args)).IsFinite
        rw [h.map_op]; exact Coterm.isFinite_op_iff.mpr ih) ht
@[simp, grind =] theorem mem_partialTerm {X : Type u} {t : Coterm Sig.ops X} :
    t ∈ (partialTerm Sig).subalg X ↔ t.IsFinite := Iff.rfl

/-- The maximum quasi-regular family $\Delta X = \mathsf{CT} X$ of all partial coterms. -/
def coterm (Sig : RankedAlphabet.{u}) : QuasiRegularFamily Sig where
  subalg _ := { carrier := Set.univ, bot_mem' := trivial, op_mem' := fun _ _ _ ↦ trivial }
  var_mem' _ := trivial; map_omegaHom_mem' := fun {_ _} _ _ {_} _ ↦ trivial
@[simp] theorem mem_coterm {X : Type u} (t : Coterm Sig.ops X) :
    t ∈ (coterm Sig).subalg X := trivial

/-- `partialTerm Sig` is the least quasi-regular family for signature `Sig`. -/
instance instOrderBot : OrderBot (QuasiRegularFamily Sig) where
  bot := partialTerm Sig; bot_le Δ _ _ ht := Δ.mem_of_isFinite ht
/-- `coterm Sig` is the greatest quasi-regular family for signature `Sig`. -/
instance instOrderTop : OrderTop (QuasiRegularFamily Sig) where
  top := coterm Sig; le_top _ _ _ _ := trivial

/-- The quasi-regular family of regular (rational) partial coterms. -/
def regular (Sig : RankedAlphabet.{u}) : QuasiRegularFamily Sig where
  subalg X := { carrier := { t | t.IsRegular }, bot_mem' := Coterm.isRegular_bot,
                op_mem' := fun f _ ha ↦ Coterm.isRegular_op f ha }
  var_mem' := Coterm.isRegular_var
  map_omegaHom_mem' := fun {_ _} h hvar {_} ht ↦ by
    have heq : h = Coterm.bindHom (fun x ↦ h (.var x)) := Coterm.hom_ext (fun _ ↦ by simp)
    rw [heq]; exact Coterm.isRegular_bind ht (fun x _ ↦ hvar x)
@[simp, grind =] theorem mem_regular {X : Type u} {t : Coterm Sig.ops X} :
    t ∈ (regular Sig).subalg X ↔ t.IsRegular := Iff.rfl

/-- Pullback invariance along any injection `i : X → Z`: `t ∈ Δ X ↔ t.map i ∈ Δ Z`. -/
theorem map_mem_iff_of_injective (Δ : QuasiRegularFamily Sig) {X Z : Type u} {i : X → Z}
    (hi : Function.Injective i) {t : Coterm Sig.ops X} :
    t.map i ∈ Δ.subalg Z ↔ t ∈ Δ.subalg X := by
  refine ⟨fun hmap ↦ ?_, Δ.map_mem i⟩
  classical
  let σ : Z → Coterm Sig.ops X := fun z ↦
    if hz : ∃ x : X, i x = z then Coterm.var hz.choose else ⊥
  have hσ : ∀ z, σ z ∈ Δ.subalg X := fun z ↦ by
    dsimp only [σ]; split_ifs with hz; exacts [Δ.var_mem hz.choose, Δ.bot_mem X]
  have hret : (t.map i).bind σ = t := by
    rw [Coterm.map_eq_bind_var i t, Coterm.bind_assoc]
    refine (Coterm.bind_congr fun x _ ↦ ?_).trans (Coterm.bind_var_self t)
    rw [Coterm.bind_var]; have hex : ∃ x' : X, i x' = i x := ⟨x, rfl⟩
    simp [σ, hex, hi hex.choose_spec]
  rw [← hret]; exact Δ.bind_mem hmap hσ

/-- Characterization of `Δ Y` via injections out of subsets of `ULift.{u} ℕ`. -/
theorem mem_subalg_iff_exists_omega (Δ : QuasiRegularFamily Sig) {Y : Type u}
    {s : Coterm Sig.ops Y} :
    s ∈ Δ.subalg Y ↔ ∃ (S : Set (ULift.{u} ℕ)) (h : S → Y),
      Function.Injective h ∧ ∃ t ∈ Δ.subalg S, t.map h = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, h, _, _, ht, hts⟩ ↦ hts ▸ Δ.map_mem h ht⟩
  have : Countable s.vars := (Coterm.vars_countable s).to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat s.vars
  let j : s.vars → ULift.{u} ℕ := fun v ↦ ULift.up (f v)
  let e : s.vars ≃ Set.range j := Equiv.ofInjective j (ULift.up_injective.comp hf)
  let h : Set.range j → Y := fun x ↦ (e.symm x).1
  have hh : Function.Injective h := Subtype.val_injective.comp e.symm.injective
  obtain ⟨t, hts, _⟩ := Coterm.existsUnique_map_eq_of_injective hh
    (fun y hy ↦ ⟨e ⟨y, hy⟩, by simp [h]⟩)
  exact ⟨_, h, hh, t, (Δ.map_mem_iff_of_injective hh).mp (hts.symm ▸ hs), hts⟩

/-- A quasi-regular family `Δ` is uniquely determined by its value on `ULift.{u} ℕ`. -/
theorem ext_omega {Δ₁ Δ₂ : QuasiRegularFamily Sig}
    (h : Δ₁.subalg (ULift.{u} ℕ) = Δ₂.subalg (ULift.{u} ℕ)) : Δ₁ = Δ₂ := by
  ext Y s; rw [Δ₁.mem_subalg_iff_exists_omega, Δ₂.mem_subalg_iff_exists_omega]
  have hsub : ∀ (S : Set (ULift.{u} ℕ)) (t : Coterm Sig.ops S),
      t ∈ Δ₁.subalg S ↔ t ∈ Δ₂.subalg S := fun _ _ ↦ by
    rw [← Δ₁.map_mem_iff_of_injective Subtype.val_injective,
      ← Δ₂.map_mem_iff_of_injective Subtype.val_injective, h]
  simp only [hsub]

/-- Every `t : Δ.Obj A` arises as `Δ.map ρ t_ω` for some `t_ω : Δ.Obj (ULift.{u} ℕ)` and `ρ`. -/
theorem exists_omega_map_eq (Δ : QuasiRegularFamily Sig) {A : Type u} [PartialOrder A] [OrderBot A]
    (t : Δ.Obj A) :
    ∃ (t_ω : Δ.Obj (ULift.{u} ℕ)) (ρ : ULift.{u} ℕ → A), Δ.map ρ t_ω = t := by
  classical
  obtain ⟨S, h, _, t₀, ht₀, ht₀_eq⟩ := Δ.mem_subalg_iff_exists_omega.mp t.2
  let ρ : ULift.{u} ℕ → A := fun n ↦ if hn : n ∈ S then h ⟨n, hn⟩ else ⊥
  refine ⟨Δ.map Subtype.val ⟨t₀, ht₀⟩, ρ, Subtype.ext ?_⟩
  change (t₀.map Subtype.val).map ρ = t.1; rw [Coterm.map_comp]
  have hcomp : ρ ∘ (Subtype.val : S → ULift.{u} ℕ) = h := by funext ⟨n, hn⟩; simp [ρ, hn]
  rw [hcomp, ht₀_eq]

/-- Pushing a directed subset of `Δ.Obj X` to `Coterm Sig.ops X` preserves directedness. -/
theorem directedOn_image_val (Δ : QuasiRegularFamily Sig) {X : Type u} {E : Set (Δ.Obj X)}
    (hdir : DirectedOn (· ≤ ·) E) : DirectedOn (· ≤ ·) (Subtype.val '' E) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy; exact ⟨z.1, ⟨z, hz, rfl⟩, hxz, hyz⟩

end QuasiRegularFamily

/-! ### $\Delta$-Sets and $\Delta$-Regular Algebras -/

namespace Coterm
section FinApproxEval
variable {Sig : RankedAlphabet.{u}} {A : Type v} [OrderedAlgebra Sig A]

variable (A) in
/-- The set $\{s^A \mid s \ll t\} \subseteq A$ of evaluations of finite approximations of `t`. -/
def finApproxEval (t : Coterm Sig.ops A) : Set A :=
  { a | ∃ s : PartialTerm Sig A, (PartialTerm.toCoterm s).FinApprox t ∧ a = s.eval _root_.id }
/-- Definitional equation for `Coterm.finApproxEval`. -/
theorem finApproxEval_def (t : Coterm Sig.ops A) :
    finApproxEval A t = { a | ∃ s : PartialTerm Sig A,
      (PartialTerm.toCoterm s).FinApprox t ∧ a = s.eval _root_.id } := rfl
@[simp, grind =] theorem mem_finApproxEval {t : Coterm Sig.ops A} {a : A} :
    a ∈ finApproxEval A t ↔
      ∃ s : PartialTerm Sig A, (PartialTerm.toCoterm s).FinApprox t ∧ a = s.eval _root_.id :=
  Iff.rfl

private theorem finApproxEval_eq_image (t : Coterm Sig.ops A) :
    finApproxEval A t = PartialTerm.evalHom _root_.id ''
      { s : PartialTerm Sig A | PartialTerm.toCoterm s ≤ t } := by
  ext a; simp only [mem_finApproxEval, Set.mem_image, Set.mem_ofPred_eq, PartialTerm.evalHom_apply,
    finApprox_def, PartialTerm.isFinite_toCoterm, true_and]
  exact ⟨fun ⟨s, hs, ha⟩ ↦ ⟨s, hs, ha.symm⟩, fun ⟨s, hs, ha⟩ ↦ ⟨s, hs, ha.symm⟩⟩

variable (A) in
/-- `finApproxEval A t` is always nonempty. -/
theorem finApproxEval_nonempty (t : Coterm Sig.ops A) : (finApproxEval A t).Nonempty :=
  ⟨⊥, .bot, ⟨isFinite_bot, bot_le⟩, rfl⟩
variable (A) in
/-- `finApproxEval A t` is countable. -/
theorem finApproxEval_countable (t : Coterm Sig.ops A) : (finApproxEval A t).Countable := by
  rw [finApproxEval_eq_image]; exact (countable_toCoterm_le t).image _
variable (A) in
/-- `finApproxEval A t` is directed. -/
theorem finApproxEval_directed (t : Coterm Sig.ops A) : DirectedOn (· ≤ ·) (finApproxEval A t) := by
  rw [finApproxEval_eq_image]; rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  obtain ⟨s₃, hs₃, h₁₃, h₂₃⟩ := (toOmegaIdealPartialTerm t).directed
    s₁ (mem_toOmegaIdealPartialTerm.mpr hs₁) s₂ (mem_toOmegaIdealPartialTerm.mpr hs₂)
  exact ⟨_, ⟨s₃, mem_toOmegaIdealPartialTerm.mp hs₃, rfl⟩,
    (PartialTerm.evalHom _root_.id).monotone h₁₃, (PartialTerm.evalHom _root_.id).monotone h₂₃⟩
/-- `finApproxEval A` is monotone under the information order on coterms. -/
theorem finApproxEval_mono {t₁ t₂ : Coterm Sig.ops A} (h : t₁ ≤ t₂) :
    finApproxEval A t₁ ⊆ finApproxEval A t₂ := fun _ ⟨s, hs, ha⟩ ↦ ⟨s, ⟨hs.1, hs.2.trans h⟩, ha⟩
/-- For a finite partial term `s`, `s.eval id` is the LUB of `finApproxEval A (toCoterm s)`. -/
theorem isLUB_finApproxEval_toCoterm (s : PartialTerm Sig A) :
    IsLUB (finApproxEval A (PartialTerm.toCoterm s)) (s.eval _root_.id) :=
  ⟨fun _ ⟨_, hs', ha⟩ ↦ ha ▸ PartialTerm.eval_mono _root_.id
      (PartialTerm.finApprox_toCoterm_iff.mp hs'),
   fun _ hu ↦ hu ⟨s, PartialTerm.finApprox_toCoterm_iff.mpr le_rfl, rfl⟩⟩
@[simp] theorem finApproxEval_bot : finApproxEval A (⊥ : Coterm Sig.ops A) = {⊥} := by
  ext a; simp only [mem_finApproxEval, finApprox_bot_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨s, hs, ha⟩ ↦ ?_, fun ha ↦ ⟨.bot, rfl, ha⟩⟩
  have hs' : s = .bot := PartialTerm.toCoterm_inj.mp (hs.trans PartialTerm.toCoterm_bot.symm)
  subst hs'; exact ha

/-- Ordered algebra morphisms commute with `finApproxEval` along `Coterm.map`. -/
theorem image_finApproxEval_eq {B : Type w} [OrderedAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) (t : Coterm Sig.ops A) :
    h '' finApproxEval A t = finApproxEval B (t.map h) := by
  ext b; simp only [Set.mem_image, mem_finApproxEval, finApprox_map_iff]; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s.map h, ⟨PartialTerm.toCoterm s, hs, (PartialTerm.toCoterm_map h s).symm⟩, ?_⟩
    rw [PartialTerm.eval_map, PartialTerm.map_eval]; rfl
  · rintro ⟨u, ⟨sc, hsc, hsc_map⟩, rfl⟩
    obtain ⟨s, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hsc.1
    have hu : u = s.map h :=
      PartialTerm.toCoterm_inj.mp (hsc_map.symm.trans (PartialTerm.toCoterm_map h s).symm)
    subst hu; refine ⟨s.eval _root_.id, ⟨s, hsc, rfl⟩, ?_⟩
    rw [PartialTerm.eval_map, PartialTerm.map_eval]; rfl

end FinApproxEval
end Coterm

section DeltaSetAndClass
variable {Sig : RankedAlphabet.{u}}

/-- A subset $D \subseteq A$ is a *$\Delta$-set* (Definition 4.4) if
$D = \{s^A \mid s \ll t\}$ for some $t \in \Delta A$. -/
def IsDeltaSet (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A] (D : Set A) :
    Prop := ∃ t ∈ Δ.subalg A, D = Coterm.finApproxEval A t
/-- Definitional equation for `IsDeltaSet`. -/
theorem isDeltaSet_def (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    (D : Set A) : IsDeltaSet Δ A D = (∃ t ∈ Δ.subalg A, D = Coterm.finApproxEval A t) := rfl
@[simp, grind =] theorem isDeltaSet_iff {Δ : QuasiRegularFamily Sig} {A : Type u}
    [OrderedAlgebra Sig A] {D : Set A} :
    IsDeltaSet Δ A D ↔ ∃ t ∈ Δ.subalg A, D = Coterm.finApproxEval A t := Iff.rfl
/-- `Coterm.finApproxEval A t` is a $\Delta$-set whenever `t ∈ Δ.subalg A`. -/
theorem isDeltaSet_finApproxEval {Δ : QuasiRegularFamily Sig} {A : Type u} [OrderedAlgebra Sig A]
    {t : Coterm Sig.ops A} (ht : t ∈ Δ.subalg A) :
    IsDeltaSet Δ A (Coterm.finApproxEval A t) := ⟨t, ht, rfl⟩
/-- Every $\Delta$-set is nonempty. -/
theorem IsDeltaSet.nonempty {Δ : QuasiRegularFamily Sig} {A : Type u} [OrderedAlgebra Sig A]
    {D : Set A} (hD : IsDeltaSet Δ A D) : D.Nonempty :=
  let ⟨t, _, h⟩ := hD; h ▸ Coterm.finApproxEval_nonempty A t
/-- Every $\Delta$-set is countable. -/
theorem IsDeltaSet.countable {Δ : QuasiRegularFamily Sig} {A : Type u} [OrderedAlgebra Sig A]
    {D : Set A} (hD : IsDeltaSet Δ A D) : D.Countable :=
  let ⟨t, _, h⟩ := hD; h ▸ Coterm.finApproxEval_countable A t
/-- Every $\Delta$-set is directed. -/
theorem IsDeltaSet.directed {Δ : QuasiRegularFamily Sig} {A : Type u} [OrderedAlgebra Sig A]
    {D : Set A} (hD : IsDeltaSet Δ A D) : DirectedOn (· ≤ ·) D :=
  let ⟨t, _, h⟩ := hD; h ▸ Coterm.finApproxEval_directed A t

/-- An ordered $\Sigma$-algebra $A$ is a *$\Delta$-regular algebra* if every $\Delta$-set in $A$
has a supremum and every algebraic operation preserves suprema of $\Delta$-sets. -/
class IsDeltaRegularAlgebra (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] : Prop where
  /-- Every $\Delta$-set in `A` admits a least upper bound. -/
  exists_isLUB_deltaSet : ∀ ⦃D : Set A⦄, IsDeltaSet Δ A D → ∃ u : A, IsLUB D u
  /-- Every algebraic operation preserves least upper bounds of $\Delta$-sets in each argument. -/
  map_op_isLUB_deltaSet : ∀ {n : ℕ} (f : Sig.ops n) (D : Fin n → Set A),
    (∀ i, IsDeltaSet Δ A (D i)) → ∀ (u : Fin n → A), (∀ i, IsLUB (D i) (u i)) →
    IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a }
      (OrderedAlgebra.op f u)

/-- Every $\omega$-continuous $\Sigma$-algebra is a $\Delta$-regular algebra for every $\Delta$. -/
instance instIsDeltaRegularAlgebraOfIsOmegaContinuous (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A] : IsDeltaRegularAlgebra Δ A where
  exists_isLUB_deltaSet _ hD :=
    exists_isLUB_of_countable_directedOn hD.nonempty hD.countable hD.directed
  map_op_isLUB_deltaSet f D hD u hu :=
    IsOmegaContinuousAlgebra.map_op_isLUB f D (fun i ↦ (hD i).nonempty)
      (fun i ↦ (hD i).countable) (fun i ↦ (hD i).directed) u hu

namespace QuasiRegularFamily
private theorem coe_eval_id_obj (Δ : QuasiRegularFamily Sig) {X : Type u}
    (s : PartialTerm Sig (Δ.Obj X)) :
    ((s.eval _root_.id : Δ.Obj X) : Coterm Sig.ops X) =
      (PartialTerm.toCoterm s).bind Subtype.val := by
  induction s with | bot => simp | var _ => simp | op _ _ ih => simp [ih]

/-- A subset `S` of `Δ.Obj X` has LUB `u` whenever `Subtype.val '' S` has LUB `u.1`. -/
theorem isLUB_obj_of_isLUB_coe (Δ : QuasiRegularFamily Sig) {X : Type u}
    {S : Set (Δ.Obj X)} {u : Δ.Obj X} (hu : IsLUB (Subtype.val '' S) u.1) : IsLUB S u :=
  ⟨fun s hs ↦ hu.1 ⟨s, hs, rfl⟩, fun _ hw ↦ hu.2 (by rintro _ ⟨s, hs, rfl⟩; exact hw hs)⟩

/-- `(Δ.join T).1` is the LUB in `Coterm Sig.ops X` of `Subtype.val '' finApproxEval _ T.1`. -/
theorem isLUB_join_finApproxEval (Δ : QuasiRegularFamily Sig) {X : Type u}
    (T : Δ.Obj (Δ.Obj X)) :
    IsLUB (Subtype.val '' Coterm.finApproxEval (Δ.Obj X) T.1) (Δ.join T).1 := by
  have h1 := Coterm.bind_isLUB (Coterm.isLUB_finApprox T.1) Subtype.val
  have himg : (fun R : Coterm Sig.ops (Δ.Obj X) ↦ R.bind Subtype.val) '' { R | R.FinApprox T.1 } =
      Subtype.val '' Coterm.finApproxEval (Δ.Obj X) T.1 := by
    ext c; simp only [Set.mem_image, Set.mem_ofPred_eq, Coterm.mem_finApproxEval]
    refine ⟨?_, fun ⟨_, ⟨s, hs, hse⟩, hc⟩ ↦
      ⟨PartialTerm.toCoterm s, hs, (Δ.coe_eval_id_obj s).symm.trans (hse ▸ hc)⟩⟩
    rintro ⟨R, hR, rfl⟩; obtain ⟨s, rfl, hs⟩ := Coterm.finApprox_iff_exists_toCoterm.mp hR
    exact ⟨s.eval _root_.id, ⟨s, ⟨PartialTerm.isFinite_toCoterm s, hs⟩, rfl⟩, Δ.coe_eval_id_obj s⟩
  rw [himg] at h1; exact h1

/-- Pointwise coercion identity for `op` on families of subsets of `Δ.Obj X`. -/
theorem image_val_op_set (Δ : QuasiRegularFamily Sig) {X : Type u} {n : ℕ} (f : Sig.ops n)
    (E : Fin n → Set (Δ.Obj X)) :
    Subtype.val '' { w : Δ.Obj X | ∃ b : Fin n → Δ.Obj X,
        (∀ i, b i ∈ E i) ∧ w = OrderedAlgebra.op f b } =
      { s : Coterm Sig.ops X | ∃ c : Fin n → Coterm Sig.ops X,
        (∀ i, c i ∈ Subtype.val '' E i) ∧ s = Coterm.op f c } := by
  ext s; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨fun i ↦ (b i).1, fun i ↦ ⟨b i, hb i, rfl⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩; choose b hb hbc using hc
    refine ⟨OrderedAlgebra.op f b, ⟨b, hb, rfl⟩, ?_⟩
    change Coterm.op f (fun i ↦ (b i).1) = Coterm.op f c; congr 1; funext i; exact hbc i

/-- For every generator set `X`, `Δ.Obj X` is itself a $\Delta$-regular algebra. -/
instance instIsDeltaRegularAlgebraObj (Δ : QuasiRegularFamily Sig) (X : Type u) :
    IsDeltaRegularAlgebra Δ (Δ.Obj X) where
  exists_isLUB_deltaSet := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨Δ.join ⟨T, hT⟩, Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval ⟨T, hT⟩)⟩
  map_op_isLUB_deltaSet f D hD u hu := by
    have hu_coe : ∀ i, IsLUB (Subtype.val '' D i) (u i).1 := fun i ↦ by
      obtain ⟨T, hT, hDi⟩ := hD i
      have hjoin : IsLUB (D i) (Δ.join ⟨T, hT⟩) :=
        hDi ▸ Δ.isLUB_obj_of_isLUB_coe (Δ.isLUB_join_finApproxEval ⟨T, hT⟩)
      rw [(hu i).unique hjoin, hDi]; exact Δ.isLUB_join_finApproxEval ⟨T, hT⟩
    have hop := Coterm.op_isLUB f (fun i ↦ (hD i).nonempty.image Subtype.val) hu_coe
    rw [← Δ.image_val_op_set f D] at hop; exact Δ.isLUB_obj_of_isLUB_coe hop
end QuasiRegularFamily
end DeltaSetAndClass

end Papers.arxiv_1612_02106
