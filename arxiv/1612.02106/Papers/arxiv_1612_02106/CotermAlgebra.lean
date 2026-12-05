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
public import Mathlib.CategoryTheory.Types.Basic
public import Papers.arxiv_1612_02106.CotermSubst
public import Papers.arxiv_1612_02106.OmegaIdeal

/-!
# Free ω-Continuous Coterm Algebras and Term/Coterm Monads

Formalizes the ordered and $\omega$-continuous $\Sigma$-algebra structure on partial
$\Sigma$-coterms $\mathsf{CT} X$, the order-embedding of finite partial terms $\mathsf{FT} X$
onto the finite coterms in $\mathsf{CT} X$, the isomorphism
$\mathsf{CT} X \cong I_\omega(\mathsf{FT} X)$ with the $\omega$-ideal completion of
$\mathsf{FT} X$, the universal property of $\mathsf{CT} X$ as the free $\omega$-continuous
$\Sigma$-algebra on $X$, the partial term monad
$(\mathsf{FT}, \mu^{\mathsf{FT}}, \eta^{\mathsf{FT}})$ and partial coterm monad
$(\mathsf{CT}, \mu^{\mathsf{CT}}, \eta^{\mathsf{CT}})$ on `Type u`, and the corresponding
Eilenberg–Moore algebra witnesses for ordered and $\omega$-continuous $\Sigma$-algebras. All
results are proved under standard Lean axioms.

## Main declarations

- `Coterm.instOrderedAlgebra`, `Coterm.instIsOmegaChainComplete`,
  `Coterm.instIsOmegaContinuousAlgebra`: ordered and $\omega$-continuous $\Sigma$-algebra structure
  on `Coterm Sig.ops X`.
- `PartialTerm.toCoterm`, `PartialTerm.toCoterm_le_iff`, `PartialTerm.range_toCoterm`: canonical
  order-embedding of finite partial terms `PartialTerm Sig X` onto
  `{ t : Coterm Sig.ops X | t.IsFinite }`.
- `PartialTerm.typeMonad`, `PartialTerm.emAlgebraOfOrderedAlgebra`: the partial term monad on
  `Type u` and the Eilenberg–Moore algebra structure induced by any ordered $\Sigma$-algebra.
- `Coterm.omegaIdealPartialTermIso`: explicit isomorphism
  $\mathsf{CT} X \cong I_\omega(\mathsf{FT} X)$ of $\omega$-continuous $\Sigma$-algebras.
- `Coterm.evalHom`, `Coterm.hom_ext`, `Coterm.liftEquiv`, `Coterm.bindHom`, `Coterm.mapHom`:
  universal property of $\mathsf{CT} X$ and compatibility with simultaneous substitution
  `Coterm.bind`.
- `Coterm.typeMonad`, `Coterm.emAlgebraOfOmegaContinuous`: the partial coterm monad on `Type u`
  and the Eilenberg–Moore algebra structure induced by any $\omega$-continuous $\Sigma$-algebra.

## Source correspondence

References Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered
Algebras", `arXiv:1612.02106v5` (`Regalg.tex`):
- Section 2 (lines 91–112): `Coterm.instOrderedAlgebra`, `Coterm.instIsOmegaChainComplete`,
  `Coterm.instIsOmegaContinuousAlgebra`, `PartialTerm.toCoterm`, `PartialTerm.range_toCoterm`,
  `Coterm.evalHom`, `Coterm.hom_ext`, `Coterm.liftEquiv`, `Coterm.bindHom`.
- Section 3 (`\label{sec:completion}`, line 170, and Example 3.1 `\label{ex:FTCT}`, lines
  183–207): `Coterm.omegaIdealPartialTermIso`, `PartialTerm.typeMonad`,
  `PartialTerm.emAlgebraOfOrderedAlgebra`, `Coterm.typeMonad`,
  `Coterm.emAlgebraOfOmegaContinuous`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u v w z

namespace Coterm
section AlgebraStructure
variable {Sig : RankedAlphabet.{u}} {X : Type v}

/-- Ordered $\Sigma$-algebra structure on partial coterms `Coterm Sig.ops X`. -/
instance instOrderedAlgebra : OrderedAlgebra Sig (Coterm Sig.ops X) where
  op f a := Coterm.op f a
  op_mono f _ _ h := Coterm.op_mono f h

@[simp, grind =] theorem op_eq_op {n : ℕ} (f : Sig.ops n) (a : Fin n → Coterm Sig.ops X) :
    OrderedAlgebra.op (Sig := Sig) f a = Coterm.op f a := rfl

/-- The poset of partial coterms `Coterm Sig.ops X` is $\omega$-chain complete. -/
instance instIsOmegaChainComplete : Order.IsOmegaChainComplete (Coterm Sig.ops X) :=
  isOmegaChainComplete_of_countable_directedOn fun C _ _ hdir ↦
    ⟨Coterm.consistentSup C (Coterm.isConsistent_of_directedOn hdir),
     Coterm.isLUB_consistentSup (Coterm.isConsistent_of_directedOn hdir)⟩

/-- The coterm algebra `Coterm Sig.ops X` is an $\omega$-continuous $\Sigma$-algebra. -/
instance instIsOmegaContinuousAlgebra : IsOmegaContinuousAlgebra Sig (Coterm Sig.ops X) where
  map_op_isLUB f _ hne _ _ _ hu := Coterm.op_isLUB f hne hu

/-- Any finite coterm below the supremum of a nonempty directed set lies below some member. -/
theorem exists_mem_of_isFinite_le_consistentSup {ops : ℕ → Type u} {Y : Type v}
    {E : Set (Coterm ops Y)} (hne : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E)
    {u : Coterm ops Y} (hu : u.IsFinite)
    (hle : u ≤ Coterm.consistentSup E (Coterm.isConsistent_of_directedOn hdir)) :
    ∃ v ∈ E, u ≤ v := by
  refine Coterm.isFinite_induction (P := fun u ↦
      ∀ (F : Set (Coterm ops Y)) (hneF : F.Nonempty) (hdirF : DirectedOn (· ≤ ·) F),
        u ≤ Coterm.consistentSup F (Coterm.isConsistent_of_directedOn hdirF) → ∃ v ∈ F, u ≤ v)
    (fun F hneF _ _ ↦ ⟨hneF.some, hneF.some_mem, bot_le⟩)
    (fun y F _ hdirF hleF ↦ ?_) (fun n f args _ ih F hneF hdirF hleF ↦ ?_) hu E hne hdir hle
  · obtain ⟨v, hvF, hv⟩ := (Coterm.label_consistentSup_eq_some_iff
      (Coterm.isConsistent_of_directedOn hdirF)).mp (hleF [] (.var y) rfl)
    exact ⟨v, hvF, fun _ _ hp ↦ by obtain ⟨rfl, rfl⟩ := label_var_eq_some_iff.mp hp; exact hv⟩
  · obtain ⟨v₀, hv₀F, hv₀⟩ := (Coterm.label_consistentSup_eq_some_iff
      (Coterm.isConsistent_of_directedOn hdirF)).mp (hleF [] (.op n f) rfl)
    have hchild : ∀ i : Fin n, ∃ v ∈ F, args i ≤ v.subtree [i.val] := fun i ↦ by
      let Fi : Set (Coterm ops Y) := (fun v : Coterm ops Y ↦ v.subtree [i.val]) '' F
      have hFi_dir : DirectedOn (· ≤ ·) Fi := by
        rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
        obtain ⟨v₃, hv₃, h₁₃, h₂₃⟩ := hdirF _ hv₁ _ hv₂
        exact ⟨v₃.subtree [i.val], ⟨v₃, hv₃, rfl⟩, subtree_mono h₁₃ _, subtree_mono h₂₃ _⟩
      have hsub_le :
          args i ≤ Coterm.consistentSup Fi (Coterm.isConsistent_of_directedOn hFi_dir) :=
        fun p l hp ↦ by
          obtain ⟨v, hvF, hv⟩ := (Coterm.label_consistentSup_eq_some_iff
            (Coterm.isConsistent_of_directedOn hdirF)).mp
            (hleF (i.val :: p) l (by simp [i.isLt, hp]))
          exact (Coterm.label_consistentSup_eq_some_iff
            (Coterm.isConsistent_of_directedOn hFi_dir)).mpr ⟨v.subtree [i.val], ⟨v, hvF, rfl⟩, hv⟩
      obtain ⟨_, ⟨v, hvF, rfl⟩, hw⟩ := ih i Fi (hneF.image _) hFi_dir hsub_le
      exact ⟨v, hvF, hw⟩
    choose vc hvcF hvc using hchild
    have hub : ∀ S : Finset (Fin n), ∃ v ∈ F, v₀ ≤ v ∧ ∀ i ∈ S, vc i ≤ v := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => exact ⟨v₀, hv₀F, le_rfl, fun _ hi ↦ by simp at hi⟩
      | @insert i S _ ihS =>
        obtain ⟨v₁, hv₁F, hv₀₁, hS⟩ := ihS
        obtain ⟨v₂, hv₂F, h₁₂, hci⟩ := hdirF _ hv₁F _ (hvcF i)
        exact ⟨v₂, hv₂F, hv₀₁.trans h₁₂, fun j hj ↦ (Finset.mem_insert.mp hj).elim
          (fun h ↦ h ▸ hci) (fun hjS ↦ (hS j hjS).trans h₁₂)⟩
    obtain ⟨v, hvF, hv₀v, hvcv⟩ := hub Finset.univ
    refine ⟨v, hvF, fun p l hp ↦ ?_⟩
    cases p with
    | nil => simp only [label_op_nil, Option.some.injEq] at hp; exact hp ▸ hv₀v [] _ hv₀
    | cons k p' =>
      simp only [label_op_cons] at hp; split_ifs at hp with hk
      exact ((hvc ⟨k, hk⟩).trans (subtree_mono (hvcv ⟨k, hk⟩ (Finset.mem_univ _)) [k])) p' l hp

/-- Truncation of a partial coterm `t` to depth `d` as an explicit finite `PartialTerm Sig X`. -/
def truncPartialTerm : ℕ → Coterm Sig.ops X → PartialTerm Sig X
  | 0, _ => .bot
  | d + 1, t =>
    match t.label [] with
    | none => .bot
    | some (.var x) => .var x
    | some (.op _ f) => .op f (fun i ↦ truncPartialTerm d (t.subtree [i.val]))

end AlgebraStructure
end Coterm

namespace PartialTerm
section ToCoterm
variable {Sig : RankedAlphabet.{u}} {X : Type v} {Y : Type w}

/-- Canonical ordered algebra embedding of finite partial terms into partial coterms. -/
def toCoterm : OrderedAlgebraHom Sig (PartialTerm Sig X) (Coterm Sig.ops X) :=
  PartialTerm.evalHom Coterm.var

/-- Definitional equation for `PartialTerm.toCoterm`. -/
theorem toCoterm_def (s : PartialTerm Sig X) :
    toCoterm s = s.eval (A := Coterm Sig.ops X) Coterm.var := rfl

@[simp, grind =] theorem toCoterm_bot : toCoterm (.bot : PartialTerm Sig X) = ⊥ := rfl
@[simp, grind =] theorem toCoterm_var (x : X) :
    toCoterm (.var x : PartialTerm Sig X) = Coterm.var x := rfl
@[simp, grind =] theorem toCoterm_op {n : ℕ} (f : Sig.ops n) (a : Fin n → PartialTerm Sig X) :
    toCoterm (.op f a) = Coterm.op f (fun i ↦ toCoterm (a i)) := rfl

/-- `PartialTerm.toCoterm` is an order embedding. -/
@[simp, grind =] theorem toCoterm_le_iff {s t : PartialTerm Sig X} :
    toCoterm s ≤ toCoterm t ↔ s ≤ t := by
  refine ⟨?_, fun h ↦ toCoterm.monotone h⟩
  induction s generalizing t with
  | bot => intro _; exact bot_le
  | var x =>
    intro h; cases t with
    | bot | op _ _ => have hnil := h [] (.var x) rfl; simp at hnil
    | var _ =>
      have hnil := h [] (.var x) rfl
      simp only [toCoterm_var, Coterm.label_var_nil, Option.some.injEq,
        CotermLabel.var.injEq] at hnil
      exact hnil ▸ le_rfl
  | @op n f a ih =>
    intro h; cases t with
    | bot | var _ => have hnil := h [] (.op n f) rfl; simp at hnil
    | @op m g b =>
      have hnil := h [] (.op n f) rfl
      simp only [toCoterm_op, Coterm.label_op_nil, Option.some.injEq, CotermLabel.op.injEq] at hnil
      rcases hnil with ⟨rfl, hfg⟩
      have hfg' : f = g := (eq_of_heq hfg).symm
      subst hfg'
      have hargs : ∀ i, toCoterm (a i) ≤ toCoterm (b i) := Coterm.op_le_op_iff.mp h
      exact (PartialTerm.op_le_op_iff f).mpr fun i ↦ ih i (hargs i)

/-- `PartialTerm.toCoterm` is injective. -/
theorem toCoterm_injective : Function.Injective (toCoterm (Sig := Sig) (X := X)) :=
  fun _ _ h ↦ le_antisymm (toCoterm_le_iff.mp h.le) (toCoterm_le_iff.mp h.ge)

@[simp, grind =] theorem toCoterm_inj {s t : PartialTerm Sig X} :
    toCoterm s = toCoterm t ↔ s = t := toCoterm_injective.eq_iff

/-- Every `PartialTerm` embeds as a finite coterm. -/
@[simp] theorem isFinite_toCoterm (s : PartialTerm Sig X) : (toCoterm s).IsFinite := by
  induction s with
  | bot => exact Coterm.isFinite_bot
  | var x => exact Coterm.isFinite_var x
  | op _ _ ih => exact Coterm.isFinite_op_iff.mpr ih

@[simp, grind =] theorem finApprox_toCoterm_iff {s t : PartialTerm Sig X} :
    (toCoterm s).FinApprox (toCoterm t) ↔ s ≤ t := by
  rw [Coterm.finApprox_def, and_iff_right (isFinite_toCoterm s), toCoterm_le_iff]

@[simp, grind =] theorem toCoterm_truncPartialTerm (d : ℕ) (t : Coterm Sig.ops X) :
    toCoterm (t.truncPartialTerm d) = t.trunc d := by
  induction d generalizing t with
  | zero => exact (Coterm.trunc_zero t).symm
  | succ _ ih =>
    rcases Coterm.eq_bot_or_eq_var_or_eq_op t with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [Coterm.truncPartialTerm, ih]

/-- Every finite coterm is in the image of `PartialTerm.toCoterm`. -/
theorem exists_toCoterm_eq_of_isFinite {t : Coterm Sig.ops X} (ht : t.IsFinite) :
    ∃ s : PartialTerm Sig X, toCoterm s = t :=
  let ⟨d, hd⟩ := Coterm.exists_trunc_eq_of_isFinite ht
  ⟨t.truncPartialTerm d, (toCoterm_truncPartialTerm d t).trans hd⟩

/-- The range of `PartialTerm.toCoterm` is precisely the set of finite partial coterms. -/
theorem range_toCoterm :
    Set.range (toCoterm (Sig := Sig) (X := X)) = { t : Coterm Sig.ops X | t.IsFinite } := by
  ext t; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ isFinite_toCoterm s, exists_toCoterm_eq_of_isFinite⟩

@[simp, grind =] theorem toCoterm_bind (σ : X → PartialTerm Sig Y) (s : PartialTerm Sig X) :
    toCoterm (s.bind σ) = (toCoterm s).bind (fun x ↦ toCoterm (σ x)) := by
  induction s with | bot => simp | var _ => simp | op _ _ ih => simp [ih]

@[simp, grind =] theorem toCoterm_map (f : X → Y) (s : PartialTerm Sig X) :
    toCoterm (s.map f) = (toCoterm s).map f := by
  induction s with | bot => simp | var _ => simp | op _ _ ih => simp [ih]

/-- Naturality of `PartialTerm.join` with respect to `PartialTerm.map`. -/
theorem join_map (f : X → Y) (t : PartialTerm Sig (PartialTerm Sig X)) :
    join (map (map f) t) = map f (join t) := by
  simp only [join_def, map_def, bind_bind, bind_var, id_eq]

@[simp, grind =] theorem eval_join {A : Type z} [OrderedAlgebra Sig A] (ρ : X → A)
    (T : PartialTerm Sig (PartialTerm Sig X)) :
    eval ρ (join T) = eval (fun s ↦ eval ρ s) T :=
  eval_bind ρ _root_.id T

/-- The partial term monad $(\mathsf{FT}, \mu^{\mathsf{FT}}, \eta^{\mathsf{FT}})$ on `Type u`. -/
def typeMonad (Sig : RankedAlphabet.{u}) : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj X := PartialTerm Sig X
      map f := ↾(PartialTerm.map f)
      map_id _ := by ext1; ext1; funext t; exact PartialTerm.map_id t
      map_comp f g := by ext1; ext1; funext t; exact (PartialTerm.map_map g f t).symm }
  η :=
    { app _ := ↾PartialTerm.var
      naturality _ _ f := by ext1; ext1; funext x; exact (PartialTerm.map_var f x).symm }
  μ :=
    { app _ := ↾PartialTerm.join
      naturality _ _ f := by ext1; ext1; funext t; exact PartialTerm.join_map f t }
  assoc _ := by ext1; ext1; funext t; exact (PartialTerm.join_join t).symm
  left_unit _ := by ext1; ext1; funext t; exact PartialTerm.join_var t
  right_unit _ := by ext1; ext1; funext t; exact PartialTerm.join_map_var t

@[simp, grind =] theorem typeMonad_obj (Sig : RankedAlphabet.{u}) (X : Type u) :
    (typeMonad Sig).obj X = PartialTerm Sig X := rfl
@[simp, grind =] theorem typeMonad_map (Sig : RankedAlphabet.{u}) {X Y : Type u} (f : X ⟶ Y)
    (t : PartialTerm Sig X) : (dsimp% (typeMonad Sig).map f t) = PartialTerm.map f t := rfl
@[simp, grind =] theorem typeMonad_η (Sig : RankedAlphabet.{u}) (X : Type u) (x : X) :
    (dsimp% (typeMonad Sig).η.app X x) = PartialTerm.var x := rfl
@[simp, grind =] theorem typeMonad_μ (Sig : RankedAlphabet.{u}) (X : Type u)
    (T : PartialTerm Sig (PartialTerm Sig X)) :
    (dsimp% (typeMonad Sig).μ.app X T) = PartialTerm.join T := rfl

/-- Every ordered $\Sigma$-algebra $A$ (in particular the free ordered algebra $\mathsf{FT} X$)
carries a canonical Eilenberg–Moore algebra structure for `PartialTerm.typeMonad Sig`. -/
def emAlgebraOfOrderedAlgebra (A : Type u) [OrderedAlgebra Sig A] :
    (PartialTerm.typeMonad Sig).Algebra where
  A := A
  a := ↾(PartialTerm.eval _root_.id)
  unit := by ext1; ext1; funext (x : A); exact PartialTerm.eval_var (Sig := Sig) _root_.id x
  assoc := by
    ext1; ext1; funext (T : PartialTerm Sig (PartialTerm Sig A))
    exact (PartialTerm.eval_join (Sig := Sig) _root_.id T).trans
      (PartialTerm.eval_map (Sig := Sig) _root_.id (PartialTerm.eval _root_.id) T).symm

@[grind =] theorem emAlgebraOfOrderedAlgebra_A (A : Type u) [OrderedAlgebra Sig A] :
    (emAlgebraOfOrderedAlgebra (Sig := Sig) A).A = A := rfl
@[simp, grind =] theorem emAlgebraOfOrderedAlgebra_a_apply (A : Type u) [OrderedAlgebra Sig A]
    (t : PartialTerm Sig A) :
    (dsimp% (emAlgebraOfOrderedAlgebra (Sig := Sig) A).a t) = PartialTerm.eval _root_.id t := rfl

end ToCoterm
end PartialTerm

namespace Coterm
section UniversalAndMonad
variable {Sig : RankedAlphabet.{u}} {X : Type v} {Y : Type w}

/-- Equivalence between `s.FinApprox t` and `s` being the image of a `PartialTerm` below `t`. -/
theorem finApprox_iff_exists_toCoterm {s t : Coterm Sig.ops X} :
    s.FinApprox t ↔ ∃ u : PartialTerm Sig X, PartialTerm.toCoterm u = s ∧ s ≤ t :=
  ⟨fun h ↦ let ⟨u, hu⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite h.1; ⟨u, hu, h.2⟩,
   fun ⟨u, hu, hle⟩ ↦ ⟨hu ▸ PartialTerm.isFinite_toCoterm u, hle⟩⟩

/-- Representation of `Coterm.map` as `Coterm.bind` with variable leaves. -/
theorem map_eq_bind_var {ops : ℕ → Type u} (g : X → Y) (t : Coterm ops X) :
    t.map g = t.bind (fun x ↦ Coterm.var (g x)) := by
  rw [Coterm.bind_eq_join_map]; change t.map g = (t.map (Coterm.var ∘ g)).join
  rw [← Coterm.map_comp g Coterm.var t, Coterm.join_map_var]

/-- `Coterm.map` preserves arbitrary existing least upper bounds. -/
theorem map_isLUB {ops : ℕ → Type u} (g : X → Y) {E : Set (Coterm ops X)} {t : Coterm ops X}
    (ht : IsLUB E t) : IsLUB (Coterm.map g '' E) (t.map g) := by
  have h1 := Coterm.bind_isLUB ht (fun x ↦ Coterm.var (g x))
  have himg : (fun s : Coterm ops X ↦ s.bind (fun x ↦ Coterm.var (g x))) '' E =
      Coterm.map g '' E := by ext u; simp [map_eq_bind_var]
  rw [himg, ← map_eq_bind_var g t] at h1; exact h1

/-- The set of `PartialTerm`s embedding below `t` is countable. -/
theorem countable_toCoterm_le (t : Coterm Sig.ops X) :
    { s : PartialTerm Sig X | PartialTerm.toCoterm s ≤ t }.Countable := by
  have : Countable { u : Coterm Sig.ops X | u.FinApprox t } :=
    (Coterm.finApprox_countable t).to_subtype
  let emb : { s : PartialTerm Sig X | PartialTerm.toCoterm s ≤ t } →
      { u : Coterm Sig.ops X | u.FinApprox t } :=
    fun s ↦ ⟨PartialTerm.toCoterm s.1, PartialTerm.isFinite_toCoterm s.1, s.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (PartialTerm.toCoterm_injective (congrArg Subtype.val h))
  exact Set.countable_coe_iff.mp hemb.countable

/-- Forward map of $\mathsf{CT} X \cong I_\omega(\mathsf{FT} X)$. -/
def toOmegaIdealPartialTerm (t : Coterm Sig.ops X) : OmegaIdeal (PartialTerm Sig X) :=
  OmegaIdeal.ofCountableDirected { s | PartialTerm.toCoterm s ≤ t }
    ⟨.bot, by change PartialTerm.toCoterm .bot ≤ t; simp⟩ (countable_toCoterm_le t)
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      obtain ⟨u, hu, h₁, h₂⟩ := Coterm.finApprox_directed t
        (PartialTerm.toCoterm s₁) ⟨PartialTerm.isFinite_toCoterm s₁, hs₁⟩
        (PartialTerm.toCoterm s₂) ⟨PartialTerm.isFinite_toCoterm s₂, hs₂⟩
      obtain ⟨s₃, rfl⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hu.1
      exact ⟨s₃, hu.2, PartialTerm.toCoterm_le_iff.mp h₁, PartialTerm.toCoterm_le_iff.mp h₂⟩)

@[simp, grind =] theorem mem_toOmegaIdealPartialTerm {t : Coterm Sig.ops X}
    {s : PartialTerm Sig X} : s ∈ toOmegaIdealPartialTerm t ↔ PartialTerm.toCoterm s ≤ t := by
  change s ∈ downClosure { u : PartialTerm Sig X | PartialTerm.toCoterm u ≤ t } ↔ _
  exact ⟨fun ⟨_, hu, hsu⟩ ↦ (PartialTerm.toCoterm.monotone hsu).trans hu,
    fun hs ↦ ⟨s, hs, le_rfl⟩⟩

@[simp] theorem lift_toCoterm_toOmegaIdealPartialTerm (t : Coterm Sig.ops X) :
    OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig) (X := X))
      (toOmegaIdealPartialTerm t) = t := by
  have hlub := OmegaIdeal.isLUB_liftFun (PartialTerm.toCoterm (Sig := Sig) (X := X))
    (toOmegaIdealPartialTerm t)
  have hset : PartialTerm.toCoterm '' (toOmegaIdealPartialTerm t : Set (PartialTerm Sig X)) =
      { u : Coterm Sig.ops X | u.FinApprox t } := by
    ext u; simp only [Set.mem_image, SetLike.mem_coe, mem_toOmegaIdealPartialTerm,
      finApprox_iff_exists_toCoterm]
    exact ⟨fun ⟨s, hs, hsu⟩ ↦ ⟨s, hsu, hsu ▸ hs⟩, fun ⟨s, hsu, hs⟩ ↦ ⟨s, hsu.symm ▸ hs, hsu⟩⟩
  rw [hset] at hlub; exact hlub.unique (Coterm.isLUB_finApprox t)

@[simp] theorem toOmegaIdealPartialTerm_lift_toCoterm (I : OmegaIdeal (PartialTerm Sig X)) :
    toOmegaIdealPartialTerm (OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig)) I) = I := by
  have hdir : DirectedOn (· ≤ ·) (PartialTerm.toCoterm '' (I : Set (PartialTerm Sig X))) := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁₃, h₂₃⟩ := I.directed _ hs₁ _ hs₂
    exact ⟨_, ⟨s₃, hs₃, rfl⟩, PartialTerm.toCoterm.monotone h₁₃, PartialTerm.toCoterm.monotone h₂₃⟩
  have hlub := OmegaIdeal.isLUB_liftFun (PartialTerm.toCoterm (Sig := Sig)) I
  have heq : OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig)) I =
      Coterm.consistentSup _ (Coterm.isConsistent_of_directedOn hdir) :=
    hlub.unique (Coterm.isLUB_consistentSup (Coterm.isConsistent_of_directedOn hdir))
  ext s; rw [mem_toOmegaIdealPartialTerm]
  refine ⟨fun hle ↦ ?_, fun hs ↦ hlub.1 ⟨s, hs, rfl⟩⟩
  obtain ⟨_, ⟨s', hs', rfl⟩, hsv⟩ := exists_mem_of_isFinite_le_consistentSup
    (I.nonempty.image _) hdir (PartialTerm.isFinite_toCoterm s) (heq ▸ hle)
  exact I.lower (PartialTerm.toCoterm_le_iff.mp hsv) hs'

/-- Explicit isomorphism $\mathsf{CT} X \cong I_\omega(\mathsf{FT} X)$ of $\omega$-continuous
$\Sigma$-algebras. -/
noncomputable def omegaIdealPartialTermIso :
    OmegaContinuousIso Sig (Coterm Sig.ops X) (OmegaIdeal (PartialTerm Sig X)) :=
  (OmegaContinuousIso.mk
    { toEquiv :=
        { toFun := OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig) (X := X))
          invFun := toOmegaIdealPartialTerm
          left_inv := toOmegaIdealPartialTerm_lift_toCoterm
          right_inv := lift_toCoterm_toOmegaIdealPartialTerm }
      map_rel_iff' := fun {I J} ↦
        ⟨fun h s hs ↦ by
          have hle : PartialTerm.toCoterm s ≤ OmegaIdeal.lift PartialTerm.toCoterm J :=
            ((OmegaIdeal.isLUB_liftFun PartialTerm.toCoterm I).1 ⟨s, hs, rfl⟩).trans h
          have hmem := mem_toOmegaIdealPartialTerm.mpr hle
          rwa [toOmegaIdealPartialTerm_lift_toCoterm] at hmem,
         fun h ↦ (OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig))).monotone h⟩
      map_bot' := (OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig) (X := X))).map_bot
      map_op' := (OmegaIdeal.lift (PartialTerm.toCoterm (Sig := Sig) (X := X))).map_op }).symm

@[simp, grind =] theorem mem_omegaIdealPartialTermIso {t : Coterm Sig.ops X}
    {s : PartialTerm Sig X} : s ∈ omegaIdealPartialTermIso t ↔ PartialTerm.toCoterm s ≤ t :=
  mem_toOmegaIdealPartialTerm
@[simp, grind =] theorem omegaIdealPartialTermIso_toCoterm (s : PartialTerm Sig X) :
    omegaIdealPartialTermIso (PartialTerm.toCoterm s) = OmegaIdeal.principal s := by ext u; simp
@[simp] theorem omegaIdealPartialTermIso_symm_principal (s : PartialTerm Sig X) :
    omegaIdealPartialTermIso.symm (OmegaIdeal.principal s) = PartialTerm.toCoterm s :=
  OmegaIdeal.lift_principal PartialTerm.toCoterm s

/-- Two $\omega$-continuous morphisms out of `Coterm Sig.ops X` are equal iff they agree on `X`. -/
theorem hom_ext {A : Type w} [OrderedAlgebra Sig A]
    {g₁ g₂ : OmegaContinuousHom Sig (Coterm Sig.ops X) A}
    (h : ∀ x : X, g₁ (.var x) = g₂ (.var x)) : g₁ = g₂ := by
  have hpt : g₁.toOrderedAlgebraHom.comp PartialTerm.toCoterm =
      g₂.toOrderedAlgebraHom.comp PartialTerm.toCoterm := PartialTerm.hom_ext h
  have hiso : g₁.comp omegaIdealPartialTermIso.symm.toOmegaContinuousHom =
      g₂.comp omegaIdealPartialTermIso.symm.toOmegaContinuousHom :=
    OmegaIdeal.hom_ext fun s ↦ by
      simpa [omegaIdealPartialTermIso_symm_principal] using DFunLike.congr_fun hpt s
  ext t; simpa using DFunLike.congr_fun hiso (omegaIdealPartialTermIso t)

section Eval
variable {A : Type w} [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A]

/-- Canonical $\omega$-continuous evaluation morphism $\mathsf{CT} X \to A$ induced by $\rho$. -/
noncomputable def evalHom (ρ : X → A) : OmegaContinuousHom Sig (Coterm Sig.ops X) A :=
  (OmegaIdeal.lift (PartialTerm.evalHom ρ)).comp omegaIdealPartialTermIso.toOmegaContinuousHom
/-- Definitional equation for `Coterm.evalHom`. -/
theorem evalHom_def (ρ : X → A) (t : Coterm Sig.ops X) :
    evalHom (Sig := Sig) ρ t =
      OmegaIdeal.lift (PartialTerm.evalHom ρ) (omegaIdealPartialTermIso t) := rfl
@[simp, grind =] theorem evalHom_toCoterm (ρ : X → A) (s : PartialTerm Sig X) :
    evalHom (Sig := Sig) ρ (PartialTerm.toCoterm s) = s.eval ρ := by simp [evalHom_def]
@[simp, grind =] theorem evalHom_var (ρ : X → A) (x : X) :
    evalHom (Sig := Sig) ρ (.var x) = ρ x := evalHom_toCoterm ρ (.var x)

/-- `evalHom ρ t` is the LUB in `A` of the evaluations of finite approximations of `t`. -/
theorem isLUB_evalHom (ρ : X → A) (t : Coterm Sig.ops X) :
    IsLUB { u : A | ∃ s : PartialTerm Sig X,
      (PartialTerm.toCoterm s).FinApprox t ∧ u = s.eval ρ } (evalHom (Sig := Sig) ρ t) := by
  have h1 := OmegaIdeal.isLUB_liftFun (PartialTerm.evalHom ρ) (omegaIdealPartialTermIso t)
  have hset : (PartialTerm.evalHom ρ '' (omegaIdealPartialTermIso t : Set (PartialTerm Sig X))) =
      { u : A | ∃ s : PartialTerm Sig X,
        (PartialTerm.toCoterm s).FinApprox t ∧ u = s.eval ρ } := by
    ext u; simp only [Set.mem_image, SetLike.mem_coe, mem_omegaIdealPartialTermIso,
      PartialTerm.evalHom_apply, Coterm.finApprox_def, PartialTerm.isFinite_toCoterm, true_and,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, hs, hsu⟩ ↦ ⟨s, hs, hsu.symm⟩, fun ⟨s, hs, hsu⟩ ↦ ⟨s, hs, hsu.symm⟩⟩
  rw [hset] at h1; exact h1

/-- Universal property of the free $\omega$-continuous algebra $\mathsf{CT} X$. -/
noncomputable def liftEquiv : (X → A) ≃ OmegaContinuousHom Sig (Coterm Sig.ops X) A where
  toFun := evalHom; invFun g x := g (.var x)
  left_inv ρ := funext (evalHom_var (Sig := Sig) ρ)
  right_inv _ := hom_ext (evalHom_var (Sig := Sig) _)
@[simp, grind =] theorem liftEquiv_apply (ρ : X → A) (t : Coterm Sig.ops X) :
    liftEquiv (Sig := Sig) ρ t = evalHom (Sig := Sig) ρ t := rfl
@[simp, grind =] theorem liftEquiv_symm_apply
    (g : OmegaContinuousHom Sig (Coterm Sig.ops X) A) (x : X) :
    liftEquiv.symm g x = g (.var x) := rfl
end Eval

/-- Simultaneous substitution `t ↦ t.bind σ` bundled as an $\omega$-continuous morphism. -/
noncomputable def bindHom (σ : X → Coterm Sig.ops Y) :
    OmegaContinuousHom Sig (Coterm Sig.ops X) (Coterm Sig.ops Y) where
  toOrderedAlgebraHom :=
    { toOrderHom := ⟨fun t ↦ t.bind σ, fun _ _ h ↦ Coterm.bind_mono h (fun _ ↦ le_rfl)⟩,
      map_bot' := Coterm.bind_bot σ, map_op' := fun f a ↦ Coterm.bind_op f a σ }
  map_isLUB' _ _ _ _ _ hu := Coterm.bind_isLUB hu σ
@[simp, grind =] theorem bindHom_apply (σ : X → Coterm Sig.ops Y) (t : Coterm Sig.ops X) :
    bindHom (Sig := Sig) σ t = t.bind σ := rfl
/-- `Coterm.evalHom σ` on coterms agrees with `Coterm.bindHom σ`. -/
theorem evalHom_eq_bindHom (σ : X → Coterm Sig.ops Y) :
    evalHom (Sig := Sig) σ = bindHom (Sig := Sig) σ :=
  hom_ext (fun x ↦ (evalHom_var (Sig := Sig) σ x).trans (Coterm.bind_var x σ).symm)

/-- Functorial variable renaming `t ↦ t.map f` bundled as an $\omega$-continuous morphism. -/
noncomputable def mapHom (f : X → Y) :
    OmegaContinuousHom Sig (Coterm Sig.ops X) (Coterm Sig.ops Y) where
  toOrderedAlgebraHom :=
    { toOrderHom := ⟨Coterm.map f, Coterm.map_mono f⟩,
      map_bot' := Coterm.map_bot f, map_op' := fun g a ↦ Coterm.map_op f g a }
  map_isLUB' _ _ _ _ _ hu := Coterm.map_isLUB f hu
@[simp, grind =] theorem mapHom_apply (f : X → Y) (t : Coterm Sig.ops X) :
    mapHom (Sig := Sig) f t = t.map f := rfl

@[simp, grind =] theorem evalHom_bind {A : Type z} [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (ρ : Y → A) (σ : X → Coterm Sig.ops Y)
    (t : Coterm Sig.ops X) :
    evalHom (Sig := Sig) ρ (t.bind σ) =
      evalHom (Sig := Sig) (fun x ↦ evalHom (Sig := Sig) ρ (σ x)) t :=
  DFunLike.congr_fun (hom_ext (fun _ ↦ by simp) :
    (evalHom (Sig := Sig) ρ).comp (bindHom (Sig := Sig) σ) = _) t

@[simp, grind =] theorem evalHom_map {A : Type z} [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (ρ : Y → A) (f : X → Y) (t : Coterm Sig.ops X) :
    evalHom (Sig := Sig) ρ (t.map f) = evalHom (Sig := Sig) (ρ ∘ f) t := by
  rw [map_eq_bind_var, evalHom_bind]; congr 2; funext x; exact evalHom_var (Sig := Sig) ρ (f x)

@[simp, grind =] theorem evalHom_join {A : Type z} [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (ρ : X → A) (T : Coterm Sig.ops (Coterm Sig.ops X)) :
    evalHom (Sig := Sig) ρ T.join =
      evalHom (Sig := Sig) (fun s ↦ evalHom (Sig := Sig) ρ s) T :=
  evalHom_bind (Sig := Sig) ρ _root_.id T

/-- The partial coterm monad $(\mathsf{CT}, \mu^{\mathsf{CT}}, \eta^{\mathsf{CT}})$ on `Type u`. -/
noncomputable def typeMonad (Sig : RankedAlphabet.{u}) : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj X := Coterm Sig.ops X, map f := ↾(Coterm.map f),
      map_id _ := by ext1; ext1; funext t; exact Coterm.map_id t,
      map_comp f g := by ext1; ext1; funext t; exact (Coterm.map_comp f g t).symm }
  η := { app _ := ↾Coterm.var,
         naturality _ _ f := by ext1; ext1; funext x; exact (map_var f x).symm }
  μ := { app _ := ↾Coterm.join, naturality _ _ f := by ext1; ext1; funext t; exact join_map f t }
  assoc _ := by ext1; ext1; funext t; exact (Coterm.join_join t).symm
  left_unit _ := by ext1; ext1; funext t; exact Coterm.join_var t
  right_unit _ := by ext1; ext1; funext t; exact Coterm.join_map_var t

@[simp, grind =] theorem typeMonad_obj (Sig : RankedAlphabet.{u}) (X : Type u) :
    (typeMonad Sig).obj X = Coterm Sig.ops X := rfl
@[simp, grind =] theorem typeMonad_map_apply (Sig : RankedAlphabet.{u}) {X Y : Type u} (f : X ⟶ Y)
    (t : Coterm Sig.ops X) : (dsimp% (typeMonad Sig).map f t) = t.map f := rfl
@[simp, grind =] theorem typeMonad_η_app_apply (Sig : RankedAlphabet.{u}) (X : Type u) (x : X) :
    (dsimp% (typeMonad Sig).η.app X x) = Coterm.var x := rfl
@[simp, grind =] theorem typeMonad_μ_app_apply (Sig : RankedAlphabet.{u}) (X : Type u)
    (T : Coterm Sig.ops (Coterm Sig.ops X)) : (dsimp% (typeMonad Sig).μ.app X T) = T.join := rfl

/-- Every $\omega$-continuous $\Sigma$-algebra $A$ (in particular the free $\omega$-continuous
algebra $\mathsf{CT} X$) carries a canonical Eilenberg–Moore algebra structure for
`Coterm.typeMonad Sig`. -/
noncomputable def emAlgebraOfOmegaContinuous (A : Type u) [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] : (Coterm.typeMonad Sig).Algebra where
  A := A
  a := ↾(Coterm.evalHom (Sig := Sig) _root_.id)
  unit := by ext1; ext1; funext (x : A); exact Coterm.evalHom_var (Sig := Sig) _root_.id x
  assoc := by
    ext1; ext1; funext (T : Coterm Sig.ops (Coterm Sig.ops A))
    exact (Coterm.evalHom_join (Sig := Sig) _root_.id T).trans
      (Coterm.evalHom_map (Sig := Sig) _root_.id (Coterm.evalHom (Sig := Sig) _root_.id) T).symm

@[grind =] theorem emAlgebraOfOmegaContinuous_A (A : Type u) [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] :
    (emAlgebraOfOmegaContinuous (Sig := Sig) A).A = A := rfl
@[simp, grind =] theorem emAlgebraOfOmegaContinuous_a_apply (A : Type u) [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] (t : Coterm Sig.ops A) :
    (dsimp% (emAlgebraOfOmegaContinuous (Sig := Sig) A).a t) =
      Coterm.evalHom (Sig := Sig) _root_.id t := rfl

end UniversalAndMonad
end Coterm

end Papers.arxiv_1612_02106
