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
public import Papers.arxiv_1612_02106.Variety

/-!
# Δ-Generated Subalgebras of ω-Continuous Algebras and Completion by Δ-Ideals

This module formalizes the $\Delta$-ideal completion construction from Section 5 ("Main Result") of
Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras"
(`arXiv:1612.02106v5`):

1. **$\Delta$-generated subalgebras of $\omega$-continuous algebras (`deltaImageSubalgebra`)**:
   for any $\omega$-continuous $\Sigma$-algebra $M$ and generator map $\rho : Y \to M$, the subset
   $\{ t^M(\rho) \mid t \in \Delta Y \} \subseteq M$ forms an ordered subalgebra that is itself a
   $\Delta$-regular algebra, with $\Delta$-evaluation given by restricting $\omega$-continuous
   coterm evaluation in $M$.
2. **Completion by $\Delta$-ideals $I_\Delta(A)$ (`IsDeltaIdeal`, `DeltaIdeal`)**:
   a $\Delta$-ideal of an ordered $\Sigma$-algebra $A$ is the downward closure $B\downarrow$ of a
   $\Delta$-set $B \subseteq A$. The $\Delta$-ideals form an ordered subalgebra
   $I_\Delta(A) \subseteq I_\omega(A)$ that is the free completion of $A$ to a $\Delta$-algebra
   (`DeltaIdeal.liftEquiv`), with unit $\eta^{I_\Delta}_A : a \mapsto \{a\}\downarrow$,
   multiplication $\mu^{I_\Delta}_A : \mathcal{I} \mapsto \bigcup \mathcal{I}$, and counit
   $\bigvee : I_\Delta(B) \to B$ satisfying condition `\eqref{eq:continuous}`.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `OmegaContinuousHom.toDeltaRegularHom`, `deltaImageSubalgebra`, `DeltaImageAlgebra`,
  `instIsDeltaRegularAlgebraDeltaImageAlgebra`, `deltaImageSubtypeHom`, `deltaImageEvalHom`,
  `deltaImage_hom_ext`: $\Delta$-generated subalgebra of an $\omega$-continuous algebra and its
  $\Delta$-regular algebra structure.
- `evalHom_principalHom_eq_ofCountableDirected`, `coe_evalHom_principalHom`, `IsDeltaIdeal`,
  `isDeltaIdeal_iff_mem_deltaImageSubalgebra`, `deltaIdealSubalgebra`, `DeltaIdeal`,
  `DeltaIdeal.instIsDeltaRegularAlgebra`, `DeltaIdeal.ofDeltaSet`, `DeltaIdeal.ofObj`,
  `DeltaIdeal.ofObjHom`, `DeltaIdeal.principal`, `DeltaIdeal.principalHom`,
  `DeltaIdeal.subtypeDeltaHom`, `DeltaIdeal.satisfiesInequalities`: $\Delta$-ideals and their
  $\Delta$-regular algebra and inequality-preservation properties.
- `DeltaIdeal.isLUB_image_ofObj`, `DeltaIdeal.exists_isLUB_image`, `DeltaIdeal.liftFun`,
  `DeltaIdeal.lift`, `DeltaIdeal.hom_ext`, `DeltaIdeal.liftEquiv`, `DeltaIdeal.supHom`,
  `DeltaIdeal.join`, `DeltaIdeal.join_principal`, `DeltaIdeal.join_map_principal`,
  `DeltaIdeal.join_op`: universal property of the free $\Delta$-ideal completion $I_\Delta(A)$,
  counit $\bigvee$, and monad multiplication $\mu^{I_\Delta}_A$.

## Source correspondence

References Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered
Algebras", `arXiv:1612.02106v5` (`Regalg.tex`, Section 5,
lines 510–571, and Section 4, line 332):
- $\Delta$-generated subalgebras of $\omega$-continuous algebras (lines 521–526):
  `OmegaContinuousHom.toDeltaRegularHom`, `deltaImageSubalgebra`, `DeltaImageAlgebra`,
  `instIsDeltaRegularAlgebraDeltaImageAlgebra`, `deltaImageSubtypeHom`, `deltaImageEvalHom`,
  `deltaImage_hom_ext`.
- $\Delta$-ideals and completion by $\Delta$-ideals (line 332; lines 549–570,
  `\eqref{eq:continuous}`): `IsDeltaIdeal`, `deltaIdealSubalgebra`, `DeltaIdeal`,
  `DeltaIdeal.principalHom`, `DeltaIdeal.liftEquiv`, `DeltaIdeal.supHom`, `DeltaIdeal.join`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

universe u

/-! ### 1. Δ-Generated Subalgebras of ω-Continuous Algebras -/

section DeltaImageSubalgebra

variable {Sig : RankedAlphabet.{u}} (Δ : QuasiRegularFamily Sig)
  {Y M N : Type u} [OrderedAlgebra Sig M] [IsOmegaContinuousAlgebra Sig M]
  [OrderedAlgebra Sig N] [IsOmegaContinuousAlgebra Sig N]

/-- Every $\omega$-continuous algebra morphism between $\omega$-continuous algebras is a
$\Delta$-algebra morphism for every quasi-regular family $\Delta$. -/
def OmegaContinuousHom.toDeltaRegularHom (g : OmegaContinuousHom Sig M N) :
    DeltaRegularHom Δ M N :=
  DeltaRegularHom.ofOrderedAlgebraHom g.toOrderedAlgebraHom fun _ hD _ hu ↦
    g.map_isLUB hD.nonempty hD.countable hD.directed hu

@[simp, grind =]
theorem OmegaContinuousHom.toDeltaRegularHom_apply (g : OmegaContinuousHom Sig M N) (m : M) :
    g.toDeltaRegularHom Δ m = g m := rfl

/-- The ordered subalgebra $\{ t^M(\rho) \mid t \in \Delta Y \} \subseteq M$ of an
$\omega$-continuous $\Sigma$-algebra $M$ consisting of all elements denoted by coterms in
$\Delta Y$ under $\rho : Y \to M$. -/
noncomputable def deltaImageSubalgebra (ρ : Y → M) : OrderedSubalgebra Sig M where
  carrier := { m : M | ∃ t : Δ.Obj Y, Coterm.evalHom (Sig := Sig) ρ t.1 = m }
  bot_mem' := ⟨⊥, (Coterm.evalHom (Sig := Sig) ρ).map_bot⟩
  op_mem' f a ha := by
    choose t ht using ha
    refine ⟨OrderedAlgebra.op f t, ?_⟩
    change Coterm.evalHom (Sig := Sig) ρ (OrderedAlgebra.op f (fun i ↦ (t i).1)) =
      OrderedAlgebra.op f a
    rw [(Coterm.evalHom (Sig := Sig) ρ).map_op]
    congr 1; funext i; exact ht i

/-- Carrier type of `deltaImageSubalgebra Δ ρ`. -/
abbrev DeltaImageAlgebra (ρ : Y → M) : Type u := ↥(deltaImageSubalgebra Δ ρ)

variable {Δ}

@[simp, grind =]
theorem mem_deltaImageSubalgebra_iff {ρ : Y → M} {m : M} :
    m ∈ deltaImageSubalgebra Δ ρ ↔
      ∃ t : Δ.Obj Y, Coterm.evalHom (Sig := Sig) ρ t.1 = m := Iff.rfl

variable (Δ)

/-- Evaluation of a coterm `t : Δ.Obj Y` in `DeltaImageAlgebra Δ ρ`. -/
noncomputable def deltaImageEval (ρ : Y → M) (t : Δ.Obj Y) : DeltaImageAlgebra Δ ρ :=
  ⟨Coterm.evalHom (Sig := Sig) ρ t.1, t, rfl⟩

@[simp, grind =]
theorem coe_deltaImageEval (ρ : Y → M) (t : Δ.Obj Y) :
    ((deltaImageEval Δ ρ t : DeltaImageAlgebra Δ ρ) : M) =
      Coterm.evalHom (Sig := Sig) ρ t.1 := rfl

/-- `deltaImageEval Δ ρ` is surjective onto `DeltaImageAlgebra Δ ρ`. -/
theorem deltaImageEval_surjective (ρ : Y → M) :
    Function.Surjective (deltaImageEval Δ ρ) := fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩

/-- Generator embedding $Y \to \text{DeltaImageAlgebra } \Delta\ \rho$. -/
noncomputable def deltaImageVar (ρ : Y → M) (y : Y) : DeltaImageAlgebra Δ ρ :=
  deltaImageEval Δ ρ (Δ.var y)

@[simp, grind =]
theorem coe_deltaImageVar (ρ : Y → M) (y : Y) :
    ((deltaImageVar Δ ρ y : DeltaImageAlgebra Δ ρ) : M) = ρ y :=
  Coterm.evalHom_var (Sig := Sig) ρ y

@[simp, grind =]
theorem deltaImageEval_var (ρ : Y → M) (y : Y) :
    deltaImageEval Δ ρ (Δ.var y) = deltaImageVar Δ ρ y := rfl

/-- For any coterm $T \in \Delta(\text{DeltaImageAlgebra } \Delta\ \rho)$, evaluating $T$ in the
ambient $\omega$-continuous algebra $M$ yields an element of `deltaImageSubalgebra Δ ρ`. -/
theorem evalHom_subtype_mem_deltaImageSubalgebra (ρ : Y → M)
    {T : Coterm Sig.ops (DeltaImageAlgebra Δ ρ)}
    (hT : T ∈ Δ.subalg (DeltaImageAlgebra Δ ρ)) :
    Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T ∈
      deltaImageSubalgebra Δ ρ := by
  choose σ hσ using fun s : DeltaImageAlgebra Δ ρ ↦ s.2
  refine ⟨⟨T.bind (fun s ↦ (σ s).1), Δ.bind_mem hT (fun s ↦ (σ s).2)⟩, ?_⟩
  rw [Coterm.evalHom_bind]
  exact congrArg (fun f ↦ Coterm.evalHom (Sig := Sig) f T) (funext hσ)

omit [IsOmegaContinuousAlgebra Sig M] in
private theorem isLUB_subtype_of_isLUB_image {S : OrderedSubalgebra Sig M}
    {D : Set S} {u : S} (hu : IsLUB (S.subtype '' D) (S.subtype u)) : IsLUB D u :=
  ⟨fun s hs ↦ hu.1 ⟨s, hs, rfl⟩,
   fun w hw ↦ hu.2 (by rintro _ ⟨s, hs, rfl⟩; exact hw hs)⟩

private theorem isLUB_finApproxEval_deltaImage (ρ : Y → M)
    {T : Coterm Sig.ops (DeltaImageAlgebra Δ ρ)}
    (hT : T ∈ Δ.subalg (DeltaImageAlgebra Δ ρ)) :
    IsLUB (Coterm.finApproxEval (DeltaImageAlgebra Δ ρ) T)
      ⟨Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T,
        evalHom_subtype_mem_deltaImageSubalgebra Δ ρ hT⟩ := by
  refine isLUB_subtype_of_isLUB_image ?_
  rw [Coterm.image_finApproxEval_eq (deltaImageSubalgebra Δ ρ).subtype T]
  have h1 := Coterm.isLUB_evalHom (Sig := Sig) (_root_.id : M → M)
    (T.map (deltaImageSubalgebra Δ ρ).subtype)
  rw [Coterm.evalHom_map] at h1
  exact h1

/-- For any $\omega$-continuous algebra $M$ and $\rho : Y \to M$, `DeltaImageAlgebra Δ ρ` is a
$\Delta$-regular algebra. -/
instance instIsDeltaRegularAlgebraDeltaImageAlgebra (ρ : Y → M) :
    IsDeltaRegularAlgebra Δ (DeltaImageAlgebra Δ ρ) where
  exists_isLUB_deltaSet := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨⟨Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T,
      evalHom_subtype_mem_deltaImageSubalgebra Δ ρ hT⟩,
      isLUB_finApproxEval_deltaImage Δ ρ hT⟩
  map_op_isLUB_deltaSet f D hD u hu := by
    have hu_coe : ∀ i, IsLUB ((deltaImageSubalgebra Δ ρ).subtype '' D i) (u i).1 := fun i ↦ by
      obtain ⟨T, hT, hDi⟩ := hD i
      have hT_lub := hDi ▸ isLUB_finApproxEval_deltaImage Δ ρ hT
      have heq : u i = ⟨Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T,
          evalHom_subtype_mem_deltaImageSubalgebra Δ ρ hT⟩ := (hu i).unique hT_lub
      rw [heq, hDi, Coterm.image_finApproxEval_eq (deltaImageSubalgebra Δ ρ).subtype T]
      have h1 := Coterm.isLUB_evalHom (Sig := Sig) (_root_.id : M → M)
        (T.map (deltaImageSubalgebra Δ ρ).subtype)
      rw [Coterm.evalHom_map] at h1
      exact h1
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB f
      (fun i ↦ (deltaImageSubalgebra Δ ρ).subtype '' D i)
      (fun i ↦ (hD i).nonempty.image _) (fun i ↦ (hD i).countable.image _)
      (fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hxz, hyz⟩ := (hD i).directed x hx y hy
        exact ⟨z.1, ⟨z, hz, rfl⟩, hxz, hyz⟩)
      (fun i ↦ (u i).1) hu_coe
    refine isLUB_subtype_of_isLUB_image ?_
    have himg : (deltaImageSubalgebra Δ ρ).subtype ''
        { y : DeltaImageAlgebra Δ ρ | ∃ a : Fin _ → DeltaImageAlgebra Δ ρ,
          (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } =
        { y : M | ∃ a : Fin _ → M,
          (∀ i, a i ∈ (deltaImageSubalgebra Δ ρ).subtype '' D i) ∧
          y = OrderedAlgebra.op f a } := by
      ext m; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨fun i ↦ (a i).1, fun i ↦ ⟨a i, ha i, rfl⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        choose b hb hba using ha
        refine ⟨OrderedAlgebra.op f b, ⟨b, hb, rfl⟩, ?_⟩
        change OrderedAlgebra.op f (fun i ↦ (b i).1) = OrderedAlgebra.op f a
        congr 1; funext i; exact hba i
    rwa [himg]

@[simp, grind =]
theorem coe_deltaEval_deltaImageAlgebra (ρ : Y → M)
    (T : Δ.Obj (DeltaImageAlgebra Δ ρ)) :
    ((deltaEval Δ T : DeltaImageAlgebra Δ ρ) : M) =
      Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T.1 := by
  have heq : deltaEval Δ T =
      ⟨Coterm.evalHom (Sig := Sig) (deltaImageSubalgebra Δ ρ).subtype T.1,
        evalHom_subtype_mem_deltaImageSubalgebra Δ ρ T.2⟩ :=
    deltaEval_eq_of_isLUB (isLUB_finApproxEval_deltaImage Δ ρ T.2)
  exact congrArg Subtype.val heq

/-- The canonical inclusion `DeltaImageAlgebra Δ ρ → M` is a morphism of $\Delta$-algebras. -/
noncomputable def deltaImageSubtypeHom (ρ : Y → M) :
    DeltaRegularHom Δ (DeltaImageAlgebra Δ ρ) M where
  toOrderHom := (deltaImageSubalgebra Δ ρ).subtype.toOrderHom
  map_bot' := rfl
  map_deltaEval' T := by
    change ((deltaEval Δ T : DeltaImageAlgebra Δ ρ) : M) =
      deltaEval Δ (Δ.map (deltaImageSubalgebra Δ ρ).subtype T)
    rw [coe_deltaEval_deltaImageAlgebra, deltaEval_eq_evalHom]
    exact (Coterm.evalHom_map (Sig := Sig) (_root_.id : M → M)
      (deltaImageSubalgebra Δ ρ).subtype T.1).symm

@[simp, grind =]
theorem deltaImageSubtypeHom_apply (ρ : Y → M) (s : DeltaImageAlgebra Δ ρ) :
    deltaImageSubtypeHom Δ ρ s = s.1 := rfl

/-- `deltaImageEval Δ ρ` bundled as a surjective morphism of $\Delta$-algebras
$\Delta Y \to \text{DeltaImageAlgebra } \Delta\ \rho$. -/
noncomputable def deltaImageEvalHom (ρ : Y → M) :
    DeltaRegularHom Δ (Δ.Obj Y) (DeltaImageAlgebra Δ ρ) where
  toOrderHom :=
    ⟨deltaImageEval Δ ρ, fun _ _ h ↦ (Coterm.evalHom (Sig := Sig) ρ).monotone h⟩
  map_bot' := Subtype.ext (Coterm.evalHom (Sig := Sig) ρ).map_bot
  map_deltaEval' T := by
    apply Subtype.ext
    rw [deltaEval_obj, coe_deltaImageEval, coe_deltaEval_deltaImageAlgebra,
      QuasiRegularFamily.coe_join, Coterm.evalHom_bind, QuasiRegularFamily.coe_map,
      Coterm.evalHom_map]
    rfl

@[simp, grind =]
theorem deltaImageEvalHom_apply (ρ : Y → M) (t : Δ.Obj Y) :
    deltaImageEvalHom Δ ρ t = deltaImageEval Δ ρ t := rfl

/-- Every `deltaImageEval Δ ρ t` equals `deltaEval Δ (Δ.map (deltaImageVar Δ ρ) t)` in
`DeltaImageAlgebra Δ ρ`. -/
theorem deltaImageEval_eq_deltaEval_map (ρ : Y → M) (t : Δ.Obj Y) :
    deltaImageEval Δ ρ t = deltaEval Δ (Δ.map (deltaImageVar Δ ρ) t) := by
  apply Subtype.ext
  rw [coe_deltaImageEval, coe_deltaEval_deltaImageAlgebra, QuasiRegularFamily.coe_map,
    Coterm.evalHom_map]
  exact congrArg (fun f ↦ Coterm.evalHom (Sig := Sig) f t.1)
    (funext fun y ↦ (coe_deltaImageVar Δ ρ y).symm)

/-- Two $\Delta$-algebra morphisms out of `DeltaImageAlgebra Δ ρ` are equal iff they agree on
`deltaImageVar Δ ρ y` for all $y \in Y$. -/
theorem deltaImage_hom_ext {ρ : Y → M} {B : Type u} [OrderedAlgebra Sig B]
    [IsDeltaRegularAlgebra Δ B] {g₁ g₂ : DeltaRegularHom Δ (DeltaImageAlgebra Δ ρ) B}
    (h : ∀ y : Y, g₁ (deltaImageVar Δ ρ y) = g₂ (deltaImageVar Δ ρ y)) : g₁ = g₂ := by
  ext s
  obtain ⟨t, rfl⟩ := deltaImageEval_surjective Δ ρ s
  rw [deltaImageEval_eq_deltaEval_map, g₁.map_deltaEval, g₂.map_deltaEval]
  have hmap : Δ.map g₁ (Δ.map (deltaImageVar Δ ρ) t) =
      Δ.map g₂ (Δ.map (deltaImageVar Δ ρ) t) := by
    apply Subtype.ext
    change (t.1.map (deltaImageVar Δ ρ)).map g₁ = (t.1.map (deltaImageVar Δ ρ)).map g₂
    rw [Coterm.map_comp, Coterm.map_comp]
    have hfun : (g₁ ∘ deltaImageVar Δ ρ) = (g₂ ∘ deltaImageVar Δ ρ) := funext h
    rw [hfun]
  rw [hmap]

end DeltaImageSubalgebra

/-! ### 2. Δ-Ideals and Free Completion of an Ordered Algebra to a Δ-Algebra -/

section DeltaIdeals

variable {Sig : RankedAlphabet.{u}} (Δ : QuasiRegularFamily Sig)

/-- In `OmegaIdeal A`, evaluating a partial coterm $t \in \mathsf{CT} A$ along the principal-ideal
embedding `OmegaIdeal.principalHom Sig A` produces the $\omega$-ideal generated by the countable
nonempty directed set `Coterm.finApproxEval A t`. -/
theorem evalHom_principalHom_eq_ofCountableDirected (A : Type u) [OrderedAlgebra Sig A]
    (t : Coterm Sig.ops A) :
    Coterm.evalHom (Sig := Sig) (OmegaIdeal.principalHom Sig A) t =
      OmegaIdeal.ofCountableDirected (Coterm.finApproxEval A t)
        (Coterm.finApproxEval_nonempty A t) (Coterm.finApproxEval_countable A t)
        (Coterm.finApproxEval_directed A t) := by
  have h1 := Coterm.isLUB_evalHom (Sig := Sig) (OmegaIdeal.principalHom Sig A) t
  let I₀ := OmegaIdeal.ofCountableDirected (Coterm.finApproxEval A t)
    (Coterm.finApproxEval_nonempty A t) (Coterm.finApproxEval_countable A t)
    (Coterm.finApproxEval_directed A t)
  have h2 : IsLUB (OmegaIdeal.principal '' Coterm.finApproxEval A t) I₀ :=
    OmegaIdeal.isLUB_principal_image_of_eq_downClosure (I := I₀) rfl
  have hset : { u : OmegaIdeal A | ∃ s : PartialTerm Sig A,
      (PartialTerm.toCoterm s).FinApprox t ∧
      u = s.eval (OmegaIdeal.principalHom Sig A) } =
      OmegaIdeal.principal '' Coterm.finApproxEval A t := by
    ext J; simp only [Set.mem_ofPred_eq, Set.mem_image, Coterm.mem_finApproxEval]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.eval _root_.id, ⟨s, hs, rfl⟩, ?_⟩
      exact PartialTerm.map_eval (OmegaIdeal.principalHom Sig A) _root_.id s
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      exact PartialTerm.map_eval (OmegaIdeal.principalHom Sig A) _root_.id s
  rw [hset] at h1
  exact h1.unique h2

/-- Carrier set of `Coterm.evalHom (OmegaIdeal.principalHom Sig A) t`. -/
@[simp, grind =]
theorem coe_evalHom_principalHom (A : Type u) [OrderedAlgebra Sig A]
    (t : Coterm Sig.ops A) :
    ((Coterm.evalHom (Sig := Sig) (OmegaIdeal.principalHom Sig A) t : OmegaIdeal A) : Set A) =
      downClosure (Coterm.finApproxEval A t) := by
  rw [evalHom_principalHom_eq_ofCountableDirected, OmegaIdeal.coe_ofCountableDirected]

/-- An $\omega$-ideal $I \in I_\omega(A)$ is a *$\Delta$-ideal* (Section 4, line 332; Section 5,
line 558) if it is the downward closure $B\downarrow$ of a $\Delta$-set $B \subseteq A$. -/
def IsDeltaIdeal (A : Type u) [OrderedAlgebra Sig A] (I : OmegaIdeal A) : Prop :=
  ∃ B : Set A, IsDeltaSet Δ A B ∧ (I : Set A) = downClosure B

/-- Definitional equation for `IsDeltaIdeal`. -/
theorem isDeltaIdeal_def (A : Type u) [OrderedAlgebra Sig A] (I : OmegaIdeal A) :
    IsDeltaIdeal Δ A I = (∃ B : Set A, IsDeltaSet Δ A B ∧ (I : Set A) = downClosure B) := rfl

variable {Δ} in
@[simp, grind =]
theorem isDeltaIdeal_iff {A : Type u} [OrderedAlgebra Sig A] {I : OmegaIdeal A} :
    IsDeltaIdeal Δ A I ↔ ∃ B : Set A, IsDeltaSet Δ A B ∧ (I : Set A) = downClosure B := Iff.rfl

/-- An $\omega$-ideal $I \in I_\omega(A)$ is a $\Delta$-ideal iff it lies in the image of
$\Delta A$ under `Coterm.evalHom (OmegaIdeal.principalHom Sig A)`. -/
theorem isDeltaIdeal_iff_mem_deltaImageSubalgebra {A : Type u} [OrderedAlgebra Sig A]
    {I : OmegaIdeal A} :
    IsDeltaIdeal Δ A I ↔
      I ∈ deltaImageSubalgebra Δ (OmegaIdeal.principalHom Sig A) := by
  simp only [isDeltaIdeal_iff, isDeltaSet_iff, mem_deltaImageSubalgebra_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hI⟩
    refine ⟨⟨t, ht⟩, SetLike.coe_injective ?_⟩
    rw [coe_evalHom_principalHom, hI]
  · rintro ⟨t, rfl⟩
    exact ⟨Coterm.finApproxEval A t.1, ⟨t.1, t.2, rfl⟩, coe_evalHom_principalHom A t.1⟩

/-- The ordered subalgebra $I_\Delta(A) \subseteq I_\omega(A)$ of all $\Delta$-ideals of $A$. -/
noncomputable def deltaIdealSubalgebra (A : Type u) [OrderedAlgebra Sig A] :
    OrderedSubalgebra Sig (OmegaIdeal A) :=
  deltaImageSubalgebra Δ (OmegaIdeal.principalHom Sig A)

@[simp, grind =]
theorem mem_deltaIdealSubalgebra_iff {A : Type u} [OrderedAlgebra Sig A] {I : OmegaIdeal A} :
    I ∈ deltaIdealSubalgebra Δ A ↔ IsDeltaIdeal Δ A I :=
  (isDeltaIdeal_iff_mem_deltaImageSubalgebra Δ).symm

/-- The type $I_\Delta(A)$ of $\Delta$-ideals of an ordered $\Sigma$-algebra $A$. -/
abbrev DeltaIdeal (A : Type u) [OrderedAlgebra Sig A] : Type u :=
  ↥(deltaIdealSubalgebra Δ A)

namespace DeltaIdeal

variable {A B : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]

/-- For every ordered $\Sigma$-algebra $A$, $I_\Delta(A)$ is a $\Delta$-regular algebra. -/
instance instIsDeltaRegularAlgebra : IsDeltaRegularAlgebra Δ (DeltaIdeal Δ A) :=
  instIsDeltaRegularAlgebraDeltaImageAlgebra Δ (OmegaIdeal.principalHom Sig A)

/-- Construct a $\Delta$-ideal from a $\Delta$-set $B \subseteq A$. -/
noncomputable def ofDeltaSet {B : Set A} (hB : IsDeltaSet Δ A B) : DeltaIdeal Δ A :=
  ⟨OmegaIdeal.ofCountableDirected B hB.nonempty hB.countable hB.directed,
    (mem_deltaIdealSubalgebra_iff Δ).mpr ⟨B, hB, rfl⟩⟩

@[simp, grind =]
theorem coe_ofDeltaSet {B : Set A} (hB : IsDeltaSet Δ A B) :
    (((ofDeltaSet Δ hB : DeltaIdeal Δ A) : OmegaIdeal A) : Set A) = downClosure B := rfl

/-- Construct the $\Delta$-ideal $(\text{Coterm.finApproxEval } A\ t.1)\downarrow$ generated by
`t : Δ.Obj A`. -/
noncomputable def ofObj (t : Δ.Obj A) : DeltaIdeal Δ A :=
  deltaImageEval Δ (OmegaIdeal.principalHom Sig A) t

@[simp, grind =]
theorem coe_ofObj (t : Δ.Obj A) :
    (((ofObj Δ t : DeltaIdeal Δ A) : OmegaIdeal A) : Set A) =
      downClosure (Coterm.finApproxEval A t.1) := by
  change ((Coterm.evalHom (Sig := Sig) (OmegaIdeal.principalHom Sig A) t.1 : OmegaIdeal A) :
    Set A) = downClosure (Coterm.finApproxEval A t.1)
  exact coe_evalHom_principalHom A t.1

/-- `DeltaIdeal.ofObj Δ` is surjective onto `DeltaIdeal Δ A`. -/
theorem ofObj_surjective : Function.Surjective (ofObj Δ (A := A)) :=
  deltaImageEval_surjective Δ (OmegaIdeal.principalHom Sig A)

/-- `DeltaIdeal.ofObj Δ` bundled as a surjective $\Delta$-algebra morphism
$\Delta A \to I_\Delta(A)$. -/
noncomputable def ofObjHom : DeltaRegularHom Δ (Δ.Obj A) (DeltaIdeal Δ A) :=
  deltaImageEvalHom Δ (OmegaIdeal.principalHom Sig A)

@[simp, grind =]
theorem ofObjHom_apply (t : Δ.Obj A) : ofObjHom Δ t = ofObj Δ t := rfl

/-- The principal $\Delta$-ideal $\{a\}\downarrow$ generated by $a \in A$. -/
noncomputable def principal (a : A) : DeltaIdeal Δ A :=
  deltaImageVar Δ (OmegaIdeal.principalHom Sig A) a

@[simp, grind =]
theorem coe_principal (a : A) :
    ((principal Δ a : DeltaIdeal Δ A) : OmegaIdeal A) = OmegaIdeal.principal a :=
  coe_deltaImageVar Δ (OmegaIdeal.principalHom Sig A) a

/-- Membership in the underlying $\omega$-ideal of `DeltaIdeal.principal Δ a`. -/
@[grind =]
theorem mem_principal_iff {a x : A} :
    x ∈ ((principal Δ a : DeltaIdeal Δ A) : OmegaIdeal A) ↔ x ≤ a := by
  rw [coe_principal, OmegaIdeal.mem_principal]

@[simp, grind =]
theorem ofObj_var (a : A) : ofObj Δ (Δ.var a) = principal Δ a := rfl

variable (A) in
/-- The unit $\eta^{I_\Delta}_A : A \to I_\Delta(A)$ embedding $A$ into its $\Delta$-ideal
completion via $a \mapsto \{a\}\downarrow$. -/
noncomputable def principalHom : OrderedAlgebraHom Sig A (DeltaIdeal Δ A) where
  toOrderHom :=
    ⟨principal Δ, fun _ _ h ↦ by
      change ((principal Δ _ : DeltaIdeal Δ A) : OmegaIdeal A) ≤
        ((principal Δ _ : DeltaIdeal Δ A) : OmegaIdeal A)
      rw [coe_principal, coe_principal]
      exact OmegaIdeal.principal_le_principal_iff.mpr h⟩
  map_bot' := Subtype.ext <| by
    change ((principal Δ ⊥ : DeltaIdeal Δ A) : OmegaIdeal A) = ⊥
    exact coe_principal Δ ⊥
  map_op' f a := Subtype.ext <| by
    change ((principal Δ (OrderedAlgebra.op f a) : DeltaIdeal Δ A) : OmegaIdeal A) =
      OrderedAlgebra.op f (fun i ↦ ((principal Δ (a i) : DeltaIdeal Δ A) : OmegaIdeal A))
    rw [coe_principal]
    exact ((OmegaIdeal.principalHom Sig A).map_op f a).trans
      (congrArg (OrderedAlgebra.op f) (funext fun i ↦ (coe_principal Δ (a i)).symm))

@[simp, grind =]
theorem principalHom_apply (a : A) : principalHom Δ A a = principal Δ a := rfl

/-- `DeltaIdeal.principalHom Δ A` is an order embedding. -/
@[simp, grind =]
theorem principal_le_principal_iff {a₁ a₂ : A} :
    principal Δ a₁ ≤ principal Δ a₂ ↔ a₁ ≤ a₂ := by
  change ((principal Δ a₁ : DeltaIdeal Δ A) : OmegaIdeal A) ≤
    ((principal Δ a₂ : DeltaIdeal Δ A) : OmegaIdeal A) ↔ a₁ ≤ a₂
  rw [coe_principal, coe_principal, OmegaIdeal.principal_le_principal_iff]

/-- `DeltaIdeal.principal Δ` is injective. -/
theorem principal_injective : Function.Injective (principal Δ (A := A)) :=
  fun _ _ h ↦ le_antisymm ((principal_le_principal_iff Δ).mp h.le)
    ((principal_le_principal_iff Δ).mp h.ge)

variable (A) in
/-- The canonical inclusion $I_\Delta(A) \hookrightarrow I_\omega(A)$ as a $\Delta$-algebra
morphism. -/
noncomputable def subtypeDeltaHom : DeltaRegularHom Δ (DeltaIdeal Δ A) (OmegaIdeal A) :=
  deltaImageSubtypeHom Δ (OmegaIdeal.principalHom Sig A)

@[simp, grind =]
theorem subtypeDeltaHom_apply (I : DeltaIdeal Δ A) : subtypeDeltaHom Δ A I = I.1 := rfl

/-- Satisfaction of finite-term inequalities $E$ passes from $A$ to $I_\Delta(A)$. -/
theorem satisfiesInequalities {E : Set (Inequality Sig)} (hA : SatisfiesInequalities A E) :
    SatisfiesInequalities (DeltaIdeal Δ A) E :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_omegaIdeal hA) (deltaIdealSubalgebra Δ A)

section UniversalProperty

variable [IsDeltaRegularAlgebra Δ B]

/-- For any ordered algebra morphism $h : A \to B$ into a $\Delta$-regular algebra $B$ and any
$t : \Delta.\text{Obj } A$, `deltaEval Δ (Δ.map h t)` is the least upper bound in $B$ of
`h '' (ofObj Δ t).1`. -/
theorem isLUB_image_ofObj (h : OrderedAlgebraHom Sig A B) (t : Δ.Obj A) :
    IsLUB (h '' (((ofObj Δ t : DeltaIdeal Δ A) : OmegaIdeal A) : Set A))
      (deltaEval Δ (Δ.map h t)) := by
  rw [coe_ofObj]
  have hlub : IsLUB (h '' Coterm.finApproxEval A t.1) (deltaEval Δ (Δ.map h t)) := by
    rw [Coterm.image_finApproxEval_eq h t.1]
    exact isLUB_deltaEval Δ (Δ.map h t)
  refine ⟨?_, fun u hu ↦ hlub.2 ?_⟩
  · rintro _ ⟨x, ⟨a, ha, hxa⟩, rfl⟩
    exact (h.monotone hxa).trans (hlub.1 ⟨a, ha, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu ⟨x, subset_downClosure _ hx, rfl⟩

/-- For any ordered algebra morphism $h : A \to B$ into a $\Delta$-regular algebra $B$ and any
$\Delta$-ideal $I \in I_\Delta(A)$, the image $h '' I$ admits a least upper bound in $B$. -/
theorem exists_isLUB_image (h : OrderedAlgebraHom Sig A B) (I : DeltaIdeal Δ A) :
    ∃ u : B, IsLUB (h '' ((I.1 : OmegaIdeal A) : Set A)) u := by
  obtain ⟨t, rfl⟩ := ofObj_surjective Δ I
  exact ⟨deltaEval Δ (Δ.map h t), isLUB_image_ofObj Δ h t⟩

/-- Underlying function of the free-completion extension $I_\Delta(A) \to B$ of $h : A \to B$. -/
noncomputable def liftFun (h : OrderedAlgebraHom Sig A B) (I : DeltaIdeal Δ A) : B :=
  (exists_isLUB_image Δ h I).choose

/-- `DeltaIdeal.liftFun Δ h I` is the least upper bound of $h '' I$ in $B$. -/
theorem isLUB_liftFun (h : OrderedAlgebraHom Sig A B) (I : DeltaIdeal Δ A) :
    IsLUB (h '' ((I.1 : OmegaIdeal A) : Set A)) (liftFun Δ h I) :=
  (exists_isLUB_image Δ h I).choose_spec

@[simp, grind =]
theorem liftFun_ofObj (h : OrderedAlgebraHom Sig A B) (t : Δ.Obj A) :
    liftFun Δ h (ofObj Δ t) = deltaEval Δ (Δ.map h t) :=
  (isLUB_liftFun Δ h (ofObj Δ t)).unique (isLUB_image_ofObj Δ h t)

@[simp, grind =]
theorem liftFun_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    liftFun Δ h (principal Δ a) = h a := by
  rw [← ofObj_var, liftFun_ofObj]
  have hmap : Δ.map h (Δ.var a) = Δ.var (h a) := Subtype.ext (Coterm.map_var h a)
  rw [hmap, deltaEval_var]

/-- `DeltaIdeal.liftFun Δ h` is monotone. -/
theorem liftFun_mono (h : OrderedAlgebraHom Sig A B) : Monotone (liftFun Δ h) :=
  fun I J hIJ ↦ (isLUB_liftFun Δ h I).2 <| by
    rintro _ ⟨a, ha, rfl⟩
    exact (isLUB_liftFun Δ h J).1 ⟨a, hIJ ha, rfl⟩

private theorem deltaEval_map_join (h : OrderedAlgebraHom Sig A B)
    (T₀ : Δ.Obj (Δ.Obj A)) :
    deltaEval Δ (Δ.map h (Δ.join T₀)) =
      deltaEval Δ (Δ.map (fun t : Δ.Obj A ↦ deltaEval Δ (Δ.map h t)) T₀) := by
  have hnat : Δ.map h (Δ.join T₀) = Δ.join (Δ.map (Δ.map h) T₀) := by
    apply Subtype.ext
    change (T₀.1.bind Subtype.val).map h = (T₀.1.map (Δ.map h)).bind Subtype.val
    rw [Coterm.map_eq_bind_var, Coterm.map_eq_bind_var, Coterm.bind_assoc, Coterm.bind_assoc]
    exact (Coterm.bind_congr fun u _ ↦
      (Coterm.bind_var _ _).trans (Coterm.map_eq_bind_var h u.1)).symm
  have hcomp : Δ.map (deltaEval Δ) (Δ.map (Δ.map h) T₀) =
      Δ.map (fun t : Δ.Obj A ↦ deltaEval Δ (Δ.map h t)) T₀ :=
    Subtype.ext (Coterm.map_comp (Δ.map h) (deltaEval Δ) T₀.1)
  rw [hnat, deltaEval_join, hcomp]

/-- Canonical extension of an ordered algebra morphism $h : A \to B$ to a $\Delta$-algebra morphism
$I_\Delta(A) \to B$. -/
noncomputable def lift (h : OrderedAlgebraHom Sig A B) :
    DeltaRegularHom Δ (DeltaIdeal Δ A) B where
  toOrderHom := ⟨liftFun Δ h, liftFun_mono Δ h⟩
  map_bot' := by
    have hbot : (⊥ : DeltaIdeal Δ A) = principal Δ ⊥ := Subtype.ext (coe_principal Δ ⊥).symm
    rw [hbot, liftFun_principal, h.map_bot]
  map_deltaEval' T := by
    choose σ hσ using fun I : DeltaIdeal Δ A ↦ ofObj_surjective Δ I
    let T₀ : Δ.Obj (Δ.Obj A) := Δ.map σ T
    have hT : Δ.map (ofObjHom Δ) T₀ = T := by
      apply Subtype.ext
      change (T.1.map σ).map (ofObj Δ) = T.1
      rw [Coterm.map_comp]
      have hid : (ofObj Δ ∘ σ) = _root_.id := funext hσ
      rw [hid, Coterm.map_id]
    calc
      liftFun Δ h (deltaEval Δ T)
          = liftFun Δ h (deltaEval Δ (Δ.map (ofObjHom Δ) T₀)) := by rw [hT]
      _ = liftFun Δ h (ofObjHom Δ (deltaEval Δ T₀)) := by rw [← (ofObjHom Δ).map_deltaEval]
      _ = deltaEval Δ (Δ.map h (Δ.join T₀)) := by
            rw [ofObjHom_apply, deltaEval_obj, liftFun_ofObj]
      _ = deltaEval Δ (Δ.map (fun t : Δ.Obj A ↦ deltaEval Δ (Δ.map h t)) T₀) :=
            deltaEval_map_join Δ h T₀
      _ = deltaEval Δ (Δ.map (liftFun Δ h) T) := by
            congr 1; apply Subtype.ext
            change (T.1.map σ).map (fun t : Δ.Obj A ↦ deltaEval Δ (Δ.map h t)) =
              T.1.map (liftFun Δ h)
            rw [Coterm.map_comp]
            have hfun : ((fun t : Δ.Obj A ↦ deltaEval Δ (Δ.map h t)) ∘ σ) = liftFun Δ h := by
              funext I
              change deltaEval Δ (Δ.map h (σ I)) = liftFun Δ h I
              rw [← liftFun_ofObj Δ h (σ I), hσ I]
            rw [hfun]

/-- Definitional equation for `DeltaIdeal.lift`. -/
theorem lift_def (h : OrderedAlgebraHom Sig A B) (I : DeltaIdeal Δ A) :
    lift Δ h I = liftFun Δ h I := rfl

@[simp, grind =]
theorem lift_ofObj (h : OrderedAlgebraHom Sig A B) (t : Δ.Obj A) :
    lift Δ h (ofObj Δ t) = deltaEval Δ (Δ.map h t) :=
  liftFun_ofObj Δ h t

@[simp, grind =]
theorem lift_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    lift Δ h (principal Δ a) = h a :=
  liftFun_principal Δ h a

@[simp]
theorem lift_comp_principalHom (h : OrderedAlgebraHom Sig A B) :
    (lift Δ h).toOrderedAlgebraHom.comp (principalHom Δ A) = h := by
  ext a; exact lift_principal Δ h a

/-- Uniqueness of $\Delta$-algebra morphisms out of `DeltaIdeal Δ A` determined on principal
$\Delta$-ideals. -/
theorem hom_ext {g₁ g₂ : DeltaRegularHom Δ (DeltaIdeal Δ A) B}
    (h : ∀ a : A, g₁ (principal Δ a) = g₂ (principal Δ a)) : g₁ = g₂ :=
  deltaImage_hom_ext Δ h

variable (A B) in
/-- **Free Completion by $\Delta$-Ideals**: ordered $\Sigma$-algebra morphisms $A \to B$ into a
$\Delta$-algebra $B$ correspond bijectively to $\Delta$-algebra morphisms $I_\Delta(A) \to B$. -/
noncomputable def liftEquiv :
    OrderedAlgebraHom Sig A B ≃ DeltaRegularHom Δ (DeltaIdeal Δ A) B where
  toFun := lift Δ
  invFun g := g.toOrderedAlgebraHom.comp (principalHom Δ A)
  left_inv h := lift_comp_principalHom Δ h
  right_inv _ := hom_ext Δ (fun _ ↦ by simp)

@[simp, grind =]
theorem liftEquiv_apply (h : OrderedAlgebraHom Sig A B) (I : DeltaIdeal Δ A) :
    liftEquiv Δ A B h I = lift Δ h I := rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (g : DeltaRegularHom Δ (DeltaIdeal Δ A) B) (a : A) :
    (liftEquiv Δ A B).symm g a = g (principal Δ a) := rfl

variable (B) in
/-- The counit $\bigvee : I_\Delta(B) \to B$ of the $\Delta$-ideal completion construction on a
$\Delta$-algebra $B$, sending each $\Delta$-ideal to its supremum in $B$ (Section 5, lines
549–553). -/
noncomputable def supHom : DeltaRegularHom Δ (DeltaIdeal Δ B) B :=
  lift Δ (OrderedAlgebraHom.id Sig B)

/-- `DeltaIdeal.supHom Δ B I` is the least upper bound of $I$ in $B$. -/
theorem isLUB_supHom (I : DeltaIdeal Δ B) :
    IsLUB ((I.1 : OmegaIdeal B) : Set B) (supHom Δ B I) := by
  have h := isLUB_liftFun Δ (OrderedAlgebraHom.id Sig B) I
  have himg : (OrderedAlgebraHom.id Sig B '' ((I.1 : OmegaIdeal B) : Set B)) =
      ((I.1 : OmegaIdeal B) : Set B) := by ext b; simp
  rwa [himg] at h

@[simp, grind =]
theorem supHom_ofObj (t : Δ.Obj B) : supHom Δ B (ofObj Δ t) = deltaEval Δ t := by
  rw [supHom, lift_ofObj]
  have hid : Δ.map (OrderedAlgebraHom.id Sig B) t = t := Subtype.ext (Coterm.map_id t.1)
  rw [hid]

@[simp, grind =]
theorem supHom_principal (b : B) : supHom Δ B (principal Δ b) = b :=
  lift_principal Δ (OrderedAlgebraHom.id Sig B) b

/-- Condition `\eqref{eq:continuous}` for the counit `DeltaIdeal.supHom Δ B`: the supremum operator
on $I_\Delta(B)$ commutes with all algebraic operations in $\Sigma$. -/
@[grind =]
theorem supHom_op {n : ℕ} (f : Sig.ops n) (I : Fin n → DeltaIdeal Δ B) :
    supHom Δ B (OrderedAlgebra.op f I) = OrderedAlgebra.op f (fun i ↦ supHom Δ B (I i)) :=
  (supHom Δ B).map_op f I

/-- Under the free completion `DeltaIdeal.lift Δ h`, every $\Delta$-ideal is sent to the supremum
of its image in $I_\Delta(B)$. -/
theorem lift_eq_supHom_comp (h : OrderedAlgebraHom Sig A B) :
    lift Δ h = (supHom Δ B).comp (lift Δ ((principalHom Δ B).comp h)) :=
  hom_ext Δ fun a ↦ by simp

end UniversalProperty

variable (A) in
/-- Monad multiplication $\mu^{I_\Delta}_A : I_\Delta(I_\Delta(A)) \to I_\Delta(A)$ for the
$\Delta$-ideal completion (Section 5, lines 557–567). -/
noncomputable def join :
    DeltaRegularHom Δ (DeltaIdeal Δ (DeltaIdeal Δ A)) (DeltaIdeal Δ A) :=
  supHom Δ (DeltaIdeal Δ A)

/-- `DeltaIdeal.join Δ A ℐ` is the least upper bound (union) of $\mathcal{I}$ in $I_\Delta(A)$. -/
theorem isLUB_join (ℐ : DeltaIdeal Δ (DeltaIdeal Δ A)) :
    IsLUB ((ℐ.1 : OmegaIdeal (DeltaIdeal Δ A)) : Set (DeltaIdeal Δ A)) (join Δ A ℐ) :=
  isLUB_supHom Δ ℐ

@[simp, grind =]
theorem mem_join_iff {ℐ : DeltaIdeal Δ (DeltaIdeal Δ A)} {x : A} :
    x ∈ ((join Δ A ℐ : DeltaIdeal Δ A) : OmegaIdeal A) ↔
      ∃ I ∈ ((ℐ.1 : OmegaIdeal (DeltaIdeal Δ A)) : Set (DeltaIdeal Δ A)),
        x ∈ (I : OmegaIdeal A) := by
  have h1 := isLUB_join Δ ℐ
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := ofObj_surjective Δ ℐ
    have hjoin : join Δ A ℐ = deltaEval Δ t := by rw [← ht, join, supHom_ofObj]
    have hcoe : ((join Δ A ℐ : DeltaIdeal Δ A) : OmegaIdeal A) =
        Coterm.evalHom (Sig := Sig) (deltaIdealSubalgebra Δ A).subtype t.1 := by
      rw [hjoin]; exact coe_deltaEval_deltaImageAlgebra Δ (OmegaIdeal.principalHom Sig A) t
    have h2 := Coterm.isLUB_evalHom (Sig := Sig) (deltaIdealSubalgebra Δ A).subtype t.1
    have hset : { u : OmegaIdeal A | ∃ s : PartialTerm Sig (DeltaIdeal Δ A),
        (PartialTerm.toCoterm s).FinApprox t.1 ∧
        u = s.eval (deltaIdealSubalgebra Δ A).subtype } =
        (deltaIdealSubalgebra Δ A).subtype ''
          Coterm.finApproxEval (DeltaIdeal Δ A) t.1 := by
      ext J; simp only [Set.mem_ofPred_eq, Set.mem_image, Coterm.mem_finApproxEval]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.eval _root_.id, ⟨s, hs, rfl⟩,
          PartialTerm.map_eval (deltaIdealSubalgebra Δ A).subtype _root_.id s⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, PartialTerm.map_eval (deltaIdealSubalgebra Δ A).subtype _root_.id s⟩
    rw [hset, ← hcoe] at h2
    have hdir : DirectedOn (· ≤ ·)
        ((deltaIdealSubalgebra Δ A).subtype ''
          Coterm.finApproxEval (DeltaIdeal Δ A) t.1) := by
      rintro _ ⟨I₁, hI₁, rfl⟩ _ ⟨I₂, hI₂, rfl⟩
      obtain ⟨I₃, hI₃, h₁₃, h₂₃⟩ :=
        (Coterm.finApproxEval_directed (DeltaIdeal Δ A) t.1) I₁ hI₁ I₂ hI₂
      exact ⟨I₃.1, ⟨I₃, hI₃, rfl⟩, h₁₃, h₂₃⟩
    have hne := (Coterm.finApproxEval_nonempty (DeltaIdeal Δ A) t.1).image
      (deltaIdealSubalgebra Δ A).subtype
    have hcnt := (Coterm.finApproxEval_countable (DeltaIdeal Δ A) t.1).image
      (deltaIdealSubalgebra Δ A).subtype
    have hu := h2.unique (OmegaIdeal.isLUB_dirUnion hne hcnt hdir)
    rw [hu] at hx
    rcases (OmegaIdeal.mem_dirUnion hne hcnt hdir).mp hx with ⟨_, ⟨I, hI, rfl⟩, hxI⟩
    refine ⟨I, ?_, hxI⟩
    rw [← ht]
    change I ∈ (((ofObj Δ t : DeltaIdeal Δ (DeltaIdeal Δ A)) : OmegaIdeal (DeltaIdeal Δ A)) :
      Set (DeltaIdeal Δ A))
    rw [coe_ofObj]
    exact subset_downClosure _ hI
  · rintro ⟨I, hI, hxI⟩
    exact h1.1 hI hxI

@[simp, grind =]
theorem join_principal (I : DeltaIdeal Δ A) :
    join Δ A (principal Δ I) = I :=
  supHom_principal Δ I

@[simp, grind =]
theorem join_map_principal (I : DeltaIdeal Δ A) :
    join Δ A (lift Δ ((principalHom Δ (DeltaIdeal Δ A)).comp (principalHom Δ A)) I) = I := by
  exact DFunLike.congr_fun (hom_ext Δ fun a ↦ by simp [join] :
    (join Δ A).comp (lift Δ ((principalHom Δ (DeltaIdeal Δ A)).comp (principalHom Δ A))) =
      DeltaRegularHom.id Δ (DeltaIdeal Δ A)) I

/-- Condition `\eqref{eq:continuous}` for $\mu^{I_\Delta}_A$: `DeltaIdeal.join Δ A` commutes with
all lifted operations on $I_\Delta(I_\Delta(A))$. -/
@[grind =]
theorem join_op {n : ℕ} (f : Sig.ops n) (ℐ : Fin n → DeltaIdeal Δ (DeltaIdeal Δ A)) :
    join Δ A (OrderedAlgebra.op f ℐ) = OrderedAlgebra.op f (fun i ↦ join Δ A (ℐ i)) :=
  (join Δ A).map_op f ℐ

end DeltaIdeal

end DeltaIdeals

end Papers.arxiv_1612_02106
