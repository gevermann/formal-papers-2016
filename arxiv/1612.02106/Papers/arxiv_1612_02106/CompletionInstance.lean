module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.OmegaIdealMonad
public import Papers.arxiv_1612_02106.PartialTermMonad

/-!
# Beck Distributive Law and Categorical Free Completion for Ordered Algebras

Instantiates the categorical free-completion framework from `FreeCompletion.lean` on the
$\omega$-ideal monad `omegaIdealMonad` (from `OmegaIdealMonad.lean`) and the partial-term monad
`posPartialTermMonad` (from `PartialTermMonad.lean`) on `BotPartOrd`:

1. **Algebraic functoriality of `OmegaIdeal`**: lifts `OrderedAlgebraHom` and `OmegaIdeal.join` to
   ordered algebra morphisms `OmegaIdeal.mapAlgHom` and `OmegaIdeal.joinAlgHom`.
2. **Beck distributive law $\lambda : F D \to D F$ (`partialTermOmegaIdealDistributiveLaw`)**:
   distributes `posPartialTermMonad Sig` over `omegaIdealMonad`, lifts ordered algebras to
   `OmegaIdeal.instOrderedAlgebra`, identifies the pentagonal distributive law with
   `IsOmegaContinuousAlgebra`, identifies composite algebras and morphisms with $\omega$-continuous
   algebras and `OmegaContinuousHom`, and recovers `OmegaIdeal A`, `OmegaIdeal.principalHom`, and
   `OmegaIdeal.lift` from `freeCompletionFunctor` and `freeCompletionAdjunction`.
3. **Intended-domain witness**: exhibits a concrete ordered algebra with a non-strict nullary
   operation (`nonStrictConstAlgebra_op_ne_bot`), confirming that strictness of the monad algebra
   structure morphism does not force algebra operations to be strict.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `OmegaIdeal.mapAlgHom`, `OmegaIdeal.mapAlgHom_apply`, `OmegaIdeal.joinAlgHom`,
  `OmegaIdeal.joinAlgHom_apply`.
- `distribAppHom`, `partialTermOmegaIdealDistributiveLaw`,
  `coe_partialTermOmegaIdealDistributiveLaw_op`.
- `liftedMonad_a_op_eq_omegaIdeal_op`, `orderedAlgebraOfEMAlgebra_liftedMonad_obj`,
  `liftedMonad_obj_emAlgebraOfOrderedAlgebra`.
- `pentagon_iff_isOmegaContinuousAlgebra`, `isOmegaContinuousAlgebra_of_compositeAlgebra`,
  `compositeAlgebraOfOmegaContinuous`, `compositeAlgebraOfOmegaContinuous_tAlg_apply`,
  `compositeHomEquivOmegaContinuousHom`.
- `freeCompletionFunctor_obj_emAlgebra`, `freeCompletionAdjunction_unit_emAlgebra_apply`,
  `freeCompletionAdjunction_counit_compositeAlgebra_apply`,
  `freeCompletionHomEquiv_symm_emAlgebra_apply`.
- `nullaryConstAlphabet`, `setNatConstOrderedAlgebra`, `nonStrictConstAlgebra_op_ne_bot`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`):
- Section 2 (lines 59–70) and Section 3 (`\label{sec:completion}`, posets with $\bot$, lines
  172–182; Example 3.1, lines 183–207): `nullaryConstAlphabet`,
  `setNatConstOrderedAlgebra`, `nonStrictConstAlgebra_op_ne_bot`.
- Section 3 (`\label{sec:completion}`, lines 157–182):
  `OmegaIdeal.mapAlgHom`, `OmegaIdeal.joinAlgHom`, `distribAppHom`,
  `partialTermOmegaIdealDistributiveLaw`, `coe_partialTermOmegaIdealDistributiveLaw_op`,
  `orderedAlgebraOfEMAlgebra_liftedMonad_obj`, `liftedMonad_obj_emAlgebraOfOrderedAlgebra`,
  `pentagon_iff_isOmegaContinuousAlgebra`, `compositeAlgebraOfOmegaContinuous`,
  `isOmegaContinuousAlgebra_of_compositeAlgebra`, `compositeHomEquivOmegaContinuousHom`,
  `freeCompletionFunctor_obj_emAlgebra`, `freeCompletionAdjunction_unit_emAlgebra_apply`,
  `freeCompletionAdjunction_counit_compositeAlgebra_apply`,
  `freeCompletionHomEquiv_symm_emAlgebra_apply`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106
open CategoryTheory CategoryTheory.Monad
universe u v w z

/-! ### 1. Algebra Functoriality for `OmegaIdeal` -/

namespace OmegaIdeal
section AlgebraFunctoriality
variable {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w}
  [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]

/-- Mapping $\omega$-ideals along an `OrderedAlgebraHom` yields an `OrderedAlgebraHom`. -/
noncomputable def mapAlgHom (h : OrderedAlgebraHom Sig A B) :
    OrderedAlgebraHom Sig (OmegaIdeal A) (OmegaIdeal B) where
  toOrderHom := (mapStrictHom h.toStrictOrderHom).toOrderHom
  map_bot' := map_bot (mapStrictHom h.toStrictOrderHom)
  map_op' f C := by
    ext y
    change y ∈ mapStrictHom h.toStrictOrderHom (OrderedAlgebra.op f C) ↔
      y ∈ OrderedAlgebra.op f (fun i ↦ mapStrictHom h.toStrictOrderHom (C i))
    simp only [mem_mapStrictHom, OrderedAlgebraHom.toStrictOrderHom_apply, mem_op]
    constructor
    · rintro ⟨x, ⟨a, ha, hxa⟩, hyx⟩
      exact ⟨fun i ↦ h (a i), fun i ↦ ⟨a i, ha i, le_rfl⟩,
        hyx.trans ((h.monotone hxa).trans (h.map_op f a).le)⟩
    · rintro ⟨b, hb, hyb⟩; choose a ha hba using hb
      exact ⟨OrderedAlgebra.op f a, ⟨a, ha, le_rfl⟩,
        hyb.trans ((OrderedAlgebra.op_mono f hba).trans (h.map_op f a).ge)⟩

@[simp, grind =] theorem mapAlgHom_apply (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) :
    mapAlgHom h I = mapStrictHom h.toStrictOrderHom I := rfl

variable (Sig A) in
/-- Multiplication `join` on $\omega$-ideals of an ordered $\Sigma$-algebra is an
`OrderedAlgebraHom`. -/
noncomputable def joinAlgHom :
    OrderedAlgebraHom Sig (OmegaIdeal (OmegaIdeal A)) (OmegaIdeal A) where
  toOrderHom := (joinStrictHom A).toOrderHom; map_bot' := map_bot (joinStrictHom A)
  map_op' f 𝒞 := by
    ext x
    change x ∈ join (OrderedAlgebra.op f 𝒞) ↔ x ∈ OrderedAlgebra.op f (fun i ↦ join (𝒞 i))
    simp only [mem_join, mem_op]
    constructor
    · rintro ⟨J, ⟨I, hI, hJI⟩, hxJ⟩
      rcases (mem_op f I).mp (hJI hxJ) with ⟨a, ha, hxa⟩
      exact ⟨a, fun i ↦ ⟨I i, hI i, ha i⟩, hxa⟩
    · rintro ⟨a, ha, hxa⟩; choose I hI haI using ha
      exact ⟨OrderedAlgebra.op f I, ⟨I, hI, le_rfl⟩, (mem_op f I).mpr ⟨a, haI, hxa⟩⟩

@[simp, grind =] theorem joinAlgHom_apply (ℐ : OmegaIdeal (OmegaIdeal A)) :
    joinAlgHom Sig A ℐ = join ℐ := rfl
end AlgebraFunctoriality
end OmegaIdeal

/-! ### 2. Beck Distributive Law $\lambda : F D \to D F$ and Free Completion Recovery -/

section DistributiveLawAndRecovery
variable {Sig : RankedAlphabet.{u}}

/-- Component $\lambda_X : F D X \to D F X$ as an `OrderedAlgebraHom` from
`PosPartialTerm Sig (OmegaIdeal X)` to `OmegaIdeal (PosPartialTerm Sig X)`. -/
noncomputable def distribAppHom (Sig : RankedAlphabet.{u}) (X : Type u) [PartialOrder X]
    [OrderBot X] :
    OrderedAlgebraHom Sig (PosPartialTerm Sig (OmegaIdeal X))
      (OmegaIdeal (PosPartialTerm Sig X)) :=
  PosPartialTerm.evalHom (OmegaIdeal.mapStrictHom PosPartialTerm.embedVar)

/-- Definitional equation for `distribAppHom`. -/
theorem distribAppHom_def (X : Type u) [PartialOrder X] [OrderBot X]
    (t : PosPartialTerm Sig (OmegaIdeal X)) :
    distribAppHom Sig X t =
      PosPartialTerm.eval (OmegaIdeal.mapStrictHom PosPartialTerm.embedVar) t := rfl

@[simp, grind =] theorem distribAppHom_bot (X : Type u) [PartialOrder X] [OrderBot X] :
    distribAppHom Sig X .bot = ⊥ := rfl

@[simp, grind =] theorem distribAppHom_var (X : Type u) [PartialOrder X] [OrderBot X]
    (I : { I : OmegaIdeal X // I ≠ ⊥ }) :
    distribAppHom Sig X (.var I) = OmegaIdeal.mapStrictHom PosPartialTerm.embedVar I.1 := rfl

@[simp, grind =] theorem distribAppHom_embedVar (X : Type u) [PartialOrder X] [OrderBot X]
    (I : OmegaIdeal X) :
    distribAppHom Sig X (PosPartialTerm.embedVar I) =
      OmegaIdeal.mapStrictHom PosPartialTerm.embedVar I := PosPartialTerm.eval_embedVar _ I

@[simp, grind =] theorem distribAppHom_op (X : Type u) [PartialOrder X] [OrderBot X] {n : ℕ}
    (f : Sig.ops n) (C : Fin n → PosPartialTerm Sig (OmegaIdeal X)) :
    distribAppHom Sig X (.op f C) =
      OrderedAlgebra.op f (fun i ↦ distribAppHom Sig X (C i)) := rfl

/-- Beck distributive law $\lambda : F D \to D F$ distributing `posPartialTermMonad Sig` over
`omegaIdealMonad` on `BotPartOrd.{u}`. -/
noncomputable def partialTermOmegaIdealDistributiveLaw (Sig : RankedAlphabet.{u}) :
    DistributiveLaw (posPartialTermMonad Sig) omegaIdealMonad.{u} where
  app X := BotPartOrd.ofHom (distribAppHom Sig X).toStrictOrderHom
  naturality {X Y} f := BotPartOrd.ext fun t ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (distribAppHom Sig Y).comp (PosPartialTerm.mapHom (OmegaIdeal.mapStrictHom f.hom)))
    (h₂ := (OmegaIdeal.mapAlgHom (PosPartialTerm.mapHom f.hom)).comp (distribAppHom Sig X))
    fun I ↦ by
      change distribAppHom Sig Y
          (PosPartialTerm.mapStrictHom (OmegaIdeal.mapStrictHom f.hom)
            (PosPartialTerm.embedVar I)) =
        OmegaIdeal.mapAlgHom (PosPartialTerm.mapHom f.hom)
          (distribAppHom Sig X (PosPartialTerm.embedVar I))
      rw [PosPartialTerm.mapStrictHom_embedVar, distribAppHom_embedVar, distribAppHom_embedVar,
        OmegaIdeal.mapAlgHom_apply]
      simp only [← StrictOrderHom.comp_apply, ← OmegaIdeal.mapStrictHom_comp]
      have hcomm : (PosPartialTerm.embedVar (Sig := Sig)).comp f.hom =
          (PosPartialTerm.mapHom f.hom).toStrictOrderHom.comp PosPartialTerm.embedVar :=
        StrictOrderHom.ext fun x ↦
          (PosPartialTerm.mapStrictHom_embedVar (Sig := Sig) f.hom x).symm
      rw [hcomm]) t
  unit_left X := BotPartOrd.ext fun I ↦ distribAppHom_embedVar X I
  unit_right X := BotPartOrd.ext fun t ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (distribAppHom Sig X).comp (PosPartialTerm.mapHom (OmegaIdeal.principalStrictHom X)))
    (h₂ := OmegaIdeal.principalHom Sig _) fun _ ↦ by simp) t
  mul_left X := BotPartOrd.ext fun tt ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (distribAppHom Sig X).comp (PosPartialTerm.joinHom Sig _))
    (h₂ := (OmegaIdeal.mapAlgHom (PosPartialTerm.joinHom Sig X)).comp
      ((distribAppHom Sig (PosPartialTerm Sig X)).comp
        (PosPartialTerm.mapHom (distribAppHom Sig X).toStrictOrderHom)))
    fun s ↦ by
      change distribAppHom Sig X
          (PosPartialTerm.joinStrictHom Sig _ (PosPartialTerm.embedVar s)) =
        OmegaIdeal.mapAlgHom (PosPartialTerm.joinHom Sig X)
          (distribAppHom Sig (PosPartialTerm Sig X)
            (PosPartialTerm.mapStrictHom (distribAppHom Sig X).toStrictOrderHom
              (PosPartialTerm.embedVar s)))
      rw [PosPartialTerm.joinStrictHom_embedVar, PosPartialTerm.mapStrictHom_embedVar,
        distribAppHom_embedVar, OmegaIdeal.mapAlgHom_apply, ← StrictOrderHom.comp_apply,
        ← OmegaIdeal.mapStrictHom_comp]
      have hlu : (PosPartialTerm.joinHom Sig X).toStrictOrderHom.comp PosPartialTerm.embedVar =
          StrictOrderHom.id _ := PosPartialTerm.evalHom_comp_embedVar (StrictOrderHom.id _)
      rw [hlu, OmegaIdeal.mapStrictHom_id, StrictOrderHom.id_apply]; rfl) tt
  mul_right X := BotPartOrd.ext fun t ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (distribAppHom Sig X).comp (PosPartialTerm.mapHom (OmegaIdeal.joinStrictHom X)))
    (h₂ := (OmegaIdeal.joinAlgHom Sig (PosPartialTerm Sig X)).comp
      ((OmegaIdeal.mapAlgHom (distribAppHom Sig X)).comp (distribAppHom Sig (OmegaIdeal X))))
    fun ℐ ↦ by
      change distribAppHom Sig X
          (PosPartialTerm.mapStrictHom (OmegaIdeal.joinStrictHom X) (PosPartialTerm.embedVar ℐ)) =
        OmegaIdeal.joinAlgHom Sig (PosPartialTerm Sig X)
          (OmegaIdeal.mapAlgHom (distribAppHom Sig X)
            (distribAppHom Sig (OmegaIdeal X) (PosPartialTerm.embedVar ℐ)))
      rw [PosPartialTerm.mapStrictHom_embedVar, distribAppHom_embedVar, distribAppHom_embedVar,
        OmegaIdeal.mapAlgHom_apply, OmegaIdeal.joinAlgHom_apply, OmegaIdeal.joinStrictHom_def,
        ← StrictOrderHom.comp_apply, ← OmegaIdeal.mapStrictHom_comp]
      have hul : (distribAppHom Sig X).toStrictOrderHom.comp PosPartialTerm.embedVar =
          OmegaIdeal.mapStrictHom PosPartialTerm.embedVar :=
        StrictOrderHom.ext fun I ↦ distribAppHom_embedVar X I
      rw [hul, ← OmegaIdeal.mapStrictHom_join]) t

@[simp, grind =] theorem partialTermOmegaIdealDistributiveLaw_app (Sig : RankedAlphabet.{u})
    (X : BotPartOrd.{u}) :
    (partialTermOmegaIdealDistributiveLaw Sig).app X =
      BotPartOrd.ofHom (distribAppHom Sig X).toStrictOrderHom := rfl

/-- Pointwise evaluation of `(partialTermOmegaIdealDistributiveLaw Sig).app X`. -/
@[grind =] theorem partialTermOmegaIdealDistributiveLaw_app_apply (Sig : RankedAlphabet.{u})
    (X : BotPartOrd.{u}) (t : PosPartialTerm Sig (OmegaIdeal X)) :
    (partialTermOmegaIdealDistributiveLaw Sig).app X t = distribAppHom Sig X t := rfl

/-- Explicit downward-closure formula for $\lambda_X$ on $f(A_1, \ldots, A_n)$:
$\lambda_X(f(A_1, \ldots, A_n)) = \{ f(a_1, \ldots, a_n) \mid a_i \in A_i \}\downarrow$. -/
theorem coe_partialTermOmegaIdealDistributiveLaw_op (X : BotPartOrd.{u}) {n : ℕ}
    (f : Sig.ops n) (A : Fin n → OmegaIdeal X) :
    ((show OmegaIdeal (PosPartialTerm Sig X) from
        (partialTermOmegaIdealDistributiveLaw Sig).app X
          (PosPartialTerm.op f (fun i ↦ PosPartialTerm.embedVar (A i)))) :
      Set (PosPartialTerm Sig X)) =
      downClosure { u : PosPartialTerm Sig X | ∃ a : Fin n → X, (∀ i, a i ∈ A i) ∧
        u = PosPartialTerm.op f (fun i ↦ PosPartialTerm.embedVar (a i)) } := by
  ext s
  change s ∈ distribAppHom Sig X (PosPartialTerm.op f (fun i ↦ PosPartialTerm.embedVar (A i))) ↔
    s ∈ downClosure _
  rw [distribAppHom_op, OmegaIdeal.mem_op, mem_downClosure]; constructor
  · rintro ⟨u, hu, hsu⟩
    have hu' : ∀ i, ∃ a ∈ A i, u i ≤ PosPartialTerm.embedVar a := fun i ↦ by
      have hi := hu i; rw [distribAppHom_embedVar, OmegaIdeal.mem_mapStrictHom] at hi; exact hi
    choose a ha hua using hu'
    exact ⟨PosPartialTerm.op f (fun i ↦ PosPartialTerm.embedVar (a i)), ⟨a, ha, rfl⟩,
      hsu.trans (PosPartialTerm.le.op_le f hua)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hsa⟩
    refine ⟨fun i ↦ PosPartialTerm.embedVar (a i), fun i ↦ ?_, hsa⟩
    rw [distribAppHom_embedVar, OmegaIdeal.mem_mapStrictHom]; exact ⟨a i, ha i, le_rfl⟩

private theorem liftedMonad_sAlg_eq (A : Type u) [OrderedAlgebra Sig A] :
    (partialTermOmegaIdealDistributiveLaw Sig).app (BotPartOrd.of A) ≫
      omegaIdealMonad.map (emAlgebraOfOrderedAlgebra Sig A).a =
      (emAlgebraOfOrderedAlgebra Sig (OmegaIdeal A)).a :=
  BotPartOrd.ext fun t ↦ DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := (OmegaIdeal.mapAlgHom (PosPartialTerm.evalHom (StrictOrderHom.id A))).comp
      (distribAppHom Sig A))
    (h₂ := PosPartialTerm.evalHom (StrictOrderHom.id (OmegaIdeal A)))
    fun I ↦ by
      change OmegaIdeal.mapAlgHom (PosPartialTerm.evalHom (StrictOrderHom.id A))
          (distribAppHom Sig A (PosPartialTerm.embedVar I)) =
        PosPartialTerm.eval (Sig := Sig) (StrictOrderHom.id (OmegaIdeal A))
          (PosPartialTerm.embedVar I)
      rw [distribAppHom_embedVar, OmegaIdeal.mapAlgHom_apply, ← StrictOrderHom.comp_apply,
        ← OmegaIdeal.mapStrictHom_comp, PosPartialTerm.evalHom_comp_embedVar,
        OmegaIdeal.mapStrictHom_id, StrictOrderHom.id_apply, PosPartialTerm.eval_embedVar,
        StrictOrderHom.id_apply]) t

/-- Action of the lifted structure map $D\alpha \circ \lambda_A$ on $f(C_1, \ldots, C_n)$ for an
ordered $\Sigma$-algebra $A$ agrees with `OrderedAlgebra.op f C` on `OmegaIdeal A`. -/
theorem liftedMonad_a_op_eq_omegaIdeal_op (A : Type u) [OrderedAlgebra Sig A] {n : ℕ}
    (f : Sig.ops n) (C : Fin n → OmegaIdeal A) :
    (show OmegaIdeal A from ((partialTermOmegaIdealDistributiveLaw Sig).liftedMonad.obj
        (emAlgebraOfOrderedAlgebra Sig A)).a
        (.op f (fun i ↦ PosPartialTerm.embedVar (C i)))) = OrderedAlgebra.op f C := by
  have h := congrArg (fun g : (posPartialTermMonad Sig).obj (BotPartOrd.of (OmegaIdeal A)) ⟶
    BotPartOrd.of (OmegaIdeal A) ↦ g (.op f (fun i ↦ PosPartialTerm.embedVar (C i))))
    (liftedMonad_sAlg_eq (Sig := Sig) A)
  refine h.trans ?_
  change PosPartialTerm.eval (Sig := Sig) (StrictOrderHom.id (OmegaIdeal A))
    (.op f (fun i ↦ PosPartialTerm.embedVar (C i))) = OrderedAlgebra.op f C
  simp only [PosPartialTerm.eval_op, PosPartialTerm.eval_embedVar, StrictOrderHom.id_apply]

/-- For any ordered $\Sigma$-algebra $A$, the `OrderedAlgebra` induced by the lifted algebra
$\hat D(A, \alpha) = (DA, D\alpha \circ \lambda_A)$ coincides with `OmegaIdeal.instOrderedAlgebra`.
-/
@[simp] theorem orderedAlgebraOfEMAlgebra_liftedMonad_obj (A : Type u) [OrderedAlgebra Sig A] :
    (show OrderedAlgebra Sig (OmegaIdeal A) from orderedAlgebraOfEMAlgebra
      ((partialTermOmegaIdealDistributiveLaw Sig).liftedMonad.obj
        (emAlgebraOfOrderedAlgebra Sig A))) = OmegaIdeal.instOrderedAlgebra :=
  OrderedAlgebra.ext_ops rfl rfl fun f C ↦ liftedMonad_a_op_eq_omegaIdeal_op A f C

/-- Lifting `emAlgebraOfOrderedAlgebra Sig A` along `partialTermOmegaIdealDistributiveLaw Sig`
produces `emAlgebraOfOrderedAlgebra Sig (OmegaIdeal A)`. -/
@[simp] theorem liftedMonad_obj_emAlgebraOfOrderedAlgebra (A : Type u) [OrderedAlgebra Sig A] :
    (partialTermOmegaIdealDistributiveLaw Sig).liftedMonad.obj
      (emAlgebraOfOrderedAlgebra Sig A) = emAlgebraOfOrderedAlgebra Sig (OmegaIdeal A) := by
  have h := emAlgebraOfOrderedAlgebra_orderedAlgebraOfEMAlgebra
    ((partialTermOmegaIdealDistributiveLaw Sig).liftedMonad.obj (emAlgebraOfOrderedAlgebra Sig A))
  change @emAlgebraOfOrderedAlgebra Sig (OmegaIdeal A)
    (show OrderedAlgebra Sig (OmegaIdeal A) from orderedAlgebraOfEMAlgebra
      ((partialTermOmegaIdealDistributiveLaw Sig).liftedMonad.obj
        (emAlgebraOfOrderedAlgebra Sig A))) = _ at h
  rw [orderedAlgebraOfEMAlgebra_liftedMonad_obj] at h; exact h.symm

private theorem pentagon_of_isOmegaContinuousAlgebra (P : Type u) [OrderedAlgebra Sig P]
    [IsOmegaContinuousAlgebra Sig P] :
    let βHom := (OmegaIdeal.lift (OrderedAlgebraHom.id Sig P)).toOrderedAlgebraHom
    let β : omegaIdealMonad.obj (BotPartOrd.of P) ⟶ BotPartOrd.of P :=
      BotPartOrd.ofHom βHom.toStrictOrderHom
    (partialTermOmegaIdealDistributiveLaw Sig).app (BotPartOrd.of P) ≫
        omegaIdealMonad.map (emAlgebraOfOrderedAlgebra Sig P).a ≫ β =
      (posPartialTermMonad Sig).map β ≫ (emAlgebraOfOrderedAlgebra Sig P).a := by
  intro βHom β; refine BotPartOrd.Hom.ext (StrictOrderHom.ext fun t ↦ ?_)
  exact DFunLike.congr_fun (PosPartialTerm.hom_ext
    (h₁ := βHom.comp ((OmegaIdeal.mapAlgHom (PosPartialTerm.evalHom (StrictOrderHom.id P))).comp
      (distribAppHom Sig P)))
    (h₂ := (PosPartialTerm.evalHom (StrictOrderHom.id P)).comp
      (PosPartialTerm.mapHom βHom.toStrictOrderHom))
    fun J ↦ by
      change βHom (OmegaIdeal.mapAlgHom (PosPartialTerm.evalHom (StrictOrderHom.id P))
          (distribAppHom Sig P (PosPartialTerm.embedVar J))) =
        PosPartialTerm.eval (Sig := Sig) (StrictOrderHom.id P)
          (PosPartialTerm.mapStrictHom βHom.toStrictOrderHom (PosPartialTerm.embedVar J))
      rw [distribAppHom_embedVar, OmegaIdeal.mapAlgHom_apply, ← StrictOrderHom.comp_apply,
        ← OmegaIdeal.mapStrictHom_comp, PosPartialTerm.evalHom_comp_embedVar,
        OmegaIdeal.mapStrictHom_id, StrictOrderHom.id_apply, PosPartialTerm.mapStrictHom_embedVar,
        PosPartialTerm.eval_embedVar, StrictOrderHom.id_apply,
        OrderedAlgebraHom.toStrictOrderHom_apply]) t

/-- Given structure morphisms $\alpha : F X \to X$ for `posPartialTermMonad Sig` and
$\beta : D X \to X$ for `omegaIdealMonad` on `X : BotPartOrd`, the pentagonal distributive law
$\beta \circ D\alpha \circ \lambda_X = \alpha \circ F\beta$ holds iff the induced `OrderedAlgebra`
on `X` is $\omega$-continuous (`IsOmegaContinuousAlgebra Sig X`). -/
theorem pentagon_iff_isOmegaContinuousAlgebra {X : BotPartOrd.{u}}
    {α : (posPartialTermMonad Sig).obj X ⟶ X}
    (hα_unit : (posPartialTermMonad Sig).η.app X ≫ α = 𝟙 X)
    (hα_assoc : (posPartialTermMonad Sig).μ.app X ≫ α = (posPartialTermMonad Sig).map α ≫ α)
    {β : omegaIdealMonad.obj X ⟶ X}
    (hβ_unit : omegaIdealMonad.η.app X ≫ β = 𝟙 X)
    (hβ_assoc : omegaIdealMonad.μ.app X ≫ β = omegaIdealMonad.map β ≫ β) :
    ((partialTermOmegaIdealDistributiveLaw Sig).app X ≫ omegaIdealMonad.map α ≫ β =
        (posPartialTermMonad Sig).map β ≫ α) ↔
      @IsOmegaContinuousAlgebra Sig X (orderedAlgebraOfEMAlgebra ⟨X, α, hα_unit, hα_assoc⟩) := by
  let E : (posPartialTermMonad Sig).Algebra := ⟨X, α, hα_unit, hα_assoc⟩
  let T : omegaIdealMonad.{u}.Algebra := ⟨X, β, hβ_unit, hβ_assoc⟩
  let _ : OrderedAlgebra Sig X := orderedAlgebraOfEMAlgebra E
  let _ : Order.IsOmegaChainComplete X := isOmegaChainComplete_of_omegaIdealAlgebra T
  have hα_hom : α = (emAlgebraOfOrderedAlgebra Sig X).a :=
    BotPartOrd.ext fun (t : PosPartialTerm Sig X) ↦ emAlgebra_a_eq_eval E t
  constructor
  · intro hpent
    refine { toIsOmegaChainComplete := inferInstance
             map_op_isLUB := fun {n} f D hne hcnt hdir u hu ↦ ?_ }
    let I : Fin n → OmegaIdeal X :=
      fun i ↦ OmegaIdeal.ofCountableDirected (D i) (hne i) (hcnt i) (hdir i)
    have hTI : ∀ i, β (I i) = u i := fun i ↦
      (isLUB_omegaIdealAlgebra_ofCountableDirected T (hne i) (hcnt i) (hdir i)).unique (hu i)
    let t : PosPartialTerm Sig (OmegaIdeal X) := .op f (fun i ↦ PosPartialTerm.embedVar (I i))
    let Jop : OmegaIdeal X := OrderedAlgebra.op f I
    have ht := congrArg (fun g : (posPartialTermMonad Sig).obj (omegaIdealMonad.obj X) ⟶ X ↦
      g t) hpent
    have hLHS : ((partialTermOmegaIdealDistributiveLaw Sig).app X ≫
        omegaIdealMonad.map α ≫ β) t = β Jop := by
      rw [hα_hom]
      change β (show OmegaIdeal X from ((partialTermOmegaIdealDistributiveLaw
        Sig).liftedMonad.obj (emAlgebraOfOrderedAlgebra Sig X)).a t) = β Jop
      exact congrArg β (liftedMonad_a_op_eq_omegaIdeal_op (Sig := Sig) X f I)
    have hRHS : ((posPartialTermMonad Sig).map β ≫ α) t = OrderedAlgebra.op f u := by
      let bhom : StrictOrderHom (OmegaIdeal X) X := β.hom
      change α (PosPartialTerm.mapStrictHom bhom t) =
        α (.op f (fun i ↦ PosPartialTerm.embedVar (u i)))
      simp only [t, PosPartialTerm.mapStrictHom_op, PosPartialTerm.mapStrictHom_embedVar]
      exact congrArg α (congrArg (PosPartialTerm.op f)
        (funext fun i ↦ congrArg PosPartialTerm.embedVar (hTI i)))
    rw [hLHS, hRHS] at ht
    have hI_lub : IsLUB (Jop : Set X) (β Jop) := isLUB_omegaIdealAlgebra_a T Jop
    rw [ht] at hI_lub
    have hset : (Jop : Set X) =
        downClosure { y : X | ∃ a : Fin n → X, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } := by
      ext x; simp only [Jop, SetLike.mem_coe, OmegaIdeal.mem_op, I,
        OmegaIdeal.mem_ofCountableDirected, mem_downClosure]; constructor
      · rintro ⟨b, hb, hxb⟩; choose a ha hba using hb
        exact ⟨OrderedAlgebra.op f a, ⟨a, ha, rfl⟩, hxb.trans (OrderedAlgebra.op_mono f hba)⟩
      · rintro ⟨y, ⟨a, ha, hy⟩, hxy⟩; subst hy; exact ⟨a, fun i ↦ ⟨a i, ha i, le_rfl⟩, hxy⟩
    rw [hset] at hI_lub; exact isLUB_downClosure_iff.mp hI_lub
  · intro _
    let βHom := (OmegaIdeal.lift (OrderedAlgebraHom.id Sig X)).toOrderedAlgebraHom
    have hβ_hom : β = BotPartOrd.ofHom βHom.toStrictOrderHom :=
      BotPartOrd.ext fun (J : OmegaIdeal X) ↦ by
        have h1 : IsLUB (J : Set X) (β J) := isLUB_omegaIdealAlgebra_a T J
        have h2 := OmegaIdeal.isLUB_liftFun (OrderedAlgebraHom.id Sig X) J
        have himg : (OrderedAlgebraHom.id Sig X '' (J : Set X)) = (J : Set X) := by ext y; simp
        rw [himg] at h2; exact h1.unique h2
    rw [hα_hom, hβ_hom]; exact pentagon_of_isOmegaContinuousAlgebra X

/-- Every `CompositeAlgebra (partialTermOmegaIdealDistributiveLaw Sig)` induces an
`IsOmegaContinuousAlgebra` structure on its underlying carrier. -/
theorem isOmegaContinuousAlgebra_of_compositeAlgebra
    (X : CompositeAlgebra (partialTermOmegaIdealDistributiveLaw Sig)) :
    @IsOmegaContinuousAlgebra Sig X.A (orderedAlgebraOfEMAlgebra
      ((forgetToSAlgebra (partialTermOmegaIdealDistributiveLaw Sig)).obj X)) :=
  (pentagon_iff_isOmegaContinuousAlgebra X.s_unit X.s_assoc X.t_unit X.t_assoc).mp X.pentagon

/-- Construct a `CompositeAlgebra (partialTermOmegaIdealDistributiveLaw Sig)` from any
$\omega$-continuous $\Sigma$-algebra $B$. -/
noncomputable def compositeAlgebraOfOmegaContinuous (Sig : RankedAlphabet.{u}) (B : Type u)
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] :
    CompositeAlgebra (partialTermOmegaIdealDistributiveLaw Sig) where
  A := BotPartOrd.of B
  sAlg := (emAlgebraOfOrderedAlgebra Sig B).a
  tAlg := (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).a
  s_unit := (emAlgebraOfOrderedAlgebra Sig B).unit
  s_assoc := (emAlgebraOfOrderedAlgebra Sig B).assoc
  t_unit := (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).unit
  t_assoc := (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).assoc
  pentagon := (pentagon_iff_isOmegaContinuousAlgebra
    (emAlgebraOfOrderedAlgebra Sig B).unit (emAlgebraOfOrderedAlgebra Sig B).assoc
    (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).unit
    (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).assoc).mpr <| by
      change @IsOmegaContinuousAlgebra Sig B
        (show OrderedAlgebra Sig B from
          orderedAlgebraOfEMAlgebra (emAlgebraOfOrderedAlgebra Sig B))
      rw [orderedAlgebraOfEMAlgebra_emAlgebraOfOrderedAlgebra]; infer_instance

@[grind =] theorem compositeAlgebraOfOmegaContinuous_A (Sig : RankedAlphabet.{u}) (B : Type u)
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] :
    (compositeAlgebraOfOmegaContinuous Sig B).A = BotPartOrd.of B := rfl

@[simp, grind =] theorem compositeAlgebraOfOmegaContinuous_sAlg (Sig : RankedAlphabet.{u})
    (B : Type u) [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] :
    (compositeAlgebraOfOmegaContinuous Sig B).sAlg = (emAlgebraOfOrderedAlgebra Sig B).a := rfl

@[simp, grind =] theorem compositeAlgebraOfOmegaContinuous_tAlg (Sig : RankedAlphabet.{u})
    (B : Type u) [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] :
    (compositeAlgebraOfOmegaContinuous Sig B).tAlg =
      (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)).a := rfl

@[simp, grind =] theorem compositeAlgebraOfOmegaContinuous_forgetToSAlgebra
    (Sig : RankedAlphabet.{u}) (B : Type u) [OrderedAlgebra Sig B]
    [IsOmegaContinuousAlgebra Sig B] :
    (forgetToSAlgebra (partialTermOmegaIdealDistributiveLaw Sig)).obj
      (compositeAlgebraOfOmegaContinuous Sig B) = emAlgebraOfOrderedAlgebra Sig B := rfl

/-- On `compositeAlgebraOfOmegaContinuous Sig B`, `tAlg` coincides with
`OmegaIdeal.lift (OrderedAlgebraHom.id Sig B)`. -/
theorem compositeAlgebraOfOmegaContinuous_tAlg_apply (Sig : RankedAlphabet.{u}) (B : Type u)
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] (I : OmegaIdeal B) :
    (compositeAlgebraOfOmegaContinuous Sig B).tAlg I =
      OmegaIdeal.lift (OrderedAlgebraHom.id Sig B) I := by
  have h1 : IsLUB (I : Set B) ((compositeAlgebraOfOmegaContinuous Sig B).tAlg I) :=
    OmegaIdeal.isLUB_supOfOmegaComplete I
  have h2 := OmegaIdeal.isLUB_liftFun (OrderedAlgebraHom.id Sig B) I
  have himg : (OrderedAlgebraHom.id Sig B '' (I : Set B)) = (I : Set B) := by ext x; simp
  rw [himg] at h2; exact h1.unique h2

/-- Bijection between morphisms in `CompositeAlgebra (partialTermOmegaIdealDistributiveLaw Sig)`
and `OmegaContinuousHom`s between $\omega$-continuous $\Sigma$-algebras. -/
noncomputable def compositeHomEquivOmegaContinuousHom (A B : Type u)
    [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A]
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] :
    (compositeAlgebraOfOmegaContinuous Sig A ⟶ compositeAlgebraOfOmegaContinuous Sig B) ≃
      OmegaContinuousHom Sig A B where
  toFun g :=
    { toOrderedAlgebraHom := emHomEquivOfOrderedAlgebra A B
        ((forgetToSAlgebra (partialTermOmegaIdealDistributiveLaw Sig)).map g)
      map_isLUB' := fun _ hne hcnt hdir _ hu ↦
        (omegaIdealAlgebra_hom_iff_map_isLUB
          (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of A))
          (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B)) g.f).mp g.t_comm hne hcnt hdir hu }
  invFun h :=
    { f := BotPartOrd.ofHom h.toOrderedAlgebraHom.toStrictOrderHom
      s_comm := ((emHomEquivOfOrderedAlgebra A B).symm h.toOrderedAlgebraHom).h
      t_comm := (omegaIdealAlgebra_hom_iff_map_isLUB
        (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of A))
        (omegaIdealAlgebraOfOmegaComplete (BotPartOrd.of B))
        (BotPartOrd.ofHom h.toOrderedAlgebraHom.toStrictOrderHom)).mpr
          fun _ hne hcnt hdir _ hu ↦ h.map_isLUB hne hcnt hdir hu }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

@[simp, grind =] theorem compositeHomEquivOmegaContinuousHom_apply (A B : Type u)
    [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A]
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B]
    (g : compositeAlgebraOfOmegaContinuous Sig A ⟶ compositeAlgebraOfOmegaContinuous Sig B)
    (a : A) : compositeHomEquivOmegaContinuousHom A B g a = g.f a := rfl

@[simp, grind =] theorem compositeHomEquivOmegaContinuousHom_symm_apply_f (A B : Type u)
    [OrderedAlgebra Sig A] [IsOmegaContinuousAlgebra Sig A]
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B]
    (h : OmegaContinuousHom Sig A B) (a : A) :
    ((compositeHomEquivOmegaContinuousHom A B).symm h).f a = h a := rfl

private theorem compositeAlgebra_eq_of_parts
    {l : DistributiveLaw (posPartialTermMonad Sig) omegaIdealMonad.{u}}
    {Z : BotPartOrd.{u}} {s₁ s₂ : (posPartialTermMonad Sig).obj Z ⟶ Z}
    {t₁ t₂ : omegaIdealMonad.obj Z ⟶ Z} {su₁ sa₁ tu₁ ta₁ p₁ su₂ sa₂ tu₂ ta₂ p₂}
    (hs : s₁ = s₂) (ht : t₁ = t₂) :
    CompositeAlgebra.mk (l := l) Z s₁ t₁ su₁ sa₁ tu₁ ta₁ p₁ =
      CompositeAlgebra.mk (l := l) Z s₂ t₂ su₂ sa₂ tu₂ ta₂ p₂ := by
  subst hs; subst ht; rfl

/-- Applying `freeCompletionFunctor` for `partialTermOmegaIdealDistributiveLaw Sig` to an ordered
$\Sigma$-algebra $A$ recovers `compositeAlgebraOfOmegaContinuous Sig (OmegaIdeal A)`. -/
@[simp] theorem freeCompletionFunctor_obj_emAlgebra (A : Type u) [OrderedAlgebra Sig A] :
    (freeCompletionFunctor (partialTermOmegaIdealDistributiveLaw Sig)).obj
      (emAlgebraOfOrderedAlgebra Sig A) = compositeAlgebraOfOmegaContinuous Sig (OmegaIdeal A) :=
  compositeAlgebra_eq_of_parts (liftedMonad_sAlg_eq (Sig := Sig) A) <|
    BotPartOrd.ext fun (ℐ : OmegaIdeal (OmegaIdeal A)) ↦
      (OmegaIdeal.isLUB_join ℐ).unique (OmegaIdeal.isLUB_supOfOmegaComplete ℐ)

/-- The unit of `freeCompletionAdjunction` at `emAlgebraOfOrderedAlgebra Sig A` recovers
`OmegaIdeal.principalHom Sig A`. -/
theorem freeCompletionAdjunction_unit_emAlgebra_apply (A : Type u) [OrderedAlgebra Sig A] (a : A) :
    ((freeCompletionAdjunction (partialTermOmegaIdealDistributiveLaw Sig)).unit.app
      (emAlgebraOfOrderedAlgebra Sig A)).f a = OmegaIdeal.principalHom Sig A a := rfl

/-- The counit of `freeCompletionAdjunction` at `compositeAlgebraOfOmegaContinuous Sig B` recovers
`OmegaIdeal.lift (OrderedAlgebraHom.id Sig B) : OmegaIdeal B → B`. -/
theorem freeCompletionAdjunction_counit_compositeAlgebra_apply (B : Type u)
    [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B] (I : OmegaIdeal B) :
    ((freeCompletionAdjunction (partialTermOmegaIdealDistributiveLaw Sig)).counit.app
        (compositeAlgebraOfOmegaContinuous Sig B)).f I =
      OmegaIdeal.lift (OrderedAlgebraHom.id Sig B) I :=
  compositeAlgebraOfOmegaContinuous_tAlg_apply Sig B I

/-- The inverse of `freeCompletionHomEquiv` for `partialTermOmegaIdealDistributiveLaw Sig`
recovers `OmegaIdeal.lift h : OmegaIdeal A → B` for any `h : OrderedAlgebraHom Sig A B`. -/
theorem freeCompletionHomEquiv_symm_emAlgebra_apply (A B : Type u)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) :
    ((freeCompletionHomEquiv (partialTermOmegaIdealDistributiveLaw Sig)
        (emAlgebraOfOrderedAlgebra Sig A) (compositeAlgebraOfOmegaContinuous Sig B)).symm
        ((emHomEquivOfOrderedAlgebra A B).symm h)).f I = OmegaIdeal.lift h I := by
  change (compositeAlgebraOfOmegaContinuous Sig B).tAlg
      (OmegaIdeal.mapStrictHom h.toStrictOrderHom I) = OmegaIdeal.lift h I
  rw [compositeAlgebraOfOmegaContinuous_tAlg_apply]
  have hcomp : ((OmegaIdeal.lift (OrderedAlgebraHom.id Sig B)).comp
      (OmegaIdeal.lift ((OmegaIdeal.principalHom Sig B).comp h))) = OmegaIdeal.lift h :=
    OmegaIdeal.hom_ext fun _ ↦ by simp
  have hmap_eq : OmegaIdeal.mapStrictHom h.toStrictOrderHom I =
      OmegaIdeal.lift ((OmegaIdeal.principalHom Sig B).comp h) I := by
    rw [OmegaIdeal.lift_def]
    refine IsLUB.unique ?_ (OmegaIdeal.isLUB_liftFun ((OmegaIdeal.principalHom Sig B).comp h) I)
    refine ⟨?_, fun J hJ _ hy ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact OmegaIdeal.principal_le_iff.mpr (OmegaIdeal.mem_mapStrictHom.mpr ⟨a, ha, le_rfl⟩)
    · rcases OmegaIdeal.mem_mapStrictHom.mp hy with ⟨a, ha, hya⟩
      exact J.lower hya (OmegaIdeal.principal_le_iff.mp (hJ ⟨a, ha, rfl⟩))
  rw [hmap_eq]; exact DFunLike.congr_fun hcomp I
end DistributiveLawAndRecovery

/-! ### 3. Concrete Intended-Domain Witness (Non-Strict Operations) -/

section ConcreteWitness
/-- Ranked alphabet with a single nullary constant symbol `PUnit.unit`. -/
def nullaryConstAlphabet : RankedAlphabet.{0} where ops | 0 => PUnit | _ => PEmpty

/-- Concrete `OrderedAlgebra nullaryConstAlphabet (Set ℕ)` with nullary constant `{0} ≠ ∅`. -/
@[instance_reducible] def setNatConstOrderedAlgebra :
    OrderedAlgebra nullaryConstAlphabet (Set ℕ) where
  toPartialOrder := inferInstance; toOrderBot := inferInstance
  op {n} f _ := match n, f with | 0, PUnit.unit => {0}
  op_mono {n} f _ _ _ := match n, f with | 0, PUnit.unit => le_rfl

/-- Concrete witness that an Eilenberg–Moore algebra `(A, α)` for `posPartialTermMonad` has a
strict structure morphism `α ⊥ = ⊥` while its induced operations need not be strict. -/
theorem nonStrictConstAlgebra_op_ne_bot :
    let _ := setNatConstOrderedAlgebra
    let E := emAlgebraOfOrderedAlgebra nullaryConstAlphabet (Set ℕ)
    E.a ⊥ = ⊥ ∧ @OrderedAlgebra.op nullaryConstAlphabet E.A (orderedAlgebraOfEMAlgebra E) 0
      PUnit.unit Fin.elim0 ≠ ⊥ := by
  let _ := setNatConstOrderedAlgebra
  let E := emAlgebraOfOrderedAlgebra nullaryConstAlphabet (Set ℕ)
  refine ⟨BotPartOrd.map_bot E.a, ?_⟩
  change @OrderedAlgebra.op nullaryConstAlphabet (Set ℕ)
    (show OrderedAlgebra nullaryConstAlphabet (Set ℕ) from orderedAlgebraOfEMAlgebra E) 0
    PUnit.unit Fin.elim0 ≠ ⊥
  rw [orderedAlgebraOfEMAlgebra_emAlgebraOfOrderedAlgebra]; intro h
  have h0 : (0 : ℕ) ∈ ({0} : Set ℕ) := Set.mem_singleton 0
  change ({0} : Set ℕ) = ∅ at h; rw [h] at h0; exact h0
end ConcreteWitness

end Papers.arxiv_1612_02106
