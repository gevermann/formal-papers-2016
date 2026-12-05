module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.DeltaIdeal

/-!
# Free Δ-Algebras in Varieties and the Main Theorem

This module formalizes Theorem 5.1 of Section 5 ("Main Result") of Zoltán
Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras"
(`arXiv:1612.02106v5`):

1. **The $\Delta$-subalgebra $F_\Delta(X) \subseteq F_\omega(X)$ (`freeDeltaSubalgebra`,
   `FreeDeltaAlgebra`)**:
   the subalgebra $F_\Delta(X) = \{ t^{F_\omega(X)} \mid t \in \Delta X \} \subseteq F_\omega(X)$
   of the free $\omega$-continuous algebra $F_\omega(X)$ in $\mathcal{V}_\omega$ is a
   $\Delta$-regular algebra belonging to the variety $\mathcal{V}_\Delta$
   (`FreeDeltaAlgebra.satisfiesInequalities`) and admits an order embedding
   `FreeDeltaAlgebra.embedFreeOrderedHom` from the free ordered algebra $F(X)$.
2. **Coincidence with $\Delta$-ideal completion (`freeDeltaSubalgebra_eq_deltaIdealSubalgebra`)**:
   inside $F_\omega(X) = I_\omega(F(X))$, $F_\Delta(X)$ coincides identically with
   $I_\Delta(F(X))$, yielding a canonical $\Delta$-algebra isomorphism
   `FreeDeltaAlgebra.toDeltaIdealFreeIso`.
3. **Universal property and Main Theorem (`FreeDeltaAlgebra.liftEquiv`, `DeltaIdeal.freeLiftEquiv`,
   `freeDeltaAlgebraIsoDeltaIdeal`)**:
   $F_\Delta(X)$ is the free $\Delta$-algebra in $\mathcal{V}_\Delta$ on generators $X$
   (`FreeDeltaAlgebra.liftEquiv`), the completion $I_\Delta(F(X))$ is likewise the free
   $\Delta$-algebra in $\mathcal{V}_\Delta$ on generators $X$ (`DeltaIdeal.freeLiftEquiv`), and
   the canonical isomorphism `freeDeltaAlgebraIsoDeltaIdeal : F_Δ(X) ≅ I_Δ(F(X))` witnesses the
   equivalence of both constructions via the unique generator-preserving $\Delta$-algebra
   morphisms.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `freeDeltaSubalgebra`, `FreeDeltaAlgebra`, `FreeDeltaAlgebra.mem_freeDeltaSubalgebra_iff`,
  `FreeDeltaAlgebra.instIsDeltaRegularAlgebra`, `FreeDeltaAlgebra.satisfiesInequalities`,
  `FreeDeltaAlgebra.evalObj`, `FreeDeltaAlgebra.evalObjHom`, `FreeDeltaAlgebra.var`,
  `FreeDeltaAlgebra.subtypeDeltaHom`, `FreeDeltaAlgebra.embedFreeOrderedHom`: the subalgebra
  $F_\Delta(X) \subseteq F_\omega(X)$, its $\Delta$-regular algebra structure, and embedding
  from $F(X)$.
- `freeDeltaSubalgebra_eq_deltaIdealSubalgebra`, `FreeDeltaAlgebra.toDeltaIdealFreeIso`:
  identification of $F_\Delta(X)$ with $I_\Delta(F(X))$ inside $F_\omega(X)$.
- `FreeDeltaAlgebra.toDeltaIdealHom`,
  `FreeDeltaAlgebra.subtype_comp_toDeltaIdealHom_eq_freeOmegaLift`, `FreeDeltaAlgebra.lift`,
  `FreeDeltaAlgebra.lift_eq_deltaIdealLift`, `FreeDeltaAlgebra.isLUB_lift`,
  `FreeDeltaAlgebra.hom_ext`, `FreeDeltaAlgebra.liftEquiv`, `DeltaIdeal.freeLiftEquiv`,
  `freeDeltaAlgebraIsoDeltaIdeal`, `freeDeltaAlgebraIsoDeltaIdeal_toDeltaRegularHom_eq_lift`,
  `freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift`,
  `freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_freeLiftEquiv`,
  `freeDeltaAlgebraIsoDeltaIdeal_comp_inv`, `freeDeltaAlgebraIsoDeltaIdeal_inv_comp`:
  universal properties of $F_\Delta(X)$ and $I_\Delta(F(X))$ and the Theorem 5.1 isomorphism.

## Source correspondence

References Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered
Algebras", `arXiv:1612.02106v5` (`Regalg.tex`, Section 5,
lines 510–571):
- Varieties $\mathcal{V}_\Delta$ of $\Delta$-algebras and
  $F_\Delta(X) = \{t^{F_\omega(X)} \mid t \in \Delta X\}$ (lines 512–527, 535):
  `freeDeltaSubalgebra`, `FreeDeltaAlgebra`, `FreeDeltaAlgebra.mem_freeDeltaSubalgebra_iff`,
  `FreeDeltaAlgebra.satisfiesInequalities`, `FreeDeltaAlgebra.embedFreeOrderedHom`.
- Universal property of $F_\Delta(X)$ (Theorem 5.1 `\label{thm:main}`, Part 1, lines 529–555):
  `FreeDeltaAlgebra.toDeltaIdealHom`,
  `FreeDeltaAlgebra.subtype_comp_toDeltaIdealHom_eq_freeOmegaLift`, `FreeDeltaAlgebra.lift`,
  `FreeDeltaAlgebra.hom_ext`, `FreeDeltaAlgebra.liftEquiv`.
- Free completion $I_\Delta(F(X))$ and isomorphism $F_\Delta(X) \cong I_\Delta(F(X))$
  (Theorem 5.1 `\label{thm:main}`, Part 2, lines 531–532 & 557–571):
  `freeDeltaSubalgebra_eq_deltaIdealSubalgebra`, `FreeDeltaAlgebra.toDeltaIdealFreeIso`,
  `DeltaIdeal.freeLiftEquiv`, `freeDeltaAlgebraIsoDeltaIdeal`,
  `freeDeltaAlgebraIsoDeltaIdeal_toDeltaRegularHom_eq_lift`,
  `freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift`,
  `freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_freeLiftEquiv`,
  `freeDeltaAlgebraIsoDeltaIdeal_comp_inv`, `freeDeltaAlgebraIsoDeltaIdeal_inv_comp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

universe u

/-! ### The Subalgebra $F_\Delta(X) \subseteq F_\omega(X)$ and Theorem 5.1 -/

section MainTheorem

variable {Sig : RankedAlphabet.{u}} (Δ : QuasiRegularFamily Sig)
  (E : Set (Inequality Sig)) (X : Type u)

/-- The ordered subalgebra $F_\Delta(X) = \{ t^{F_\omega(X)} \mid t \in \Delta X \} \subseteq
F_\omega(X)$ of the free $\omega$-continuous algebra $F_\omega(X)$ in $\mathcal{V}_\omega$
determined by the coterms in $\Delta X$ (Section 5, lines 521–526). -/
noncomputable def freeDeltaSubalgebra :
    OrderedSubalgebra Sig (FreeOmegaAlgebra Sig E X) :=
  deltaImageSubalgebra Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))

/-- The free $\Delta$-algebra $F_\Delta(X)$ in the variety $\mathcal{V}_\Delta$ on generators $X$.
-/
abbrev FreeDeltaAlgebra : Type u := ↥(freeDeltaSubalgebra Δ E X)

namespace FreeDeltaAlgebra

variable {E X}

@[simp, grind =]
theorem mem_freeDeltaSubalgebra_iff {I : FreeOmegaAlgebra Sig E X} :
    I ∈ freeDeltaSubalgebra Δ E X ↔
      ∃ t : Δ.Obj X,
        Coterm.evalHom
          (Sig := Sig) (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) t.1 = I :=
  Iff.rfl

/-- `FreeDeltaAlgebra Δ E X` ($F_\Delta(X)$) is a $\Delta$-regular algebra. -/
instance instIsDeltaRegularAlgebra : IsDeltaRegularAlgebra Δ (FreeDeltaAlgebra Δ E X) :=
  instIsDeltaRegularAlgebraDeltaImageAlgebra Δ
    (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))

/-- By Birkhoff's subalgebra property (Section 5, line 535), $F_\Delta(X)$ satisfies every
inequality in $E$, and therefore belongs to the variety $\mathcal{V}_\Delta$ of $\Delta$-algebras
defined by $E$. -/
theorem satisfiesInequalities : SatisfiesInequalities (FreeDeltaAlgebra Δ E X) E :=
  satisfiesInequalities_subalgebra FreeOmegaAlgebra.satisfiesInequalities
    (freeDeltaSubalgebra Δ E X)

/-- Denotation $t^{F_\omega(X)} \in F_\Delta(X)$ of a coterm $t \in \Delta X$. -/
noncomputable def evalObj (t : Δ.Obj X) : FreeDeltaAlgebra Δ E X :=
  deltaImageEval Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) t

@[simp, grind =]
theorem coe_evalObj (t : Δ.Obj X) :
    ((evalObj Δ t : FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) =
      Coterm.evalHom
        (Sig := Sig) (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) t.1 := rfl

/-- `FreeDeltaAlgebra.evalObj Δ` is surjective onto $F_\Delta(X)$. -/
theorem evalObj_surjective : Function.Surjective (evalObj Δ (E := E) (X := X)) :=
  deltaImageEval_surjective Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))

/-- `FreeDeltaAlgebra.evalObj Δ` bundled as a surjective $\Delta$-algebra morphism
$\Delta X \to F_\Delta(X)$. -/
noncomputable def evalObjHom : DeltaRegularHom Δ (Δ.Obj X) (FreeDeltaAlgebra Δ E X) :=
  deltaImageEvalHom Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))

@[simp, grind =]
theorem evalObjHom_apply (t : Δ.Obj X) :
    evalObjHom Δ (E := E) t = evalObj Δ (E := E) t := rfl

/-- The canonical generator map $X \to F_\Delta(X)$. -/
noncomputable def var (x : X) : FreeDeltaAlgebra Δ E X :=
  deltaImageVar Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) x

@[simp, grind =]
theorem coe_var (x : X) :
    ((var Δ x : FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) =
      FreeOmegaAlgebra.var (Sig := Sig) (E := E) x :=
  coe_deltaImageVar Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) x

@[simp, grind =]
theorem evalObj_var (x : X) :
    evalObj Δ (E := E) (Δ.var x) = var Δ (E := E) x := rfl

/-- Every `evalObj Δ t` equals `deltaEval Δ (Δ.map (var Δ) t)` in `FreeDeltaAlgebra Δ E X`. -/
theorem evalObj_eq_deltaEval_map (t : Δ.Obj X) :
    evalObj Δ (E := E) t = deltaEval Δ (Δ.map (var Δ (E := E)) t) :=
  deltaImageEval_eq_deltaEval_map Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) t

variable (E X) in
/-- Canonical $\Delta$-algebra inclusion $F_\Delta(X) \hookrightarrow F_\omega(X)$. -/
noncomputable def subtypeDeltaHom :
    DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) (FreeOmegaAlgebra Sig E X) :=
  deltaImageSubtypeHom Δ (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))

@[simp, grind =]
theorem subtypeDeltaHom_apply (r : FreeDeltaAlgebra Δ E X) :
    subtypeDeltaHom Δ E X r = r.1 := rfl

variable (E X) in
/-- Canonical ordered algebra embedding of the free ordered algebra $F(X)$ into $F_\Delta(X)$.
-/
noncomputable def embedFreeOrderedHom :
    OrderedAlgebraHom Sig (FreeOrderedAlgebra Sig E X) (FreeDeltaAlgebra Δ E X) :=
  FreeOrderedAlgebra.lift (satisfiesInequalities Δ) (var Δ)

@[simp, grind =]
theorem coe_embedFreeOrderedHom (q : FreeOrderedAlgebra Sig E X) :
    ((embedFreeOrderedHom Δ E X q : FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) =
      OmegaIdeal.principal q := by
  exact DFunLike.congr_fun (FreeOrderedAlgebra.hom_ext (fun x ↦ by
    change ((embedFreeOrderedHom Δ E X (FreeOrderedAlgebra.var x) :
      FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) =
      OmegaIdeal.principal (FreeOrderedAlgebra.var x)
    dsimp [embedFreeOrderedHom]
    exact coe_var Δ x) :
    (freeDeltaSubalgebra Δ E X).subtype.comp (embedFreeOrderedHom Δ E X) =
      OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X)) q

/-- `FreeDeltaAlgebra.embedFreeOrderedHom Δ E X` is an order embedding $F(X) \hookrightarrow
F_\Delta(X)$. -/
@[simp, grind =]
theorem embedFreeOrderedHom_le_iff {q₁ q₂ : FreeOrderedAlgebra Sig E X} :
    embedFreeOrderedHom Δ E X q₁ ≤ embedFreeOrderedHom Δ E X q₂ ↔ q₁ ≤ q₂ := by
  change ((embedFreeOrderedHom Δ E X q₁ : FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) ≤
    ((embedFreeOrderedHom Δ E X q₂ : FreeDeltaAlgebra Δ E X) : FreeOmegaAlgebra Sig E X) ↔ q₁ ≤ q₂
  rw [coe_embedFreeOrderedHom, coe_embedFreeOrderedHom, OmegaIdeal.principal_le_principal_iff]

end FreeDeltaAlgebra

/-- Inside $F_\omega(X) = I_\omega(F(X))$, the subalgebra
$F_\Delta(X) = \{t^{F_\omega(X)} \mid t \in \Delta X\}$ coincides identically with the subalgebra
$I_\Delta(F(X))$ of $\Delta$-ideals of $F(X)$. -/
theorem freeDeltaSubalgebra_eq_deltaIdealSubalgebra :
    freeDeltaSubalgebra Δ E X = deltaIdealSubalgebra Δ (FreeOrderedAlgebra Sig E X) := by
  ext I
  simp only [FreeDeltaAlgebra.mem_freeDeltaSubalgebra_iff, mem_deltaIdealSubalgebra_iff,
    isDeltaIdeal_iff_mem_deltaImageSubalgebra, mem_deltaImageSubalgebra_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Δ.map FreeOrderedAlgebra.var t, ?_⟩
    rw [QuasiRegularFamily.coe_map, Coterm.evalHom_map]
    rfl
  · rintro ⟨u, rfl⟩
    let σ : FreeOrderedAlgebra Sig E X → PartialTerm Sig X := Quotient.out
    have hσ : ∀ q : FreeOrderedAlgebra Sig E X,
        OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X) q =
          Coterm.evalHom (Sig := Sig) (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X))
            (PartialTerm.toCoterm (σ q)) := fun q ↦ by
      rw [Coterm.evalHom_toCoterm]
      have hmk : FreeOrderedAlgebra.mk (E := E) (σ q) = q := Quotient.out_eq q
      have hmk_eval : (σ q).eval (FreeOrderedAlgebra.var (Sig := Sig) (E := E)) =
          FreeOrderedAlgebra.mk (E := E) (σ q) := by
        change (σ q).eval (fun x ↦ FreeOrderedAlgebra.mkHom (E := E) (.var x)) =
          FreeOrderedAlgebra.mk (E := E) (σ q)
        rw [← PartialTerm.map_eval (FreeOrderedAlgebra.mkHom (E := E))]
        change FreeOrderedAlgebra.mk (E := E) ((σ q).bind PartialTerm.var) = _
        rw [PartialTerm.bind_pure]
      have hev : (σ q).eval (FreeOmegaAlgebra.var (Sig := Sig) (E := E) (X := X)) =
          OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X)
            (FreeOrderedAlgebra.mk (E := E) (σ q)) := by
        change (σ q).eval (fun x ↦ OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X)
          (FreeOrderedAlgebra.var x)) = _
        rw [← PartialTerm.map_eval (OmegaIdeal.principalHom Sig (FreeOrderedAlgebra Sig E X)),
          hmk_eval]
      rw [hev, hmk]
    refine ⟨⟨u.1.bind (fun q ↦ PartialTerm.toCoterm (σ q)),
      Δ.bind_mem u.2 (fun q ↦ Δ.toCoterm_mem (σ q))⟩, ?_⟩
    rw [Coterm.evalHom_bind]
    exact congrArg (fun ρ ↦ Coterm.evalHom (Sig := Sig) ρ u.1) (funext fun q ↦ (hσ q).symm)

namespace FreeDeltaAlgebra

variable {E X}

/-- Canonical $\Delta$-algebra isomorphism $F_\Delta(X) \cong I_\Delta(F(X))$ induced by the
identity `freeDeltaSubalgebra_eq_deltaIdealSubalgebra`. -/
noncomputable def toDeltaIdealFreeIso :
    DeltaRegularIso Δ (FreeDeltaAlgebra Δ E X)
      (DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) where
  toEquiv :=
    { toFun := fun r ↦ ⟨r.1, freeDeltaSubalgebra_eq_deltaIdealSubalgebra Δ E X ▸ r.2⟩
      invFun := fun I ↦ ⟨I.1, (freeDeltaSubalgebra_eq_deltaIdealSubalgebra Δ E X).symm ▸ I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl
  map_bot' := rfl
  map_op' _ _ := rfl

@[simp, grind =]
theorem coe_toDeltaIdealFreeIso (r : FreeDeltaAlgebra Δ E X) :
    ((toDeltaIdealFreeIso Δ r : DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) :
      FreeOmegaAlgebra Sig E X) = r.1 := rfl

@[simp, grind =]
theorem coe_toDeltaIdealFreeIso_symm (I : DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) :
    ((toDeltaIdealFreeIso Δ).symm I : FreeDeltaAlgebra Δ E X).1 = I.1 := rfl

@[simp, grind =]
theorem toDeltaIdealFreeIso_var (x : X) :
    toDeltaIdealFreeIso Δ (var Δ (E := E) x) =
      DeltaIdeal.principal Δ (FreeOrderedAlgebra.var (Sig := Sig) (E := E) x) := by
  apply Subtype.ext
  exact (coe_var Δ x).trans
    (DeltaIdeal.coe_principal Δ (FreeOrderedAlgebra.var (Sig := Sig) (E := E) x)).symm

@[simp, grind =]
theorem toDeltaIdealFreeIso_symm_principal (q : FreeOrderedAlgebra Sig E X) :
    (toDeltaIdealFreeIso Δ).symm (DeltaIdeal.principal Δ q) =
      embedFreeOrderedHom Δ E X q := by
  apply Subtype.ext
  exact (DeltaIdeal.coe_principal Δ q).trans (coe_embedFreeOrderedHom Δ q).symm

section UniversalProperty

variable {A : Type u} [OrderedAlgebra Sig A]

/-- First step of the proof of Theorem 5.1 (Section 5, lines 537–548): given $h : X \to A$ into
an ordered algebra $A$ satisfying $E$, the unique $\omega$-continuous extension
$\hat h : F_\omega(X) \to I_\omega(A)$ of $x \mapsto \{h(x)\}\downarrow$ restricts on
$F_\Delta(X)$ to a $\Delta$-algebra morphism $F_\Delta(X) \to I_\Delta(A)$. -/
noncomputable def toDeltaIdealHom (hA : SatisfiesInequalities A E) (h : X → A) :
    DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) (DeltaIdeal Δ A) :=
  (DeltaIdeal.lift Δ ((DeltaIdeal.principalHom Δ A).comp
    (FreeOrderedAlgebra.lift hA h))).comp (toDeltaIdealFreeIso Δ).toDeltaRegularHom

/-- The composition of `FreeDeltaAlgebra.toDeltaIdealHom Δ hA h` with the inclusion
$I_\Delta(A) \hookrightarrow I_\omega(A)$ agrees with the restriction to $F_\Delta(X)$ of the
$\omega$-continuous extension $\hat h : F_\omega(X) \to I_\omega(A)$ (lines 544–545). -/
theorem subtype_comp_toDeltaIdealHom_eq_freeOmegaLift
    (hA : SatisfiesInequalities A E) (h : X → A) (r : FreeDeltaAlgebra Δ E X) :
    ((toDeltaIdealHom Δ hA h r : DeltaIdeal Δ A) : OmegaIdeal A) =
      FreeOmegaAlgebra.liftEquiv (satisfiesInequalities_omegaIdeal hA)
        (fun x ↦ OmegaIdeal.principal (h x)) r.1 := by
  let g := FreeOmegaAlgebra.liftEquiv (satisfiesInequalities_omegaIdeal hA)
    (fun x ↦ OmegaIdeal.principal (h x))
  have hhom : (DeltaIdeal.subtypeDeltaHom Δ A).comp (toDeltaIdealHom Δ hA h) =
      (g.toDeltaRegularHom Δ).comp (subtypeDeltaHom Δ E X) :=
    deltaImage_hom_ext Δ fun x ↦ by
      change (DeltaIdeal.subtypeDeltaHom Δ A) (toDeltaIdealHom Δ hA h (var Δ (E := E) x)) =
        (g.toDeltaRegularHom Δ) (subtypeDeltaHom Δ E X (var Δ (E := E) x))
      simp [toDeltaIdealHom, g]
  exact DFunLike.congr_fun hhom r

variable [IsDeltaRegularAlgebra Δ A]

/-- Canonical extension of $h : X \to A$ to a $\Delta$-algebra morphism $F_\Delta(X) \to A$,
constructed as in lines 549–555 by composing
`FreeDeltaAlgebra.toDeltaIdealHom Δ hA h : F_Δ(X) → I_Δ(A)` with the supremum counit
`DeltaIdeal.supHom Δ A : I_Δ(A) → A`. -/
noncomputable def lift (hA : SatisfiesInequalities A E) (h : X → A) :
    DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) A :=
  (DeltaIdeal.supHom Δ A).comp (toDeltaIdealHom Δ hA h)

/-- `FreeDeltaAlgebra.lift Δ hA h` also equals the direct $\Delta$-ideal completion lift
`DeltaIdeal.lift Δ (FreeOrderedAlgebra.lift hA h)` transported across `toDeltaIdealFreeIso Δ`. -/
theorem lift_eq_deltaIdealLift (hA : SatisfiesInequalities A E) (h : X → A) :
    lift Δ hA h =
      (DeltaIdeal.lift Δ (FreeOrderedAlgebra.lift hA h)).comp
        (toDeltaIdealFreeIso Δ).toDeltaRegularHom := by
  rw [lift, toDeltaIdealHom, ← DeltaRegularHom.comp_assoc, ← DeltaIdeal.lift_eq_supHom_comp]

/-- For every $r \in F_\Delta(X)$, `FreeDeltaAlgebra.lift Δ hA h r` is the least upper bound in $A$
of `(FreeOrderedAlgebra.lift hA h) '' r.1`. -/
theorem isLUB_lift (hA : SatisfiesInequalities A E) (h : X → A)
    (r : FreeDeltaAlgebra Δ E X) :
    IsLUB (FreeOrderedAlgebra.lift hA h ''
      ((r.1 : FreeOmegaAlgebra Sig E X) : Set (FreeOrderedAlgebra Sig E X)))
      (lift Δ hA h r) := by
  rw [lift_eq_deltaIdealLift]
  exact DeltaIdeal.isLUB_liftFun Δ (FreeOrderedAlgebra.lift hA h) (toDeltaIdealFreeIso Δ r)

@[simp, grind =]
theorem lift_var (hA : SatisfiesInequalities A E) (h : X → A) (x : X) :
    lift Δ hA h (var Δ (E := E) x) = h x := by
  rw [lift_eq_deltaIdealLift]; simp

@[simp, grind =]
theorem lift_evalObj (hA : SatisfiesInequalities A E) (h : X → A) (t : Δ.Obj X) :
    lift Δ hA h (evalObj Δ (E := E) t) = deltaEval Δ (Δ.map h t) := by
  rw [evalObj_eq_deltaEval_map, (lift Δ hA h).map_deltaEval]
  congr 1; apply Subtype.ext
  change (t.1.map (var Δ (E := E))).map (lift Δ hA h) = t.1.map h
  rw [Coterm.map_comp]
  have hfun : (lift Δ hA h ∘ var Δ (E := E)) = h := funext (lift_var Δ hA h)
  rw [hfun]

/-- Uniqueness of $\Delta$-algebra morphisms out of `FreeDeltaAlgebra Δ E X` ($F_\Delta(X)$)
determined on the generators $X$. -/
theorem hom_ext {g₁ g₂ : DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) A}
    (h : ∀ x : X, g₁ (var Δ (E := E) x) = g₂ (var Δ (E := E) x)) : g₁ = g₂ :=
  deltaImage_hom_ext Δ h

/-- **Theorem 5.1 (`thm:main`, Part 1, Section 5, line 531)**: $F_\Delta(X)$
(`FreeDeltaAlgebra Δ E X`) is the free $\Delta$-algebra in the variety $\mathcal{V}_\Delta$ on
generators $X$. -/
noncomputable def liftEquiv (hA : SatisfiesInequalities A E) :
    (X → A) ≃ DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) A where
  toFun := lift Δ hA
  invFun g x := g (var Δ (E := E) x)
  left_inv h := funext (lift_var Δ hA h)
  right_inv g := hom_ext Δ (fun x ↦ lift_var Δ hA (fun y ↦ g (var Δ (E := E) y)) x)

@[simp, grind =]
theorem liftEquiv_apply (hA : SatisfiesInequalities A E) (h : X → A)
    (r : FreeDeltaAlgebra Δ E X) :
    liftEquiv Δ hA h r = lift Δ hA h r := rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (hA : SatisfiesInequalities A E)
    (g : DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X) A) (x : X) :
    (liftEquiv Δ hA).symm g x = g (var Δ (E := E) x) := rfl

end UniversalProperty

end FreeDeltaAlgebra

namespace DeltaIdeal

variable {E X}

/-- The free $\Delta$-ideal completion $I_\Delta(F(X))$ of the free ordered algebra $F(X)$ is
the free $\Delta$-algebra in the variety $\mathcal{V}_\Delta$ on generators $X$
(Section 5, lines 557–567). -/
noncomputable def freeLiftEquiv {A : Type u} [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A]
    (hA : SatisfiesInequalities A E) :
    (X → A) ≃ DeltaRegularHom Δ (DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) A :=
  (FreeOrderedAlgebra.liftEquiv hA).trans (DeltaIdeal.liftEquiv Δ _ _)

@[simp, grind =]
theorem freeLiftEquiv_apply {A : Type u} [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A]
    (hA : SatisfiesInequalities A E) (h : X → A)
    (I : DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) :
    freeLiftEquiv Δ hA h I = DeltaIdeal.lift Δ (FreeOrderedAlgebra.lift hA h) I := rfl

@[simp, grind =]
theorem freeLiftEquiv_symm_apply {A : Type u} [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A]
    (hA : SatisfiesInequalities A E)
    (g : DeltaRegularHom Δ (DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) A) (x : X) :
    (freeLiftEquiv Δ hA).symm g x = g (principal Δ (FreeOrderedAlgebra.var x)) := rfl

/-- Evaluation of `DeltaIdeal.freeLiftEquiv Δ hA h` on the principal $\Delta$-ideal of a generator
$x \in X$ yields $h(x)$. -/
theorem freeLiftEquiv_principal_var {A : Type u} [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A]
    (hA : SatisfiesInequalities A E) (h : X → A) (x : X) :
    freeLiftEquiv Δ hA h (principal Δ (FreeOrderedAlgebra.var x)) = h x := by
  simp

end DeltaIdeal

/-- **Theorem 5.1 (`thm:main`, Part 2, Section 5, lines 531–532 & 557–571)**: the free
$\Delta$-algebra $F_\Delta(X)$ in $\mathcal{V}_\Delta$ on generators $X$ is isomorphic as a
$\Delta$-algebra to the free completion $I_\Delta(F(X))$ of the free ordered algebra $F(X)$ by
$\Delta$-ideals. -/
noncomputable def freeDeltaAlgebraIsoDeltaIdeal :
    DeltaRegularIso Δ (FreeDeltaAlgebra Δ E X)
      (DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) :=
  FreeDeltaAlgebra.toDeltaIdealFreeIso Δ

/-- The forward morphism $h : F_\Delta(X) \to I_\Delta(F(X))$ of `freeDeltaAlgebraIsoDeltaIdeal`
is the unique $\Delta$-algebra morphism extending $x \mapsto \{x\}\downarrow$ (lines 569–570).
-/
theorem freeDeltaAlgebraIsoDeltaIdeal_toDeltaRegularHom_eq_lift :
    (freeDeltaAlgebraIsoDeltaIdeal Δ E X).toDeltaRegularHom =
      FreeDeltaAlgebra.lift Δ
        (DeltaIdeal.satisfiesInequalities Δ FreeOrderedAlgebra.satisfiesInequalities)
        (fun x ↦ DeltaIdeal.principal Δ (FreeOrderedAlgebra.var x)) :=
  FreeDeltaAlgebra.hom_ext Δ fun x ↦ by simp [freeDeltaAlgebraIsoDeltaIdeal]

/-- The inverse morphism $\hat g : I_\Delta(F(X)) \to F_\Delta(X)$ of
`freeDeltaAlgebraIsoDeltaIdeal` is the unique $\Delta$-algebra morphism extending
`FreeDeltaAlgebra.embedFreeOrderedHom Δ E X` (lines 569–570). -/
theorem freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift :
    (freeDeltaAlgebraIsoDeltaIdeal Δ E X).symm.toDeltaRegularHom =
      DeltaIdeal.lift Δ (FreeDeltaAlgebra.embedFreeOrderedHom Δ E X) :=
  DeltaIdeal.hom_ext Δ fun q ↦ by simp [freeDeltaAlgebraIsoDeltaIdeal]

/-- The inverse morphism $\hat g : I_\Delta(F(X)) \to F_\Delta(X)$ of
`freeDeltaAlgebraIsoDeltaIdeal` equals the universal extension `DeltaIdeal.freeLiftEquiv` of
$x \mapsto x \in F_\Delta(X)$ (lines 569–570). -/
theorem freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_freeLiftEquiv :
    (freeDeltaAlgebraIsoDeltaIdeal Δ E X).symm.toDeltaRegularHom =
      DeltaIdeal.freeLiftEquiv Δ (FreeDeltaAlgebra.satisfiesInequalities Δ)
        (FreeDeltaAlgebra.var Δ) :=
  freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift Δ E X

/-- Both compositions $h \circ \hat g$ and $\hat g \circ h$ of the universal $\Delta$-algebra
morphisms between $I_\Delta(F(X))$ and $F_\Delta(X)$ are the identity morphisms (lines 569–571).
-/
theorem freeDeltaAlgebraIsoDeltaIdeal_comp_inv :
    (FreeDeltaAlgebra.lift Δ
      (DeltaIdeal.satisfiesInequalities Δ FreeOrderedAlgebra.satisfiesInequalities)
      (fun x : X ↦ DeltaIdeal.principal Δ (FreeOrderedAlgebra.var x))).comp
      (DeltaIdeal.lift Δ (FreeDeltaAlgebra.embedFreeOrderedHom Δ E X)) =
      DeltaRegularHom.id Δ (DeltaIdeal Δ (FreeOrderedAlgebra Sig E X)) := by
  rw [← freeDeltaAlgebraIsoDeltaIdeal_toDeltaRegularHom_eq_lift,
    ← freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift]
  refine DeltaRegularHom.ext fun I ↦ ?_
  exact (freeDeltaAlgebraIsoDeltaIdeal Δ E X).apply_symm_apply I

/-- The reverse composition $\hat g \circ h$ on $F_\Delta(X)$ is the identity $\Delta$-algebra
morphism. -/
theorem freeDeltaAlgebraIsoDeltaIdeal_inv_comp :
    (DeltaIdeal.lift Δ (FreeDeltaAlgebra.embedFreeOrderedHom Δ E X)).comp
      (FreeDeltaAlgebra.lift Δ
        (DeltaIdeal.satisfiesInequalities Δ FreeOrderedAlgebra.satisfiesInequalities)
        (fun x : X ↦ DeltaIdeal.principal Δ (FreeOrderedAlgebra.var x))) =
      DeltaRegularHom.id Δ (FreeDeltaAlgebra Δ E X) := by
  rw [← freeDeltaAlgebraIsoDeltaIdeal_toDeltaRegularHom_eq_lift,
    ← freeDeltaAlgebraIsoDeltaIdeal_symm_toDeltaRegularHom_eq_lift]
  refine DeltaRegularHom.ext fun r ↦ ?_
  exact (freeDeltaAlgebraIsoDeltaIdeal Δ E X).symm_apply_apply r

end MainTheorem

end Papers.arxiv_1612_02106
