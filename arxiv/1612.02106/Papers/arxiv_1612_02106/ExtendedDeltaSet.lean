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

import Mathlib.Data.Fintype.Prod

/-!
# Extended Δ-Sets, Directed Extended Δ-Sets, and Theorem 4.9 (`thm:Delalg3`)

This module formalizes the concluding portion of Section 4 of Zoltán Ésik and Dexter Kozen, "On
Free $\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`, lines 484–509):
extended $\Delta$-sets, nonempty extended $\Delta$-sets, directed extended $\Delta$-sets,
preservation of directed extended $\Delta$-sets and their suprema by algebraic operations and
$\Delta$-algebra morphisms (sharp repair of Theorem 4.9, `thm:Delalg3`), the characterization of
$\Delta$-regular algebras in terms of directed extended $\Delta$-sets, sharpness counterexamples
showing that nonemptiness alone is insufficient and directedness cannot be dropped, and
standing-hypothesis non-vacuity witnesses. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `IsExtendedDeltaSet`, `IsNonemptyExtendedDeltaSet`,
  `isNonemptyExtendedDeltaSet_iff_exists_nonempty`, `IsDirectedExtendedDeltaSet`,
  `isDirectedExtendedDeltaSet_iff_exists_isLUB`, `IsDirectedExtendedDeltaSet.nonempty`,
  `IsDirectedExtendedDeltaSet.isExtendedDeltaSet`,
  `IsDirectedExtendedDeltaSet.isNonemptyExtendedDeltaSet`, `IsDeltaSet.isDirectedExtendedDeltaSet`,
  `IsDeltaSet.isExtendedDeltaSet`, `IsDeltaSet.isNonemptyExtendedDeltaSet`: definitions and basic
  hierarchy of $\Delta$-sets, directed extended $\Delta$-sets, nonempty extended $\Delta$-sets, and
  extended $\Delta$-sets.
- `isLUB_deltaEval_of_directed`, `IsDirectedExtendedDeltaSet.exists_isLUB`,
  `map_op_isLUB_directedExtendedDeltaSet`, `DeltaRegularHom.isDirectedExtendedDeltaSet_image`,
  `DeltaRegularHom.map_isLUB_directedExtendedDeltaSet`,
  `isDeltaRegularAlgebra_iff_exists_directedExtended`: existence and preservation of suprema of
  directed extended $\Delta$-sets (sharp directedness repair of Theorem 4.9, `thm:Delalg3`) and
  equivalent characterization of $\Delta$-regular algebras.
- `BinUnaryOp`, `BinUnarySig`, `instOrderedAlgebraBoolPair`, `instIsOmegaContinuousBoolPair`,
  `exists_extendedDeltaSet_not_op_map_isLUB`, `instOrderedAlgebraBool`,
  `instIsOmegaContinuousBool`, `exists_extendedDeltaSet_not_hom_map_isLUB`: sharpness
  counterexamples for nonempty non-directed extended $\Delta$-sets.
- `extendedDeltaSet_not_op_map_isLUB_witness`, `extendedDeltaSet_not_hom_map_isLUB_witness`,
  `theorem_4_9_extendedDeltaSet_refutation_nonvacuous`: concrete standing-hypothesis non-vacuity
  witnesses for the Theorem 4.9 (`thm:Delalg3`) counterexamples instantiated at
  `QuasiRegularFamily.regular BinUnarySig`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`, Section 4,
lines 484–509):
- Extended $\Delta$-sets, nonempty extended $\Delta$-sets, directed extended $\Delta$-sets,
  Theorem 4.9 (`\label{thm:Delalg3}`, lines 500–504), and equivalent characterization of
  $\Delta$-regular algebras (lines 506–508):
  `IsExtendedDeltaSet`, `IsNonemptyExtendedDeltaSet`,
  `isNonemptyExtendedDeltaSet_iff_exists_nonempty`, `IsDirectedExtendedDeltaSet`,
  `isDirectedExtendedDeltaSet_iff_exists_isLUB`, `IsDirectedExtendedDeltaSet.nonempty`,
  `IsDirectedExtendedDeltaSet.isExtendedDeltaSet`,
  `IsDirectedExtendedDeltaSet.isNonemptyExtendedDeltaSet`, `IsDeltaSet.isDirectedExtendedDeltaSet`,
  `IsDeltaSet.isExtendedDeltaSet`, `IsDeltaSet.isNonemptyExtendedDeltaSet`,
  `isLUB_deltaEval_of_directed`, `IsDirectedExtendedDeltaSet.exists_isLUB`,
  `map_op_isLUB_directedExtendedDeltaSet`, `DeltaRegularHom.isDirectedExtendedDeltaSet_image`,
  `DeltaRegularHom.map_isLUB_directedExtendedDeltaSet`,
  `isDeltaRegularAlgebra_iff_exists_directedExtended`.
- Sharpness counterexamples and standing-hypothesis non-vacuity witnesses for nonempty non-directed
  extended $\Delta$-sets (Theorem 4.9, lines 500–504): `BinUnaryOp`, `BinUnarySig`,
  `instOrderedAlgebraBoolPair`, `instIsOmegaContinuousBoolPair`,
  `exists_extendedDeltaSet_not_op_map_isLUB`, `instOrderedAlgebraBool`,
  `instIsOmegaContinuousBool`, `exists_extendedDeltaSet_not_hom_map_isLUB`,
  `extendedDeltaSet_not_op_map_isLUB_witness`, `extendedDeltaSet_not_hom_map_isLUB_witness`,
  `theorem_4_9_extendedDeltaSet_refutation_nonvacuous`.

## Formalization notes

In Theorem 4.9 (Section 4, lines 484–509, `\label{thm:Delalg3}` of `arXiv:1612.02106v5`), an
extended $\Delta$-set in $(A, \varepsilon_A)$ is defined as $D = \{t^A \mid t \in E\}$ for any
consistent subset $E \subseteq \Delta A$ with $\bigvee E \in \Delta A$, and Theorem 4.9 restricts
to **nonempty** extended $\Delta$-sets without requiring $E$ to be directed. Even with nonemptiness
enforced, for two-element non-directed consistent sets $E \subseteq \mathsf{FT} A \subseteq
\Delta A$ in finite $\omega$-continuous complete-lattice algebras, neither algebraic operations nor
$\Delta$-algebra morphisms need preserve $\bigvee D$
(`Papers.arxiv_1612_02106.exists_extendedDeltaSet_not_op_map_isLUB`,
`Papers.arxiv_1612_02106.exists_extendedDeltaSet_not_hom_map_isLUB`), with concrete
standing-hypothesis witnesses on `QuasiRegularFamily.regular BinUnarySig` proved in
`Papers.arxiv_1612_02106.extendedDeltaSet_not_op_map_isLUB_witness`,
`Papers.arxiv_1612_02106.extendedDeltaSet_not_hom_map_isLUB_witness`, and
`Papers.arxiv_1612_02106.theorem_4_9_extendedDeltaSet_refutation_nonvacuous`. Requiring
$E \subseteq \Delta A$ to be nonempty and directed
(`Papers.arxiv_1612_02106.IsDirectedExtendedDeltaSet`) contains all $\Delta$-sets and yields
existence and preservation of $\bigvee D = (\bigvee E)^A$. See
`Papers/arxiv_1612_02106/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

universe u v

/-! #### Extended $\Delta$-Sets, Directed Extended $\Delta$-Sets, and Theorem 4.9 -/

section ExtendedDeltaSets
variable {Sig : RankedAlphabet.{u}}

/-- A subset $D \subseteq A$ is an *extended $\Delta$-set* if $D = \{t^A \mid t \in E\}$ for a
consistent $E \subseteq \Delta A$ with $\bigvee E \in \Delta A$. -/
def IsExtendedDeltaSet (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] (D : Set A) : Prop :=
  ∃ (E : Set (Δ.Obj A)) (hcons : Coterm.IsConsistent (Subtype.val '' E)),
    Coterm.consistentSup (Subtype.val '' E) hcons ∈ Δ.subalg A ∧ D = deltaEval Δ '' E
/-- Definitional equation for `IsExtendedDeltaSet`. -/
theorem isExtendedDeltaSet_def (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] (D : Set A) :
    IsExtendedDeltaSet Δ A D =
      (∃ (E : Set (Δ.Obj A)) (hcons : Coterm.IsConsistent (Subtype.val '' E)),
        Coterm.consistentSup (Subtype.val '' E) hcons ∈ Δ.subalg A ∧ D = deltaEval Δ '' E) := rfl
@[simp, grind =] theorem isExtendedDeltaSet_iff {Δ : QuasiRegularFamily Sig} {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] {D : Set A} :
    IsExtendedDeltaSet Δ A D ↔
      ∃ (E : Set (Δ.Obj A)) (hcons : Coterm.IsConsistent (Subtype.val '' E)),
        Coterm.consistentSup (Subtype.val '' E) hcons ∈ Δ.subalg A ∧ D = deltaEval Δ '' E :=
  Iff.rfl

/-- A subset $D \subseteq A$ is a *nonempty extended $\Delta$-set* if it is nonempty and an
extended $\Delta$-set. -/
def IsNonemptyExtendedDeltaSet (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] (D : Set A) : Prop :=
  D.Nonempty ∧ IsExtendedDeltaSet Δ A D
/-- Definitional equation for `IsNonemptyExtendedDeltaSet`. -/
theorem isNonemptyExtendedDeltaSet_def (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] (D : Set A) :
    IsNonemptyExtendedDeltaSet Δ A D = (D.Nonempty ∧ IsExtendedDeltaSet Δ A D) := rfl
@[simp, grind =] theorem isNonemptyExtendedDeltaSet_iff {Δ : QuasiRegularFamily Sig} {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] {D : Set A} :
    IsNonemptyExtendedDeltaSet Δ A D ↔ D.Nonempty ∧ IsExtendedDeltaSet Δ A D := Iff.rfl

/-- A subset $D \subseteq A$ is a nonempty extended $\Delta$-set iff it is the image of a nonempty
consistent subset $E \subseteq \Delta A$ with $\bigvee E \in \Delta A$. -/
theorem isNonemptyExtendedDeltaSet_iff_exists_nonempty {Δ : QuasiRegularFamily Sig} {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] {D : Set A} :
    IsNonemptyExtendedDeltaSet Δ A D ↔
      ∃ (E : Set (Δ.Obj A)), E.Nonempty ∧
        ∃ (hcons : Coterm.IsConsistent (Subtype.val '' E)),
          Coterm.consistentSup (Subtype.val '' E) hcons ∈ Δ.subalg A ∧ D = deltaEval Δ '' E := by
  constructor
  · rintro ⟨hDne, E, hcons, hmem, rfl⟩
    exact ⟨E, hDne.of_image, hcons, hmem, rfl⟩
  · rintro ⟨E, hEne, hcons, hmem, rfl⟩
    exact ⟨hEne.image _, E, hcons, hmem, rfl⟩

/-- A subset $D \subseteq A$ is a *directed extended $\Delta$-set* if $D = \varepsilon_A '' E$ for
a nonempty directed $E \subseteq \Delta A$ whose supremum in $\mathsf{CT} A$ belongs to
$\Delta A$. -/
def IsDirectedExtendedDeltaSet (Δ : QuasiRegularFamily Sig) (A : Type u) [OrderedAlgebra Sig A]
    [IsDeltaRegularAlgebra Δ A] (D : Set A) : Prop :=
  ∃ (E : Set (Δ.Obj A)) (_ : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E),
    Coterm.consistentSup (Subtype.val '' E)
      (Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir)) ∈ Δ.subalg A ∧
    D = deltaEval Δ '' E
/-- Definitional equation for `IsDirectedExtendedDeltaSet`. -/
theorem isDirectedExtendedDeltaSet_def (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] (D : Set A) :
    IsDirectedExtendedDeltaSet Δ A D =
      (∃ (E : Set (Δ.Obj A)) (_ : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E),
        Coterm.consistentSup (Subtype.val '' E)
          (Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir)) ∈ Δ.subalg A ∧
        D = deltaEval Δ '' E) := rfl
@[simp, grind =] theorem isDirectedExtendedDeltaSet_iff {Δ : QuasiRegularFamily Sig} {A : Type u}
    [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] {D : Set A} :
    IsDirectedExtendedDeltaSet Δ A D ↔
      ∃ (E : Set (Δ.Obj A)) (_ : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E),
        Coterm.consistentSup (Subtype.val '' E)
          (Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir)) ∈ Δ.subalg A ∧
        D = deltaEval Δ '' E := Iff.rfl

private theorem exists_directed_finApprox_obj (Δ : QuasiRegularFamily Sig) {A : Type u}
    [OrderedAlgebra Sig A] {α : Δ.Obj A → A}
    (hfin : ∀ s : PartialTerm Sig A, α ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ =
      s.eval _root_.id)
    (t : Coterm Sig.ops A) :
    ∃ E : Set (Δ.Obj A), E.Nonempty ∧ DirectedOn (· ≤ ·) E ∧
      IsLUB (Subtype.val '' E) t ∧ Coterm.finApproxEval A t = α '' E := by
  let E : Set (Δ.Obj A) := { u | u.1.FinApprox t }
  have hval : Subtype.val '' E = { s : Coterm Sig.ops A | s.FinApprox t } := by
    ext s; simp only [Set.mem_image, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, hsu⟩ ↦ hsu ▸ hu, fun hs ↦ ⟨⟨s, Δ.mem_of_isFinite hs.1⟩, hs, rfl⟩⟩
  have hdir : DirectedOn (· ≤ ·) E := fun u₁ hu₁ u₂ hu₂ ↦ by
    obtain ⟨s, hs, h₁, h₂⟩ := Coterm.finApprox_directed t u₁.1 hu₁ u₂.1 hu₂
    exact ⟨⟨s, Δ.mem_of_isFinite hs.1⟩, hs, h₁, h₂⟩
  refine ⟨E, ⟨⊥, Coterm.isFinite_bot, bot_le⟩, hdir, hval ▸ Coterm.isLUB_finApprox t, ?_⟩
  ext a; simp only [Coterm.mem_finApproxEval, Set.mem_image, E, Set.mem_ofPred_eq]
  refine ⟨fun ⟨s, hs, ha⟩ ↦ ⟨⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩, hs, ha ▸ hfin s⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩; obtain ⟨s, hs⟩ := PartialTerm.exists_toCoterm_eq_of_isFinite hu.1
  have hu_eq : u = ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ := Subtype.ext hs.symm
  rw [hu_eq, hfin s]; exact ⟨s, hs ▸ hu, rfl⟩

section WithDeltaRegular
variable {Δ : QuasiRegularFamily Sig} {A B : Type u}
  [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
  [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]

/-- Equivalent `IsLUB`-based characterization of `IsDirectedExtendedDeltaSet`. -/
theorem isDirectedExtendedDeltaSet_iff_exists_isLUB {D : Set A} :
    IsDirectedExtendedDeltaSet Δ A D ↔
      ∃ (E : Set (Δ.Obj A)) (t : Δ.Obj A), E.Nonempty ∧ DirectedOn (· ≤ ·) E ∧
        IsLUB (Subtype.val '' E) t.1 ∧ D = deltaEval Δ '' E := by
  constructor
  · rintro ⟨E, hne, hdir, hmem, rfl⟩
    let hcons := Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir)
    exact ⟨E, ⟨Coterm.consistentSup (Subtype.val '' E) hcons, hmem⟩, hne, hdir,
      Coterm.isLUB_consistentSup hcons, rfl⟩
  · rintro ⟨E, t, hne, hdir, ht, rfl⟩
    let hcons := Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir)
    exact ⟨E, hne, hdir, ((Coterm.isLUB_consistentSup hcons).unique ht) ▸ t.2, rfl⟩
/-- Every directed extended $\Delta$-set is nonempty. -/
theorem IsDirectedExtendedDeltaSet.nonempty {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) : D.Nonempty :=
  let ⟨_, hne, _, _, hDE⟩ := hD
  hDE ▸ hne.image _
/-- Every directed extended $\Delta$-set is an extended $\Delta$-set. -/
theorem IsDirectedExtendedDeltaSet.isExtendedDeltaSet {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) : IsExtendedDeltaSet Δ A D :=
  let ⟨E, _, hdir, hmem, hDE⟩ := hD
  ⟨E, Coterm.isConsistent_of_directedOn (Δ.directedOn_image_val hdir), hmem, hDE⟩
/-- Every directed extended $\Delta$-set is a nonempty extended $\Delta$-set. -/
theorem IsDirectedExtendedDeltaSet.isNonemptyExtendedDeltaSet {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) : IsNonemptyExtendedDeltaSet Δ A D :=
  ⟨hD.nonempty, hD.isExtendedDeltaSet⟩
/-- Every $\Delta$-set is a directed extended $\Delta$-set. -/
theorem IsDeltaSet.isDirectedExtendedDeltaSet {D : Set A} (hD : IsDeltaSet Δ A D) :
    IsDirectedExtendedDeltaSet Δ A D := by
  obtain ⟨t, ht, rfl⟩ := hD
  obtain ⟨E, hne, hdir, htlub, hEq⟩ := exists_directed_finApprox_obj Δ (deltaEval_toCoterm Δ) t
  exact isDirectedExtendedDeltaSet_iff_exists_isLUB.mpr ⟨E, ⟨t, ht⟩, hne, hdir, htlub, hEq⟩
/-- Every $\Delta$-set is an extended $\Delta$-set. -/
theorem IsDeltaSet.isExtendedDeltaSet {D : Set A} (hD : IsDeltaSet Δ A D) :
    IsExtendedDeltaSet Δ A D := hD.isDirectedExtendedDeltaSet.isExtendedDeltaSet
/-- Every $\Delta$-set is a nonempty extended $\Delta$-set. -/
theorem IsDeltaSet.isNonemptyExtendedDeltaSet {D : Set A} (hD : IsDeltaSet Δ A D) :
    IsNonemptyExtendedDeltaSet Δ A D := hD.isDirectedExtendedDeltaSet.isNonemptyExtendedDeltaSet

variable (Δ) in
/-- For any nonempty directed $E \subseteq \Delta A$ with supremum $t \in \Delta A$ in
$\mathsf{CT} A$, `deltaEval Δ t` is the least upper bound of `deltaEval Δ '' E` in $A$. -/
theorem isLUB_deltaEval_of_directed {E : Set (Δ.Obj A)} {t : Δ.Obj A}
    (hne : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E) (ht : IsLUB (Subtype.val '' E) t.1) :
    IsLUB (deltaEval Δ '' E) (deltaEval Δ t) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact deltaEval_mono Δ (ht.1 ⟨s, hs, rfl⟩), fun u hu ↦ ?_⟩
  refine (isLUB_deltaEval Δ t).2 ?_; rintro _ ⟨s, hs, rfl⟩
  let hdir_val := Δ.directedOn_image_val hdir
  have hsup : t.1 =
      Coterm.consistentSup (Subtype.val '' E) (Coterm.isConsistent_of_directedOn hdir_val) :=
    ht.unique (Coterm.isLUB_consistentSup (Coterm.isConsistent_of_directedOn hdir_val))
  obtain ⟨_, ⟨v, hvE, rfl⟩, hsv⟩ := Coterm.exists_mem_of_isFinite_le_consistentSup
    (hne.image Subtype.val) hdir_val hs.1 (hsup ▸ hs.2)
  exact ((isLUB_deltaEval Δ v).1 ⟨s, ⟨hs.1, hsv⟩, rfl⟩).trans (hu ⟨v, hvE, rfl⟩)
/-- Every directed extended $\Delta$-set admits a least upper bound in `A`. -/
theorem IsDirectedExtendedDeltaSet.exists_isLUB {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) : ∃ u : A, IsLUB D u := by
  obtain ⟨E, t, hne, hdir, ht, rfl⟩ := isDirectedExtendedDeltaSet_iff_exists_isLUB.mp hD
  exact ⟨deltaEval Δ t, isLUB_deltaEval_of_directed Δ hne hdir ht⟩

/-- **Theorem `thm:Delalg3` (operations)**: algebraic operations of a $\Delta$-algebra map
directed extended $\Delta$-sets to directed extended $\Delta$-sets and preserve their suprema. -/
theorem map_op_isLUB_directedExtendedDeltaSet {n : ℕ} (f : Sig.ops n)
    (D : Fin n → Set A) (hD : ∀ i, IsDirectedExtendedDeltaSet Δ A (D i))
    (u : Fin n → A) (hu : ∀ i, IsLUB (D i) (u i)) :
    IsDirectedExtendedDeltaSet Δ A
      { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } ∧
    IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a }
      (OrderedAlgebra.op f u) := by
  choose E t hne hdir ht hDE using
    fun i ↦ isDirectedExtendedDeltaSet_iff_exists_isLUB.mp (hD i)
  let Ef : Set (Δ.Obj A) :=
    { w | ∃ b : Fin n → Δ.Obj A, (∀ i, b i ∈ E i) ∧ w = OrderedAlgebra.op f b }
  have hEf_ne : Ef.Nonempty := by choose b hb using hne; exact ⟨OrderedAlgebra.op f b, b, hb, rfl⟩
  have hEf_dir : DirectedOn (· ≤ ·) Ef := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
    choose b₃ hb₃ h₁₃ h₂₃ using fun i ↦ hdir i (b₁ i) (hb₁ i) (b₂ i) (hb₂ i)
    exact ⟨OrderedAlgebra.op f b₃, ⟨b₃, hb₃, rfl⟩,
      OrderedAlgebra.op_mono f h₁₃, OrderedAlgebra.op_mono f h₂₃⟩
  have hEf_lub : IsLUB (Subtype.val '' Ef) (OrderedAlgebra.op f t : Δ.Obj A).1 :=
    (Δ.image_val_op_set f E).symm ▸ Coterm.op_isLUB f (fun i ↦ (hne i).image Subtype.val) ht
  have himg : deltaEval Δ '' Ef =
      { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } := by
    ext y; constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rw [deltaEval_op]
      exact ⟨fun i ↦ deltaEval Δ (b i), fun i ↦ by rw [hDE i]; exact ⟨b i, hb i, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : ∀ i, ∃ b ∈ E i, deltaEval Δ b = a i := fun i ↦ by
        have hi := ha i; rw [hDE i] at hi; exact hi
      choose b hb hba using ha'; refine ⟨OrderedAlgebra.op f b, ⟨b, hb, rfl⟩, ?_⟩
      rw [deltaEval_op]; congr 1; funext i; exact hba i
  have hu_eq : ∀ i, u i = deltaEval Δ (t i) := fun i ↦
    (hu i).unique (hDE i ▸ isLUB_deltaEval_of_directed Δ (hne i) (hdir i) (ht i))
  refine ⟨isDirectedExtendedDeltaSet_iff_exists_isLUB.mpr
    ⟨Ef, OrderedAlgebra.op f t, hEf_ne, hEf_dir, hEf_lub, himg.symm⟩, ?_⟩
  have hlub := isLUB_deltaEval_of_directed Δ hEf_ne hEf_dir hEf_lub
  rw [himg, deltaEval_op] at hlub
  have hop_eq : OrderedAlgebra.op f (fun i ↦ deltaEval Δ (t i)) = OrderedAlgebra.op f u := by
    congr 1; funext i; exact (hu_eq i).symm
  rwa [hop_eq] at hlub

private theorem map_directed_obj_witness (h : DeltaRegularHom Δ A B) {E : Set (Δ.Obj A)}
    {t : Δ.Obj A} (hne : E.Nonempty) (hdir : DirectedOn (· ≤ ·) E)
    (ht : IsLUB (Subtype.val '' E) t.1) :
    (Δ.map h '' E).Nonempty ∧ DirectedOn (· ≤ ·) (Δ.map h '' E) ∧
      IsLUB (Subtype.val '' (Δ.map h '' E)) (Δ.map h t).1 ∧
      h '' (deltaEval Δ '' E) = deltaEval Δ '' (Δ.map h '' E) := by
  have hE'_dir : DirectedOn (· ≤ ·) (Δ.map h '' E) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨Δ.map h z, ⟨z, hz, rfl⟩, Δ.map_mono h hxz, Δ.map_mono h hyz⟩
  have hval : Subtype.val '' (Δ.map h '' E) = Coterm.map h '' (Subtype.val '' E) := by
    ext s; constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨Δ.map h x, ⟨x, hx, rfl⟩, rfl⟩
  have himg : h '' (deltaEval Δ '' E) = deltaEval Δ '' (Δ.map h '' E) := by
    ext b; constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨Δ.map h x, ⟨x, hx, rfl⟩, (h.map_deltaEval x).symm⟩
    · exact ⟨deltaEval Δ x, ⟨x, hx, rfl⟩, h.map_deltaEval x⟩
  exact ⟨hne.image _, hE'_dir, hval ▸ Coterm.map_isLUB h ht, himg⟩

/-- **Theorem `thm:Delalg3` (morphism image)**: $\Delta$-algebra morphisms map directed extended
$\Delta$-sets to directed extended $\Delta$-sets. -/
theorem DeltaRegularHom.isDirectedExtendedDeltaSet_image (h : DeltaRegularHom Δ A B) {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) : IsDirectedExtendedDeltaSet Δ B (h '' D) := by
  obtain ⟨E, t, hne, hdir, ht, rfl⟩ := isDirectedExtendedDeltaSet_iff_exists_isLUB.mp hD
  obtain ⟨hne', hdir', hlub', himg⟩ := map_directed_obj_witness h hne hdir ht
  exact isDirectedExtendedDeltaSet_iff_exists_isLUB.mpr ⟨_, Δ.map h t, hne', hdir', hlub', himg⟩

/-- **Theorem `thm:Delalg3` (morphism preservation)**: $\Delta$-algebra morphisms preserve least
upper bounds of directed extended $\Delta$-sets. -/
theorem DeltaRegularHom.map_isLUB_directedExtendedDeltaSet (h : DeltaRegularHom Δ A B) {D : Set A}
    (hD : IsDirectedExtendedDeltaSet Δ A D) {u : A} (hu : IsLUB D u) : IsLUB (h '' D) (h u) := by
  obtain ⟨E, t, hne, hdir, ht, rfl⟩ := isDirectedExtendedDeltaSet_iff_exists_isLUB.mp hD
  rw [hu.unique (isLUB_deltaEval_of_directed Δ hne hdir ht)]
  obtain ⟨hne', hdir', hlub', himg⟩ := map_directed_obj_witness h hne hdir ht
  rw [himg, h.map_deltaEval t]; exact isLUB_deltaEval_of_directed Δ hne' hdir' hlub'
end WithDeltaRegular

/-- Equivalent characterization of $\Delta$-regular algebras in terms of directed extended
$\Delta$-sets. -/
theorem isDeltaRegularAlgebra_iff_exists_directedExtended (Δ : QuasiRegularFamily Sig)
    (A : Type u) [OrderedAlgebra Sig A] :
    IsDeltaRegularAlgebra Δ A ↔
      ∃ α : Δ.Obj A → A,
        (∀ s : PartialTerm Sig A, α ⟨PartialTerm.toCoterm s, Δ.toCoterm_mem s⟩ =
          s.eval _root_.id) ∧
        (∀ (E : Set (Δ.Obj A)) (t : Δ.Obj A), E.Nonempty → DirectedOn (· ≤ ·) E →
          IsLUB (Subtype.val '' E) t.1 → IsLUB (α '' E) (α t)) ∧
        (∀ {n : ℕ} (f : Sig.ops n) (E : Fin n → Set (Δ.Obj A)) (t : Fin n → Δ.Obj A),
          (∀ i, (E i).Nonempty) → (∀ i, DirectedOn (· ≤ ·) (E i)) →
          (∀ i, IsLUB (Subtype.val '' E i) (t i).1) →
          ∀ (u : Fin n → A), (∀ i, IsLUB (α '' E i) (u i)) →
          IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ α '' E i) ∧ y = OrderedAlgebra.op f a }
            (OrderedAlgebra.op f u)) := by
  refine ⟨fun _ ↦ ⟨deltaEval Δ, deltaEval_toCoterm Δ,
      fun _ _ hne hdir ht ↦ isLUB_deltaEval_of_directed Δ hne hdir ht,
      fun f E t hne hdir ht u hu ↦ (map_op_isLUB_directedExtendedDeltaSet f
        (fun i ↦ deltaEval Δ '' E i) (fun i ↦ isDirectedExtendedDeltaSet_iff_exists_isLUB.mpr
          ⟨E i, t i, hne i, hdir i, ht i, rfl⟩) u hu).2⟩, ?_⟩
  rintro ⟨α, hfin, hsup, hop⟩; refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨E, hne, hdir, htlub, hEq⟩ := exists_directed_finApprox_obj Δ hfin t
    exact ⟨α ⟨t, ht⟩, hEq ▸ hsup E ⟨t, ht⟩ hne hdir htlub⟩
  · intro n f D hD u hu; choose t ht hDt using hD
    choose E hne hdir htlub hEq using fun i ↦ exists_directed_finApprox_obj Δ hfin (t i)
    have hDE : ∀ i, D i = α '' E i := fun i ↦ (hDt i).trans (hEq i)
    have hres := hop f E (fun i ↦ ⟨t i, ht i⟩) hne hdir htlub u (fun i ↦ hDE i ▸ hu i)
    simpa only [← hDE] using hres
end ExtendedDeltaSets

/-! ### Sharpness Counterexamples for Nonempty Non-Directed Extended $\Delta$-Sets -/

section ExtendedDeltaCounterexamples

private theorem finite_directedOn_exists_max {P : Type*} [PartialOrder P] [Finite P] {C : Set P}
    (hne : C.Nonempty) (hdir : DirectedOn (· ≤ ·) C) : ∃ m ∈ C, ∀ x ∈ C, x ≤ m := by
  classical
  have hfin : C.Finite := Set.toFinite C
  have haux : ∀ S : Finset P, (S : Set P) ⊆ C → S.Nonempty → ∃ m ∈ C, ∀ x ∈ S, x ≤ m := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _ h; simp at h
    | @insert a S _ ih =>
      intro hsub _; have haC : a ∈ C := hsub (Finset.mem_insert_self a S)
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨a, haC, fun x hx ↦ (Finset.mem_singleton.mp hx).le⟩
      · obtain ⟨m₁, hm₁C, hm₁⟩ := ih (Set.Subset.trans (Finset.subset_insert a S) hsub) hSne
        obtain ⟨m₂, hm₂C, ha₂, hm₁₂⟩ := hdir a haC m₁ hm₁C
        exact ⟨m₂, hm₂C, fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ h ▸ ha₂) (fun hxS ↦ (hm₁ x hxS).trans hm₁₂)⟩
  obtain ⟨m, hmC, hm⟩ := haux hfin.toFinset (by simp) (hfin.toFinset_nonempty.mpr hne)
  exact ⟨m, hmC, fun x hx ↦ hm x (hfin.mem_toFinset.mpr hx)⟩

private theorem isOmegaContinuousAlgebra_of_finite {Sig : RankedAlphabet.{u}} (A : Type v)
    [OrderedAlgebra Sig A] [Finite A] : IsOmegaContinuousAlgebra Sig A where
  exists_isLUB_monotone c hc := by
    have hdir : DirectedOn (· ≤ ·) (Set.range c) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨c (max m n), ⟨max m n, rfl⟩, hc (le_max_left m n), hc (le_max_right m n)⟩
    let ⟨m, hmC, hm⟩ := finite_directedOn_exists_max (Set.range_nonempty c) hdir
    exact ⟨m, hm, fun _ hu ↦ hu hmC⟩
  map_op_isLUB f D hne _ hdir u hu := by
    have hmem : ∀ i, u i ∈ D i := fun i ↦ by
      obtain ⟨m, hmD, hm⟩ := finite_directedOn_exists_max (hne i) (hdir i)
      exact ((hu i).unique ⟨hm, fun _ h ↦ h hmD⟩) ▸ hmD
    exact ⟨fun _ ⟨a, ha, hy⟩ ↦ hy ▸ OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (ha i),
      fun _ hw ↦ hw ⟨u, hmem, rfl⟩⟩

/-- Ranked operation symbols with one binary symbol `bin` and one unary symbol `un`. -/
inductive BinUnaryOp : ℕ → Type
  /-- Binary operation symbol of arity `2`. -/
  | bin : BinUnaryOp 2
  /-- Unary operation symbol of arity `1`. -/
  | un : BinUnaryOp 1

/-- Ranked alphabet with one binary operation symbol and one unary operation symbol. -/
def BinUnarySig : RankedAlphabet.{0} := ⟨BinUnaryOp⟩

private def binOp : BinUnarySig.ops 2 := BinUnaryOp.bin
private def unOp : BinUnarySig.ops 1 := BinUnaryOp.un

private theorem isLUB_binPair_coterm {A : Type} (x y : A) :
    let pt₁ : PartialTerm BinUnarySig A :=
      .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var x else .bot)
    let pt₂ : PartialTerm BinUnarySig A :=
      .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .bot else .var y)
    let pt₃ : PartialTerm BinUnarySig A :=
      .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var x else .var y)
    IsLUB {PartialTerm.toCoterm pt₁, PartialTerm.toCoterm pt₂} (PartialTerm.toCoterm pt₃) := by
  intro pt₁ pt₂ pt₃
  have h13 : pt₁ ≤ pt₃ := (PartialTerm.op_le_op_iff binOp).mpr fun _ ↦ by
    split_ifs <;> [exact le_rfl; exact bot_le]
  have h23 : pt₂ ≤ pt₃ := (PartialTerm.op_le_op_iff binOp).mpr fun _ ↦ by
    split_ifs <;> [exact bot_le; exact le_rfl]
  refine ⟨by rintro _ (rfl | rfl); exacts [PartialTerm.toCoterm_le_iff.mpr h13,
    PartialTerm.toCoterm_le_iff.mpr h23], fun w hw p l hp ↦ ?_⟩
  have hw₁ : PartialTerm.toCoterm pt₁ ≤ w := hw (Or.inl rfl)
  have hw₂ : PartialTerm.toCoterm pt₂ ≤ w := hw (Or.inr rfl)
  dsimp only [pt₁, pt₂, pt₃] at hw₁ hw₂ hp
  rw [PartialTerm.toCoterm_op] at hw₁ hw₂ hp
  cases p with
  | nil => exact hw₁ [] l (by simpa using hp)
  | cons k q =>
    rcases k with _ | _ | k
    · exact hw₁ (0 :: q) l (by simpa using hp)
    · exact hw₂ (1 :: q) l (by simpa using hp)
    · have hk : ¬ (k + 2 < 2) := by omega
      simp [Coterm.label_op_cons, hk] at hp

private theorem isNonemptyExtendedDeltaSet_binPair (Δ : QuasiRegularFamily BinUnarySig) (A : Type)
    [OrderedAlgebra BinUnarySig A] [IsDeltaRegularAlgebra Δ A] (x y : A) :
    IsNonemptyExtendedDeltaSet Δ A
      { OrderedAlgebra.op binOp (fun i : Fin 2 ↦ if i.val = 0 then x else ⊥),
        OrderedAlgebra.op binOp (fun i : Fin 2 ↦ if i.val = 0 then ⊥ else y) } := by
  let pt₁ : PartialTerm BinUnarySig A :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var x else .bot)
  let pt₂ : PartialTerm BinUnarySig A :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .bot else .var y)
  let pt₃ : PartialTerm BinUnarySig A :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var x else .var y)
  let t₁ : Δ.Obj A := ⟨PartialTerm.toCoterm pt₁, Δ.toCoterm_mem pt₁⟩
  let t₂ : Δ.Obj A := ⟨PartialTerm.toCoterm pt₂, Δ.toCoterm_mem pt₂⟩
  have hlub : IsLUB (Subtype.val '' ({t₁, t₂} : Set (Δ.Obj A))) (PartialTerm.toCoterm pt₃) := by
    simpa only [Set.image_pair] using isLUB_binPair_coterm x y
  have hcons := Coterm.isConsistent_of_bddAbove ⟨PartialTerm.toCoterm pt₃, hlub.1⟩
  have hsup : Coterm.consistentSup _ hcons = PartialTerm.toCoterm pt₃ :=
    (Coterm.isLUB_consistentSup hcons).unique hlub
  refine isNonemptyExtendedDeltaSet_iff_exists_nonempty.mpr
    ⟨{t₁, t₂}, ⟨t₁, Or.inl rfl⟩, hcons, hsup ▸ Δ.toCoterm_mem pt₃, ?_⟩
  ext a; simp only [Set.image_pair, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hev₁ : deltaEval Δ t₁ =
      OrderedAlgebra.op binOp (fun i : Fin 2 ↦ if i.val = 0 then x else ⊥) := by
    rw [deltaEval_toCoterm Δ pt₁]; dsimp only [pt₁]; rw [PartialTerm.eval_op]
    congr 1; funext i; by_cases hi : i.val = 0 <;> simp [hi]
  have hev₂ : deltaEval Δ t₂ =
      OrderedAlgebra.op binOp (fun i : Fin 2 ↦ if i.val = 0 then ⊥ else y) := by
    rw [deltaEval_toCoterm Δ pt₂]; dsimp only [pt₂]; rw [PartialTerm.eval_op]
    congr 1; funext i; by_cases hi : i.val = 0 <;> simp [hi]
  rw [hev₁, hev₂]

private theorem bool_and_mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ && a₂) ≤ (b₁ && b₂) := by
  revert h₁ h₂; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- Finite complete-lattice ordered `BinUnarySig`-algebra structure on `Bool × Bool`. -/
noncomputable instance instOrderedAlgebraBoolPair : OrderedAlgebra BinUnarySig (Bool × Bool) where
  op | .bin, a => ((a 0).1, (a 1).2) | .un, a => ((a 0).1 && (a 0).2, (a 0).1 && (a 0).2)
  op_mono f _ _ hab := by
    cases f with
    | bin => exact ⟨(hab 0).1, (hab 1).2⟩
    | un => exact ⟨bool_and_mono (hab 0).1 (hab 0).2, bool_and_mono (hab 0).1 (hab 0).2⟩
/-- `Bool × Bool` is an $\omega$-continuous `BinUnarySig`-algebra. -/
noncomputable instance instIsOmegaContinuousBoolPair :
    IsOmegaContinuousAlgebra BinUnarySig (Bool × Bool) :=
  isOmegaContinuousAlgebra_of_finite (Bool × Bool)

/-- Counterexample to preservation of suprema of nonempty extended $\Delta$-sets by algebraic
operations (`thm:Delalg3`). -/
theorem exists_extendedDeltaSet_not_op_map_isLUB (Δ : QuasiRegularFamily BinUnarySig) :
    ∃ (D : Set (Bool × Bool)) (u : Bool × Bool) (f : BinUnarySig.ops 1),
      D.Nonempty ∧ IsExtendedDeltaSet Δ (Bool × Bool) D ∧ IsLUB D u ∧
      ¬ IsLUB { y : Bool × Bool | ∃ a : Fin 1 → Bool × Bool,
          (∀ i, a i ∈ D) ∧ y = OrderedAlgebra.op f a }
          (OrderedAlgebra.op f (fun _ ↦ u)) := by
  have hpair := isNonemptyExtendedDeltaSet_binPair Δ (Bool × Bool) (true, false) (false, true)
  refine ⟨{(true, false), (false, true)}, (true, true), unOp,
    ⟨(true, false), Or.inl rfl⟩, ?_, ?_, ?_⟩
  · simpa [OrderedAlgebra.op, binOp] using hpair.2
  · exact ⟨by rintro _ (rfl | rfl) <;> exact ⟨by decide, by decide⟩,
      fun ⟨_, _⟩ hw ↦ ⟨(hw (Or.inl rfl)).1, (hw (Or.inr rfl)).2⟩⟩
  · intro hlub
    have hle : ((true, true) : Bool × Bool) ≤ (false, false) := hlub.2 fun _ h ↦ by
      rcases h with ⟨a, ha, rfl⟩; rcases ha 0 with ha0 | ha0
      · have h' : a 0 = (true, false) := ha0; simp [OrderedAlgebra.op, unOp, h']
      · have h' : a 0 = (false, true) := Set.mem_singleton_iff.mp ha0
        simp [OrderedAlgebra.op, unOp, h']
    exact Bool.noConfusion (le_bot_iff.mp hle.1)

/-- Finite complete-lattice ordered `BinUnarySig`-algebra structure on `Bool`. -/
noncomputable instance instOrderedAlgebraBool : OrderedAlgebra BinUnarySig Bool where
  op | .bin, a => a 0 && a 1 | .un, a => a 0
  op_mono f _ _ hab := by
    cases f with | bin => exact bool_and_mono (hab 0) (hab 1) | un => exact hab 0
/-- `Bool` is an $\omega$-continuous `BinUnarySig`-algebra. -/
noncomputable instance instIsOmegaContinuousBool : IsOmegaContinuousAlgebra BinUnarySig Bool :=
  isOmegaContinuousAlgebra_of_finite Bool

/-- Counterexample to preservation of suprema of nonempty extended $\Delta$-sets by
$\Delta$-algebra morphisms (`thm:Delalg3`). -/
theorem exists_extendedDeltaSet_not_hom_map_isLUB (Δ : QuasiRegularFamily BinUnarySig) :
    ∃ (D : Set (Δ.Obj Bool)) (u : Δ.Obj Bool),
      D.Nonempty ∧ IsExtendedDeltaSet Δ (Δ.Obj Bool) D ∧ IsLUB D u ∧
      ¬ IsLUB (deltaEvalDeltaHom Δ Bool '' D) (deltaEvalDeltaHom Δ Bool u) := by
  let pt₁ : PartialTerm BinUnarySig Bool :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var true else .bot)
  let pt₂ : PartialTerm BinUnarySig Bool :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .bot else .var true)
  let pt₃ : PartialTerm BinUnarySig Bool :=
    .op binOp (fun i : Fin 2 ↦ if i.val = 0 then .var true else .var true)
  let t₁ : Δ.Obj Bool := ⟨PartialTerm.toCoterm pt₁, Δ.toCoterm_mem pt₁⟩
  let t₂ : Δ.Obj Bool := ⟨PartialTerm.toCoterm pt₂, Δ.toCoterm_mem pt₂⟩
  let u : Δ.Obj Bool := ⟨PartialTerm.toCoterm pt₃, Δ.toCoterm_mem pt₃⟩
  have hD : IsNonemptyExtendedDeltaSet Δ (Δ.Obj Bool) {t₁, t₂} := by
    have h := isNonemptyExtendedDeltaSet_binPair Δ (Δ.Obj Bool) (Δ.var true) (Δ.var true)
    have ht₁ : OrderedAlgebra.op binOp
        (fun i : Fin 2 ↦ if i.val = 0 then Δ.var true else ⊥) = t₁ := Subtype.ext <| by
      rw [OrderedSubalgebra.coe_op, Coterm.op_eq_op]
      dsimp only [t₁, pt₁]; rw [PartialTerm.toCoterm_op]
      congr 1; funext i; by_cases hi : i.val = 0 <;> simp [hi]
    have ht₂ : OrderedAlgebra.op binOp
        (fun i : Fin 2 ↦ if i.val = 0 then ⊥ else Δ.var true) = t₂ := Subtype.ext <| by
      rw [OrderedSubalgebra.coe_op, Coterm.op_eq_op]
      dsimp only [t₂, pt₂]; rw [PartialTerm.toCoterm_op]
      congr 1; funext i; by_cases hi : i.val = 0 <;> simp [hi]
    rwa [ht₁, ht₂] at h
  refine ⟨{t₁, t₂}, u, hD.1, hD.2, Δ.isLUB_obj_of_isLUB_coe ?_, ?_⟩
  · simpa only [Set.image_pair] using isLUB_binPair_coterm true true
  · intro hlub
    have hu_val : deltaEvalDeltaHom Δ Bool u = true := by
      rw [deltaEvalDeltaHom_apply, deltaEval_toCoterm Δ pt₃]; rfl
    have ht₁_val : deltaEvalDeltaHom Δ Bool t₁ = false := by
      rw [deltaEvalDeltaHom_apply, deltaEval_toCoterm Δ pt₁]; rfl
    have ht₂_val : deltaEvalDeltaHom Δ Bool t₂ = false := by
      rw [deltaEvalDeltaHom_apply, deltaEval_toCoterm Δ pt₂]; rfl
    have hle : true ≤ false := by
      rw [← hu_val]; refine hlub.2 ?_; rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp [ht₁_val, ht₂_val]
    exact Bool.noConfusion (le_bot_iff.mp hle)

/-- Concrete standing-hypothesis non-vacuity witness for
`exists_extendedDeltaSet_not_op_map_isLUB` instantiated at `QuasiRegularFamily.regular BinUnarySig`
on the non-degenerate finite complete-lattice algebra `Bool × Bool`. -/
theorem extendedDeltaSet_not_op_map_isLUB_witness :
    let Δ : QuasiRegularFamily BinUnarySig := QuasiRegularFamily.regular BinUnarySig
    Nonempty (QuasiRegularFamily BinUnarySig) ∧
      Nonempty (OrderedAlgebra BinUnarySig (Bool × Bool)) ∧
      Nontrivial (Bool × Bool) ∧
      IsOmegaContinuousAlgebra BinUnarySig (Bool × Bool) ∧
      IsDeltaRegularAlgebra Δ (Bool × Bool) ∧
      ∃ (D : Set (Bool × Bool)) (u : Bool × Bool) (f : BinUnarySig.ops 1),
        D.Nonempty ∧ IsExtendedDeltaSet Δ (Bool × Bool) D ∧ IsLUB D u ∧
        ¬ IsLUB { y : Bool × Bool | ∃ a : Fin 1 → Bool × Bool,
            (∀ i, a i ∈ D) ∧ y = OrderedAlgebra.op f a }
            (OrderedAlgebra.op f (fun _ ↦ u)) :=
  let Δ := QuasiRegularFamily.regular BinUnarySig
  ⟨⟨Δ⟩, ⟨instOrderedAlgebraBoolPair⟩, ⟨⟨(true, false), (false, true), by decide⟩⟩,
    instIsOmegaContinuousBoolPair, inferInstance,
    exists_extendedDeltaSet_not_op_map_isLUB Δ⟩

/-- Concrete standing-hypothesis non-vacuity witness for
`exists_extendedDeltaSet_not_hom_map_isLUB` instantiated at `QuasiRegularFamily.regular BinUnarySig`
on the non-degenerate carriers `(QuasiRegularFamily.regular BinUnarySig).Obj Bool` and `Bool`. -/
theorem extendedDeltaSet_not_hom_map_isLUB_witness :
    let Δ : QuasiRegularFamily BinUnarySig := QuasiRegularFamily.regular BinUnarySig
    Nonempty (QuasiRegularFamily BinUnarySig) ∧
      Nonempty (OrderedAlgebra BinUnarySig (Δ.Obj Bool)) ∧
      Nonempty (OrderedAlgebra BinUnarySig Bool) ∧
      Nontrivial (Δ.Obj Bool) ∧
      Nontrivial Bool ∧
      IsOmegaContinuousAlgebra BinUnarySig Bool ∧
      IsDeltaRegularAlgebra Δ (Δ.Obj Bool) ∧
      IsDeltaRegularAlgebra Δ Bool ∧
      Nonempty (DeltaRegularHom Δ (Δ.Obj Bool) Bool) ∧
      ∃ (D : Set (Δ.Obj Bool)) (u : Δ.Obj Bool),
        D.Nonempty ∧ IsExtendedDeltaSet Δ (Δ.Obj Bool) D ∧ IsLUB D u ∧
        ¬ IsLUB (deltaEvalDeltaHom Δ Bool '' D) (deltaEvalDeltaHom Δ Bool u) := by
  intro Δ
  have hnt : Nontrivial (Δ.Obj Bool) := ⟨⟨Δ.var true, Δ.var false, fun h ↦ by
    have hval := congrArg (deltaEvalDeltaHom Δ Bool) h
    simp only [deltaEvalDeltaHom_apply, deltaEval_var] at hval
    exact Bool.noConfusion hval⟩⟩
  exact ⟨⟨Δ⟩, ⟨inferInstance⟩, ⟨instOrderedAlgebraBool⟩, hnt, ⟨⟨true, false, by decide⟩⟩,
    instIsOmegaContinuousBool, inferInstance, inferInstance, ⟨deltaEvalDeltaHom Δ Bool⟩,
    exists_extendedDeltaSet_not_hom_map_isLUB Δ⟩

/-- Combined standing-hypothesis non-vacuity witness for the refutation of Theorem `thm:Delalg3`
instantiated at `QuasiRegularFamily.regular BinUnarySig`, confirming that all standing hypotheses,
non-degenerate carriers, and nonempty non-singleton extended $\Delta$-sets failing supremum
preservation are simultaneously inhabited. -/
theorem theorem_4_9_extendedDeltaSet_refutation_nonvacuous :
    let Δ : QuasiRegularFamily BinUnarySig := QuasiRegularFamily.regular BinUnarySig
    Nonempty (QuasiRegularFamily BinUnarySig) ∧
      Nonempty (OrderedAlgebra BinUnarySig (Bool × Bool)) ∧
      Nonempty (OrderedAlgebra BinUnarySig (Δ.Obj Bool)) ∧
      Nonempty (OrderedAlgebra BinUnarySig Bool) ∧
      Nontrivial (Bool × Bool) ∧
      Nontrivial (Δ.Obj Bool) ∧
      Nontrivial Bool ∧
      IsOmegaContinuousAlgebra BinUnarySig (Bool × Bool) ∧
      IsOmegaContinuousAlgebra BinUnarySig Bool ∧
      IsDeltaRegularAlgebra Δ (Bool × Bool) ∧
      IsDeltaRegularAlgebra Δ (Δ.Obj Bool) ∧
      IsDeltaRegularAlgebra Δ Bool ∧
      Nonempty (DeltaRegularHom Δ (Δ.Obj Bool) Bool) ∧
      (∃ (D : Set (Bool × Bool)) (u : Bool × Bool) (f : BinUnarySig.ops 1),
        D.Nonempty ∧ D.Nontrivial ∧ IsExtendedDeltaSet Δ (Bool × Bool) D ∧ IsLUB D u ∧
        ¬ IsLUB { y : Bool × Bool | ∃ a : Fin 1 → Bool × Bool,
            (∀ i, a i ∈ D) ∧ y = OrderedAlgebra.op f a }
            (OrderedAlgebra.op f (fun _ ↦ u))) ∧
      (∃ (D : Set (Δ.Obj Bool)) (u : Δ.Obj Bool),
        D.Nonempty ∧ D.Nontrivial ∧ IsExtendedDeltaSet Δ (Δ.Obj Bool) D ∧ IsLUB D u ∧
        ¬ IsLUB (deltaEvalDeltaHom Δ Bool '' D) (deltaEvalDeltaHom Δ Bool u)) := by
  intro Δ
  rcases extendedDeltaSet_not_op_map_isLUB_witness with
    ⟨hΔ, hA₁, hnt₁, hω₁, hreg₁, D₁, u₁, f, hD₁_ne, hD₁_ext, hD₁_lub, hD₁_not⟩
  rcases extendedDeltaSet_not_hom_map_isLUB_witness with
    ⟨_, hA₂, hA₃, hnt₂, hnt₃, hω₃, hreg₂, hreg₃, hhom, D₂, u₂, hD₂_ne, hD₂_ext, hD₂_lub, hD₂_not⟩
  have hD₁_nt : D₁.Nontrivial := by
    by_contra h
    have hsub : ∀ x ∈ D₁, ∀ y ∈ D₁, x = y := Set.not_nontrivial_iff.mp h
    rcases hD₁_ne with ⟨x, hx⟩
    have hu : u₁ = x :=
      hD₁_lub.unique ⟨fun y hy ↦ (hsub y hy x hx).le, fun _ hw ↦ hw hx⟩
    apply hD₁_not
    refine ⟨?_, fun _ hw ↦ hw ⟨fun _ ↦ u₁, fun _ ↦ hu ▸ hx, rfl⟩⟩
    rintro _ ⟨a, ha, rfl⟩
    have haeq : a = fun _ ↦ u₁ := funext fun i ↦ (hsub (a i) (ha i) x hx).trans hu.symm
    rw [haeq]
  have hD₂_nt : D₂.Nontrivial := by
    by_contra h
    have hsub : ∀ x ∈ D₂, ∀ y ∈ D₂, x = y := Set.not_nontrivial_iff.mp h
    rcases hD₂_ne with ⟨x, hx⟩
    have hu : u₂ = x :=
      hD₂_lub.unique ⟨fun y hy ↦ (hsub y hy x hx).le, fun _ hw ↦ hw hx⟩
    apply hD₂_not
    refine ⟨by rintro _ ⟨y, hy, rfl⟩; rw [hsub y hy x hx, hu],
      fun _ hw ↦ hw ⟨u₂, hu ▸ hx, rfl⟩⟩
  exact ⟨hΔ, hA₁, hA₂, hA₃, hnt₁, hnt₂, hnt₃, hω₁, hω₃, hreg₁, hreg₂, hreg₃, hhom,
    ⟨D₁, u₁, f, hD₁_ne, hD₁_nt, hD₁_ext, hD₁_lub, hD₁_not⟩,
    ⟨D₂, u₂, hD₂_ne, hD₂_nt, hD₂_ext, hD₂_lub, hD₂_not⟩⟩

end ExtendedDeltaCounterexamples

end Papers.arxiv_1612_02106
