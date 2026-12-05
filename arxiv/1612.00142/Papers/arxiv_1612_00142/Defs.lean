/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Do Sang Kim, Nguyen Van
   Tuyen, "Strong Second-Order Karush--Kuhn--Tucker Optimality Conditions for Vector
   Optimization", arXiv:1612.00142, https://arxiv.org/abs/1612.00142. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import PaperLib.Optimization.VariationalAnalysis.SymmetricTaylor

/-!
# Definitions, Regularity Conditions, and Structural Properties for `arXiv:1612.00142`

This module formalizes the foundational definitions, order relations, constraint and objective
sublevel sets, second-order linearizing approximations, Abadie-type second-order regularity
conditions, and strong second-order Karush--Kuhn--Tucker (`SSKKT`) conditions from Huy, Kim, and
Tuyen (`arXiv:1612.00142`, Sections 3--4) on a finite-dimensional real inner product space `H`:

1. **Lexicographic orders (`lexLe`, `lexLt`)**:
   weak and strict lexicographic orders on `ℝ × ℝ` and characterizations against `(0, 0)`.
2. **Problem `(VP)` feasible, active, critical, Maeda, and Rizvi--Nasser sets**:
   `feasibleSet` (`Q₀`), `activeSet` (`J(x⁰)`), `dirActiveSet` (`J(x⁰; u)`), `criticalCone`
   (`K(x⁰)`), `maedaSet` (`Qⁱ`), `optSublevelSet` (`Q`), `rnSet` (`Mⁱ`), set-inclusion
   identities, and Remark 3.1 (`iInter_posTangentConeAt_maedaSet_subset`,
   `iInter_secondOrderTangentSet_maedaSet_subset`).
3. **Second-order linearizing approximations and Abadie regularity conditions**:
   `secondOrderObjPair` (`F²ᵢ`), `secondOrderConPair` (`G²ⱼ`), `linearizingCone` (`L(Q; x⁰)`),
   `secondOrderLinearizingSet` (`L²(Q; x⁰, u)`), zero-direction collapse onto `linearizingCone`,
   `HoldsASORC`, `HoldsGASORC`, `HoldsAFORC`, `HoldsGAFORC`, and Remark 3.2(i)--(iii).
4. **Strong first- and second-order Karush--Kuhn--Tucker conditions**:
   `HoldsSSKKT`, `HoldsSFKKT`, and the zero-direction collapse `HoldsSSKKT.holdsSFKKT_of_zero`
   (Remark 4.1(i)).

## Main declarations

- `Papers.arxiv_1612_00142.lexLe`, `Papers.arxiv_1612_00142.lexLt`.
- `Papers.arxiv_1612_00142.feasibleSet`, `Papers.arxiv_1612_00142.activeSet`,
  `Papers.arxiv_1612_00142.dirActiveSet`, `Papers.arxiv_1612_00142.criticalCone`,
  `Papers.arxiv_1612_00142.maedaSet`, `Papers.arxiv_1612_00142.optSublevelSet`,
  `Papers.arxiv_1612_00142.rnSet`,
  `Papers.arxiv_1612_00142.iInter_posTangentConeAt_maedaSet_subset`,
  `Papers.arxiv_1612_00142.iInter_secondOrderTangentSet_maedaSet_subset`.
- `Papers.arxiv_1612_00142.secondOrderObjPair`, `Papers.arxiv_1612_00142.secondOrderConPair`,
  `Papers.arxiv_1612_00142.linearizingCone`,
  `Papers.arxiv_1612_00142.secondOrderLinearizingSet`,
  `Papers.arxiv_1612_00142.secondOrderLinearizingSet_zero_eq_linearizingCone`,
  `Papers.arxiv_1612_00142.HoldsASORC`, `Papers.arxiv_1612_00142.HoldsGASORC`,
  `Papers.arxiv_1612_00142.HoldsAFORC`, `Papers.arxiv_1612_00142.HoldsGAFORC`,
  `Papers.arxiv_1612_00142.HoldsASORC.holdsGASORC`.
- `Papers.arxiv_1612_00142.HoldsSSKKT`, `Papers.arxiv_1612_00142.HoldsSFKKT`,
  `Papers.arxiv_1612_00142.HoldsSSKKT.holdsSFKKT_of_zero`.

## Source correspondence

Anchored to Huy, Kim, and Tuyen (`arXiv:1612.00142`):

- Section 1 (`(VP)`): `feasibleSet` (`Q₀`).
- Section 3: `lexLe`, `lexLt`, `activeSet` (`J(x⁰)`), `dirActiveSet` (`J(x⁰; u)`),
  `criticalCone` (`K(x⁰)`), `maedaSet` (`Qⁱ`), `optSublevelSet` (`Q`), `rnSet` (`Mⁱ`),
  Remark 3.1 (`iInter_posTangentConeAt_maedaSet_subset`,
  `iInter_secondOrderTangentSet_maedaSet_subset`), `secondOrderObjPair` (`F²ᵢ`),
  `secondOrderConPair` (`G²ⱼ`), Definition 3.1 (`linearizingCone`,
  `secondOrderLinearizingSet`), Definition 3.2 (`HoldsASORC`, `HoldsGASORC`),
  Definition 3.3 (`HoldsAFORC`, `HoldsGAFORC`), and Remark 3.2.
- Section 4: Definition 4.2 (`HoldsSSKKT`) and Remark 4.1(i) (`HoldsSSKKT.holdsSFKKT_of_zero`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the `[Nontrivial ι]` (`l ≥ 2`) hypothesis on
Remark 3.1 and Remark 3.2(i) (`optSublevelSet_eq_iInter_maedaSet`,
`iInter_posTangentConeAt_maedaSet_subset`, `iInter_secondOrderTangentSet_maedaSet_subset`,
`HoldsASORC.holdsGASORC`, `HoldsAFORC.holdsGAFORC`) and the additional hypothesis required for
Theorem 4.3 and Remark 4.1(ii) in `NecessaryConditions.lean` and `Examples.lean`.
-/

@[expose] public section

open Set VariationalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_1612_00142

/-! ### Lexicographic order on `ℝ × ℝ` -/

section LexOrder

/-- Weak lexicographic order `a ≦_lex b` on `ℝ × ℝ`:
`a.1 < b.1` or (`a.1 = b.1` and `a.2 ≤ b.2`). -/
def lexLe (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Definitional unfolding of `lexLe`. -/
theorem lexLe_def (a b : ℝ × ℝ) :
    lexLe a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := rfl

/-- Logical characterization of `lexLe`. -/
@[simp, grind =]
theorem lexLe_iff {a b : ℝ × ℝ} :
    lexLe a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := Iff.rfl

/-- Strict lexicographic order `a <_lex b` on `ℝ × ℝ`: `a.1 < b.1` or (`a.1 = b.1` and `a.2 < b.2`).
-/
def lexLt (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Definitional unfolding of `lexLt`. -/
theorem lexLt_def (a b : ℝ × ℝ) :
    lexLt a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := rfl

/-- Logical characterization of `lexLt`. -/
@[simp, grind =]
theorem lexLt_iff {a b : ℝ × ℝ} :
    lexLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := Iff.rfl

/-- Strict lexicographic order implies weak lexicographic order. -/
theorem lexLt.lexLe {a b : ℝ × ℝ} (h : lexLt a b) : lexLe a b :=
  h.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩

/-- Reflexivity of `lexLe`. -/
theorem lexLe_refl (a : ℝ × ℝ) : lexLe a a :=
  Or.inr ⟨rfl, le_rfl⟩

/-- First-coordinate nonpositivity from `lexLe a (0, 0)`. -/
theorem fst_nonpos_of_lexLe_zero {a : ℝ × ℝ} (h : lexLe a (0, 0)) : a.1 ≤ 0 := by
  rcases h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

/-- First-coordinate nonpositivity from `lexLt a (0, 0)`. -/
theorem fst_nonpos_of_lexLt_zero {a : ℝ × ℝ} (h : lexLt a (0, 0)) : a.1 ≤ 0 :=
  fst_nonpos_of_lexLe_zero h.lexLe

/-- When `a.1 = 0`, `lexLe a (0, 0)` holds iff `a.2 ≤ 0`. -/
theorem lexLe_zero_iff_snd_nonpos {a : ℝ × ℝ} (ha : a.1 = 0) :
    lexLe a (0, 0) ↔ a.2 ≤ 0 := by
  simp [lexLe_iff, ha]

/-- When `a.1 = 0`, `lexLt a (0, 0)` holds iff `a.2 < 0`. -/
theorem lexLt_zero_iff_snd_neg {a : ℝ × ℝ} (ha : a.1 = 0) :
    lexLt a (0, 0) ↔ a.2 < 0 := by
  simp [lexLt_iff, ha]

end LexOrder

/-! ### Feasible, active, critical, Maeda, and Rizvi--Nasser sets -/

section ProblemSets

variable {H ι κ : Type*}

/-- The inequality-constrained feasible set `Q₀ := {x : H | ∀ j, g j x ≤ 0}`. -/
def feasibleSet (g : κ → H → ℝ) : Set H :=
  {x | ∀ j, g j x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (g : κ → H → ℝ) :
    feasibleSet g = {x | ∀ j, g j x ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {g : κ → H → ℝ} {x : H} :
    x ∈ feasibleSet g ↔ ∀ j, g j x ≤ 0 := Iff.rfl

/-- The active constraint index set `J(x⁰) := {j : κ | g j x⁰ = 0}` at `x⁰`. -/
def activeSet (g : κ → H → ℝ) (x0 : H) : Set κ :=
  {j | g j x0 = 0}

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def (g : κ → H → ℝ) (x0 : H) :
    activeSet g x0 = {j | g j x0 = 0} := rfl

/-- Membership characterization for `activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {g : κ → H → ℝ} {x0 : H} {j : κ} :
    j ∈ activeSet g x0 ↔ g j x0 = 0 := Iff.rfl

/-- For `x⁰ ∈ feasibleSet g` and `j ∉ activeSet g x⁰`, `g j x⁰ < 0`. -/
theorem lt_zero_of_notMem_activeSet {g : κ → H → ℝ} {x0 : H} (hx0 : x0 ∈ feasibleSet g)
    {j : κ} (hj : j ∉ activeSet g x0) : g j x0 < 0 :=
  lt_of_le_of_ne (hx0 j) hj

/-- Maeda's auxiliary sublevel set `Qⁱ := Q₀ ∩ {x | ∀ k ≠ i, f k x ≤ f k x⁰}`. -/
def maedaSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) : Set H :=
  feasibleSet g ∩ {x | ∀ k, k ≠ i → f k x ≤ f k x0}

/-- Definitional unfolding of `maedaSet`. -/
theorem maedaSet_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) :
    maedaSet f g x0 i = feasibleSet g ∩ {x | ∀ k, k ≠ i → f k x ≤ f k x0} := rfl

/-- Membership characterization for `maedaSet`. -/
@[simp, grind =]
theorem mem_maedaSet_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 x : H} {i : ι} :
    x ∈ maedaSet f g x0 i ↔ x ∈ feasibleSet g ∧ ∀ k, k ≠ i → f k x ≤ f k x0 := Iff.rfl

/-- The full objective sublevel set `Q := Q₀ ∩ {x | ∀ k, f k x ≤ f k x⁰}`. -/
def optSublevelSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Set H :=
  feasibleSet g ∩ {x | ∀ k, f k x ≤ f k x0}

/-- Definitional unfolding of `optSublevelSet`. -/
theorem optSublevelSet_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    optSublevelSet f g x0 = feasibleSet g ∩ {x | ∀ k, f k x ≤ f k x0} := rfl

/-- Membership characterization for `optSublevelSet`. -/
@[simp, grind =]
theorem mem_optSublevelSet_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 x : H} :
    x ∈ optSublevelSet f g x0 ↔ x ∈ feasibleSet g ∧ ∀ k, f k x ≤ f k x0 := Iff.rfl

/-- Rizvi--Nasser's single-objective sublevel set `Mⁱ := Q₀ ∩ {x | f i x ≤ f i x⁰}`. -/
def rnSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) : Set H :=
  feasibleSet g ∩ {x | f i x ≤ f i x0}

/-- Definitional unfolding of `rnSet`. -/
theorem rnSet_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) :
    rnSet f g x0 i = feasibleSet g ∩ {x | f i x ≤ f i x0} := rfl

/-- Membership characterization for `rnSet`. -/
@[simp, grind =]
theorem mem_rnSet_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 x : H} {i : ι} :
    x ∈ rnSet f g x0 i ↔ x ∈ feasibleSet g ∧ f i x ≤ f i x0 := Iff.rfl

/-- Every `rnSet` is contained in `feasibleSet`. -/
theorem rnSet_subset_feasibleSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) :
    rnSet f g x0 i ⊆ feasibleSet g :=
  inter_subset_left

/-- Every `maedaSet` is contained in `feasibleSet`. -/
theorem maedaSet_subset_feasibleSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) (i : ι) :
    maedaSet f g x0 i ⊆ feasibleSet g :=
  inter_subset_left

/-- Base-point membership `x⁰ ∈ rnSet f g x⁰ i` whenever `x⁰ ∈ feasibleSet g`. -/
theorem mem_rnSet_self {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H} (hx0 : x0 ∈ feasibleSet g)
    (i : ι) : x0 ∈ rnSet f g x0 i :=
  ⟨hx0, show f i x0 ≤ f i x0 from le_rfl⟩

/-- Base-point membership `x⁰ ∈ maedaSet f g x⁰ i` whenever `x⁰ ∈ feasibleSet g`. -/
theorem mem_maedaSet_self {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H} (hx0 : x0 ∈ feasibleSet g)
    (i : ι) : x0 ∈ maedaSet f g x0 i :=
  ⟨hx0, fun _ _ ↦ le_rfl⟩

/-- Inclusion `Qⁱ ⊆ Mᵏ` for every `k ≠ i`. -/
theorem maedaSet_subset_rnSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) {i k : ι} (hki : k ≠ i) :
    maedaSet f g x0 i ⊆ rnSet f g x0 k :=
  fun _ ⟨hg, hf⟩ ↦ ⟨hg, hf k hki⟩

/-- Intersection representation `Q = ⋂ i, Mⁱ` when `ι` is nonempty. -/
theorem optSublevelSet_eq_iInter_rnSet [Nonempty ι] (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    optSublevelSet f g x0 = ⋂ i, rnSet f g x0 i := by
  ext x
  simp only [mem_optSublevelSet_iff, mem_iInter, mem_rnSet_iff]
  exact ⟨fun ⟨hg, hf⟩ i ↦ ⟨hg, hf i⟩,
    fun h ↦ ⟨(h (Classical.arbitrary ι)).1, fun i ↦ (h i).2⟩⟩

/-- When `ι` is a subsingleton (`I = {1}`), `maedaSet f g x⁰ i` equals `feasibleSet g`. -/
theorem maedaSet_eq_feasibleSet_of_subsingleton [Subsingleton ι] (f : ι → H → ℝ) (g : κ → H → ℝ)
    (x0 : H) (i : ι) :
    maedaSet f g x0 i = feasibleSet g := by
  ext x
  simp only [mem_maedaSet_iff, and_iff_left_iff_imp]
  intro _ k hki
  exact absurd (Subsingleton.elim k i) hki

/-- Intersection representation `Q = ⋂ i, Qⁱ` when `ι` has at least two elements. -/
theorem optSublevelSet_eq_iInter_maedaSet [Nontrivial ι] (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    optSublevelSet f g x0 = ⋂ i, maedaSet f g x0 i := by
  ext x
  simp only [mem_optSublevelSet_iff, mem_iInter, mem_maedaSet_iff]
  refine ⟨fun ⟨hg, hf⟩ i ↦ ⟨hg, fun k _ ↦ hf k⟩, fun h ↦ ?_⟩
  refine ⟨(h (Classical.arbitrary ι)).1, fun k ↦ ?_⟩
  obtain ⟨i, hik⟩ := exists_ne k
  exact (h i).2 k hik.symm

end ProblemSets

/-! ### Remark 3.1: Tangent and second-order tangent inclusions -/

section Remark31

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Remark 3.1 (first-order part)**: for `[Nontrivial ι]`,
`⋂ i, posTangentConeAt (maedaSet f g x⁰ i) x⁰` is contained in
`⋂ i, posTangentConeAt (rnSet f g x⁰ i) x⁰`. -/
theorem iInter_posTangentConeAt_maedaSet_subset [Nontrivial ι] (f : ι → H → ℝ) (g : κ → H → ℝ)
    (x0 : H) :
    (⋂ i, posTangentConeAt (maedaSet f g x0 i) x0) ⊆
      ⋂ i, posTangentConeAt (rnSet f g x0 i) x0 := by
  intro d hd
  rw [mem_iInter] at hd ⊢
  intro k
  obtain ⟨i, hik⟩ := exists_ne k
  exact tangentConeAt_mono (maedaSet_subset_rnSet f g x0 hik.symm) (hd i)

/-- **Remark 3.1 (second-order part)**: for `[Nontrivial ι]`,
`⋂ i, secondOrderTangentSet (maedaSet f g x⁰ i) x⁰ u` is contained in
`⋂ i, secondOrderTangentSet (rnSet f g x⁰ i) x⁰ u`. -/
theorem iInter_secondOrderTangentSet_maedaSet_subset [Nontrivial ι] (f : ι → H → ℝ) (g : κ → H → ℝ)
    (x0 u : H) :
    (⋂ i, secondOrderTangentSet (maedaSet f g x0 i) x0 u) ⊆
      ⋂ i, secondOrderTangentSet (rnSet f g x0 i) x0 u := by
  intro v hv
  rw [mem_iInter] at hv ⊢
  intro k
  obtain ⟨i, hik⟩ := exists_ne k
  exact secondOrderTangentSet_mono (maedaSet_subset_rnSet f g x0 hik.symm) x0 u (hv i)

end Remark31

/-! ### Critical directions, linearizing sets, and Abadie regularity conditions -/

section LinearizingAndRegularity

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Directional active constraint set
`J(x⁰; u) := {j ∈ activeSet g x⁰ | ⟪gradient (g j) x⁰, u⟫_ℝ = 0}`. -/
def dirActiveSet (g : κ → H → ℝ) (x0 u : H) : Set κ :=
  {j | j ∈ activeSet g x0 ∧ ⟪gradient (g j) x0, u⟫_ℝ = 0}

/-- Definitional unfolding of `dirActiveSet`. -/
theorem dirActiveSet_def (g : κ → H → ℝ) (x0 u : H) :
    dirActiveSet g x0 u = {j | j ∈ activeSet g x0 ∧ ⟪gradient (g j) x0, u⟫_ℝ = 0} := rfl

/-- Membership characterization for `dirActiveSet`. -/
@[simp, grind =]
theorem mem_dirActiveSet_iff {g : κ → H → ℝ} {x0 u : H} {j : κ} :
    j ∈ dirActiveSet g x0 u ↔ j ∈ activeSet g x0 ∧ ⟪gradient (g j) x0, u⟫_ℝ = 0 := Iff.rfl

/-- At `u = 0`, `dirActiveSet g x⁰ 0` coincides with `activeSet g x⁰`. -/
@[simp]
theorem dirActiveSet_zero (g : κ → H → ℝ) (x0 : H) :
    dirActiveSet g x0 0 = activeSet g x0 := by
  ext j
  simp

/-- The critical cone `K(x⁰)` of problem `(VP)` at `x⁰`: directions `u` with
`⟪gradient (f i) x⁰, u⟫_ℝ = 0` for all `i` and `⟪gradient (g j) x⁰, u⟫_ℝ ≤ 0` for all
`j ∈ activeSet g x⁰`. -/
def criticalCone (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Set H :=
  {u | (∀ i, ⟪gradient (f i) x0, u⟫_ℝ = 0) ∧
    (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0)}

/-- Definitional unfolding of `criticalCone`. -/
theorem criticalCone_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    criticalCone f g x0 =
      {u | (∀ i, ⟪gradient (f i) x0, u⟫_ℝ = 0) ∧
        (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0)} := rfl

/-- Membership characterization for `criticalCone`. -/
@[simp, grind =]
theorem mem_criticalCone_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H} :
    u ∈ criticalCone f g x0 ↔
      (∀ i, ⟪gradient (f i) x0, u⟫_ℝ = 0) ∧
      (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0) := Iff.rfl

/-- Zero always belongs to `criticalCone f g x⁰`. -/
theorem zero_mem_criticalCone (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    (0 : H) ∈ criticalCone f g x0 := by
  simp

/-- Second-order objective directional pair `F²ᵢ(x⁰; u, v)` with first component
`⟪gradient (f i) x⁰, u⟫_ℝ` and second component
`⟪gradient (f i) x⁰, v⟫_ℝ + secondOrderSymmMax (f i) x⁰ u`. -/
noncomputable def secondOrderObjPair (f : ι → H → ℝ) (x0 u v : H) (i : ι) : ℝ × ℝ :=
  (⟪gradient (f i) x0, u⟫_ℝ, ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u)

/-- Definitional unfolding of `secondOrderObjPair`. -/
theorem secondOrderObjPair_def (f : ι → H → ℝ) (x0 u v : H) (i : ι) :
    secondOrderObjPair f x0 u v i =
      (⟪gradient (f i) x0, u⟫_ℝ, ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u) := rfl

/-- Second-order constraint directional pair `G²ⱼ(x⁰; u, v)` with first component
`⟪gradient (g j) x⁰, u⟫_ℝ` and second component
`⟪gradient (g j) x⁰, v⟫_ℝ + secondOrderSymmMax (g j) x⁰ u`. -/
noncomputable def secondOrderConPair (g : κ → H → ℝ) (x0 u v : H) (j : κ) : ℝ × ℝ :=
  (⟪gradient (g j) x0, u⟫_ℝ, ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u)

/-- Definitional unfolding of `secondOrderConPair`. -/
theorem secondOrderConPair_def (g : κ → H → ℝ) (x0 u v : H) (j : κ) :
    secondOrderConPair g x0 u v j =
      (⟪gradient (g j) x0, u⟫_ℝ, ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u) := rfl

/-- At `u = 0`, `secondOrderObjPair f x⁰ 0 v i = (0, ⟪gradient (f i) x⁰, v⟫_ℝ)`. -/
@[simp]
theorem secondOrderObjPair_zero (f : ι → H → ℝ) (x0 v : H) (i : ι) :
    secondOrderObjPair f x0 0 v i = (0, ⟪gradient (f i) x0, v⟫_ℝ) := by
  simp [secondOrderObjPair_def]

/-- At `u = 0`, `secondOrderConPair g x⁰ 0 v j = (0, ⟪gradient (g j) x⁰, v⟫_ℝ)`. -/
@[simp]
theorem secondOrderConPair_zero (g : κ → H → ℝ) (x0 v : H) (j : κ) :
    secondOrderConPair g x0 0 v j = (0, ⟪gradient (g j) x0, v⟫_ℝ) := by
  simp [secondOrderConPair_def]

/-- **Remark 3.2(ii) (objective $C^2$ collapse)**: if `f i` is $C^2$ at `x⁰`, then
`secondOrderObjPair f x⁰ u v i` agrees with the Hessian quadratic form
`(⟪gradient (f i) x⁰, u⟫_ℝ, ⟪gradient (f i) x⁰, v⟫_ℝ + ⟪TauCeti.hessianOperator (f i) x⁰ u, u⟫_ℝ)`.
-/
theorem secondOrderObjPair_eq_hessianOperator_of_contDiffAt (f : ι → H → ℝ) {x0 : H} {i : ι}
    (hf : ContDiffAt ℝ 2 (f i) x0) (u v : H) :
    secondOrderObjPair f x0 u v i =
      (⟪gradient (f i) x0, u⟫_ℝ,
        ⟪gradient (f i) x0, v⟫_ℝ + ⟪TauCeti.hessianOperator (f i) x0 u, u⟫_ℝ) := by
  rw [secondOrderObjPair_def, secondOrderSymmMax_eq_hessianOperator_of_contDiffAt hf u]

/-- **Remark 3.2(ii) (constraint $C^2$ collapse)**: if `g j` is $C^2$ at `x⁰`, then
`secondOrderConPair g x⁰ u v j` agrees with the Hessian quadratic form. -/
theorem secondOrderConPair_eq_hessianOperator_of_contDiffAt (g : κ → H → ℝ) {x0 : H} {j : κ}
    (hg : ContDiffAt ℝ 2 (g j) x0) (u v : H) :
    secondOrderConPair g x0 u v j =
      (⟪gradient (g j) x0, u⟫_ℝ,
        ⟪gradient (g j) x0, v⟫_ℝ + ⟪TauCeti.hessianOperator (g j) x0 u, u⟫_ℝ) := by
  rw [secondOrderConPair_def, secondOrderSymmMax_eq_hessianOperator_of_contDiffAt hg u]

/-- **Definition 3.1(i)**: The linearizing cone `L(Q; x⁰)` to `Q` at `x⁰`. -/
def linearizingCone (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Set H :=
  {u | (∀ i, ⟪gradient (f i) x0, u⟫_ℝ ≤ 0) ∧
    (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0)}

/-- Definitional unfolding of `linearizingCone`. -/
theorem linearizingCone_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    linearizingCone f g x0 =
      {u | (∀ i, ⟪gradient (f i) x0, u⟫_ℝ ≤ 0) ∧
        (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0)} := rfl

/-- Membership characterization for `linearizingCone`. -/
@[simp, grind =]
theorem mem_linearizingCone_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H} :
    u ∈ linearizingCone f g x0 ↔
      (∀ i, ⟪gradient (f i) x0, u⟫_ℝ ≤ 0) ∧
      (∀ j ∈ activeSet g x0, ⟪gradient (g j) x0, u⟫_ℝ ≤ 0) := Iff.rfl

/-- **Definition 3.1(ii)**: The second-order linearizing set `L²(Q; x⁰, u)` of `Q` at `x⁰` in
direction `u`. -/
noncomputable def secondOrderLinearizingSet (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) : Set H :=
  {v | (∀ i, lexLe (secondOrderObjPair f x0 u v i) (0, 0)) ∧
    (∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0))}

/-- Definitional unfolding of `secondOrderLinearizingSet`. -/
theorem secondOrderLinearizingSet_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) :
    secondOrderLinearizingSet f g x0 u =
      {v | (∀ i, lexLe (secondOrderObjPair f x0 u v i) (0, 0)) ∧
        (∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0))} := rfl

/-- Membership characterization for `secondOrderLinearizingSet`. -/
@[simp, grind =]
theorem mem_secondOrderLinearizingSet_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u v : H} :
    v ∈ secondOrderLinearizingSet f g x0 u ↔
      (∀ i, lexLe (secondOrderObjPair f x0 u v i) (0, 0)) ∧
      (∀ j ∈ activeSet g x0, lexLe (secondOrderConPair g x0 u v j) (0, 0)) := Iff.rfl

/-- At `u = 0`, `secondOrderLinearizingSet f g x⁰ 0` collapses to `linearizingCone f g x⁰`. -/
@[simp]
theorem secondOrderLinearizingSet_zero_eq_linearizingCone (f : ι → H → ℝ) (g : κ → H → ℝ)
    (x0 : H) :
    secondOrderLinearizingSet f g x0 0 = linearizingCone f g x0 := by
  ext v
  simp [mem_secondOrderLinearizingSet_iff, mem_linearizingCone_iff]

/-- Every element of `secondOrderLinearizingSet f g x⁰ u` forces `u ∈ linearizingCone f g x⁰`. -/
theorem mem_linearizingCone_of_mem_secondOrderLinearizingSet {f : ι → H → ℝ} {g : κ → H → ℝ}
    {x0 u v : H} (hv : v ∈ secondOrderLinearizingSet f g x0 u) :
    u ∈ linearizingCone f g x0 :=
  ⟨fun i ↦ fst_nonpos_of_lexLe_zero (hv.1 i),
    fun j hj ↦ fst_nonpos_of_lexLe_zero (hv.2 j hj)⟩

/-- Along a critical direction `u ∈ criticalCone f g x⁰`, `v ∈ secondOrderLinearizingSet f g x⁰ u`
is equivalent to the linear inequality system on `f` and `dirActiveSet g x⁰ u`. -/
theorem mem_secondOrderLinearizingSet_iff_of_mem_criticalCone {f : ι → H → ℝ} {g : κ → H → ℝ}
    {x0 u v : H} (hu : u ∈ criticalCone f g x0) :
    v ∈ secondOrderLinearizingSet f g x0 u ↔
      (∀ i, ⟪gradient (f i) x0, v⟫_ℝ + secondOrderSymmMax (f i) x0 u ≤ 0) ∧
      (∀ j ∈ dirActiveSet g x0 u,
        ⟪gradient (g j) x0, v⟫_ℝ + secondOrderSymmMax (g j) x0 u ≤ 0) := by
  simp only [mem_secondOrderLinearizingSet_iff, mem_dirActiveSet_iff, and_imp]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    exact lexLe_zero_iff_snd_nonpos (hu.1 i)
  · constructor
    · intro h j hj hgu
      exact (lexLe_zero_iff_snd_nonpos hgu).1 (h j hj)
    · intro h j hj
      rcases lt_or_eq_of_le (hu.2 j hj) with hlt | heq
      · exact Or.inl hlt
      · exact (lexLe_zero_iff_snd_nonpos heq).2 (h j hj heq)

/-- **Definition 3.2(i) (`ASORC`)**: The Abadie second-order regularity condition holds at `x⁰`
for direction `u` iff `L²(Q; x⁰, u) ⊆ ⋂ i, T²(Qⁱ; x⁰, u)`. -/
def HoldsASORC (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) : Prop :=
  secondOrderLinearizingSet f g x0 u ⊆ ⋂ i, secondOrderTangentSet (maedaSet f g x0 i) x0 u

/-- Definitional unfolding of `HoldsASORC`. -/
theorem holdsASORC_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) :
    HoldsASORC f g x0 u =
      (secondOrderLinearizingSet f g x0 u ⊆
        ⋂ i, secondOrderTangentSet (maedaSet f g x0 i) x0 u) := rfl

/-- Logical characterization of `HoldsASORC`. -/
@[simp, grind =]
theorem holdsASORC_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H} :
    HoldsASORC f g x0 u ↔
      secondOrderLinearizingSet f g x0 u ⊆
        ⋂ i, secondOrderTangentSet (maedaSet f g x0 i) x0 u := Iff.rfl

/-- **Definition 3.2(ii) (`GASORC`)**: The generalized Abadie second-order regularity condition
holds at `x⁰` for direction `u` iff `L²(Q; x⁰, u) ⊆ ⋂ i, T²(Mⁱ; x⁰, u)`. -/
def HoldsGASORC (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) : Prop :=
  secondOrderLinearizingSet f g x0 u ⊆ ⋂ i, secondOrderTangentSet (rnSet f g x0 i) x0 u

/-- Definitional unfolding of `HoldsGASORC`. -/
theorem holdsGASORC_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) :
    HoldsGASORC f g x0 u =
      (secondOrderLinearizingSet f g x0 u ⊆
        ⋂ i, secondOrderTangentSet (rnSet f g x0 i) x0 u) := rfl

/-- Logical characterization of `HoldsGASORC`. -/
@[simp, grind =]
theorem holdsGASORC_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H} :
    HoldsGASORC f g x0 u ↔
      secondOrderLinearizingSet f g x0 u ⊆
        ⋂ i, secondOrderTangentSet (rnSet f g x0 i) x0 u := Iff.rfl

/-- **Definition 3.3(i) (`AFORC`)**: The Abadie first-order regularity condition holds at `x⁰`
iff `ASORC` holds at `x⁰` for direction `0`. -/
def HoldsAFORC (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Prop :=
  HoldsASORC f g x0 0

/-- Definitional unfolding of `HoldsAFORC`. -/
theorem holdsAFORC_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    HoldsAFORC f g x0 = HoldsASORC f g x0 0 := rfl

/-- Logical characterization of `HoldsAFORC`. -/
@[simp, grind =]
theorem holdsAFORC_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H} :
    HoldsAFORC f g x0 ↔ HoldsASORC f g x0 0 := Iff.rfl

/-- **Definition 3.3(ii) (`GAFORC`)**: The generalized Abadie first-order regularity condition
holds at `x⁰` iff `GASORC` holds at `x⁰` for direction `0`. -/
def HoldsGAFORC (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Prop :=
  HoldsGASORC f g x0 0

/-- Definitional unfolding of `HoldsGAFORC`. -/
theorem holdsGAFORC_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    HoldsGAFORC f g x0 = HoldsGASORC f g x0 0 := rfl

/-- Logical characterization of `HoldsGAFORC`. -/
@[simp, grind =]
theorem holdsGAFORC_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H} :
    HoldsGAFORC f g x0 ↔ HoldsGASORC f g x0 0 := Iff.rfl

/-- **Remark 3.2(i)**: For `[Nontrivial ι]`, `ASORC` implies `GASORC`. -/
theorem HoldsASORC.holdsGASORC [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H}
    (h : HoldsASORC f g x0 u) : HoldsGASORC f g x0 u :=
  h.trans (iInter_secondOrderTangentSet_maedaSet_subset f g x0 u)

/-- **Remark 3.2(i) (first-order specialization)**: For `[Nontrivial ι]`, `AFORC` implies `GAFORC`.
-/
theorem HoldsAFORC.holdsGAFORC [Nontrivial ι] {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (h : HoldsAFORC f g x0) : HoldsGAFORC f g x0 :=
  HoldsASORC.holdsGASORC h

/-- **Remark 3.2(iii) (`φ^{∘∘}` coincidence)**: for `φ ∈ C^{1,1}(D)` and `x⁰ ∈ D` in finite
dimensions, `secondOrderSymmMax φ x⁰ u` coincides with `TauCeti.clarkeDirDeriv` of
`y ↦ ⟪gradient φ y, u⟫_ℝ` at `x⁰` in direction `u`. -/
theorem secondOrderSymmMax_eq_clarkeDirDeriv_inner_gradient [FiniteDimensional ℝ H]
    {D : Set H} {φ : H → ℝ} (hφ : IsC11On D φ) {x0 : H} (hx0 : x0 ∈ D) (u : H) :
    TauCeti.clarkeDirDeriv (fun y ↦ ⟪gradient φ y, u⟫_ℝ) x0 u = secondOrderSymmMax φ x0 u :=
  (clarkeDirDeriv_inner_gradient_eq_secondOrderSymmMax hφ hx0 u).1

end LinearizingAndRegularity

/-! ### Strong first- and second-order Karush--Kuhn--Tucker conditions -/

section KKT

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι] [Fintype κ]

/-- Strong first-order Karush--Kuhn--Tucker (`SFKKT`) necessary optimality condition at `x⁰`:
there exist strictly positive objective multipliers `lam` and nonnegative complementary constraint
multipliers `mu` with `∑ i, lam i • gradient (f i) x⁰ + ∑ j, mu j • gradient (g j) x⁰ = 0`. -/
def HoldsSFKKT (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) : Prop :=
  ∃ (lam : ι → ℝ) (mu : κ → ℝ),
    (∀ i, 0 < lam i) ∧
    (∀ j, 0 ≤ mu j) ∧
    (∀ j, j ∉ activeSet g x0 → mu j = 0) ∧
    ∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0

/-- Definitional unfolding of `HoldsSFKKT`. -/
theorem holdsSFKKT_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    HoldsSFKKT f g x0 =
      (∃ (lam : ι → ℝ) (mu : κ → ℝ),
        (∀ i, 0 < lam i) ∧
        (∀ j, 0 ≤ mu j) ∧
        (∀ j, j ∉ activeSet g x0 → mu j = 0) ∧
        ∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0) := rfl

/-- Logical characterization of `HoldsSFKKT`. -/
@[simp, grind =]
theorem holdsSFKKT_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H} :
    HoldsSFKKT f g x0 ↔
      ∃ (lam : ι → ℝ) (mu : κ → ℝ),
        (∀ i, 0 < lam i) ∧
        (∀ j, 0 ≤ mu j) ∧
        (∀ j, j ∉ activeSet g x0 → mu j = 0) ∧
        ∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0 := Iff.rfl

/-- **Definition 4.2 (`SSKKT`)**: The strong second-order Karush--Kuhn--Tucker necessary
optimality condition holds at `x⁰` for direction `u` iff there exist `lam : ι → ℝ` and
`mu : κ → ℝ` satisfying (13)--(16) of `arXiv:1612.00142`. -/
noncomputable def HoldsSSKKT (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) : Prop :=
  ∃ (lam : ι → ℝ) (mu : κ → ℝ),
    (∀ i, 0 < lam i) ∧
    (∀ j, 0 ≤ mu j) ∧
    (∀ j, j ∉ dirActiveSet g x0 u → mu j = 0) ∧
    (∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0) ∧
    0 ≤ ∑ i, lam i * secondOrderSymmMax (f i) x0 u +
      ∑ j, mu j * secondOrderSymmMax (g j) x0 u

/-- Definitional unfolding of `HoldsSSKKT`. -/
theorem holdsSSKKT_def (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 u : H) :
    HoldsSSKKT f g x0 u =
      (∃ (lam : ι → ℝ) (mu : κ → ℝ),
        (∀ i, 0 < lam i) ∧
        (∀ j, 0 ≤ mu j) ∧
        (∀ j, j ∉ dirActiveSet g x0 u → mu j = 0) ∧
        (∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0) ∧
        0 ≤ ∑ i, lam i * secondOrderSymmMax (f i) x0 u +
          ∑ j, mu j * secondOrderSymmMax (g j) x0 u) := rfl

/-- Logical characterization of `HoldsSSKKT`. -/
@[simp, grind =]
theorem holdsSSKKT_iff {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 u : H} :
    HoldsSSKKT f g x0 u ↔
      ∃ (lam : ι → ℝ) (mu : κ → ℝ),
        (∀ i, 0 < lam i) ∧
        (∀ j, 0 ≤ mu j) ∧
        (∀ j, j ∉ dirActiveSet g x0 u → mu j = 0) ∧
        (∑ i, lam i • gradient (f i) x0 + ∑ j, mu j • gradient (g j) x0 = 0) ∧
        0 ≤ ∑ i, lam i * secondOrderSymmMax (f i) x0 u +
          ∑ j, mu j * secondOrderSymmMax (g j) x0 u := Iff.rfl

/-- **Remark 4.1(i)**: At `u = 0`, `HoldsSSKKT f g x⁰ 0` is equivalent to `HoldsSFKKT f g x⁰`. -/
theorem holdsSSKKT_zero_iff_holdsSFKKT (f : ι → H → ℝ) (g : κ → H → ℝ) (x0 : H) :
    HoldsSSKKT f g x0 0 ↔ HoldsSFKKT f g x0 := by
  simp [holdsSSKKT_iff, holdsSFKKT_iff]

/-- **Remark 4.1(i) (forward direction)**: `HoldsSSKKT f g x⁰ 0` implies `HoldsSFKKT f g x⁰`. -/
theorem HoldsSSKKT.holdsSFKKT_of_zero {f : ι → H → ℝ} {g : κ → H → ℝ} {x0 : H}
    (h : HoldsSSKKT f g x0 0) : HoldsSFKKT f g x0 :=
  (holdsSSKKT_zero_iff_holdsSFKKT f g x0).1 h

end KKT

end Papers.arxiv_1612_00142
