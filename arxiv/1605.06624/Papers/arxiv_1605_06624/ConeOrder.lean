module

public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Optimization.Conic.ReflexiveCone
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_1605_06624.DualScheme

/-!
# Positive Cones, Polar Cones, and Order Isomorphism of `ω̄`

This module formalizes Section 3 of Marc Atteia's *Green's formula and variational inequations*
(`arXiv:1605.06624v1`). Section 3 theorem numbers follow the compiled PDF's shared theorem
counter: Proposition 1, Lemma 2, Lemma 3, Lemma 4, and Proposition 5. Given a trace triple
`ht : IsTraceTriple j₀ j₁ j γ₀` together with a closed convex pointed cone `C⁺ : ProperCone ℝ L`,
we induce positive cones `C₀⁺` and `C₁⁺` on `B₀` and `B₁` via `ProperCone.comap jₘ C⁺`, use the
canonical polar cones `D⁺ = C⁺.strongDual`, `D₀⁺ = C₀⁺.strongDual`, `D₁⁺ = C₁⁺.strongDual`
(`ProperCone.strongDual`), and establish:

1. **Proposition 1 (Section 3)**: For any reflexive `B_m` and continuous linear `j_m : B_m →L[ℝ] L`,
   the norm closure of the transpose image `(precomp ℝ jₘ) '' D⁺` in `StrongDual ℝ Bₘ` equals
   `Dₘ⁺` (this holds even without density of `jₘ '' Cₘ⁺` in `C⁺`).
2. **Lemma 2 (Section 3)**: Under density of `j₀ '' C₀⁺` and `j₁ '' C₁⁺` in `C⁺`, a functional
   `l' : StrongDual ℝ L` lies in `D⁺` iff `precomp ℝ j₀ l' ∈ D₀⁺` iff `precomp ℝ j₁ l' ∈ D₁⁺`;
   hence `ht.overlineOmega` restricts to an order bijection between
   `{v' ∈ range (precomp ℝ j₀) | ∃ l' ∈ D⁺, precomp ℝ j₀ l' = v'}` and
   `{w' ∈ range (precomp ℝ j₁) | ∃ l' ∈ D⁺, precomp ℝ j₁ l' = w'}`.
3. **Lemma 3 (Section 3, amended)**: For `0 ≤ u` in `B₁`, `v' ∈ precomp ℝ j '' D₁⁺`, and
   `w' ∈ (precomp ℝ j)⁻¹ {v'} ∩ D₁⁺`, every `v ∈ B₀` with `0 ≤ v` and `j v ≤ u` satisfies
   `v' v ≤ w' u`, so `sSup {v' v | 0 ≤ v ∧ j v ≤ u} ≤ w' u`.
4. **Lemma 4 & Proposition 5 (Section 3, amended)**: Under the downward-approximation property
   (namely, for every `u ∈ C₁⁺` there exists a sequence `v_n ∈ C₀⁺` with `j v_n ≤ u` and
   `j₀ v_n → j₁ u` in `L`), for every `v' = precomp ℝ j₀ l'` with `l' ∈ D⁺`,
   `ht.overlineOmega v' u = sSup {v'.1 v | 0 ≤ v ∧ j v ≤ u}` and this equals
   `sInf {w' u | w' ∈ (precomp ℝ j)⁻¹ {v'.1} ∩ D₁⁺}`.
   We also prove that downward approximation holds automatically whenever `L` is a reflexive
   Banach lattice whose positive cone is `C⁺`, `j₀ '' C₀⁺` is dense in `C⁺`, and
   `j₁ u ⊓ j₀ v` lies in `j₀ (B₀)` for nonnegative `u : B₁, v : B₀` (e.g., when `j (B₀)` is
   an order ideal of a sublattice `B₁ ⊆ L`).

## Main declarations

- `Papers.arxiv_1605_06624.conePartialOrder`: partial order induced by a pointed `ProperCone`.
- `Papers.arxiv_1605_06624.IsTraceTriple.inducedCone`: `ProperCone.comap jₘ C⁺`.
- `Papers.arxiv_1605_06624.IsTraceTriple.closure_image_precomp_strongDual`: Proposition 1
  `closure (precomp ℝ jₘ '' D⁺) = Dₘ⁺`.
- `Papers.arxiv_1605_06624.IsTraceTriple.precomp_mem_strongDual_iff`: bipositivity
  `precomp ℝ jₘ l' ∈ Dₘ⁺ ↔ l' ∈ D⁺`.
- `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmega_mem_strongDual_iff`: Lemma 2 order
  isomorphism.
- `Papers.arxiv_1605_06624.IsTraceTriple.sSup_dual_le_of_mem_strongDual`: amended Lemma 3.
- `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmega_apply_eq_sSup`: amended Lemma 4.
- `Papers.arxiv_1605_06624.IsTraceTriple.hasDownwardApproximation_of_isOrderIdeal`: deduction of
  downward approximation from Banach-lattice + order-ideal structure + dense cone `(*)`.
- `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmega_apply_eq_sSup_eq_sInf`: amended
  Proposition 5.

## Source correspondence

- `Green_s_formulas_and_variational_equations.tex` (`arXiv:1605.06624v1`) Section 3
  (lines 366–568): `inducedCone`, `closure_image_precomp_strongDual`,
  `overlineOmega_mem_strongDual_iff`, `sSup_dual_le_of_mem_strongDual`,
  `overlineOmega_apply_eq_sSup`, `overlineOmega_apply_eq_sSup_eq_sInf`.

## Formalization notes

- Section 3 Lemma 3 (lines 491–509) and Proposition 5 (lines 558–568) omit the positivity
  constraint `w' ∈ D₁⁺` in `(precomp ℝ j)⁻¹ {v'}`; without `w' ∈ D₁⁺`, `w' u` is unbounded below
  whenever `γ₀ u ≠ 0`. Both statements are amended by restricting to `w' ∈ D₁⁺`.
- Section 3 Hypothesis `(**)` (lines 394–395), Lemma 4 (lines 510–557), and Proposition 5
  (lines 558–568) require downward approximation from below (`v_n ∈ C₀⁺`, `j v_n ≤ u`,
  `j₀ v_n → j₁ u`); mere `j₀ '' C₀⁺` density and lattice-subspace structure do not suffice unless
  truncations `j₁ u ⊓ j₀ v` lift into `B₀` (verified by
  `hasDownwardApproximation_of_isOrderIdeal`).
- Lines 512 and 559 write `^t j₁ D₁⁺` instead of `^t j₁ D⁺` (`^t j₀ D⁺ = ρ (^t j₁ D⁺)`),
  line 563 writes `u'` in the infimum where `w'` is intended, and line 566 cites "lemmas 2 and 3"
  where compiled Lemmas 3 and 4 are used.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_1605_06624

section ConePrimitives

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial order induced on a normed space `X` by a pointed `ProperCone ℝ X` via
`x ≤ y ↔ y - x ∈ C`. -/
@[instance_reducible]
def conePartialOrder (C : ProperCone ℝ X) (hpoint : ∀ x : X, x ∈ C → -x ∈ C → x = 0) :
    PartialOrder X where
  le x y := y - x ∈ C
  lt x y := (y - x ∈ C) ∧ ¬ (x - y ∈ C)
  le_refl x := by simp
  le_trans x y z hxy hyz := by
    have hadd : (z - y) + (y - x) ∈ C := C.add_mem hyz hxy
    simpa [sub_add_sub_cancel] using hadd
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    have hneg : -(x - y) ∈ C := by simpa [neg_sub] using hxy
    exact sub_eq_zero.mp (hpoint (x - y) hyx hneg)

end ConePrimitives

namespace IsTraceTriple

section ConesAndProposition1

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The induced positive cone `C_m⁺ = {u | j_m u ∈ C⁺}` as a `ProperCone` on `B_m`. -/
def inducedCone {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (jm : B →L[ℝ] L) (C : ProperCone ℝ L) : ProperCone ℝ B :=
  C.comap jm

@[simp, grind =]
theorem mem_inducedCone_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (jm : B →L[ℝ] L) (C : ProperCone ℝ L) (u : B) :
    u ∈ inducedCone jm C ↔ jm u ∈ C :=
  Iff.rfl

/-- For a continuous injection `jm : B →L[ℝ] L`, if `C⁺` is pointed then `Cₘ⁺ = inducedCone jm C⁺`
is pointed as well. -/
theorem pointed_inducedCone {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (jm : B →L[ℝ] L) (hjm : Function.Injective jm) (C : ProperCone ℝ L)
    (hpoint : ∀ x : L, x ∈ C → -x ∈ C → x = 0) :
    ∀ u : B, u ∈ inducedCone jm C → -u ∈ inducedCone jm C → u = 0 := by
  intro u hu hnu
  have hjnu : -(jm u) ∈ C := by
    rw [← map_neg]
    exact hnu
  exact hjm ((hpoint (jm u) hu hjnu).trans (map_zero jm).symm)

/-- Unconditional inclusion `(precomp ℝ jm) '' D⁺ ⊆ Dₘ⁺`. -/
theorem image_precomp_strongDual_subset {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (jm : B →L[ℝ] L) (C : ProperCone ℝ L) :
    (ContinuousLinearMap.precomp ℝ jm : StrongDual ℝ L →L[ℝ] StrongDual ℝ B) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L)) ⊆
      (ProperCone.strongDual (inducedCone jm C) : Set (StrongDual ℝ B)) := by
  rintro _ ⟨l', hl', rfl⟩ u hu
  exact hl' hu

/-- **Proposition 1 (Section 3, generalized without needing cone density).** If `B` is reflexive
and `jm : B →L[ℝ] L` is a continuous linear map, then the norm closure of `(precomp ℝ jm) '' D⁺`
in `StrongDual ℝ B` equals `D_m⁺ = ProperCone.strongDual (inducedCone jm C)`. -/
theorem closure_image_precomp_strongDual {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hB : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    (jm : B →L[ℝ] L) (C : ProperCone ℝ L) :
    closure ((ContinuousLinearMap.precomp ℝ jm : StrongDual ℝ L →L[ℝ] StrongDual ℝ B) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L))) =
      (ProperCone.strongDual (inducedCone jm C) : Set (StrongDual ℝ B)) := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal (image_precomp_strongDual_subset jm C)
      (ProperCone.strongDual (inducedCone jm C)).isClosed
  · intro u' hu'
    by_contra hnot
    let Kcone : ProperCone ℝ (StrongDual ℝ B) :=
      ProperCone.map (ContinuousLinearMap.precomp ℝ jm : StrongDual ℝ L →L[ℝ] StrongDual ℝ B)
        (ProperCone.strongDual C)
    have hKcone : (Kcone : Set (StrongDual ℝ B)) =
        closure ((ContinuousLinearMap.precomp ℝ jm : StrongDual ℝ L →L[ℝ] StrongDual ℝ B) ''
          (ProperCone.strongDual C : Set (StrongDual ℝ L))) :=
      rfl
    have hnotK : u' ∉ Kcone := by
      intro hmem
      exact hnot (hKcone ▸ hmem)
    obtain ⟨Φ, hΦ_nonneg, hΦ_neg⟩ := Kcone.hyperplane_separation_point hnotK
    obtain ⟨u, hu⟩ := hB Φ
    have h_dual_L : ∀ l' ∈ ProperCone.strongDual C, 0 ≤ l' (jm u) := by
      intro l' hl'
      have hmem : ContinuousLinearMap.precomp ℝ jm l' ∈ Kcone := by
        rw [← SetLike.mem_coe, hKcone]
        exact subset_closure ⟨l', hl', rfl⟩
      have hpos := hΦ_nonneg _ hmem
      simpa [← hu, NormedSpace.dual_def] using hpos
    have hju_C : jm u ∈ C := by
      by_contra hnotC
      obtain ⟨l', hl'_nonneg, hl'_neg⟩ := C.hyperplane_separation_point hnotC
      have hl'_dual : l' ∈ ProperCone.strongDual C := fun x hx ↦ hl'_nonneg x hx
      have h0 := h_dual_L l' hl'_dual
      linarith
    have hu_Cm : u ∈ inducedCone jm C := hju_C
    have hu'_nonneg : 0 ≤ u' u := hu' hu_Cm
    have hu'_neg : u' u < 0 := by
      simpa [← hu, NormedSpace.dual_def] using hΦ_neg
    linarith

/-- Bipositivity of `precomp ℝ jm`: under density of `jm '' C_m⁺` in `C⁺`, a functional
`l' : StrongDual ℝ L` satisfies `precomp ℝ jm l' ∈ D_m⁺` if and only if `l' ∈ D⁺`. -/
theorem precomp_mem_strongDual_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (jm : B →L[ℝ] L) (C : ProperCone ℝ L)
    (hdense : closure (jm '' (inducedCone jm C : Set B)) = (C : Set L))
    (l' : StrongDual ℝ L) :
    ContinuousLinearMap.precomp ℝ jm l' ∈ ProperCone.strongDual (inducedCone jm C) ↔
      l' ∈ ProperCone.strongDual C := by
  constructor
  · intro hl' x hx
    have hxcl : x ∈ closure (jm '' (inducedCone jm C : Set B)) := hdense ▸ hx
    have hnonneg : IsClosed {y : L | 0 ≤ l' y} := isClosed_Ici.preimage l'.continuous
    have hsub : jm '' (inducedCone jm C : Set B) ⊆ {y : L | 0 ≤ l' y} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hl' hu
    exact closure_minimal hsub hnonneg hxcl
  · intro hl' u hu
    exact hl' hu

section TripleCones

variable [CompleteSpace L] {B₀ B₁ T : Type*}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- Compatibility `u ∈ C₀⁺ ↔ j u ∈ C₁⁺` since `j₁ (j u) = j₀ u`. -/
theorem j_mem_inducedCone_iff (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L) (v : B₀) :
    j v ∈ inducedCone j₁ C ↔ v ∈ inducedCone j₀ C := by
  simp [inducedCone, ht.j₁_j v]

/-- Specialization of Proposition 1 to `j₀ : B₀ →L[ℝ] L`. -/
theorem closure_image_precomp_j₀_strongDual (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L) :
    closure ((ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L))) =
      (ProperCone.strongDual (inducedCone j₀ C) : Set (StrongDual ℝ B₀)) :=
  closure_image_precomp_strongDual ht.reflexive_B₀ j₀ C

/-- Specialization of Proposition 1 to `j₁ : B₁ →L[ℝ] L`. -/
theorem closure_image_precomp_j₁_strongDual (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L) :
    closure ((ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L))) =
      (ProperCone.strongDual (inducedCone j₁ C) : Set (StrongDual ℝ B₁)) :=
  closure_image_precomp_strongDual ht.reflexive_B₁ j₁ C

/-- **Lemma 2 (Section 3).** When both `j₀ '' C₀⁺` and `j₁ '' C₁⁺` are dense in `C⁺`, the operator
`overlineOmega` preserves and reflects membership in the dual cones `D₀⁺` and `D₁⁺`. -/
theorem overlineOmega_mem_strongDual_iff (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (hdense₀ : closure (j₀ '' (inducedCone j₀ C : Set B₀)) = (C : Set L))
    (hdense₁ : closure (j₁ '' (inducedCone j₁ C : Set B₁)) = (C : Set L))
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ht.overlineOmega v' ∈ ProperCone.strongDual (inducedCone j₁ C) ↔
      v'.1 ∈ ProperCone.strongDual (inducedCone j₀ C) := by
  obtain ⟨l', hl'⟩ := v'.2
  have hv_eq : v' = ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩ := Subtype.ext hl'.symm
  rw [hv_eq, ht.overlineOmega_precomp_j₀]
  exact (precomp_mem_strongDual_iff j₁ C hdense₁ l').trans
    (precomp_mem_strongDual_iff j₀ C hdense₀ l').symm

/-- Image version of Lemma 2: `overlineOmega` sends `(precomp ℝ j₀) '' D⁺` onto
`(precomp ℝ j₁) '' D⁺`. -/
theorem image_overlineOmega_precomp_strongDual (ht : IsTraceTriple j₀ j₁ j γ₀)
    (C : ProperCone ℝ L) :
    (fun l' ↦ ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L)) =
      (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁) ''
        (ProperCone.strongDual C : Set (StrongDual ℝ L)) := by
  ext w'
  simp only [Set.mem_image, SetLike.mem_coe, ht.overlineOmega_precomp_j₀]

end TripleCones

end ConesAndProposition1

section OrderBoundsAndMinimax

variable {L B₀ B₁ T : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- The primal order interval set `{v' v | v : B₀, 0 ≤ v ∧ j v ≤ u}` in Lemma 3, Lemma 4, and
Proposition 5. -/
def primalOrderIntervalValues (_ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (v' : StrongDual ℝ B₀) (u : B₁) : Set ℝ :=
  {r : ℝ | ∃ v : B₀, v ∈ inducedCone j₀ C ∧ u - j v ∈ inducedCone j₁ C ∧ v' v = r}

/-- The primal order interval image is always nonempty when `u ∈ C₁⁺` (witnessed by `v = 0`). -/
theorem primalOrderIntervalValues_nonempty (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (v' : StrongDual ℝ B₀) {u : B₁} (hu : u ∈ inducedCone j₁ C) :
    (ht.primalOrderIntervalValues C v' u).Nonempty :=
  ⟨0, 0, (inducedCone j₀ C).zero_mem, by simpa using hu, map_zero v'⟩

/-- Pointwise inequality in **Lemma 3 (Section 3, amended)**: for `u ∈ C₁⁺`,
`v' : StrongDual ℝ B₀`, and any **positive** extension `w' ∈ (precomp ℝ j)⁻¹ {v'} ∩ D₁⁺`,
every `v ∈ B₀` with `0 ≤ v` and `j v ≤ u` satisfies `v' v ≤ w' u`. -/
theorem apply_le_of_mem_strongDual (_ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    {u : B₁} {v : B₀} (_hv : v ∈ inducedCone j₀ C) (hvu : u - j v ∈ inducedCone j₁ C)
    {v' : StrongDual ℝ B₀} {w' : StrongDual ℝ B₁}
    (hw'_dual : w' ∈ ProperCone.strongDual (inducedCone j₁ C))
    (hw'_res : ContinuousLinearMap.precomp ℝ j w' = v') :
    v' v ≤ w' u := by
  have hnonneg : 0 ≤ w' (u - j v) := hw'_dual hvu
  have hres : w' (j v) = v' v := by
    rw [← hw'_res]
    rfl
  rw [map_sub, hres] at hnonneg
  linarith

/-- Consequently `primalOrderIntervalValues C v' u` is bounded above whenever `v'` admits a positive
extension `w' ∈ D₁⁺`. -/
theorem bddAbove_primalOrderIntervalValues (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    {u : B₁} {v' : StrongDual ℝ B₀} {w' : StrongDual ℝ B₁}
    (hw'_dual : w' ∈ ProperCone.strongDual (inducedCone j₁ C))
    (hw'_res : ContinuousLinearMap.precomp ℝ j w' = v') :
    BddAbove (ht.primalOrderIntervalValues C v' u) := by
  refine ⟨w' u, ?_⟩
  rintro r ⟨v, hv, hvu, rfl⟩
  exact ht.apply_le_of_mem_strongDual C hv hvu hw'_dual hw'_res

/-- **Lemma 3 (Section 3, amended).** For `u ∈ C₁⁺`, `v' ∈ precomp ℝ j '' D₁⁺`, and every
positive preimage `w' ∈ (precomp ℝ j)⁻¹ {v'} ∩ D₁⁺`,
`sSup {v' v | 0 ≤ v ∧ j v ≤ u} ≤ w' u`. -/
theorem sSup_dual_le_of_mem_strongDual (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    {u : B₁} (hu : u ∈ inducedCone j₁ C) {v' : StrongDual ℝ B₀}
    {w' : StrongDual ℝ B₁} (hw'_dual : w' ∈ ProperCone.strongDual (inducedCone j₁ C))
    (hw'_res : ContinuousLinearMap.precomp ℝ j w' = v') :
    sSup (ht.primalOrderIntervalValues C v' u) ≤ w' u :=
  csSup_le (ht.primalOrderIntervalValues_nonempty C v' hu) fun _ ⟨_, hv, hvu, hr⟩ ↦
    hr ▸ ht.apply_le_of_mem_strongDual C hv hvu hw'_dual hw'_res

/-- Downward approximation from below: for every `u ∈ C₁⁺`, there exists a sequence `v_n ∈ C₀⁺`
satisfying `j v_n ≤ u` (`u - j v_n ∈ C₁⁺`) and `j₀ v_n → j₁ u` in `L`. -/
def HasDownwardApproximation (_ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L) : Prop :=
  ∀ u : B₁, u ∈ inducedCone j₁ C →
    ∃ v : ℕ → B₀, (∀ n, v n ∈ inducedCone j₀ C) ∧
      (∀ n, u - j (v n) ∈ inducedCone j₁ C) ∧
      Tendsto (fun n ↦ j₀ (v n)) atTop (𝓝 (j₁ u))

/-- **Lemma 4 (Section 3, amended).** Under `HasDownwardApproximation ht C`, for every `u ∈ C₁⁺`
and every `v' = precomp ℝ j₀ l'` with `l' ∈ D⁺`,
`ht.overlineOmega v' u = sSup {v'.1 v | 0 ≤ v ∧ j v ≤ u}`. -/
theorem overlineOmega_apply_eq_sSup (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (hdown : ht.HasDownwardApproximation C)
    {u : B₁} (hu : u ∈ inducedCone j₁ C)
    {l' : StrongDual ℝ L} (hl' : l' ∈ ProperCone.strongDual C) :
    let v' : LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
      ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩
    ht.overlineOmega v' u = sSup (ht.primalOrderIntervalValues C v'.1 u) := by
  intro v'
  have hw'_dual : ht.overlineOmega v' ∈ ProperCone.strongDual (inducedCone j₁ C) := by
    rw [show v' = ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩ from rfl,
      ht.overlineOmega_precomp_j₀]
    exact fun x hx ↦ hl' hx
  have hw'_res : ContinuousLinearMap.precomp ℝ j (ht.overlineOmega v') = v'.1 :=
    ht.precomp_j_overlineOmega v'
  refine le_antisymm ?_ (ht.sSup_dual_le_of_mem_strongDual C hu hw'_dual hw'_res)
  obtain ⟨seq, hseq_nonneg, hseq_le, hseq_tend⟩ := hdown u hu
  have hval_tend : Tendsto (fun n ↦ v'.1 (seq n)) atTop (𝓝 (ht.overlineOmega v' u)) := by
    have heq : (fun n ↦ v'.1 (seq n)) = fun n ↦ l' (j₀ (seq n)) := rfl
    have hlim : l' (j₁ u) = ht.overlineOmega v' u := by
      have hv_omega : ht.overlineOmega v' = ContinuousLinearMap.precomp ℝ j₁ l' :=
        ht.overlineOmega_precomp_j₀ l'
      rw [hv_omega]
      rfl
    rw [heq, ← hlim]
    exact (l'.continuous.tendsto (j₁ u)).comp hseq_tend
  have hbdd : BddAbove (ht.primalOrderIntervalValues C v'.1 u) :=
    ht.bddAbove_primalOrderIntervalValues C hw'_dual hw'_res
  refine le_of_tendsto hval_tend (Eventually.of_forall fun n ↦ ?_)
  exact le_csSup hbdd ⟨seq n, hseq_nonneg n, hseq_le n, rfl⟩

/-- The dual candidate set `{w' u | w' ∈ (precomp ℝ j)⁻¹ {v'} ∩ D₁⁺}` in Proposition 5. -/
def dualPreimageValues (_ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (v' : StrongDual ℝ B₀) (u : B₁) : Set ℝ :=
  {r : ℝ | ∃ w' : StrongDual ℝ B₁,
    w' ∈ ProperCone.strongDual (inducedCone j₁ C) ∧
      ContinuousLinearMap.precomp ℝ j w' = v' ∧ w' u = r}

/-- **Proposition 5 (Section 3, amended).** Under `HasDownwardApproximation ht C`, for every
`u ∈ C₁⁺` and `v' = precomp ℝ j₀ l'` with `l' ∈ D⁺`,
`ht.overlineOmega v' u = sSup {v'.1 v | 0 ≤ v ∧ j v ≤ u}` and this equals
`sInf {w' u | w' ∈ (precomp ℝ j)⁻¹ {v'.1} ∩ D₁⁺}`. -/
theorem overlineOmega_apply_eq_sSup_eq_sInf (ht : IsTraceTriple j₀ j₁ j γ₀) (C : ProperCone ℝ L)
    (hdown : ht.HasDownwardApproximation C)
    {u : B₁} (hu : u ∈ inducedCone j₁ C)
    {l' : StrongDual ℝ L} (hl' : l' ∈ ProperCone.strongDual C) :
    let v' : LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
      ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩
    ht.overlineOmega v' u = sSup (ht.primalOrderIntervalValues C v'.1 u) ∧
      sSup (ht.primalOrderIntervalValues C v'.1 u) = sInf (ht.dualPreimageValues C v'.1 u) := by
  intro v'
  have hsup := ht.overlineOmega_apply_eq_sSup C hdown hu hl'
  refine ⟨hsup, ?_⟩
  have hw'_dual : ht.overlineOmega v' ∈ ProperCone.strongDual (inducedCone j₁ C) := by
    rw [show v' = ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩ from rfl,
      ht.overlineOmega_precomp_j₀]
    exact fun x hx ↦ hl' hx
  have hw'_res : ContinuousLinearMap.precomp ℝ j (ht.overlineOmega v') = v'.1 :=
    ht.precomp_j_overlineOmega v'
  have hne : (ht.dualPreimageValues C v'.1 u).Nonempty :=
    ⟨ht.overlineOmega v' u, ht.overlineOmega v', hw'_dual, hw'_res, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨w', hw'_d, hw'_r, rfl⟩
    exact ht.sSup_dual_le_of_mem_strongDual C hu hw'_d hw'_r
  · rw [← hsup]
    exact csInf_le ⟨sSup (ht.primalOrderIntervalValues C v'.1 u), fun r ⟨w', hw'_d, hw'_r, hr⟩ ↦
      hr ▸ ht.sSup_dual_le_of_mem_strongDual C hu hw'_d hw'_r⟩
      ⟨ht.overlineOmega v', hw'_dual, hw'_res, rfl⟩

end OrderBoundsAndMinimax

section BanachLatticeIdealDeduction

variable {L B₀ B₁ T : Type*}
  [NormedAddCommGroup L] [Lattice L] [IsOrderedAddMonoid L] [NormedSpace ℝ L] [CompleteSpace L]
  [HasSolidNorm L] [PosSMulMono ℝ L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- **Order-ideal justification of Lemma 4.** When `L` is a real Banach lattice, `j₀ '' C₀⁺` is
dense in `C⁺ = ProperCone.positive ℝ L`, and the lattice truncation `(j₁ u) ⊓ (j₀ v)` lifts to
`B₀` for all `u ∈ C₁⁺` and `v ∈ C₀⁺` (which holds automatically when `j₁ (B₁)` is a vector
sublattice of `L` and `j₀ (B₀)` is an order ideal of `j₁ (B₁)`),
`HasDownwardApproximation ht (ProperCone.positive ℝ L)` holds. -/
theorem hasDownwardApproximation_of_isOrderIdeal (ht : IsTraceTriple j₀ j₁ j γ₀)
    (hdense₀ : closure (j₀ '' (inducedCone j₀ (ProperCone.positive ℝ L) : Set B₀)) =
      (ProperCone.positive ℝ L : Set L))
    (hinf_mem : ∀ (u : B₁) (v : B₀), j₁ u ∈ ProperCone.positive ℝ L →
      j₀ v ∈ ProperCone.positive ℝ L →
      ∃ w : B₀, j₀ w = (j₁ u) ⊓ (j₀ v)) :
    ht.HasDownwardApproximation (ProperCone.positive ℝ L) := by
  intro u hu
  have hju_pos : (0 : L) ≤ j₁ u := hu
  have hju_cl : j₁ u ∈ closure (j₀ '' (inducedCone j₀ (ProperCone.positive ℝ L) : Set B₀)) :=
    hdense₀ ▸ hju_pos
  have hex : ∀ n : ℕ, ∃ v : B₀, v ∈ inducedCone j₀ (ProperCone.positive ℝ L) ∧
      u - j v ∈ inducedCone j₁ (ProperCone.positive ℝ L) ∧
      dist (j₀ v) (j₁ u) < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨y, ⟨v₀, hv₀, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hju_cl _ hpos
    rw [dist_comm] at hdist
    obtain ⟨w, hw⟩ := hinf_mem u v₀ hu hv₀
    have hw_pos : (0 : L) ≤ j₀ w := hw ▸ le_inf hju_pos hv₀
    have hw_le_u : j₀ w ≤ j₁ u := hw ▸ inf_le_left
    have hw_sub_u : (0 : L) ≤ j₁ (u - j w) := by
      rw [map_sub, ht.j₁_j w, sub_nonneg]
      exact hw_le_u
    have hdist_w : dist (j₀ w) (j₁ u) ≤ dist (j₀ v₀) (j₁ u) := by
      rw [dist_eq_norm, dist_eq_norm, hw, inf_comm]
      have habs : |j₀ v₀ ⊓ j₁ u - j₁ u| ≤ |j₀ v₀ - j₁ u| := by
        simpa [inf_idem] using abs_inf_sub_inf_le_abs (j₀ v₀) (j₁ u) (j₁ u)
      exact HasSolidNorm.solid habs
    exact ⟨w, hw_pos, hw_sub_u, hdist_w.trans_lt hdist⟩
  choose seq h1 h2 hdist using hex
  refine ⟨seq, h1, h2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
  have h1d : ((N : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hN
  exact (hdist n).trans (hle.trans_lt h1d)

end BanachLatticeIdealDeduction

end IsTraceTriple

end Papers.arxiv_1605_06624
