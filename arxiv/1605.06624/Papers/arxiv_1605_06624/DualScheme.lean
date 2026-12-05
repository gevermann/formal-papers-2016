module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Normed.Module.Annihilator
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Duality Framework and Trace Triples

This module formalizes Section 1 of Marc Atteia's *Green's formula and variational inequations*
(`arXiv:1605.06624v1`). Given reflexive real Banach spaces `L`, `B₀`, `B₁`, `T` equipped with
continuous linear injections `j₀ : B₀ →L[ℝ] L`, `j₁ : B₁ →L[ℝ] L`, an isometric inclusion
`j : B₀ →L[ℝ] B₁` with `j₁.comp j = j₀`, and a boundary trace `γ₀ : B₁ →L[ℝ] T` with closed
range satisfying `range j = ker γ₀`, we derive the dual scheme:

1. The transposes `precomp ℝ j₀` and `precomp ℝ j₁` are injective with norm-dense range in
   `StrongDual ℝ B₀` and `StrongDual ℝ B₁`, and satisfy `precomp ℝ j ∘ precomp ℝ j₁ = precomp ℝ j₀`.
2. By the closed-range theorem, `precomp ℝ j` and `precomp ℝ γ₀` have closed range, and
   `range (precomp ℝ γ₀) = ker (precomp ℝ j)`.
3. Under surjectivity of `γ₀` (amended from mere closedness of `range γ₀`), `precomp ℝ γ₀` is
   injective and induces a continuous linear equivalence onto `ker (precomp ℝ j)`.
4. Restricting `ρ = precomp ℝ j` to `range (precomp ℝ j₁)` yields a linear bijection onto
   `range (precomp ℝ j₀)`, whose inverse is `overlineOmega`.

## Main declarations

- `Papers.arxiv_1605_06624.IsTraceTriple`: reflexive Banach trace-triple hypotheses `(*)`, `(**)`,
  `(***)`.
- `Papers.arxiv_1605_06624.denseRange_precomp_of_injective_of_reflexive`: norm-dense range of the
  transpose of a continuous linear injection out of a reflexive space.
- `Papers.arxiv_1605_06624.IsTraceTriple.range_precomp_gamma₀_eq_ker_precomp_j`:
  `range (precomp ℝ γ₀) = ker (precomp ℝ j)`.
- `Papers.arxiv_1605_06624.IsTraceTriple.precompGamma₀Equiv`: continuous linear equivalence
  between `StrongDual ℝ T` and `ker (precomp ℝ j)` when `γ₀` is surjective.
- `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmegaEquiv`,
  `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmega`: the linear bijection `overlineOmega`
  from `range (precomp ℝ j₀)` onto `range (precomp ℝ j₁)` inverting `precomp ℝ j`.

## Source correspondence

- `Green_s_formulas_and_variational_equations.tex` (`arXiv:1605.06624v1`) Section 1
  (lines 52–148): `IsTraceTriple`, `injective_precomp_j₀`, `injective_precomp_j₁`,
  `denseRange_precomp_j₀`, `denseRange_precomp_j₁`, `isClosed_range_precomp_j`,
  `isClosed_range_precomp_gamma₀`, `range_precomp_gamma₀_eq_ker_precomp_j`,
  `injective_precomp_gamma₀`, `overlineOmegaEquiv`, `overlineOmega`.

## Formalization notes

- Section 1 (lines 90–92) states that `precomp ℝ γ₀` is injective from closedness of `range γ₀`
  alone; surjectivity of `γ₀` is required and made explicit on `injective_precomp_gamma₀` and
  `precompGamma₀Equiv`.
-/

@[expose] public section

noncomputable section

open Function Set

namespace Papers.arxiv_1605_06624

section TransposeHelpers

/-- If a continuous linear map `T : E →L[ℝ] F` has dense range, its Banach transpose
`ContinuousLinearMap.precomp ℝ T` is injective. -/
theorem injective_precomp_of_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : DenseRange T) :
    Function.Injective
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) :=
  fun f₁ f₂ hf ↦ ContinuousLinearMap.ext fun y ↦
    congrFun (hT.equalizer f₁.continuous f₂.continuous (funext fun x ↦ DFunLike.congr_fun hf x)) y

/-- If `T : E →L[ℝ] F` is an injective continuous linear map and `E` is reflexive, then its
Banach transpose `ContinuousLinearMap.precomp ℝ T` has norm-dense range in `StrongDual ℝ E`. -/
theorem denseRange_precomp_of_injective_of_reflexive {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E →L[ℝ] F} (hT : Function.Injective T) :
    DenseRange
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  let S : Submodule ℝ (StrongDual ℝ E) :=
    LinearMap.range
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).toLinearMap
  have hcoe : (S : Set (StrongDual ℝ E)) =
      Set.range (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
    ext f
    simp [S]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot,
    Submodule.eq_bot_iff]
  intro Φ hΦ
  obtain ⟨x, hx⟩ := hE Φ
  have hTx : ∀ g : StrongDual ℝ F, g (T x) = 0 := by
    intro g
    have hg := Submodule.mem_orthogonalBilin.mp hΦ (g.comp T) ⟨g, rfl⟩
    simpa [← hx, NormedSpace.dual_def] using hg
  have hTx0 : T x = T 0 :=
    ((SeparatingDual.eq_zero_iff_forall_dual_eq_zero (T x)).mpr hTx).trans (map_zero T).symm
  have hx0 : x = 0 := hT hTx0
  rw [← hx, hx0, map_zero]

end TransposeHelpers

/-- A reflexive Banach trace triple `(L, B₀, B₁, T)` with maps `(j₀, j₁, j, γ₀)` satisfying the
structural hypotheses `(*)`, `(**)`, and `(***)` of Section 1 of `arXiv:1605.06624v1`:
`j₀` and `j₁` are dense continuous injections into `L`, `j` is a linear isometric inclusion of `B₀`
into `B₁` with `j₁ ∘ j = j₀`, and `γ₀ : B₁ →L[ℝ] T` has closed range with `range j = ker γ₀`. -/
class IsTraceTriple {L B₀ B₁ T : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (j₀ : B₀ →L[ℝ] L) (j₁ : B₁ →L[ℝ] L) (j : B₀ →L[ℝ] B₁) (γ₀ : B₁ →L[ℝ] T) : Prop where
  /-- `L` is reflexive. -/
  reflexive_L : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ L)
  /-- `B₀` is reflexive. -/
  reflexive_B₀ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B₀)
  /-- `B₁` is reflexive. -/
  reflexive_B₁ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B₁)
  /-- `T` is reflexive. -/
  reflexive_T : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ T)
  /-- `j₀ : B₀ →L[ℝ] L` is injective. -/
  injective_j₀ : Function.Injective j₀
  /-- `j₀ : B₀ →L[ℝ] L` has dense range. -/
  denseRange_j₀ : DenseRange j₀
  /-- `j₁ : B₁ →L[ℝ] L` is injective. -/
  injective_j₁ : Function.Injective j₁
  /-- `j₁ : B₁ →L[ℝ] L` has dense range. -/
  denseRange_j₁ : DenseRange j₁
  /-- `j : B₀ →L[ℝ] B₁` embeds `B₀` isometrically into `B₁`. -/
  isometry_j : Isometry j
  /-- Compatibility `j₁ ∘ j = j₀`. -/
  comp_eq : j₁.comp j = j₀
  /-- `γ₀ : B₁ →L[ℝ] T` has closed range `Γ`. -/
  isClosed_range_gamma₀ : IsClosed (Set.range γ₀)
  /-- Exactness `Im j = ker γ₀`. -/
  range_j_eq_ker_gamma₀ : LinearMap.range j.toLinearMap = LinearMap.ker γ₀.toLinearMap

namespace IsTraceTriple

section BasicProperties

variable {L B₀ B₁ T : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- `j : B₀ →L[ℝ] B₁` is injective. -/
theorem injective_j (ht : IsTraceTriple j₀ j₁ j γ₀) : Function.Injective j :=
  ht.isometry_j.injective

/-- `j : B₀ →L[ℝ] B₁` has closed range in `B₁`. -/
theorem isClosed_range_j (ht : IsTraceTriple j₀ j₁ j γ₀) : IsClosed (Set.range j) :=
  ht.isometry_j.isClosedEmbedding.isClosed_range

/-- Compatibility `j₁ (j v) = j₀ v`. -/
theorem j₁_j (ht : IsTraceTriple j₀ j₁ j γ₀) (v : B₀) : j₁ (j v) = j₀ v :=
  DFunLike.congr_fun ht.comp_eq v

/-- `γ₀ (j v) = 0` for every `v : B₀`. -/
theorem gamma₀_j (ht : IsTraceTriple j₀ j₁ j γ₀) (v : B₀) : γ₀ (j v) = 0 := by
  have hmem : j v ∈ LinearMap.ker γ₀.toLinearMap := by
    rw [← ht.range_j_eq_ker_gamma₀]
    exact ⟨v, rfl⟩
  exact LinearMap.mem_ker.mp hmem

/-- Transpose factorization `precomp ℝ j ∘ precomp ℝ j₁ = precomp ℝ j₀`. -/
theorem precomp_j_comp_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).comp
        (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁) =
      ContinuousLinearMap.precomp ℝ j₀ :=
  ContinuousLinearMap.ext fun l' ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, ht.j₁_j v]

/-- Pointwise transpose factorization `precomp ℝ j (precomp ℝ j₁ l') = precomp ℝ j₀ l'`. -/
theorem precomp_j_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀) (l' : StrongDual ℝ L) :
    ContinuousLinearMap.precomp ℝ j (ContinuousLinearMap.precomp ℝ j₁ l') =
      ContinuousLinearMap.precomp ℝ j₀ l' :=
  DFunLike.congr_fun (precomp_j_comp_precomp_j₁ ht) l'

/-- `precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀` is injective. -/
theorem injective_precomp_j₀ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    Function.Injective
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀) :=
  injective_precomp_of_denseRange ht.denseRange_j₀

/-- `precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁` is injective. -/
theorem injective_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    Function.Injective
      (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁) :=
  injective_precomp_of_denseRange ht.denseRange_j₁

/-- `precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀` has norm-dense range. -/
theorem denseRange_precomp_j₀ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    DenseRange
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀) :=
  denseRange_precomp_of_injective_of_reflexive ht.reflexive_B₀ ht.injective_j₀

/-- `precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁` has norm-dense range. -/
theorem denseRange_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    DenseRange
      (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁) :=
  denseRange_precomp_of_injective_of_reflexive ht.reflexive_B₁ ht.injective_j₁

/-- The restriction map `ρ = precomp ℝ j` has closed range (indeed, it is surjective). -/
theorem isClosed_range_precomp_j (ht : IsTraceTriple j₀ j₁ j γ₀) :
    IsClosed
      (Set.range (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀)) := by
  have hcl : IsClosed ((ContinuousLinearMap.precomp ℝ j :
      StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).range : Set (StrongDual ℝ B₀)) :=
    ContinuousLinearMap.isClosed_range_precomp_of_isClosed_range j
      (by simpa [LinearMap.coe_range] using ht.isClosed_range_j)
  simpa [LinearMap.coe_range] using hcl

/-- `precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀` is surjective. -/
theorem surjective_precomp_j (ht : IsTraceTriple j₀ j₁ j γ₀) :
    Function.Surjective
      (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀) := by
  have hrange :
      (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).range = ⊤ := by
    rw [ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker j
      (by simpa [LinearMap.coe_range] using ht.isClosed_range_j)]
    have hker : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr ht.injective_j
    rw [hker, Submodule.orthogonalBilin_bot]
  intro v'
  have hv : v' ∈ (ContinuousLinearMap.precomp ℝ j :
      StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).range := hrange ▸ Submodule.mem_top
  exact hv

/-- By the closed-range theorem, `precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁` has
closed range. -/
theorem isClosed_range_precomp_gamma₀ (ht : IsTraceTriple j₀ j₁ j γ₀) :
    IsClosed
      (Set.range (ContinuousLinearMap.precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁)) := by
  have hcl : IsClosed ((ContinuousLinearMap.precomp ℝ γ₀ :
      StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁).range : Set (StrongDual ℝ B₁)) :=
    ContinuousLinearMap.isClosed_range_precomp_of_isClosed_range γ₀
      (by simpa [LinearMap.coe_range] using ht.isClosed_range_gamma₀)
  simpa [LinearMap.coe_range] using hcl

/-- Exact duality identity `Im(precomp ℝ γ₀) = ker(precomp ℝ j)`. -/
theorem range_precomp_gamma₀_eq_ker_precomp_j (ht : IsTraceTriple j₀ j₁ j γ₀) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁).toLinearMap =
      LinearMap.ker
        (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap := by
  rw [ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker γ₀
    (by simpa [LinearMap.coe_range] using ht.isClosed_range_gamma₀)]
  rw [ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range j]
  change (LinearMap.ker γ₀.toLinearMap).orthogonalBilin (topDualPairing ℝ B₁).flip =
    (LinearMap.range j.toLinearMap).orthogonalBilin (topDualPairing ℝ B₁).flip
  rw [ht.range_j_eq_ker_gamma₀]

/-- Repaired injectivity of `precomp ℝ γ₀`: when `γ₀` is surjective onto `T`, its transpose
`precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁` is injective. -/
theorem injective_precomp_gamma₀ (_ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀) :
    Function.Injective
      (ContinuousLinearMap.precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁) :=
  injective_precomp_of_denseRange hγ₀.denseRange

/-- When `γ₀ : B₁ →L[ℝ] T` is surjective, `precomp ℝ γ₀` induces a continuous linear equivalence
between `StrongDual ℝ T` and the closed subspace `ker (precomp ℝ j) ≤ StrongDual ℝ B₁`. -/
def precompGamma₀Equiv (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀) :
    StrongDual ℝ T ≃L[ℝ]
      LinearMap.ker
        (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
  let K : Submodule ℝ (StrongDual ℝ B₁) :=
    LinearMap.ker
      (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap
  have hKclosed : IsClosed (K : Set (StrongDual ℝ B₁)) :=
    (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).isClosed_ker
  have : CompleteSpace K := hKclosed.completeSpace_coe
  let Tmap : StrongDual ℝ T →L[ℝ] K :=
    (ContinuousLinearMap.precomp ℝ γ₀ : StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁).codRestrict K
      fun z' ↦ by
        change ContinuousLinearMap.precomp ℝ γ₀ z' ∈
          LinearMap.ker
            (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap
        rw [← ht.range_precomp_gamma₀_eq_ker_precomp_j]
        exact ⟨z', rfl⟩
  ContinuousLinearEquiv.ofBijective Tmap
    (LinearMap.ker_eq_bot.mpr fun z₁ z₂ hz ↦
      ht.injective_precomp_gamma₀ hγ₀ (congrArg Subtype.val hz))
    (LinearMap.range_eq_top.mpr fun ⟨w', hw'⟩ ↦ by
      have hwK : w' ∈ LinearMap.range
          (ContinuousLinearMap.precomp ℝ γ₀ :
            StrongDual ℝ T →L[ℝ] StrongDual ℝ B₁).toLinearMap := by
        rw [ht.range_precomp_gamma₀_eq_ker_precomp_j]
        exact hw'
      obtain ⟨z', hz'⟩ := hwK
      exact ⟨z', Subtype.ext hz'⟩)

/-- Applying `precompGamma₀Equiv hγ₀` yields `precomp ℝ γ₀`. -/
@[simp]
theorem precompGamma₀Equiv_apply (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (z' : StrongDual ℝ T) :
    ((ht.precompGamma₀Equiv hγ₀ z' :
        LinearMap.ker
          (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
        StrongDual ℝ B₁) =
      ContinuousLinearMap.precomp ℝ γ₀ z' :=
  rfl

/-- Applying `precomp ℝ γ₀` to `(precompGamma₀Equiv hγ₀).symm w'` recovers `w'`. -/
theorem precomp_gamma₀_precompGamma₀Equiv_symm (ht : IsTraceTriple j₀ j₁ j γ₀)
    (hγ₀ : Function.Surjective γ₀)
    (w' : LinearMap.ker
      (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ContinuousLinearMap.precomp ℝ γ₀ ((ht.precompGamma₀Equiv hγ₀).symm w') = w'.1 :=
  congrArg Subtype.val ((ht.precompGamma₀Equiv hγ₀).apply_symm_apply w')

/-- `(precompGamma₀Equiv hγ₀).symm` recovers `z'` from `precomp ℝ γ₀ z'`. -/
theorem precompGamma₀Equiv_symm_precomp_gamma₀ (ht : IsTraceTriple j₀ j₁ j γ₀)
    (hγ₀ : Function.Surjective γ₀) (z' : StrongDual ℝ T)
    (hz' : ContinuousLinearMap.precomp ℝ γ₀ z' ∈
      LinearMap.ker
        (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    (ht.precompGamma₀Equiv hγ₀).symm ⟨ContinuousLinearMap.precomp ℝ γ₀ z', hz'⟩ = z' :=
  (ht.precompGamma₀Equiv hγ₀).symm_apply_apply z'

end BasicProperties

section OverlineOmega

variable {L B₀ B₁ T : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- Restriction of `ρ = precomp ℝ j` as a linear bijection from `range (precomp ℝ j₁)` onto
`range (precomp ℝ j₀)`. -/
def restrictPrecompJEquiv (ht : IsTraceTriple j₀ j₁ j γ₀) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap ≃ₗ[ℝ]
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
  let f :
      LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₁ :
            StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap →ₗ[ℝ]
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₀ :
            StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
    { toFun := fun w ↦
        ⟨ContinuousLinearMap.precomp ℝ j w.1, by
          obtain ⟨l', hl'⟩ := w.2
          refine ⟨l', ?_⟩
          change ContinuousLinearMap.precomp ℝ j₀ l' = ContinuousLinearMap.precomp ℝ j w.1
          change ContinuousLinearMap.precomp ℝ j₁ l' = w.1 at hl'
          rw [← hl', ht.precomp_j_precomp_j₁]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  LinearEquiv.ofBijective f
    ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h ↦ by
        obtain ⟨l₁', hl₁⟩ := hw₁
        obtain ⟨l₂', hl₂⟩ := hw₂
        change ContinuousLinearMap.precomp ℝ j₁ l₁' = w₁ at hl₁
        change ContinuousLinearMap.precomp ℝ j₁ l₂' = w₂ at hl₂
        have h12 : ContinuousLinearMap.precomp ℝ j₀ l₁' = ContinuousLinearMap.precomp ℝ j₀ l₂' := by
          have hw := congrArg Subtype.val h
          dsimp only [f] at hw
          change ContinuousLinearMap.precomp ℝ j w₁ = ContinuousLinearMap.precomp ℝ j w₂ at hw
          rw [← hl₁, ← hl₂, ht.precomp_j_precomp_j₁, ht.precomp_j_precomp_j₁] at hw
          exact hw
        have hl : l₁' = l₂' := ht.injective_precomp_j₀ h12
        exact Subtype.ext (hl₁.symm.trans (by rw [hl, hl₂])),
      fun ⟨v', l', hl'⟩ ↦
        ⟨⟨ContinuousLinearMap.precomp ℝ j₁ l', l', rfl⟩,
          Subtype.ext (by
            change ContinuousLinearMap.precomp ℝ j (ContinuousLinearMap.precomp ℝ j₁ l') = v'
            change ContinuousLinearMap.precomp ℝ j₀ l' = v' at hl'
            rw [ht.precomp_j_precomp_j₁, hl'])⟩⟩

@[simp]
theorem restrictPrecompJEquiv_apply (ht : IsTraceTriple j₀ j₁ j γ₀)
    (w : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap) :
    ((ht.restrictPrecompJEquiv w :
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
        StrongDual ℝ B₀) =
      ContinuousLinearMap.precomp ℝ j w.1 :=
  rfl

/-- The linear bijection `overlineOmegaEquiv : range (precomp ℝ j₀) ≃ₗ[ℝ] range (precomp ℝ j₁)`
inverting the restriction of `ρ = precomp ℝ j`. -/
def overlineOmegaEquiv (ht : IsTraceTriple j₀ j₁ j γ₀) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap ≃ₗ[ℝ]
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap :=
  ht.restrictPrecompJEquiv.symm

/-- The inverse lifting operator `overlineOmega : range (precomp ℝ j₀) →ₗ[ℝ] StrongDual ℝ B₁`
sending `precomp ℝ j₀ l'` to `precomp ℝ j₁ l'`. -/
def overlineOmega (ht : IsTraceTriple j₀ j₁ j γ₀) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap →ₗ[ℝ]
      StrongDual ℝ B₁ :=
  (LinearMap.range
    (ContinuousLinearMap.precomp ℝ j₁ :
      StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap).subtype.comp
    ht.overlineOmegaEquiv.toLinearMap

/-- Unfolding identity for `overlineOmega`. -/
theorem overlineOmega_def (ht : IsTraceTriple j₀ j₁ j γ₀) :
    ht.overlineOmega =
      (LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₁ :
          StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap).subtype.comp
        ht.overlineOmegaEquiv.toLinearMap :=
  rfl

/-- `overlineOmega` sends `precomp ℝ j₀ l'` to `precomp ℝ j₁ l'`. -/
theorem overlineOmega_precomp_j₀ (ht : IsTraceTriple j₀ j₁ j γ₀) (l' : StrongDual ℝ L) :
    ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩ =
      ContinuousLinearMap.precomp ℝ j₁ l' := by
  have heq :
      ht.overlineOmegaEquiv ⟨ContinuousLinearMap.precomp ℝ j₀ l', l', rfl⟩ =
        ⟨ContinuousLinearMap.precomp ℝ j₁ l', l', rfl⟩ := by
    rw [overlineOmegaEquiv, LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by
      rw [restrictPrecompJEquiv_apply]
      exact (ht.precomp_j_precomp_j₁ l').symm)
  exact congrArg Subtype.val heq

/-- `ρ = precomp ℝ j` is a left inverse to `overlineOmega`. -/
theorem precomp_j_overlineOmega (ht : IsTraceTriple j₀ j₁ j γ₀)
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ContinuousLinearMap.precomp ℝ j (ht.overlineOmega v') = v'.1 := by
  have h := congrArg Subtype.val (ht.restrictPrecompJEquiv.apply_symm_apply v')
  rwa [ht.restrictPrecompJEquiv_apply] at h

/-- `overlineOmega v'` lies in `range (precomp ℝ j₁)`. -/
theorem overlineOmega_mem_range_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀)
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ht.overlineOmega v' ∈
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap :=
  (ht.overlineOmegaEquiv v').2

/-- Uniqueness of `overlineOmega v'` in `range (precomp ℝ j₁)` with restriction `v'`. -/
theorem eq_overlineOmega_of_mem_range_precomp_j₁ (ht : IsTraceTriple j₀ j₁ j γ₀)
    {v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap}
    {w' : StrongDual ℝ B₁}
    (hw' : w' ∈
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap)
    (hρ : ContinuousLinearMap.precomp ℝ j w' = v'.1) :
    w' = ht.overlineOmega v' := by
  have h : (⟨w', hw'⟩ : LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₁ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₁).toLinearMap) =
      ht.overlineOmegaEquiv v' := by
    rw [overlineOmegaEquiv, eq_comm, LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [ht.restrictPrecompJEquiv_apply, hρ])
  exact congrArg Subtype.val h

/-- `overlineOmega` is injective. -/
theorem overlineOmega_injective (ht : IsTraceTriple j₀ j₁ j γ₀) :
    Function.Injective ht.overlineOmega :=
  Subtype.val_injective.comp ht.overlineOmegaEquiv.injective

end OverlineOmega

end IsTraceTriple

end Papers.arxiv_1605_06624
