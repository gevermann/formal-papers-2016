module

public import Papers.arxiv_1605_06624.DualScheme

/-!
# Abstract Green's Formula and Extensions to Ambient Spaces

This module formalizes Section 2 of Marc Atteia's *Green's formula and variational inequations*
(`arXiv:1605.06624v1`). Given a trace triple `ht : IsTraceTriple j₀ j₁ j γ₀` and a map
`G : B₁ → StrongDual ℝ B₁`, we define:

1. The domain `B_G = {u : B₁ | precomp ℝ j (G u) ∈ range (precomp ℝ j₀)}`.
2. Assuming surjectivity `hγ₀ : Function.Surjective γ₀` (amended from mere closedness of
   `range γ₀` in the source so `precomp ℝ γ₀` has a well-defined inverse on `ker (precomp ℝ j)`),
   the generalized boundary operator
   `γ_G u = (ht.precompGamma₀Equiv hγ₀).symm ⟨G u - ω̄ (ρ (G u)), ...⟩` in `StrongDual ℝ T`,
   together with the linear boundary extraction map on `(precomp ℝ j)⁻¹'(range (precomp ℝ j₀))`.
3. The abstract Green's formula: for every `u ∈ domainBG` and `y : B₁`,
   `G u y = ω̄ (ρ (G u)) y + γ_G u (γ₀ y)`.
4. The extension through an injective continuous linear map `k : L →L[ℝ] E` into a reflexive
   Banach space `E`, yielding `l₀ = k ∘ j₀`, `l₁ = k ∘ j₁`, the restricted lift `overlineOmegaE`,
   the smaller domain `domainBGE ⊆ domainBG`, agreement of `overlineOmegaE` and `γ_GE` with
   `overlineOmega` and `γ_G` on `domainBGE`, and the extended Green's formula.
   We also record strong norm-density of `precomp ℝ k` when `L` is reflexive (since in general
   non-reflexive Banach spaces only weak-* density holds).

## Main declarations

- `Papers.arxiv_1605_06624.IsTraceTriple.domainBG`:
  `{u : B₁ | ρ (G u) ∈ range (precomp ℝ j₀)}`.
- `Papers.arxiv_1605_06624.IsTraceTriple.greenRemainderL`: the linear operator
  `w' ↦ (ht.precompGamma₀Equiv hγ₀).symm (w' - ω̄ (ρ w'))` on
  `(precomp ℝ j)⁻¹'(range (precomp ℝ j₀))` (Remark `(*)`).
- `Papers.arxiv_1605_06624.IsTraceTriple.gammaG`: the generalized Neumann boundary operator
  `γ_G u`.
- `Papers.arxiv_1605_06624.IsTraceTriple.greens_formula`: abstract Green's formula on `domainBG`.
- `Papers.arxiv_1605_06624.IsTraceTriple.overlineOmegaE`,
  `Papers.arxiv_1605_06624.IsTraceTriple.domainBGE`,
  `Papers.arxiv_1605_06624.IsTraceTriple.gammaGE`,
  `Papers.arxiv_1605_06624.IsTraceTriple.greens_formula_ext`:
  the `k : L →L[ℝ] E` extension and coincidence on `domainBGE`.

## Source correspondence

- `Green_s_formulas_and_variational_equations.tex` (`arXiv:1605.06624v1`) Section 2
  (lines 215–365): `domainBG`, `greenRemainderL`, `gammaG`, `greens_formula`,
  `domainBGE_subset_domainBG`, `overlineOmegaE`, `overlineOmegaE_eq_overlineOmega`, `gammaGE`,
  `gammaGE_eq_gammaG`, `greens_formula_ext`, `denseRange_precomp_k_of_injective_of_reflexive`.

## Formalization notes

- Section 2 (lines 251–253, 341–343) applies `(precomp ℝ γ₀)⁻¹` to `(I₁' - ω̄ ρ) G u`; this
  requires surjectivity of `γ₀` rather than merely closedness of `range γ₀`, made explicit via
  `hγ₀ : Function.Surjective γ₀`.
- Remark `(**)` (lines 266–267) references undefined symbols `χ₁, J₁`; Remark `(*)` (lines 260–264)
  and the Green's formula (lines 269–274) are formalized directly without those undefined symbols.
- Lines 318–321 state that `precomp ℝ k` has strongly dense range for arbitrary (possibly
  non-reflexive) Banach spaces; strong norm-density is proved under reflexivity of `L`.
-/

@[expose] public section

noncomputable section

open Function Set

namespace Papers.arxiv_1605_06624

namespace IsTraceTriple

section Section2

variable {L B₀ B₁ T : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- The domain `ℬ_G = {u : B₁ | ρ (G u) ∈ range (precomp ℝ j₀)}` on which Green's formula
holds for an operator `G : B₁ → StrongDual ℝ B₁`. -/
def domainBG (_ht : IsTraceTriple j₀ j₁ j γ₀) (G : B₁ → StrongDual ℝ B₁) : Set B₁ :=
  {u : B₁ | ContinuousLinearMap.precomp ℝ j (G u) ∈
    LinearMap.range
      (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap}

/-- Unfolding identity for `domainBG`. -/
theorem domainBG_def (ht : IsTraceTriple j₀ j₁ j γ₀) (G : B₁ → StrongDual ℝ B₁) :
    ht.domainBG G = {u : B₁ | ContinuousLinearMap.precomp ℝ j (G u) ∈
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap} :=
  rfl

/-- Membership characterization for `domainBG`. -/
@[simp, grind =]
theorem mem_domainBG_iff (ht : IsTraceTriple j₀ j₁ j γ₀) (G : B₁ → StrongDual ℝ B₁) (u : B₁) :
    u ∈ ht.domainBG G ↔
      ∃ l' : StrongDual ℝ L,
        ContinuousLinearMap.precomp ℝ j (G u) = ContinuousLinearMap.precomp ℝ j₀ l' := by
  simp [domainBG, eq_comm]

/-- For `u ∈ domainBG G`, the functional `G u - ω̄ (ρ (G u))` belongs to
`ker (precomp ℝ j) = range (precomp ℝ γ₀)`. -/
theorem sub_overlineOmega_precomp_j_mem_ker (ht : IsTraceTriple j₀ j₁ j γ₀)
    {G : B₁ → StrongDual ℝ B₁} {u : B₁} (hu : u ∈ ht.domainBG G) :
    G u - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u), hu⟩ ∈
      LinearMap.ker
        (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap := by
  rw [LinearMap.mem_ker]
  change ContinuousLinearMap.precomp ℝ j
    (G u - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u), hu⟩) = 0
  rw [map_sub, ht.precomp_j_overlineOmega, sub_self]

/-- The linear preimage subspace `{w' : StrongDual ℝ B₁ | ρ w' ∈ range (precomp ℝ j₀)}`. -/
def dualLiftPreimage (_ht : IsTraceTriple j₀ j₁ j γ₀) : Submodule ℝ (StrongDual ℝ B₁) :=
  (LinearMap.range
    (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap).comap
    (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap

@[simp, grind =]
theorem mem_dualLiftPreimage_iff (ht : IsTraceTriple j₀ j₁ j γ₀) (w' : StrongDual ℝ B₁) :
    w' ∈ ht.dualLiftPreimage ↔
      ContinuousLinearMap.precomp ℝ j w' ∈
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₀ :
            StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap :=
  Iff.rfl

/-- Any `w' ∈ dualLiftPreimage` satisfies `w' - ω̄ (ρ w') ∈ ker (precomp ℝ j)`. -/
theorem sub_overlineOmega_mem_ker_of_mem_dualLiftPreimage (ht : IsTraceTriple j₀ j₁ j γ₀)
    (w' : ht.dualLiftPreimage) :
    w'.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩ ∈
      LinearMap.ker
        (ContinuousLinearMap.precomp ℝ j : StrongDual ℝ B₁ →L[ℝ] StrongDual ℝ B₀).toLinearMap := by
  rw [LinearMap.mem_ker]
  change ContinuousLinearMap.precomp ℝ j
    (w'.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩) = 0
  rw [map_sub, ht.precomp_j_overlineOmega, sub_self]

/-- Remark `(*)`: the operator `(precomp ℝ γ₀)⁻¹ ∘ (I₁' - ω̄ ρ)` is a well-defined linear map on the
subspace `dualLiftPreimage = {w' | ρ w' ∈ range (precomp ℝ j₀)}`. -/
def greenRemainderL (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀) :
    ht.dualLiftPreimage →ₗ[ℝ] StrongDual ℝ T where
  toFun w' :=
    (ht.precompGamma₀Equiv hγ₀).symm
      ⟨w'.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩,
        ht.sub_overlineOmega_mem_ker_of_mem_dualLiftPreimage w'⟩
  map_add' w₁ w₂ := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change w₁.1 + w₂.1 -
        ht.overlineOmega
          ⟨ContinuousLinearMap.precomp ℝ j (w₁.1 + w₂.1), (w₁ + w₂).2⟩ =
      (w₁.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w₁.1, w₁.2⟩) +
        (w₂.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w₂.1, w₂.2⟩)
    have hρ :
        (⟨ContinuousLinearMap.precomp ℝ j (w₁.1 + w₂.1), (w₁ + w₂).2⟩ :
          LinearMap.range
            (ContinuousLinearMap.precomp ℝ j₀ :
              StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) =
        ⟨ContinuousLinearMap.precomp ℝ j w₁.1, w₁.2⟩ +
          ⟨ContinuousLinearMap.precomp ℝ j w₂.1, w₂.2⟩ :=
      Subtype.ext (map_add _ _ _)
    rw [hρ, map_add]
    abel
  map_smul' c w' := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply Subtype.ext
    change c • w'.1 -
        ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (c • w'.1), (c • w').2⟩ =
      c • (w'.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩)
    have hρ :
        (⟨ContinuousLinearMap.precomp ℝ j (c • w'.1), (c • w').2⟩ :
          LinearMap.range
            (ContinuousLinearMap.precomp ℝ j₀ :
              StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap) =
        c • ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩ :=
      Subtype.ext (map_smul _ _ _)
    rw [hρ, map_smul, smul_sub]

/-- Applying `precomp ℝ γ₀` to `greenRemainderL` recovers `w' - ω̄ (ρ w')`. -/
theorem precomp_gamma₀_greenRemainderL (ht : IsTraceTriple j₀ j₁ j γ₀)
    (hγ₀ : Function.Surjective γ₀) (w' : ht.dualLiftPreimage) :
    ContinuousLinearMap.precomp ℝ γ₀ (ht.greenRemainderL hγ₀ w') =
      w'.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j w'.1, w'.2⟩ :=
  ht.precomp_gamma₀_precompGamma₀Equiv_symm hγ₀ _

/-- The generalized boundary operator `γ_G u = (precomp ℝ γ₀)⁻¹ (G u - ω̄ (ρ (G u)))` defined for
any `u ∈ domainBG G` (with `γ₀` surjective onto `T`). -/
def gammaG (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBG G) : StrongDual ℝ T :=
  ht.greenRemainderL hγ₀ ⟨G u.1, u.2⟩

/-- Explicit definition of `gammaG` in terms of `greenRemainderL`. -/
theorem gammaG_def (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBG G) :
    ht.gammaG hγ₀ G u = ht.greenRemainderL hγ₀ ⟨G u.1, u.2⟩ :=
  rfl

/-- Applying `precomp ℝ γ₀` to `gammaG` recovers `G u - ω̄ (ρ (G u))`. -/
theorem precomp_gamma₀_gammaG (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBG G) :
    ContinuousLinearMap.precomp ℝ γ₀ (ht.gammaG hγ₀ G u) =
      G u.1 - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ :=
  ht.precomp_gamma₀_greenRemainderL hγ₀ ⟨G u.1, u.2⟩

/-- **Abstract Green's Formula (Section 2).** For every `u ∈ domainBG G` and every `y : B₁`,
`G u y = ω̄ (ρ (G u)) y + γ_G u (γ₀ y)`. -/
theorem greens_formula (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBG G) (y : B₁) :
    G u.1 y =
      ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ y +
        ht.gammaG hγ₀ G u (γ₀ y) := by
  have h := DFunLike.congr_fun (ht.precomp_gamma₀_gammaG hγ₀ G u) y
  change ht.gammaG hγ₀ G u (γ₀ y) =
    G u.1 y - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ y at h
  linarith

/-- Uniqueness of the boundary pairing term in Green's formula when `γ₀` is surjective. -/
theorem eq_gammaG_of_greens_formula (ht : IsTraceTriple j₀ j₁ j γ₀)
    (hγ₀ : Function.Surjective γ₀) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBG G)
    (z' : StrongDual ℝ T)
    (hz : ∀ y : B₁,
      G u.1 y = ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ y + z' (γ₀ y)) :
    z' = ht.gammaG hγ₀ G u := by
  apply ht.injective_precomp_gamma₀ hγ₀
  rw [ht.precomp_gamma₀_gammaG]
  ext y
  have hy := hz y
  change z' (γ₀ y) =
    G u.1 y - ht.overlineOmega ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ y
  linarith

/-- When `G` is a linear map `(G : B₁ →ₗ[ℝ] StrongDual ℝ B₁)`, `gammaG` is additive on
elements in `domainBG`. -/
theorem gammaG_add (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ →ₗ[ℝ] StrongDual ℝ B₁) {u₁ u₂ : B₁}
    (hu₁ : u₁ ∈ ht.domainBG G) (hu₂ : u₂ ∈ ht.domainBG G) :
    ht.gammaG hγ₀ G ⟨u₁ + u₂, by
      change ContinuousLinearMap.precomp ℝ j (G (u₁ + u₂)) ∈
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap
      rw [map_add, map_add]
      exact Submodule.add_mem _ hu₁ hu₂⟩ =
      ht.gammaG hγ₀ G ⟨u₁, hu₁⟩ + ht.gammaG hγ₀ G ⟨u₂, hu₂⟩ := by
  have hu₁₂ : u₁ + u₂ ∈ ht.domainBG G := by
    change ContinuousLinearMap.precomp ℝ j (G (u₁ + u₂)) ∈
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap
    rw [map_add, map_add]
    exact Submodule.add_mem _ hu₁ hu₂
  have hadd : (⟨G (u₁ + u₂), hu₁₂⟩ : ht.dualLiftPreimage) =
      ⟨G u₁, hu₁⟩ + ⟨G u₂, hu₂⟩ :=
    Subtype.ext (map_add G u₁ u₂)
  rw [gammaG_def, hadd, map_add]
  rfl

/-- Scalar homogeneity of `gammaG` for a linear operator `G`. -/
theorem gammaG_smul (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (G : B₁ →ₗ[ℝ] StrongDual ℝ B₁) (c : ℝ) {u : B₁} (hu : u ∈ ht.domainBG G) :
    ht.gammaG hγ₀ G ⟨c • u, by
      change ContinuousLinearMap.precomp ℝ j (G (c • u)) ∈
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ c hu⟩ =
      c • ht.gammaG hγ₀ G ⟨u, hu⟩ := by
  have hcu : c • u ∈ ht.domainBG G := by
    change ContinuousLinearMap.precomp ℝ j (G (c • u)) ∈
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ : StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ c hu
  have hsmul : (⟨G (c • u), hcu⟩ : ht.dualLiftPreimage) = c • ⟨G u, hu⟩ :=
    Subtype.ext (map_smul G c u)
  rw [gammaG_def, hsmul, map_smul]
  rfl

end Section2

section ExtensionToAmbientSpace

variable {L B₀ B₁ T E : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {j₀ : B₀ →L[ℝ] L} {j₁ : B₁ →L[ℝ] L} {j : B₀ →L[ℝ] B₁} {γ₀ : B₁ →L[ℝ] T}

/-- The composite map `l₀ = k ∘ j₀ : B₀ →L[ℝ] E`. -/
def l₀Map (k : L →L[ℝ] E) (j₀ : B₀ →L[ℝ] L) : B₀ →L[ℝ] E := k.comp j₀

/-- The composite map `l₁ = k ∘ j₁ : B₁ →L[ℝ] E`. -/
def l₁Map (k : L →L[ℝ] E) (j₁ : B₁ →L[ℝ] L) : B₁ →L[ℝ] E := k.comp j₁

section WithTriple

variable [CompleteSpace L] [CompleteSpace B₀] [CompleteSpace B₁] [CompleteSpace T]

/-- Compatibility `l₁ ∘ j = l₀`. -/
theorem l₁Map_comp_j (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E) :
    (l₁Map k j₁).comp j = l₀Map k j₀ := by
  ext v
  simp [l₁Map, l₀Map, ht.j₁_j v]

/-- Transpose factorization `precomp ℝ j ∘ precomp ℝ l₁ = precomp ℝ l₀`. -/
theorem precomp_j_precomp_l₁ (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (e' : StrongDual ℝ E) :
    ContinuousLinearMap.precomp ℝ j (ContinuousLinearMap.precomp ℝ (l₁Map k j₁) e') =
      ContinuousLinearMap.precomp ℝ (l₀Map k j₀) e' := by
  ext v
  simp [l₁Map, l₀Map, ht.j₁_j v]

end WithTriple

/-- Factoring `precomp ℝ l₀` through `precomp ℝ j₀ ∘ precomp ℝ k`. -/
@[simp]
theorem precomp_l₀_eq (k : L →L[ℝ] E) (j₀ : B₀ →L[ℝ] L) (e' : StrongDual ℝ E) :
    ContinuousLinearMap.precomp ℝ (l₀Map k j₀) e' =
      ContinuousLinearMap.precomp ℝ j₀ (ContinuousLinearMap.precomp ℝ k e') :=
  rfl

/-- Factoring `precomp ℝ l₁` through `precomp ℝ j₁ ∘ precomp ℝ k`. -/
@[simp]
theorem precomp_l₁_eq (k : L →L[ℝ] E) (j₁ : B₁ →L[ℝ] L) (e' : StrongDual ℝ E) :
    ContinuousLinearMap.precomp ℝ (l₁Map k j₁) e' =
      ContinuousLinearMap.precomp ℝ j₁ (ContinuousLinearMap.precomp ℝ k e') :=
  rfl

/-- When `k : L →L[ℝ] E` is injective and `L` is reflexive, `precomp ℝ k` has strongly dense
range in `StrongDual ℝ L` (as stated on lines 318–321 for reflexive spaces; for non-reflexive
spaces only weak-* density holds in general). -/
theorem denseRange_precomp_k_of_injective_of_reflexive
    [CompleteSpace L] [CompleteSpace B₀] [CompleteSpace B₁] [CompleteSpace T]
    (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E) (hk : Function.Injective k) :
    DenseRange (ContinuousLinearMap.precomp ℝ k : StrongDual ℝ E →L[ℝ] StrongDual ℝ L) :=
  denseRange_precomp_of_injective_of_reflexive ht.reflexive_L hk

/-- When `k : L →L[ℝ] E` has dense range, `precomp ℝ k` is injective. -/
theorem injective_precomp_k_of_denseRange (k : L →L[ℝ] E) (hk : DenseRange k) :
    Function.Injective
      (ContinuousLinearMap.precomp ℝ k : StrongDual ℝ E →L[ℝ] StrongDual ℝ L) :=
  injective_precomp_of_denseRange hk

/-- Inclusion of ranges `range (precomp ℝ l₀) ≤ range (precomp ℝ j₀)`. -/
theorem range_precomp_l₀_le (k : L →L[ℝ] E) (j₀ : B₀ →L[ℝ] L) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
          StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap ≤
      LinearMap.range
        (ContinuousLinearMap.precomp ℝ j₀ :
          StrongDual ℝ L →L[ℝ] StrongDual ℝ B₀).toLinearMap := by
  rintro _ ⟨e', rfl⟩
  exact ⟨ContinuousLinearMap.precomp ℝ k e', rfl⟩

section TripleExt

variable [CompleteSpace L] [CompleteSpace B₀] [CompleteSpace B₁] [CompleteSpace T]

/-- The extended domain `ℬ_{G, E} = {u : B₁ | ρ (G u) ∈ range (precomp ℝ l₀)}`. -/
def domainBGE (_ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) :
    Set B₁ :=
  {u : B₁ | ContinuousLinearMap.precomp ℝ j (G u) ∈
    LinearMap.range
      (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
        StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap}

/-- Unfolding identity for `domainBGE`. -/
theorem domainBGE_def (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (G : B₁ → StrongDual ℝ B₁) :
    ht.domainBGE k G =
      {u : B₁ | ContinuousLinearMap.precomp ℝ j (G u) ∈
        LinearMap.range
          (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
            StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap} :=
  rfl

/-- Inclusion `ℬ_{G, E} ⊆ ℬ_G`. -/
theorem domainBGE_subset_domainBG (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (G : B₁ → StrongDual ℝ B₁) :
    ht.domainBGE k G ⊆ ht.domainBG G := fun _ hu ↦
  range_precomp_l₀_le k j₀ hu

/-- The linear lift `overlineOmegaE : range (precomp ℝ l₀) →ₗ[ℝ] StrongDual ℝ B₁` restricting
`overlineOmega` to `range (precomp ℝ l₀)`. -/
def overlineOmegaE (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E) :
    LinearMap.range
        (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
          StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap →ₗ[ℝ]
      StrongDual ℝ B₁ :=
  ht.overlineOmega.comp (Submodule.inclusion (range_precomp_l₀_le k j₀))

/-- Unfolding identity for `overlineOmegaE`. -/
theorem overlineOmegaE_def (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E) :
    ht.overlineOmegaE k =
      ht.overlineOmega.comp (Submodule.inclusion (range_precomp_l₀_le k j₀)) :=
  rfl

/-- `overlineOmegaE` coincides with `overlineOmega` via the range inclusion
`range (precomp ℝ l₀) ≤ range (precomp ℝ j₀)`. -/
@[simp]
theorem overlineOmegaE_eq_overlineOmega (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
        StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ht.overlineOmegaE k v' = ht.overlineOmega ⟨v'.1, range_precomp_l₀_le k j₀ v'.2⟩ :=
  rfl

/-- On `precomp ℝ l₀ e'`, `overlineOmegaE` evaluates to `precomp ℝ l₁ e'`. -/
theorem overlineOmegaE_precomp_l₀ (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (e' : StrongDual ℝ E) :
    ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ (l₀Map k j₀) e', e', rfl⟩ =
      ContinuousLinearMap.precomp ℝ (l₁Map k j₁) e' := by
  rw [overlineOmegaE_eq_overlineOmega]
  exact ht.overlineOmega_precomp_j₀ (ContinuousLinearMap.precomp ℝ k e')

/-- `ρ = precomp ℝ j` is a left inverse to `overlineOmegaE`. -/
theorem precomp_j_overlineOmegaE (ht : IsTraceTriple j₀ j₁ j γ₀) (k : L →L[ℝ] E)
    (v' : LinearMap.range
      (ContinuousLinearMap.precomp ℝ (l₀Map k j₀) :
        StrongDual ℝ E →L[ℝ] StrongDual ℝ B₀).toLinearMap) :
    ContinuousLinearMap.precomp ℝ j (ht.overlineOmegaE k v') = v'.1 :=
  ht.precomp_j_overlineOmega ⟨v'.1, range_precomp_l₀_le k j₀ v'.2⟩

/-- The extended generalized boundary operator `γ_{G, E}` on `domainBGE`. -/
def gammaGE (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBGE k G) : StrongDual ℝ T :=
  (ht.precompGamma₀Equiv hγ₀).symm
    ⟨G u.1 - ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩, by
      rw [LinearMap.mem_ker]
      change ContinuousLinearMap.precomp ℝ j
        (G u.1 - ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩) = 0
      rw [map_sub, ht.precomp_j_overlineOmegaE, sub_self]⟩

/-- Unfolding identity for `gammaGE`. -/
theorem gammaGE_def (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBGE k G) :
    ht.gammaGE hγ₀ k G u =
      (ht.precompGamma₀Equiv hγ₀).symm
        ⟨G u.1 - ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩, by
          rw [LinearMap.mem_ker]
          change ContinuousLinearMap.precomp ℝ j
            (G u.1 - ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩) = 0
          rw [map_sub, ht.precomp_j_overlineOmegaE, sub_self]⟩ :=
  rfl

/-- `gammaGE` is the restriction of `gammaG` from `domainBG G` to `domainBGE k G`. -/
@[simp]
theorem gammaGE_eq_gammaG (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBGE k G) :
    ht.gammaGE hγ₀ k G u = ht.gammaG hγ₀ G ⟨u.1, ht.domainBGE_subset_domainBG k G u.2⟩ :=
  rfl

/-- Applying `precomp ℝ γ₀` to `gammaGE` recovers `G u - overlineOmegaE k (ρ (G u))`. -/
theorem precomp_gamma₀_gammaGE (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBGE k G) :
    ContinuousLinearMap.precomp ℝ γ₀ (ht.gammaGE hγ₀ k G u) =
      G u.1 - ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ :=
  ht.precomp_gamma₀_precompGamma₀Equiv_symm hγ₀ _

/-- **Extended Abstract Green's Formula (Section 2).** For every `u ∈ domainBGE k G` and `y : B₁`,
`G u y = overlineOmegaE k (ρ (G u)) y + γ_{G, E} u (γ₀ y)`. -/
theorem greens_formula_ext (ht : IsTraceTriple j₀ j₁ j γ₀) (hγ₀ : Function.Surjective γ₀)
    (k : L →L[ℝ] E) (G : B₁ → StrongDual ℝ B₁) (u : ht.domainBGE k G) (y : B₁) :
    G u.1 y =
      ht.overlineOmegaE k ⟨ContinuousLinearMap.precomp ℝ j (G u.1), u.2⟩ y +
        ht.gammaGE hγ₀ k G u (γ₀ y) :=
  ht.greens_formula hγ₀ G ⟨u.1, ht.domainBGE_subset_domainBG k G u.2⟩ y

end TripleExt

end ExtensionToAmbientSpace

end IsTraceTriple

end Papers.arxiv_1605_06624
