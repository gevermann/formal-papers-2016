module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Papers.arxiv_1604_03063.Ambigraphs
public import Papers.arxiv_1604_03063.ChromaticSymmetric

/-!
# Abstract Generalized Chromatic Invariants and Vanishing Alternating Sums

This module formalizes Section 6.4 and Section 7 of Darij Grinberg, *Generalized Whitney formulas
for broken circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`), under standard Lean axioms:

- Definition 6.33: the abstract chromatic sum `genAmbiChrom G α` ($\Xi_G$) and monochromatic-set
  sum `genEqsSum B α` ($\pi_B$) valued in a Hausdorff topological `k`-module `M` for an arbitrary
  color type `Y` and subsum-summable family `α : (V → Y) → M`;
- Theorems 6.34–6.35 and Corollaries 6.36–6.37: generalized weighted broken-circuit, `𝔉`-free,
  no-broken-circuit, and unfiltered subset expansions of `genAmbiChrom G α`;
- Theorem 7.2 (`thm.dahwil.gen`): the Dahlberg–van Willigenburg vanishing alternating sum
  $\sum_{F \subseteq C \setminus \{e\}} (-1)^{|F|} \Xi_{G \setminus F} = 0$ for any circuit `C` of
  a finite ambigraph `G` and any singleton edgery `e ∈ C`;
- Theorem 7.1 (`thm.dahwil.graph`): specialization to the chromatic symmetric function `chromSym`
  and `chromSymFunc` (`TauCeti.SymmetricFunction k`) of a finite simple graph `G` via the
  coefficientwise (`WithPiTopology`) convergence bridge on `MvPowerSeries ℕ+ k`.

## Source correspondence

In `chromatic.tex` (Sections 6.4 and 7):

- Definition 6.33 (`def.genambichrom`, `chromatic.tex:11358–11383`): `genAmbiChrom`, `genEqsSum`.
- Theorem 6.34 (`thm.genambichromsym.empty`, `chromatic.tex:11406–11415`):
  `thm_genambichromsym_empty`.
- Theorem 6.35 (`thm.genambichromsym.varis`, `chromatic.tex:11417–11431`):
  `thm_genambichromsym_varis`.
- Corollary 6.36 (`cor.genambichromsym.K-free`, `chromatic.tex:11433–11445`):
  `cor_genambichromsym_K_free`.
- Corollary 6.37 (`cor.genambichromsym.NBC`, `chromatic.tex:11447–11458`):
  `cor_genambichromsym_NBC`.
- Theorem 7.1 (`thm.dahwil.graph`, `chromatic.tex:11698–11708`): `thm_dahwil_graph`,
  `thm_dahwil_graph_fromEdgeSet`, `thm_dahwil_graph_symmetricFunction`.
- Theorem 7.2 (`thm.dahwil.gen`, `chromatic.tex:11717–11729`): `thm_dahwil_gen`.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_1604_03063

/-! ### 1. Abstract Generalized Chromatic Invariants (Section 6.4) -/

/-- The abstract chromatic sum `Ξ_G = ∑_{f proper} α_f ∈ M` of an ambigraph `G` with respect to
a family `α : (V → Y) → M` in a topological additive monoid `M` (Definition 6.33 (a)). -/
noncomputable def genAmbiChrom {V E Y M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (G : Ambigraph V E) (α : (V → Y) → M) : M :=
  ∑' f : { f : V → Y // G.IsProperColoring f }, α f.1

/-- Unfolding lemma for `genAmbiChrom`. -/
theorem genAmbiChrom_def {V E Y M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (G : Ambigraph V E) (α : (V → Y) → M) :
    genAmbiChrom G α = ∑' f : { f : V → Y // G.IsProperColoring f }, α f.1 := by
  rfl

/-- The abstract monochromatic-edge sum `π_B = ∑_{B ⊆ eqs f} α_f ∈ M` attached to a set of edges
`B : Set (Sym2 V)` (Definition 6.33 (b)). -/
noncomputable def genEqsSum {V Y M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (B : Set (Sym2 V)) (α : (V → Y) → M) : M :=
  ∑' f : { f : V → Y // B ⊆ eqs f }, α f.1

/-- Unfolding lemma for `genEqsSum`. -/
theorem genEqsSum_def {V Y M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (B : Set (Sym2 V)) (α : (V → Y) → M) :
    genEqsSum B α = ∑' f : { f : V → Y // B ⊆ eqs f }, α f.1 := by
  rfl

/-- Theorem 6.35 (`thm.genambichromsym.varis`): generalized weighted broken-circuit expansion for
the abstract chromatic sum `Ξ_G` in any Hausdorff topological `k`-module `M`. -/
theorem thm_genambichromsym_varis {V E Y X k M : Type*} [Finite E] [LinearOrder X] [CommRing k]
    [AddCommGroup M] [Module k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [T2Space M] (G : Ambigraph V E) (α : (V → Y) → M)
    (hα : ∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1)) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    genAmbiChrom G α =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            genEqsSum (G.unionEdges F) α) := by
  classical
  let _ : Fintype (Set E) := Fintype.ofFinite _
  let w : Set E → k := fun F ↦
    (-1 : k) ^ F.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1
  let S_prop : Set (V → Y) := { f : V → Y | G.IsProperColoring f }
  let S_edge : Set E → Set (V → Y) := fun F ↦ { f : V → Y | G.unionEdges F ⊆ eqs f }
  have hhas_term : ∀ F : Set E,
      HasSum (fun f : V → Y ↦ w F • (S_edge F).indicator α f)
        (w F • genEqsSum (G.unionEdges F) α) := by
    intro F
    have hsub : HasSum (fun f : S_edge F ↦ α f.1) (genEqsSum (G.unionEdges F) α) :=
      (hα (S_edge F)).hasSum
    have hind : HasSum ((S_edge F).indicator α) (genEqsSum (G.unionEdges F) α) :=
      (hasSum_subtype_iff_indicator (s := S_edge F) (f := α)).mp hsub
    exact hind.const_smul (w F)
  have hhas_sum :
      HasSum (fun f : V → Y ↦ ∑ F : Set E, w F • (S_edge F).indicator α f)
        (∑ F : Set E, w F • genEqsSum (G.unionEdges F) α) :=
    hasSum_sum fun F _ ↦ hhas_term F
  have hpoint : ∀ f : V → Y,
      (∑ F : Set E, w F • (S_edge F).indicator α f) = S_prop.indicator α f := by
    intro f
    have hrew : ∀ F : Set E,
        w F • (S_edge F).indicator α f =
          (if F ⊆ G.eqsSet f then w F else 0) • α f := by
      intro F
      have hiff : f ∈ S_edge F ↔ F ⊆ G.eqsSet f := (lem_ambiEqs_union G f F).symm
      by_cases hF : F ⊆ G.eqsSet f
      · simp only [hF, ↓reduceIte, Set.indicator_of_mem (hiff.mpr hF)]
      · simp only [hF, ↓reduceIte, Set.indicator_of_notMem (fun h ↦ hF (hiff.mp h)),
          smul_zero, zero_smul]
    simp_rw [hrew, ← Finset.sum_smul]
    have hmoeb : (∑ F : Set E, if F ⊆ G.eqsSet f then w F else 0) =
        ((iverson (G.eqsSet f = ∅) : ℤ) : k) := by
      rw [← lem_ambiNBCm_moeb G ℓ h𝔉 a f,
        finsum_subtype_eq_finsum_cond (p := fun F : Set E ↦ F ⊆ G.eqsSet f) (f := w),
        finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun F _ ↦ finsum_eq_if.symm
    rw [hmoeb, intCast_iverson]
    by_cases hp : G.IsProperColoring f
    · have h0 : G.eqsSet f = ∅ := (lem_ambiEqs_proper G f).mp hp
      have hmem : f ∈ S_prop := hp
      simp only [h0, ↓reduceIte, one_smul, Set.indicator_of_mem hmem]
    · have h0 : G.eqsSet f ≠ ∅ := fun h ↦ hp ((lem_ambiEqs_proper G f).mpr h)
      have hmem : f ∉ S_prop := hp
      simp only [h0, ↓reduceIte, zero_smul, Set.indicator_of_notMem hmem]
  have hhas_prop :
      HasSum (S_prop.indicator α) (∑ F : Set E, w F • genEqsSum (G.unionEdges F) α) := by
    simpa only [hpoint] using hhas_sum
  have hhas_sub : HasSum (fun f : S_prop ↦ α f.1)
      (∑ F : Set E, w F • genEqsSum (G.unionEdges F) α) :=
    (hasSum_subtype_iff_indicator (s := S_prop) (f := α)).mpr hhas_prop
  rw [genAmbiChrom_def]
  change (∑' f : S_prop, α f.1) = _
  rw [hhas_sub.tsum_eq, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [mul_smul]

/-- Corollary 6.36 (`cor.genambichromsym.K-free`): `𝔉`-free broken-circuit expansion of `Ξ_G`. -/
theorem cor_genambichromsym_K_free {V E Y X k M : Type*} [Finite E] [LinearOrder X] [CommRing k]
    [AddCommGroup M] [Module k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [T2Space M] (G : Ambigraph V E) (α : (V → Y) → M)
    (hα : ∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1)) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    genAmbiChrom G α =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : k) ^ (F : Set E).ncard • genEqsSum (G.unionEdges F.1) α := by
  classical
  rw [thm_genambichromsym_varis G α hα ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set E → M := fun F ↦ (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α
  have hzero : ∀ F : Set E,
      (-1 : k) ^ F.ncard •
          ((∏ᶠ _ : { K : 𝔉 // (K : Set E) ⊆ F }, (0 : k)) • genEqsSum (G.unionEdges F) α) =
        if IsKFree 𝔉 F then term F else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite F)]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero, finsum_subtype_eq_finsum_cond (p := IsKFree 𝔉) (f := term)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Corollary 6.37 (`cor.genambichromsym.NBC`): non-broken-circuit expansion of `Ξ_G`. -/
theorem cor_genambichromsym_NBC {V E Y X k M : Type*} [Finite E] [LinearOrder X] [CommRing k]
    [AddCommGroup M] [Module k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [T2Space M] (G : Ambigraph V E) (α : (V → Y) → M)
    (hα : ∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1)) (ℓ : E → X) :
    genAmbiChrom G α =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : k) ^ (F : Set E).ncard • genEqsSum (G.unionEdges F.1) α :=
  cor_genambichromsym_K_free G α hα ℓ fun _ hK ↦ hK

/-- Theorem 6.34 (`thm.genambichromsym.empty`): unfiltered subset expansion of `Ξ_G`. -/
theorem thm_genambichromsym_empty {V E Y k M : Type*} [Finite E] [CommRing k]
    [AddCommGroup M] [Module k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [T2Space M] (G : Ambigraph V E) (α : (V → Y) → M)
    (hα : ∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1)) :
    genAmbiChrom G α =
      ∑ᶠ F : Set E, (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α := by
  rw [thm_genambichromsym_varis (k := k) G α hα (fun _ : E ↦ (0 : ℕ)) (𝔉 := ∅)
    (fun _ h ↦ False.elim h) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set E)) // (K : Set E) ⊆ F } := ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, one_smul]

/-! ### 2. Vanishing Alternating Sum for Abstract Ambigraphs (Section 7, Theorem 7.2) -/

/-- Theorem 7.2 (`thm.dahwil.gen`): Dahlberg–van Willigenburg vanishing alternating sum for the
abstract chromatic sum `Ξ_G` of a finite ambigraph `G`. For any circuit `C` of `G` and any
singleton edgery `e ∈ C`,
$$\sum_{F \subseteq C \setminus \{e\}} (-1)^{|F|} \Xi_{G \setminus F} = 0.$$ -/
theorem thm_dahwil_gen {V E Y k M : Type*} [Finite E] [CommRing k] [AddCommGroup M]
    [Module k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [T2Space M]
    (G : Ambigraph V E) (α : (V → Y) → M)
    (hα : ∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1))
    {C : Set E} (hC : G.IsCircuit C) {e : E} (he : e ∈ C) (hsing : G.IsSingleton e) :
    (∑ᶠ F : { F : Set E // F ⊆ C \ {e} },
      (-1 : k) ^ (F : Set E).ncard • genAmbiChrom (G.delete F.1) α) = 0 := by
  classical
  let B : Set E := C \ {e}
  let _ : Fintype (Set E) := Fintype.ofFinite _
  let _ : Fintype { J : Set E // J ⊆ B } := Fintype.ofFinite _
  -- Step 1 (Claim 1): expand `Ξ_{G \ J}` over `F : Set E` disjoint from `J`.
  have hClaim1 : ∀ J : { J : Set E // J ⊆ B },
      genAmbiChrom (G.delete J.1) α =
        ∑ F : Set E, if Disjoint F J.1 then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α
          else 0 := by
    intro J
    rw [thm_genambichromsym_empty (k := k) (G.delete J.1) α hα]
    let _ : Fintype (Set { x : E // x ∉ J.1 }) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    let sDisj : Finset (Set E) := Finset.univ.filter fun F : Set E ↦ Disjoint F J.1
    change _ = ∑ F ∈ sDisj, (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α
    rw [← Finset.sum_coe_sort sDisj]
    let eF : Set { x : E // x ∉ J.1 } ≃ sDisj :=
      { toFun := fun F' ↦
          ⟨Subtype.val '' F', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Set.disjoint_left.mpr fun _ ⟨x, _, hxeq⟩ hxJ ↦ x.2 (hxeq ▸ hxJ)⟩⟩
        invFun := fun F ↦ Subtype.val ⁻¹' F.1
        left_inv := fun F' ↦ Set.preimage_image_eq F' Subtype.val_injective
        right_inv := fun F ↦ by
          apply Subtype.ext
          ext x
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          have hdisj : Disjoint F.1 J.1 := (Finset.mem_filter.mp F.2).2
          exact ⟨fun ⟨_, hxF⟩ ↦ hxF, fun hxF ↦ ⟨Set.disjoint_left.mp hdisj hxF, hxF⟩⟩ }
    refine Fintype.sum_equiv eF _ _ fun F' ↦ ?_
    have hcard : F'.ncard = (Subtype.val '' F').ncard :=
      (Set.ncard_image_of_injective F' Subtype.val_injective).symm
    have hunion : (G.delete J.1).unionEdges F' = G.unionEdges (Subtype.val '' F') := by
      ext p
      simp only [Ambigraph.mem_unionEdges_iff, Ambigraph.delete_edges, Set.mem_image]
      constructor
      · rintro ⟨x, hxF', hpx⟩
        exact ⟨x.1, ⟨x, hxF', rfl⟩, hpx⟩
      · rintro ⟨_, ⟨x, hxF', rfl⟩, hpx⟩
        exact ⟨x, hxF', hpx⟩
    rw [hcard, hunion]
    rfl
  -- Step 2 (Claim 2): show `∑_{F, B ⊆ F} (-1)^|F| • π_{union F} = 0`.
  have hClaim2 :
      (∑ F : Set E,
        if B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0) = 0 := by
    let ℓ : E → ℕ := fun x ↦ if x = e then 1 else 0
    have hBC : G.IsBrokenCircuit ℓ B := by
      rw [Ambigraph.isBrokenCircuit_def]
      refine ⟨C, hC, e, he, hsing, fun e' _ _ hle ↦ ?_, rfl⟩
      dsimp only [ℓ] at hle
      simp only [↓reduceIte] at hle
      by_contra hne
      simp [hne] at hle
    have hFull := thm_genambichromsym_empty (k := k) G α hα
    have hFree := cor_genambichromsym_K_free (k := k) G α hα ℓ (𝔉 := {B})
      (by rintro K rfl; exact hBC)
    have hEq := hFull.symm.trans hFree
    rw [finsum_eq_sum_of_fintype] at hEq
    have hFree_sum :
        (∑ᶠ F : { F : Set E // IsKFree ({B} : Set (Set E)) F },
          (-1 : k) ^ (F : Set E).ncard • genEqsSum (G.unionEdges F.1) α) =
        ∑ F : Set E, if ¬ B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0 := by
      let _ : Fintype { F : Set E // IsKFree ({B} : Set (Set E)) F } := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
      let sNotB : Finset (Set E) := Finset.univ.filter fun F : Set E ↦ ¬ B ⊆ F
      change _ = ∑ F ∈ sNotB, (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α
      rw [← Finset.sum_coe_sort sNotB]
      let eNB : { F : Set E // IsKFree ({B} : Set (Set E)) F } ≃ sNotB :=
        { toFun := fun F ↦ ⟨F.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hBF ↦
            isKFree_iff.mp F.2 B rfl hBF⟩⟩
          invFun := fun F ↦ ⟨F.1, isKFree_iff.mpr fun K hK hKF ↦ by
            rw [mem_singleton_iff.mp hK] at hKF
            exact (Finset.mem_filter.mp F.2).2 hKF⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      exact Fintype.sum_equiv eNB _ _ fun _ ↦ rfl
    rw [hFree_sum] at hEq
    have hsplit :
        (∑ F : Set E, if B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0) +
        (∑ F : Set E, if ¬ B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0) =
        ∑ F : Set E, (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      by_cases hBF : B ⊆ F <;> simp [hBF]
    have hsub := congrArg (· - ∑ F : Set E,
      if ¬ B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0) hsplit
    rw [add_sub_cancel_right, ← hEq, sub_self] at hsub
    exact hsub
  -- Step 3: interchange the finite sums and cancel via `lem_cancel`.
  rw [finsum_eq_sum_of_fintype]
  have hlhs :
      (∑ J : { J : Set E // J ⊆ B }, (-1 : k) ^ J.1.ncard • genAmbiChrom (G.delete J.1) α) =
      ∑ F : Set E,
        (∑ J : { J : Set E // J ⊆ B }, if Disjoint F J.1 then (-1 : k) ^ J.1.ncard else 0) •
          ((-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α) := by
    calc (∑ J : { J : Set E // J ⊆ B }, (-1 : k) ^ J.1.ncard • genAmbiChrom (G.delete J.1) α)
        = ∑ J : { J : Set E // J ⊆ B }, (-1 : k) ^ J.1.ncard •
            (∑ F : Set E, if Disjoint F J.1 then
              (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0) := by
          refine Finset.sum_congr rfl fun J _ ↦ by rw [hClaim1 J]
      _ = ∑ J : { J : Set E // J ⊆ B }, ∑ F : Set E,
            (if Disjoint F J.1 then (-1 : k) ^ J.1.ncard else 0) •
              ((-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ F : Set E, ∑ J : { J : Set E // J ⊆ B },
            (if Disjoint F J.1 then (-1 : k) ^ J.1.ncard else 0) •
              ((-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.sum_smul]
  rw [hlhs]
  have hinner : ∀ F : Set E,
      (∑ J : { J : Set E // J ⊆ B }, if Disjoint F J.1 then (-1 : k) ^ J.1.ncard else 0) =
        if B ⊆ F then 1 else 0 := by
    intro F
    let _ : Fintype { J : Set E // J ⊆ B \ F } := Fintype.ofFinite _
    let sF : Finset { J : Set E // J ⊆ B } :=
      Finset.univ.filter fun J : { J : Set E // J ⊆ B } ↦ Disjoint F J.1
    rw [← Finset.sum_filter]
    change (∑ J ∈ sF, (-1 : k) ^ J.1.ncard) = _
    rw [← Finset.sum_coe_sort sF]
    let eJ : sF ≃ { J : Set E // J ⊆ B \ F } :=
      { toFun := fun J ↦ ⟨J.1.1, fun x hx ↦
          ⟨J.1.2 hx, Set.disjoint_right.mp (Finset.mem_filter.mp J.2).2 hx⟩⟩
        invFun := fun J ↦ ⟨⟨J.1, J.2.trans sdiff_subset⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Set.disjoint_right.mpr fun _ hxJ ↦ (J.2 hxJ).2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hsum_eq :
        (∑ J : sF, (-1 : k) ^ J.1.1.ncard) =
          ∑ J : { J : Set E // J ⊆ B \ F }, (-1 : k) ^ J.1.ncard :=
      Fintype.sum_equiv eJ _ _ fun _ ↦ rfl
    rw [hsum_eq, ← finsum_eq_sum_of_fintype, lem_cancel (Set.toFinite (B \ F)), intCast_iverson]
    simp only [Set.sdiff_eq_empty]
  calc (∑ F : Set E,
        (∑ J : { J : Set E // J ⊆ B }, if Disjoint F J.1 then (-1 : k) ^ J.1.ncard else 0) •
          ((-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α))
      = ∑ F : Set E, if B ⊆ F then (-1 : k) ^ F.ncard • genEqsSum (G.unionEdges F) α else 0 := by
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [hinner F]
        split_ifs <;> simp
    _ = 0 := hClaim2

/-! ### 3. Bridge to `MvPowerSeries ℕ+ k` and Vanishing Alternating Sum for Graphs (Theorem 7.1) -/

section MvPowerSeriesBridge

open scoped MvPowerSeries.WithPiTopology

/-- Under the product topology (`WithPiTopology`) on `MvPowerSeries ℕ+ k` (with discrete topology
on `k`), every coefficientwise-finite family `F` is summable with sum `formalSum F`. -/
theorem hasSum_formalSum_of_isCoeffFinite {ι k : Type*} [CommRing k] [TopologicalSpace k]
    {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) :
    HasSum F (formalSum F) := by
  rw [HasSum, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  have hfin := isCoeffFinite_iff.mp hF m
  have hEq : (fun s : Finset ι ↦ MvPowerSeries.coeff m (∑ i ∈ s, F i)) =
      fun s : Finset ι ↦ ∑ i ∈ s, MvPowerSeries.coeff m (F i) := by
    funext s
    exact map_sum (MvPowerSeries.coeff m) F s
  rw [hEq, coeff_formalSum, finsum_eq_sum _ hfin]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr hne)

/-- Every graph circuit of a simple graph `G` lifts to a circuit of `Ambigraph.ofSimpleGraph G`. -/
theorem isCircuit_ofSimpleGraph_of_isGraphCircuit {V : Type*} {G : SimpleGraph V}
    {C : Set (Sym2 V)} (hC : IsGraphCircuit G C) :
    (Ambigraph.ofSimpleGraph G).IsCircuit { e : G.edgeSet | (e : Sym2 V) ∈ C } := by
  rw [isGraphCircuit_iff] at hC
  obtain ⟨vs, hcyc, rfl⟩ := hC
  rw [isGraphCycle_iff] at hcyc
  obtain ⟨hlen, hhl, hnodup, hadj⟩ := hcyc
  let m : ℕ := vs.length - 1
  have hm3 : 3 ≤ m := by omega
  let es : List G.edgeSet :=
    List.ofFn fun i : Fin m ↦ ⟨s(vs[i.1]'(by omega), vs[i.1 + 1]'(by omega)), hadj i.1 (by omega)⟩
  have heslen : es.length = m := List.length_ofFn
  have hvs_eq : vs[0]'(by omega) = vs[m]'(by omega) := by
    have hhead : vs.head? = some (vs[0]'(by omega)) := by
      cases vs with
      | nil => simp at hlen
      | cons x xs => rfl
    have hlast : vs.getLast? = some (vs[m]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast (by intro h0; simp [h0] at hlen), List.getLast_eq_getElem]
    rw [hhead, hlast, Option.some.injEq] at hhl
    exact hhl
  have hinj_drop : ∀ (a b : ℕ) (ha : a < m) (hb : b < m),
      vs[a]'(by omega) = vs[b]'(by omega) → a = b := by
    intro a b ha hb heq
    have hdl : vs.dropLast.length = m := by simp [m]
    have ha' : a < vs.dropLast.length := by omega
    have hb' : b < vs.dropLast.length := by omega
    have heq' : vs.dropLast[a]'ha' = vs.dropLast[b]'hb' := by
      simpa only [List.getElem_dropLast] using heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) heq')
  have hes_nodup : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < m := by omega
    have hj : j.1 < m := by omega
    have hval := congrArg Subtype.val hij
    simp only [es, List.getElem_ofFn, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hinj_drop i.1 j.1 hi hj h1)
    · -- `vs[i] = vs[j+1]` and `vs[i+1] = vs[j]` is impossible since `m ≥ 3`.
      have hsub1 : (j.1 + 1 < m ∧ i.1 = j.1 + 1) ∨ (j.1 + 1 = m ∧ i.1 = 0) := by
        by_cases hj1 : j.1 + 1 < m
        · exact Or.inl ⟨hj1, hinj_drop i.1 (j.1 + 1) hi hj1 h1⟩
        · have hjlast : j.1 + 1 = m := by omega
          have h1' : vs[i.1]'(by omega) = vs[0]'(by omega) := by
            rw [h1, hvs_eq]
            simp only [hjlast]
          exact Or.inr ⟨hjlast, hinj_drop i.1 0 hi (by omega) h1'⟩
      have hsub2 : (i.1 + 1 < m ∧ j.1 = i.1 + 1) ∨ (i.1 + 1 = m ∧ j.1 = 0) := by
        by_cases hi1 : i.1 + 1 < m
        · exact Or.inl ⟨hi1, hinj_drop j.1 (i.1 + 1) hj hi1 h2.symm⟩
        · have hilast : i.1 + 1 = m := by omega
          have h2' : vs[j.1]'(by omega) = vs[0]'(by omega) := by
            rw [← h2, hvs_eq]
            simp only [hilast]
          exact Or.inr ⟨hilast, hinj_drop j.1 0 hj (by omega) h2'⟩
      exfalso
      rcases hsub1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsub2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [Ambigraph.isCircuit_def]
  refine ⟨vs, es, ?_, ?_⟩
  · rw [Ambigraph.isCycle_def]
    refine ⟨by omega, by omega, hhl, hnodup, hes_nodup, fun i hi h1 h2 ↦ ?_⟩
    simp [es, Ambigraph.ofSimpleGraph_edges]
  · ext e
    simp only [Set.mem_ofPred_eq, mem_cycleEdgeSet_iff, es, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1, by omega, (congrArg Subtype.val hi).symm⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨⟨i, by omega⟩, Subtype.ext heq.symm⟩

/-- Theorem 7.1 (`thm.dahwil.graph`): Dahlberg–van Willigenburg vanishing alternating sum for the
chromatic symmetric function `chromSym k G` of a finite simple graph `G`. For any circuit `C` of
`G` and any edge `e ∈ C`,
$$\sum_{F \subseteq C \setminus \{e\}} (-1)^{|F|} X_{G \setminus F} = 0.$$ -/
theorem thm_dahwil_graph {V k : Type*} [Finite V] [CommRing k] (G : SimpleGraph V)
    {C : Set (Sym2 V)} (hC : IsGraphCircuit G C) {e : Sym2 V} (he : e ∈ C) :
    (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
      (-1 : k) ^ (F : Set (Sym2 V)).ncard • chromSym k (G.deleteEdges F.1)) = 0 := by
  classical
  let _ : TopologicalSpace k := ⊥
  have _ : DiscreteTopology k := ⟨rfl⟩
  let G_amb := Ambigraph.ofSimpleGraph G
  let C_amb : Set G.edgeSet := { x : G.edgeSet | (x : Sym2 V) ∈ C }
  let e_amb : G.edgeSet := ⟨e, hC.subset_edgeSet he⟩
  have hC_amb : G_amb.IsCircuit C_amb := isCircuit_ofSimpleGraph_of_isGraphCircuit hC
  have he_amb : e_amb ∈ C_amb := he
  have hsing_amb : G_amb.IsSingleton e_amb := Ambigraph.ofSimpleGraph_isSingleton G e_amb
  have hα : ∀ S : Set (V → ℕ+),
      Summable (fun f : S ↦ coloringMonomial k f.1) := fun S ↦ by
    have hcf : IsCoeffFinite (fun f : S ↦ coloringMonomial k f.1) := isCoeffFinite_iff.mpr fun m ↦
      (isCoeffFinite_iff.mp (isCoeffFinite_coloringMonomial k (V := V)) m).preimage
        Subtype.val_injective.injOn
    exact (hasSum_formalSum_of_isCoeffFinite hcf).summable
  have hgen := thm_dahwil_gen (k := k) G_amb (coloringMonomial k) hα hC_amb he_amb hsing_amb
  have hprop_iff : ∀ (F' : Set G.edgeSet) (f : V → ℕ+),
      (G_amb.delete F').IsProperColoring f ↔
        IsProperColoring (G.deleteEdges (Subtype.val '' F')) f := by
    intro F' f
    rw [Ambigraph.isProperColoring_def, isProperColoring_iff]
    constructor
    · intro h u v hadj
      have huv : G.Adj u v ∧ s(u, v) ∉ Subtype.val '' F' := by
        simpa [SimpleGraph.deleteEdges_adj] using hadj
      have hnotF' : (⟨s(u, v), huv.1⟩ : G.edgeSet) ∉ F' :=
        fun hmem ↦ huv.2 ⟨⟨s(u, v), huv.1⟩, hmem, rfl⟩
      obtain ⟨s, t, hst, hne⟩ := h ⟨⟨s(u, v), huv.1⟩, hnotF'⟩
      have hst' : s(s, t) = s(u, v) := by
        simpa [G_amb, Ambigraph.delete_edges, Ambigraph.ofSimpleGraph_edges] using hst
      rcases Sym2.eq_iff.mp hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · intro h x
      have hmem : (x.1 : Sym2 V) ∈ G.edgeSet := x.1.2
      induction hx : (x.1 : Sym2 V) using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := by simpa [hx] using hmem
        have hnotim : s(u, v) ∉ Subtype.val '' F' := by
          rintro ⟨y, hyF', hyEq⟩
          have : y = x.1 := Subtype.ext (hyEq.trans hx.symm)
          exact x.2 (this ▸ hyF')
        have hadj : (G.deleteEdges (Subtype.val '' F')).Adj u v := by
          simp [SimpleGraph.deleteEdges_adj, huv, hnotim]
        refine ⟨u, v, ?_, h hadj⟩
        simp [G_amb, Ambigraph.delete_edges, Ambigraph.ofSimpleGraph_edges, hx]
  have hgen_eq : ∀ F' : Set G.edgeSet,
      genAmbiChrom (G_amb.delete F') (coloringMonomial k) =
        chromSym k (G.deleteEdges (Subtype.val '' F')) := by
    intro F'
    have hcf : IsCoeffFinite
        (fun f : { f : V → ℕ+ // (G_amb.delete F').IsProperColoring f } ↦
          coloringMonomial k f.1) := isCoeffFinite_iff.mpr fun m ↦
      (isCoeffFinite_iff.mp (isCoeffFinite_coloringMonomial k (V := V)) m).preimage
        Subtype.val_injective.injOn
    rw [genAmbiChrom_def, (hasSum_formalSum_of_isCoeffFinite hcf).tsum_eq, chromSym_def]
    let eP : { f : V → ℕ+ // (G_amb.delete F').IsProperColoring f } ≃
        { f : V → ℕ+ // IsProperColoring (G.deleteEdges (Subtype.val '' F')) f } :=
      Equiv.subtypeEquivRight (hprop_iff F')
    exact formalSum_equiv eP (fun f ↦ coloringMonomial k f.1)
  let eSub : { F : Set (Sym2 V) // F ⊆ C \ {e} } ≃ { F' : Set G.edgeSet // F' ⊆ C_amb \ {e_amb} } :=
    { toFun := fun F ↦ ⟨Subtype.val ⁻¹' F.1, fun x hx ↦
        ⟨(F.2 hx).1, fun heq ↦ (F.2 hx).2 (congrArg Subtype.val heq)⟩⟩
      invFun := fun F' ↦ ⟨Subtype.val '' F'.1, by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(F'.2 hx).1, fun heq ↦ (F'.2 hx).2 (Subtype.ext heq)⟩⟩
      left_inv := fun F ↦ by
        apply Subtype.ext
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hxF⟩ ↦ hxF, fun hxF ↦ ⟨hC.subset_edgeSet (F.2 hxF).1, hxF⟩⟩
      right_inv := fun F' ↦ Subtype.ext (Set.preimage_image_eq F'.1 Subtype.val_injective) }
  have hrew :
      (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard • chromSym k (G.deleteEdges F.1)) =
      ∑ᶠ F' : { F' : Set G.edgeSet // F' ⊆ C_amb \ {e_amb} },
        (-1 : k) ^ (F' : Set G.edgeSet).ncard •
          genAmbiChrom (G_amb.delete F'.1) (coloringMonomial k) := by
    refine finsum_eq_of_bijective eSub eSub.bijective fun F ↦ ?_
    have him : Subtype.val '' (eSub F).1 = F.1 := congrArg Subtype.val (eSub.left_inv F)
    have hcard : (eSub F).1.ncard = F.1.ncard := by
      rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hgen_eq (eSub F).1, him, hcard]
  rw [hrew, hgen]

/-- Explicit `(V, E \ F)` (`SimpleGraph.fromEdgeSet (G.edgeSet \ F)`) form of Theorem 7.1
(`thm.dahwil.graph`). -/
theorem thm_dahwil_graph_fromEdgeSet {V k : Type*} [Finite V] [CommRing k] (G : SimpleGraph V)
    {C : Set (Sym2 V)} (hC : IsGraphCircuit G C) {e : Sym2 V} (he : e ∈ C) :
    (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
      (-1 : k) ^ (F : Set (Sym2 V)).ncard •
        chromSym k (SimpleGraph.fromEdgeSet (G.edgeSet \ F.1))) = 0 := by
  have h := thm_dahwil_graph (k := k) G hC he
  rw [← h]
  refine finsum_congr fun F ↦ ?_
  have hGeq : SimpleGraph.fromEdgeSet (G.edgeSet \ F.1) = G.deleteEdges F.1 := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h1.ne⟩⟩
  rw [hGeq]

/-- Canonical `TauCeti.SymmetricFunction k` form of Theorem 7.1 (`thm.dahwil.graph`). -/
theorem thm_dahwil_graph_symmetricFunction {V k : Type*} [Finite V] [CommRing k]
    (G : SimpleGraph V) {C : Set (Sym2 V)} (hC : IsGraphCircuit G C) {e : Sym2 V} (he : e ∈ C) :
    (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
      (-1 : k) ^ (F : Set (Sym2 V)).ncard • chromSymFunc k (G.deleteEdges F.1)) = 0 := by
  have hfin : Finite { F : Set (Sym2 V) // F ⊆ C \ {e} } :=
    (Set.toFinite (C \ {e})).powerset
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ C \ {e} } := Fintype.ofFinite _
  apply (symmetricFunctionsAlgEquiv k).injective
  apply Subtype.ext
  have hmap :
      (symmetricFunctionsAlgEquiv k
        (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
          (-1 : k) ^ (F : Set (Sym2 V)).ncard • chromSymFunc k (G.deleteEdges F.1)) :
        MvPowerSeries ℕ+ k) =
      seriesOfSymmetricFunctionAlgHom k
        (∑ᶠ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
          (-1 : k) ^ (F : Set (Sym2 V)).ncard • chromSymFunc k (G.deleteEdges F.1)) := by
    rw [seriesOfSymmetricFunctionAlgHom_apply, coe_symmetricFunctionsAlgEquiv]
  rw [hmap, finsum_eq_sum_of_fintype, map_sum, map_zero, ZeroMemClass.coe_zero]
  have hterm : ∀ F : { F : Set (Sym2 V) // F ⊆ C \ {e} },
      seriesOfSymmetricFunctionAlgHom k
        ((-1 : k) ^ F.1.ncard • chromSymFunc k (G.deleteEdges F.1)) =
      (-1 : k) ^ F.1.ncard • chromSym k (G.deleteEdges F.1) := fun F ↦ by
    rw [map_smul, seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
      coe_symmetricFunctionsAlgEquiv_chromSymFunc]
  rw [Finset.sum_congr rfl fun F _ ↦ hterm F, ← finsum_eq_sum_of_fintype]
  exact thm_dahwil_graph (k := k) G hC he

/-- Concrete non-vacuity witness for Section 7 on `K₃`: for the triangle circuit `C` of
`⊤ : SimpleGraph (Fin 3)` and edge `s(0, 2) ∈ C`, the alternating sum over the four subsets of
`C \ {s(0, 2)}` vanishes while `chromSym ℤ (⊤ : SimpleGraph (Fin 3)) ≠ 0`. -/
theorem dahwil_k3_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let C : Set (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(0, 2)}
    IsGraphCircuit G C ∧ s((0 : Fin 3), 2) ∈ C ∧ chromSym ℤ G ≠ 0 ∧
      (∑ᶠ F : { F : Set (Sym2 (Fin 3)) // F ⊆ C \ {s((0 : Fin 3), 2)} },
        (-1 : ℤ) ^ (F : Set (Sym2 (Fin 3))).ncard • chromSym ℤ (G.deleteEdges F.1)) = 0 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let C : Set (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(0, 2)}
  have hC : IsGraphCircuit G C := by
    rw [isGraphCircuit_iff]
    refine ⟨[0, 1, 2, 0], isGraphCycle_iff.mpr ⟨by decide, rfl, by decide, fun i hi ↦ ?_⟩, ?_⟩
    · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      rcases hi3 with rfl | rfl | rfl <;> simp [G]
    · ext p
      simp only [mem_cycleEdgeSet_iff, C, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
          simp only [List.length_cons, List.length_nil] at hi
          omega
        rcases hi3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [Sym2.eq_swap]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, by simp [Sym2.eq_swap]⟩
  have he : s((0 : Fin 3), 2) ∈ C := by simp [C]
  exact ⟨hC, he, chromSym_int_ne_zero G, thm_dahwil_graph (k := ℤ) G hC he⟩

end MvPowerSeriesBridge

end Papers.arxiv_1604_03063
