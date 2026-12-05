module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr neighborhoods in
   three-fold difference sets", arXiv:1608.02111 (v1), https://arxiv.org/abs/1608.02111. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02111.CompactConvolution
public import Papers.arxiv_1608_02111.EigenCharacters

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Kronecker Factor Construction and Properties

Explicit Pontryagin-dual construction of the Kronecker factor $\mathbf{Z} = (Z, \mathcal{Z}, m,
R_\rho)$ and Borel factor map $\pi : X \to Z$ for an ergodic probability $\Gamma$-system $(X,
\mathscr{X}, \mu, T)$ on a second-countable Borel space, together with dense image of
$\rho : \Gamma \to Z$, Equations (5.6) and (5.7), and orthogonality of
$L^2(\pi^{-1}(\mathcal{Z}))^\perp$ to all joint $\Gamma$-eigenfunctions in Lean with standard
axioms for Griesmer's *Bohr neighborhoods in three-fold difference sets* (`arXiv:1608.02111v1`,
§§5.2, 5.4).

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Section 5.2 (`EigenCharacterDual`, `kroneckerGroup`, `kroneckerHaar`, `kroneckerHom`,
  `denseRange_kroneckerHom`, `kroneckerFactorMap`, `measurePreserving_kroneckerFactorMap`,
  `isFactorMap_kroneckerFactorMap`).
- Section 5.4 (Equations (5.6)–(5.7)):
  `eqnKroneckerFactor`, `eqnKroneckerIntegrate`, `inner_eq_zero_of_orthogonal_factor`,
  `exists_kroneckerFactor`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_1608_02111

/-! ### 1. Explicit Kronecker Factor Construction and Properties (§5.2, §5.4) -/

section KroneckerFactorConstruction

/-- Discrete topological group wrapper around `eigenCharacters Γ μ` for Pontryagin duality. -/
structure EigenCharacterDual (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) : Type _ where
  /-- Underlying unimodular eigencharacter in `eigenCharacters Γ μ`. -/
  toSubgroup : eigenCharacters Γ μ

namespace EigenCharacterDual

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

/-- Extensionality for `EigenCharacterDual`. -/
@[ext]
theorem ext {a b : EigenCharacterDual Γ μ} (h : a.toSubgroup = b.toSubgroup) : a = b := by
  cases a; cases b; cases h; rfl

instance instCommGroup : CommGroup (EigenCharacterDual Γ μ) where
  mul a b := ⟨a.toSubgroup * b.toSubgroup⟩
  mul_assoc a b c := ext (mul_assoc a.toSubgroup b.toSubgroup c.toSubgroup)
  one := ⟨1⟩
  one_mul a := ext (one_mul a.toSubgroup)
  mul_one a := ext (mul_one a.toSubgroup)
  inv a := ⟨a.toSubgroup⁻¹⟩
  inv_mul_cancel a := ext (inv_mul_cancel a.toSubgroup)
  mul_comm a b := ext (mul_comm a.toSubgroup b.toSubgroup)

/-- Extracting the underlying subgroup element from `1 : EigenCharacterDual Γ μ`. -/
@[simp]
theorem toSubgroup_one : (1 : EigenCharacterDual Γ μ).toSubgroup = 1 := by rfl

/-- Extracting the underlying subgroup element from a product in `EigenCharacterDual Γ μ`. -/
@[simp]
theorem toSubgroup_mul (a b : EigenCharacterDual Γ μ) :
    (a * b).toSubgroup = a.toSubgroup * b.toSubgroup := by rfl

instance instTopologicalSpace : TopologicalSpace (EigenCharacterDual Γ μ) := ⊥

instance instDiscreteTopology : DiscreteTopology (EigenCharacterDual Γ μ) :=
  discreteTopology_bot _

instance instIsTopologicalGroup : IsTopologicalGroup (EigenCharacterDual Γ μ) := {}

instance instCountable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] :
    Countable (EigenCharacterDual Γ μ) := by
  have _ : Countable (eigenCharacters Γ μ) := countable_eigenCharacters Γ μ
  exact Function.Injective.countable fun _ _ h ↦ ext h

end EigenCharacterDual

/-- The **Kronecker group** $Z = \mathrm{Additive}(\widehat{\Lambda})$ dual to the discrete
eigencharacter group $\Lambda = \mathrm{eigenCharacters}(\Gamma, \mu)$ (§5.2). -/
@[expose] def kroneckerGroup (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) : Type _ :=
  Additive (PontryaginDual (EigenCharacterDual Γ μ))

namespace KroneckerGroup

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

instance instAddCommGroup : AddCommGroup (kroneckerGroup Γ μ) :=
  inferInstanceAs (AddCommGroup (Additive (PontryaginDual (EigenCharacterDual Γ μ))))

instance instTopologicalSpace : TopologicalSpace (kroneckerGroup Γ μ) :=
  inferInstanceAs (TopologicalSpace (Additive (PontryaginDual (EigenCharacterDual Γ μ))))

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (kroneckerGroup Γ μ) :=
  inferInstanceAs (IsTopologicalAddGroup (Additive (PontryaginDual (EigenCharacterDual Γ μ))))

instance instCompactSpace : CompactSpace (kroneckerGroup Γ μ) :=
  inferInstanceAs (CompactSpace (Additive (PontryaginDual (EigenCharacterDual Γ μ))))

instance instT2Space : T2Space (kroneckerGroup Γ μ) :=
  (Topology.IsEmbedding.mk
    (ContinuousMonoidHom.isInducing_toContinuousMap (EigenCharacterDual Γ μ) Circle)
    (fun _ _ h ↦ ContinuousMonoidHom.ext fun χ ↦ DFunLike.congr_fun h χ)).t2Space

instance instMeasurableSpace : MeasurableSpace (kroneckerGroup Γ μ) :=
  borel (kroneckerGroup Γ μ)

instance instBorelSpace : BorelSpace (kroneckerGroup Γ μ) := ⟨rfl⟩

end KroneckerGroup

private lemma isInducing_kroneckerGroup_eval {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) :
    Topology.IsInducing (fun z : kroneckerGroup Γ μ ↦
      fun χ : EigenCharacterDual Γ μ ↦ (Additive.toMul z) χ) := by
  let Λ := EigenCharacterDual Γ μ
  have h1 : Topology.IsInducing
      (ContinuousMonoidHom.toContinuousMap : PontryaginDual Λ → C(Λ, Circle)) :=
    ContinuousMonoidHom.isInducing_toContinuousMap _ _
  have h2 : Topology.IsInducing (DFunLike.coe : C(Λ, Circle) → (Λ → Circle)) := by
    let inv : (Λ → Circle) → C(Λ, Circle) := fun g ↦ ⟨g, continuous_of_discreteTopology⟩
    have hinv_cont : Continuous inv := by
      rw [ContinuousMap.continuous_compactOpen]; intro s hs u hu
      have hpre : {x : Λ → Circle | Set.MapsTo (⇑(inv x)) s u} =
          ⋂ χ ∈ s, {g : Λ → Circle | g χ ∈ u} := by ext g; simp [inv, Set.MapsTo]
      rw [hpre]
      exact hs.finite_of_discrete.isOpen_biInter fun χ _ ↦ hu.preimage (continuous_apply χ)
    rw [Topology.isInducing_iff_nhds]; intro f
    refine le_antisymm
      ((continuous_pi fun χ ↦ continuous_eval_const χ).continuousAt.tendsto.le_comap) ?_
    exact fun s hs ↦ ⟨inv ⁻¹' s, hinv_cont.continuousAt hs, fun _ h ↦ h⟩
  exact h2.comp h1

instance instSecondCountableTopologyKroneckerGroup {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] :
    SecondCountableTopology (kroneckerGroup Γ μ) :=
  (isInducing_kroneckerGroup_eval μ).secondCountableTopology

/-- Normalized Haar probability measure $m$ on the Kronecker group `kroneckerGroup Γ μ`. -/
@[expose] def kroneckerHaar (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) : Measure (kroneckerGroup Γ μ) :=
  haarAddProb (kroneckerGroup Γ μ)

instance instIsProbabilityMeasureKroneckerHaar {Γ X : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) :
    IsProbabilityMeasure (kroneckerHaar Γ μ) :=
  isProbabilityMeasure_haarAddProb

instance instIsAddHaarMeasureKroneckerHaar {Γ X : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) :
    (kroneckerHaar Γ μ).IsAddHaarMeasure :=
  isAddHaarMeasure_haarAddProb

/-- The canonical homomorphism $\rho : \Gamma \to+ Z$ into the Kronecker group (§5.2). -/
def kroneckerHom (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
    [AddAction Γ X] (μ : Measure X) : Γ →+ kroneckerGroup Γ μ where
  toFun γ := Additive.ofMul
    { toFun := fun χ : EigenCharacterDual Γ μ ↦ χ.toSubgroup.1 (Multiplicative.ofAdd γ)
      map_one' := by simp [EigenCharacterDual.toSubgroup_one]
      map_mul' := fun _ _ ↦ by simp [EigenCharacterDual.toSubgroup_mul]
      continuous_toFun := continuous_of_discreteTopology }
  map_zero' := by
    apply Additive.toMul.injective; apply ContinuousMonoidHom.ext; intro χ
    change χ.toSubgroup.1 (Multiplicative.ofAdd (0 : Γ)) = 1; rw [ofAdd_zero, map_one]
  map_add' γ₁ γ₂ := by
    apply Additive.toMul.injective; apply ContinuousMonoidHom.ext; intro χ
    change χ.toSubgroup.1 (Multiplicative.ofAdd (γ₁ + γ₂)) =
      χ.toSubgroup.1 (Multiplicative.ofAdd γ₁) * χ.toSubgroup.1 (Multiplicative.ofAdd γ₂)
    rw [ofAdd_add, map_mul]

/-- The image of $\Gamma$ under `kroneckerHom Γ μ` is dense in `kroneckerGroup Γ μ` (§5.2). -/
theorem denseRange_kroneckerHom (Γ : Type*) {X : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] (μ : Measure X) :
    DenseRange (kroneckerHom Γ μ) := by
  let Λ := EigenCharacterDual Γ μ
  have _ : DiscreteTopology Λ := EigenCharacterDual.instDiscreteTopology
  let Z := kroneckerGroup Γ μ
  have heval_cont : ∀ χ : Λ, Continuous (fun z : Z ↦ (Additive.toMul z) χ) := fun χ ↦
    (continuous_apply χ).comp (isInducing_kroneckerGroup_eval μ).continuous
  let ev : Λ → C(Z, ℂ) := fun χ ↦
    ⟨fun z : Z ↦ ((Additive.toMul z) χ : ℂ), continuous_subtype_val.comp (heval_cont χ)⟩
  have hev_dense : Dense ((Submodule.span ℂ (Set.range ev) : Submodule ℂ C(Z, ℂ)) :
      Set C(Z, ℂ)) := by
    let compMap : C(PontryaginDual Λ, ℂ) →ₗ[ℂ] C(Z, ℂ) :=
      { toFun := fun f ↦ f.comp ⟨Additive.toMul, continuous_toAdd⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcont_comp : Continuous compMap := Metric.continuous_iff.mpr fun f ε hε ↦
      ⟨ε, hε, fun g hfg ↦ (ContinuousMap.dist_lt_iff hε).mpr fun z ↦
        (ContinuousMap.dist_lt_iff hε).mp hfg (Additive.toMul z)⟩
    have hrange_eq : Set.range ev =
        compMap '' Set.range (PontryaginDual.toContinuousMap (G := PontryaginDual Λ)) := by
      ext g; simp only [Set.mem_range, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨χ, rfl⟩
        refine ⟨PontryaginDual.toContinuousMap
          (PontryaginDual.evalContinuousMulEquivOfDiscrete Λ χ), ⟨_, rfl⟩, ?_⟩
        ext z
        exact (PontryaginDual.toContinuousMap_apply (G := PontryaginDual Λ)
          (PontryaginDual.evalContinuousMulEquivOfDiscrete Λ χ) (Additive.toMul z)).trans
          (congrArg Subtype.val
            (PontryaginDual.evalContinuousMulEquivOfDiscrete_apply χ (Additive.toMul z)))
      · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
        obtain ⟨χ, rfl⟩ := (PontryaginDual.evalContinuousMulEquivOfDiscrete Λ).surjective ψ
        refine ⟨χ, ?_⟩; ext z
        exact (congrArg Subtype.val
          (PontryaginDual.evalContinuousMulEquivOfDiscrete_apply χ (Additive.toMul z))).symm.trans
          (PontryaginDual.toContinuousMap_apply (G := PontryaginDual Λ)
            (PontryaginDual.evalContinuousMulEquivOfDiscrete Λ χ) (Additive.toMul z)).symm
    have hspan_eq : compMap '' ((Submodule.span ℂ
        (Set.range (PontryaginDual.toContinuousMap (G := PontryaginDual Λ))) :
          Submodule ℂ C(PontryaginDual Λ, ℂ)) : Set C(PontryaginDual Λ, ℂ)) =
        ((Submodule.span ℂ (Set.range ev) : Submodule ℂ C(Z, ℂ)) : Set C(Z, ℂ)) := by
      rw [hrange_eq]; ext g; simp only [SetLike.mem_coe, Set.mem_image]
      exact ⟨by rintro ⟨f, hf, rfl⟩; exact Submodule.apply_mem_span_image_of_mem_span compMap hf,
        fun hg ↦ by rw [← Submodule.map_span compMap, Submodule.mem_map] at hg; exact hg⟩
    intro g
    rw [← hspan_eq, show g = compMap (g.comp ⟨Additive.ofMul, continuous_ofAdd⟩) by ext; rfl]
    exact image_closure_subset_closure_image hcont_comp
      ⟨_, PontryaginDual.dense_span_toContinuousMap (G := PontryaginDual Λ) _, rfl⟩
  by_contra hnot_dense
  obtain ⟨z₀, hz₀⟩ : (closure (Set.range (kroneckerHom Γ μ)))ᶜ.Nonempty :=
    Set.nonempty_compl.mpr fun hcl ↦ hnot_dense (dense_iff_closure_eq.mpr hcl)
  obtain ⟨F, hF0, hFz₀, hFrange⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := Set.range (kroneckerHom Γ μ))) isClosed_singleton
    (Set.disjoint_singleton_right.mpr hz₀)
  let δ : ℝ := ∫ z : Z, F z ∂kroneckerHaar Γ μ
  have hδ_pos : 0 < δ := by
    let U : Set Z := {z : Z | (1 / 2 : ℝ) < F z}
    have hopen : IsOpen U := isOpen_lt continuous_const F.continuous
    have hm_pos : 0 < (kroneckerHaar Γ μ).real U := ENNReal.toReal_pos
      (hopen.measure_pos (kroneckerHaar Γ μ)
        ⟨z₀, by change (1 / 2 : ℝ) < F z₀; rw [hFz₀ rfl]; norm_num⟩).ne'
      (measure_ne_top (kroneckerHaar Γ μ) _)
    have hle : ∫ z : Z, U.indicator (fun _ : Z ↦ (1 / 2 : ℝ)) z ∂kroneckerHaar Γ μ ≤ δ := by
      refine integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hopen.measurableSet)
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace F)) fun z ↦ ?_
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]; exact le_of_lt hz
      · rw [Set.indicator_of_notMem hz]; exact (hFrange z).1
    rw [integral_indicator hopen.measurableSet, setIntegral_const, smul_eq_mul] at hle
    exact (by positivity : 0 < (kroneckerHaar Γ μ).real U * (1 / 2 : ℝ)).trans_le hle
  let FC : C(Z, ℂ) := ⟨fun z ↦ (F z : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  obtain ⟨⟨P, hP_mem⟩, hP_dist⟩ :=
    Metric.denseRange_iff.mp (denseRange_subtype_val.mpr hev_dense) FC (δ / 3) (by positivity)
  rw [dist_comm, dist_eq_norm] at hP_dist; classical
  have hP_span : P ∈ Submodule.span ℂ (Set.range ev) := hP_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, hcP⟩ := hP_span
  have hint_ev : ∀ χ : Λ, ∫ z : Z, ev χ z ∂kroneckerHaar Γ μ = if χ = 1 then 1 else 0 := fun χ ↦ by
    let ψ : PontryaginDual (Multiplicative Z) :=
      { toFun := fun g ↦ (Additive.toMul g.toAdd) χ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        continuous_toFun := (heval_cont χ).comp continuous_toAdd }
    have hψ_one : ψ = 1 ↔ χ = 1 :=
      ⟨fun h1 ↦ EigenCharacterDual.ext (Subtype.ext (MonoidHom.ext fun m_γ ↦
        DFunLike.congr_fun h1 (Multiplicative.ofAdd (Additive.ofMul
          { toFun := fun χ' : Λ ↦ χ'.toSubgroup.1 m_γ,
            map_one' := by simp [EigenCharacterDual.toSubgroup_one],
            map_mul' := fun _ _ ↦ by simp [EigenCharacterDual.toSubgroup_mul],
            continuous_toFun := continuous_of_discreteTopology })))),
        fun h1 ↦ by
          subst h1
          exact ContinuousMonoidHom.ext fun g ↦ map_one (Additive.toMul g.toAdd)⟩
    change ∫ z : Z, (ψ (Multiplicative.ofAdd z) : ℂ) ∂haarAddProb Z = _
    rw [integral_haarAddProb_char_eq_ite ψ]
    by_cases hχ1 : χ = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hψ_one.mpr hχ1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hχ1 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hψ_one.mp h) hχ1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hχ1]
  have hint_P : ∫ z : Z, P z ∂kroneckerHaar Γ μ = c 1 := by
    have hfun : ∀ z : Z, P z = ∑ χ ∈ c.support, c χ * ev χ z := fun z ↦ by
      rw [← hcP, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
      simp [smul_eq_mul]
    simp_rw [hfun]
    have hint_ev_fn : ∀ χ ∈ c.support,
        Integrable (fun z : Z ↦ c χ * ev χ z) (kroneckerHaar Γ μ) := fun χ _ ↦
      (continuous_const.mul (ev χ).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum c.support hint_ev_fn]
    simp_rw [integral_const_mul, hint_ev]
    by_cases h1 : (1 : Λ) ∈ c.support
    · simp [Finset.sum_ite_eq', h1]
    · simp [Finset.sum_ite_eq', h1, Finsupp.notMem_support_iff.mp h1]
  have hclose_c1 : ‖(δ : ℂ) - c 1‖ < δ / 3 := by
    have hFC_int : ∫ z : Z, FC z ∂kroneckerHaar Γ μ = (δ : ℂ) := integral_ofReal
    rw [← hFC_int, ← hint_P, ← integral_sub
      (FC.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
      (Eventually.of_forall fun z ↦ (FC - P).norm_coe_le_norm z)).trans_lt ?_)
    simpa [norm_sub_rev] using hP_dist
  let H : AddSubgroup Z := (kroneckerHom Γ μ).range.topologicalClosure
  have hH_closed : IsClosed (H : Set Z) := AddSubgroup.isClosed_topologicalClosure _
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  let mH : Measure H := haarAddProb H
  have hH_ev : ∀ χ : Λ, ∫ h : H, ev χ h.1 ∂mH = if χ = 1 then 1 else 0 := fun χ ↦ by
    by_cases hχ1 : χ = 1
    · subst hχ1; simp [ev, mH]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hχ1]
      obtain ⟨m₀, hm₀⟩ := DFunLike.ne_iff.mp
        (Subtype.coe_ne_coe.mpr fun h ↦
          hχ1 (EigenCharacterDual.ext (h.trans EigenCharacterDual.toSubgroup_one.symm)))
      let γ₀ : Γ := Multiplicative.toAdd m₀
      have hγ₀_ne : (χ.toSubgroup.1 (Multiplicative.ofAdd γ₀) : ℂ) ≠ 1 :=
        fun h1 ↦ hm₀ (Subtype.ext h1)
      let h₀ : H := ⟨kroneckerHom Γ μ γ₀, subset_closure ⟨γ₀, rfl⟩⟩
      have hint_shift : ∫ h : H, ev χ h.1 ∂mH =
          (χ.toSubgroup.1 (Multiplicative.ofAdd γ₀) : ℂ) * ∫ h : H, ev χ h.1 ∂mH := by
        conv_lhs => rw [← integral_add_left_eq_self (μ := mH) (fun h : H ↦ ev χ h.1) h₀]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
        dsimp only [ev]
        have hadd_mul : Additive.toMul (kroneckerHom Γ μ γ₀ + h.1) =
            Additive.toMul (kroneckerHom Γ μ γ₀) * Additive.toMul h.1 :=
          toMul_add (kroneckerHom Γ μ γ₀ : Additive _) (h.1 : Additive _)
        change ((Additive.toMul (kroneckerHom Γ μ γ₀ + h.1)) χ : ℂ) =
          (χ.toSubgroup.1 (Multiplicative.ofAdd γ₀) : ℂ) * ((Additive.toMul h.1) χ : ℂ)
        rw [hadd_mul]; exact Circle.coe_mul _ _
      have hzero : (1 - (χ.toSubgroup.1 (Multiplicative.ofAdd γ₀) : ℂ)) *
          ∫ h : H, ev χ h.1 ∂mH = 0 := by
        linear_combination hint_shift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hγ₀_ne.symm)
  have hH_P : ∫ h : H, P h.1 ∂mH = c 1 := by
    have hfun : ∀ h : H, P h.1 = ∑ χ ∈ c.support, c χ * ev χ h.1 := fun h ↦ by
      rw [← hcP, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
      simp [smul_eq_mul]
    simp_rw [hfun]
    have hint_H_fn : ∀ χ ∈ c.support,
        Integrable (fun h : H ↦ c χ * ev χ h.1) mH := fun χ _ ↦
      (continuous_const.mul ((ev χ).continuous.comp
        continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum c.support hint_H_fn]
    simp_rw [integral_const_mul, hH_ev]
    by_cases h1 : (1 : Λ) ∈ c.support
    · simp [Finset.sum_ite_eq', h1]
    · simp [Finset.sum_ite_eq', h1, Finsupp.notMem_support_iff.mp h1]
  have hc1_le : ‖c 1‖ ≤ δ / 3 := by
    rw [← hH_P]
    have hFC_H : ∀ h : H, FC h.1 = 0 := fun h ↦ by
      change (F h.1 : ℂ) = 0; rw [hF0 h.2]; simp
    rw [show (∫ h : H, P h.1 ∂mH) = ∫ h : H, (P h.1 - FC h.1) ∂mH by simp_rw [hFC_H, sub_zero]]
    have _ : IsProbabilityMeasure mH := isProbabilityMeasure_haarAddProb
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖P - FC‖)
      (Eventually.of_forall fun h : H ↦ (P - FC).norm_coe_le_norm h.1)).trans ?_)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simpa [norm_sub_rev] using hP_dist.le
  have htri : (δ : ℝ) ≤ ‖(δ : ℂ) - c 1‖ + ‖c 1‖ := by
    calc (δ : ℝ) = ‖(δ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      _ = ‖((δ : ℂ) - c 1) + c 1‖ := by ring_nf
      _ ≤ ‖(δ : ℂ) - c 1‖ + ‖c 1‖ := norm_add_le _ _
  linarith

section ErgodicSystem

universe u v

variable (Γ : Type u) {X : Type v} [AddCommGroup Γ]
  [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]

private lemma exists_kroneckerFactorData (μ : Measure X)
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) :
    ∃ π : X → kroneckerGroup Γ μ,
      Measurable π ∧
      (∀ γ : Γ, (fun x ↦ π ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ π x + kroneckerHom Γ μ γ) ∧
      (∀ χ : EigenCharacterDual Γ μ,
        ∃ u : X → Circle, Measurable u ∧
          (∀ γ : Γ, (fun x ↦ u ((-γ) +ᵥ x)) =ᵐ[μ]
            fun x ↦ χ.toSubgroup.1 (Multiplicative.ofAdd γ) * u x) ∧
          ∀ᵐ x ∂μ, (Additive.toMul (π x)) χ = u x) := by
  obtain ⟨u, hu_meas, hu_eig, hu_mul, hu_one⟩ := exists_coherent_eigenfunctions μ herg
  let Λ := EigenCharacterDual Γ μ
  have _ : Countable Λ := EigenCharacterDual.instCountable
  have _ : Countable (eigenCharacters Γ μ) := countable_eigenCharacters Γ μ
  let X₀ : Set X := {x : X | u 1 x = 1 ∧ ∀ χ₁ χ₂ : eigenCharacters Γ μ,
    u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x}
  have hX₀_meas : MeasurableSet X₀ := by
    have h1 : MeasurableSet {x : X | u 1 x = 1} :=
      (hu_meas 1) (isClosed_singleton (x := (1 : Circle))).measurableSet
    have h2 : MeasurableSet {x : X | ∀ χ₁ χ₂ : eigenCharacters Γ μ,
        u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} := by
      rw [show {x : X | ∀ χ₁ χ₂ : eigenCharacters Γ μ, u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} =
          ⋂ χ₁ : eigenCharacters Γ μ, ⋂ χ₂ : eigenCharacters Γ μ,
            {x : X | u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} by ext x; simp]
      exact MeasurableSet.iInter fun χ₁ ↦ MeasurableSet.iInter fun χ₂ ↦
        measurableSet_eq_fun ((hu_meas χ₁).mul (hu_meas χ₂)) (hu_meas (χ₁ * χ₂))
    exact h1.inter h2
  have hX₀_ae : X₀ =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ]
    have h2 : μ {x : X | ¬ ∀ χ₁ χ₂ : eigenCharacters Γ μ,
        u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} = 0 := by
      have hsub : {x : X | ¬ ∀ χ₁ χ₂ : eigenCharacters Γ μ,
          u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} ⊆
          ⋃ χ₁ : eigenCharacters Γ μ, ⋃ χ₂ : eigenCharacters Γ μ,
            {x : X | ¬ u χ₁ x * u χ₂ x = u (χ₁ * χ₂) x} := by
        intro x hx; push Not at hx; obtain ⟨χ₁, χ₂, hne⟩ := hx
        exact Set.mem_iUnion.mpr ⟨χ₁, Set.mem_iUnion.mpr ⟨χ₂, hne⟩⟩
      exact measure_mono_null hsub
        (measure_iUnion_null fun χ₁ ↦ measure_iUnion_null fun χ₂ ↦ hu_mul χ₁ χ₂)
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hu_one h2)
    change ¬(u 1 x = 1 ∧ _) at hx; rw [not_and_or] at hx; exact hx
  classical
  let toChar (χ : Λ) : eigenCharacters Γ μ := χ.toSubgroup
  let π : X → kroneckerGroup Γ μ := fun x ↦
    if hx : x ∈ X₀ then
      Additive.ofMul
        { toFun := fun χ : Λ ↦ u (toChar χ) x,
          map_one' := by simpa [toChar, EigenCharacterDual.toSubgroup_one] using hx.1,
          map_mul' := fun χ₁ χ₂ ↦ by
            simpa [toChar, EigenCharacterDual.toSubgroup_mul] using
              (hx.2 (toChar χ₁) (toChar χ₂)).symm,
          continuous_toFun := continuous_of_discreteTopology }
    else 0
  have hπ_of_mem : ∀ (x : X) (hx : x ∈ X₀),
      Additive.toMul (π x) =
        { toFun := fun χ' : Λ ↦ u (toChar χ') x,
          map_one' := by simpa [toChar, EigenCharacterDual.toSubgroup_one] using hx.1,
          map_mul' := fun χ₁ χ₂ ↦ by
            simpa [toChar, EigenCharacterDual.toSubgroup_mul] using
              (hx.2 (toChar χ₁) (toChar χ₂)).symm,
          continuous_toFun := continuous_of_discreteTopology } := by
    intro x hx
    have hπx : π x = Additive.ofMul
        { toFun := fun χ' : Λ ↦ u (toChar χ') x,
          map_one' := by simpa [toChar, EigenCharacterDual.toSubgroup_one] using hx.1,
          map_mul' := fun χ₁ χ₂ ↦ by
            simpa [toChar, EigenCharacterDual.toSubgroup_mul] using
              (hx.2 (toChar χ₁) (toChar χ₂)).symm,
          continuous_toFun := continuous_of_discreteTopology } := by
      dsimp only [π]; exact dite_eq_left hx
    rw [hπx]; rfl
  have hπ_meas : Measurable π := by
    refine measurable_generateFrom fun U hU ↦ ?_
    obtain ⟨V, hV, rfl⟩ := (isInducing_kroneckerGroup_eval μ).isOpen_iff.mp hU
    have hcoord : Measurable (fun x : X ↦ fun χ : Λ ↦ (Additive.toMul (π x)) χ) :=
      measurable_pi_iff.mpr fun χ ↦ by
        have heq : (fun x : X ↦ (Additive.toMul (π x)) χ) =
            fun x : X ↦ if x ∈ X₀ then u (toChar χ) x else 1 := by
          ext x; by_cases hx : x ∈ X₀
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, hπ_of_mem x hx]; rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
            have hπx : π x = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hx
            rw [hπx]; rfl
        rw [heq]; exact (hu_meas (toChar χ)).ite hX₀_meas measurable_const
    exact hcoord hV.measurableSet
  have hπ_vadd : ∀ γ : Γ, (fun x ↦ π ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ π x + kroneckerHom Γ μ γ := by
    intro γ
    have hX₀_shift : ∀ᵐ x ∂μ, (-γ) +ᵥ x ∈ X₀ := by
      have hmp := measurePreserving_neg_vadd Γ μ γ; rw [ae_iff]
      exact (hmp.measure_preimage hX₀_meas.compl.nullMeasurableSet).trans (ae_eq_univ.mp hX₀_ae)
    have hall_eig : ∀ᵐ x ∂μ, ∀ χ : Λ,
        u (toChar χ) ((-γ) +ᵥ x) = χ.toSubgroup.1 (Multiplicative.ofAdd γ) * u (toChar χ) x :=
      ae_all_iff.mpr fun χ ↦ hu_eig (toChar χ) γ
    filter_upwards [hX₀_ae, hX₀_shift, hall_eig] with x hx0 hxγ heig
    have hx_mem : x ∈ X₀ := by simpa using hx0
    apply Additive.toMul.injective; apply ContinuousMonoidHom.ext; intro χ
    have hadd : Additive.toMul (π x + kroneckerHom Γ μ γ) =
        Additive.toMul (π x) * Additive.toMul (kroneckerHom Γ μ γ) := rfl
    rw [hadd]
    change (Additive.toMul (π ((-γ) +ᵥ x))) χ =
      (Additive.toMul (π x)) χ * (Additive.toMul (kroneckerHom Γ μ γ)) χ
    rw [hπ_of_mem _ hxγ, hπ_of_mem _ hx_mem]
    change u (toChar χ) ((-γ) +ᵥ x) = u (toChar χ) x * χ.toSubgroup.1 (Multiplicative.ofAdd γ)
    rw [heig χ, mul_comm]
  refine ⟨π, hπ_meas, hπ_vadd, fun χ ↦ ⟨u (toChar χ), hu_meas (toChar χ), hu_eig (toChar χ), ?_⟩⟩
  filter_upwards [hX₀_ae] with x hx0
  rw [hπ_of_mem x (by simpa using hx0)]; rfl

/-- The explicit **Kronecker factor map** $\pi : X \to Z$ from an ergodic probability
$\Gamma$-system $(X, \mathscr{X}, \mu, T)$ onto its Kronecker group $Z$. -/
def kroneckerFactorMap (μ : Measure X) [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    (herg : ErgodicVAdd Γ X μ) : X → kroneckerGroup Γ μ :=
  (exists_kroneckerFactorData Γ μ herg).choose

/-- Borel measurability of `kroneckerFactorMap`. -/
theorem measurable_kroneckerFactorMap (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) :
    Measurable (kroneckerFactorMap Γ μ herg) :=
  (exists_kroneckerFactorData Γ μ herg).choose_spec.1

/-- Equivariance $\pi((-\gamma) +_v x) = \pi(x) + \rho(\gamma)$ $\mu$-a.e. for all
$\gamma \in \Gamma$. -/
theorem kroneckerFactorMap_ae_vadd (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) (γ : Γ) :
    (fun x ↦ kroneckerFactorMap Γ μ herg ((-γ) +ᵥ x)) =ᵐ[μ]
      fun x ↦ kroneckerFactorMap Γ μ herg x + kroneckerHom Γ μ γ :=
  (exists_kroneckerFactorData Γ μ herg).choose_spec.2.1 γ

/-- `kroneckerFactorMap` is measure-preserving from $\mu$ to `kroneckerHaar Γ μ`. -/
theorem measurePreserving_kroneckerFactorMap (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) :
    MeasurePreserving (kroneckerFactorMap Γ μ herg) μ (kroneckerHaar Γ μ) := by
  let Z := kroneckerGroup Γ μ
  let π := kroneckerFactorMap Γ μ herg
  let ρ := kroneckerHom Γ μ
  have hπ_meas : Measurable π := measurable_kroneckerFactorMap Γ μ herg
  refine ⟨hπ_meas, ?_⟩
  let ν : Measure Z := μ.map π
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_inv_range : ∀ γ : Γ, ν.map (· + ρ γ) = ν := fun γ ↦ by
    have hmpγ := measurePreserving_neg_vadd Γ μ γ
    have hae : ((fun x ↦ x + ρ γ) ∘ π) =ᵐ[μ] (π ∘ ((-γ) +ᵥ ·)) :=
      (kroneckerFactorMap_ae_vadd Γ μ herg γ).symm
    rw [Measure.map_map (continuous_add_const (ρ γ)).measurable hπ_meas,
      Measure.map_congr hae, ← Measure.map_map hπ_meas hmpγ.measurable, hmpγ.map_eq]
  have hν_left : ν.IsAddLeftInvariant := by
    refine ⟨fun k ↦ ?_⟩
    have _ : SecondCountableTopology Z := instSecondCountableTopologyKroneckerGroup μ
    have _ : TopologicalSpace.MetrizableSpace Z :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable Z
    have _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
    have _ : (ν.map (k + ·)).Regular := Measure.Regular.map (Homeomorph.addLeft k)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let fC : C(Z, ℝ) := f.toContinuousMap
    have hcont : Continuous fun y : Z ↦ ∫ z, fC (z + y) ∂ν := by
      have hcomp : Continuous fun y : Z ↦ ∫ z, (fC ∘ Neg.neg) (-z + -y) ∂ν :=
        (continuous_integral_apply_neg_add (fC.continuous.comp continuous_neg)
          (HasCompactSupport.of_compactSpace _)).comp continuous_neg
      refine hcomp.congr fun y ↦ integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_apply, neg_add_rev, neg_neg, add_comm]
    have heq_range : (fun y : Z ↦ ∫ z, fC (z + y) ∂ν) ∘ ρ =
        (fun _ : Z ↦ ∫ z, fC z ∂ν) ∘ ρ := by
      ext γ; dsimp only [Function.comp_apply]
      rw [← integral_map (continuous_add_const (ρ γ)).measurable.aemeasurable
        fC.continuous.aestronglyMeasurable, hν_inv_range γ]
    have hall : ∀ y : Z, ∫ z, fC (z + y) ∂ν = ∫ z, fC z ∂ν :=
      congrFun ((denseRange_kroneckerHom Γ μ).equalizer hcont continuous_const heq_range)
    change ∫ z, fC z ∂(ν.map (k + ·)) = ∫ z, fC z ∂ν
    rw [integral_map (continuous_const_add k).aemeasurable fC.continuous.aestronglyMeasurable]
    simpa [add_comm k] using hall k
  have _ : ν.IsAddLeftInvariant := hν_left
  have _ : ν.IsOpenPosMeasure := ⟨fun U hU ⟨z₀, hz₀⟩ hU0 ↦ by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun z : Z ↦ (z - z₀ + ·) '' U)
      (fun z _ ↦ ((Homeomorph.addLeft (z - z₀)).isOpenMap U hU).mem_nhds
        ⟨z₀, hz₀, sub_add_cancel z z₀⟩)
    have h1 : ν Set.univ ≤ ∑ z ∈ t, ν ((z - z₀ + ·) '' U) :=
      (measure_mono (fun z _ ↦ ht.2 (Set.mem_univ z))).trans (measure_biUnion_finset_le _ _)
    have hsum0 : ∑ z ∈ t, ν ((z - z₀ + ·) '' U) = 0 := Finset.sum_eq_zero fun z _ ↦ by
      have heq : ((z - z₀ + ·) '' U) = ((-(z - z₀)) + ·) ⁻¹' U := by ext y; simp
      rw [heq, ← Measure.map_apply (measurable_const_add _) hU.measurableSet,
        hν_left.map_add_left_eq_self, hU0]
    rw [measure_univ, hsum0] at h1; exact zero_ne_one (le_antisymm h1 zero_le_one).symm⟩
  have _ : ν.IsAddHaarMeasure := ⟨⟩
  exact eq_haarAddProb ν

/-- `GroupRotation.ofZ (-kroneckerHom Γ μ) ∘ kroneckerFactorMap Γ μ herg` is a factor map from
$(X, \mu)$ to `GroupRotation (-kroneckerHom Γ μ)`. -/
theorem isFactorMap_kroneckerFactorMap (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) :
    IsFactorMap Γ (Y := GroupRotation (-(kroneckerHom Γ μ))) μ (kroneckerHaar Γ μ)
      (GroupRotation.ofZ (-(kroneckerHom Γ μ)) ∘ kroneckerFactorMap Γ μ herg) := by
  refine ⟨measurePreserving_kroneckerFactorMap Γ μ herg, fun γ ↦ ?_⟩
  have heq := kroneckerFactorMap_ae_vadd Γ μ herg (-γ); rw [neg_neg] at heq
  filter_upwards [heq] with x hx
  change GroupRotation.ofZ (-(kroneckerHom Γ μ)) (kroneckerFactorMap Γ μ herg (γ +ᵥ x)) =
    γ +ᵥ GroupRotation.ofZ (-(kroneckerHom Γ μ)) (kroneckerFactorMap Γ μ herg x)
  rw [hx, GroupRotation.vadd_ofZ, AddMonoidHom.neg_apply, map_neg]

/-- **Equation (5.6)** (line 361): for any measurable $D \subseteq X$,
there exists a Borel measurable $g : Z \to [0, 1]$ with $\int g\,dm = \mu(D)$ and
$P_{\mathcal{Z}} 1_D = g \circ \pi$ $\mu$-a.e. such that
$g(\pi(x) + \rho(\gamma)) = P_{\mathcal{Z}} 1_D(T^\gamma x)$ for $\mu$-a.e. $x$ and all
$\gamma \in \Gamma$. -/
theorem eqnKroneckerFactor (μ : Measure X) [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    (herg : ErgodicVAdd Γ X μ) {D : Set X} (hD : MeasurableSet D) :
    ∃ g : kroneckerGroup Γ μ → ℝ, Measurable g ∧ (∀ z, g z ∈ Set.Icc 0 1) ∧
      ∫ z, g z ∂kroneckerHaar Γ μ = μ.real D ∧
      μ[D.indicator (1 : X → ℝ) |
        (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)] =ᵐ[μ]
        g ∘ kroneckerFactorMap Γ μ herg ∧
      ∀ γ : Γ,
        (fun x ↦ g (kroneckerFactorMap Γ μ herg x + kroneckerHom Γ μ γ)) =ᵐ[μ]
          fun x ↦ (μ[D.indicator (1 : X → ℝ) |
            (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)])
            ((-γ) +ᵥ x) := by
  let π := kroneckerFactorMap Γ μ herg
  obtain ⟨g, hg_meas, hg_bounds, hg_cond, hg_int⟩ :=
    exists_condExp_factor (mY := KroneckerGroup.instMeasurableSpace)
      (measurePreserving_kroneckerFactorMap Γ μ herg)
      ((integrable_const (1 : ℝ)).indicator hD)
      (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (fun x ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one] at hg_int
  refine ⟨g, hg_meas, hg_bounds, hg_int, hg_cond, fun γ ↦ ?_⟩
  have hshift := (measurePreserving_neg_vadd Γ μ γ).quasiMeasurePreserving.ae_eq_comp hg_cond
  filter_upwards [hshift, kroneckerFactorMap_ae_vadd Γ μ herg γ] with x hx1 hx2
  change (μ[D.indicator (1 : X → ℝ) |
    (KroneckerGroup.instMeasurableSpace).comap π]) ((-γ) +ᵥ x) = g (π ((-γ) +ᵥ x)) at hx1
  change π ((-γ) +ᵥ x) = π x + kroneckerHom Γ μ γ at hx2
  change g (π x + kroneckerHom Γ μ γ) =
    (μ[D.indicator (1 : X → ℝ) | (KroneckerGroup.instMeasurableSpace).comap π]) ((-γ) +ᵥ x)
  rw [hx1, hx2]

open KroneckerGroup in
/-- **Equation (5.7)** (line 365): for any
$\tilde{f} \in L^2(m)$ and any a.e.-strongly measurable $g : Z \to \mathbb{R}$ representing
$P_{\mathcal{Z}} 1_D$,
$\int \tilde{f}(\pi(x)) 1_D(T^{-\gamma} x)\,d\mu(x) = \int \tilde{f}(z) g(z - \rho(\gamma))\,dm(z)$
for all $\gamma \in \Gamma$. -/
theorem eqnKroneckerIntegrate (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) {D : Set X} (hD : MeasurableSet D)
    {fTil g : kroneckerGroup Γ μ → ℝ} (hfTil : MemLp fTil 2 (kroneckerHaar Γ μ))
    (hg_meas : AEStronglyMeasurable g (kroneckerHaar Γ μ))
    (hg_cond : μ[D.indicator (1 : X → ℝ) |
      (KroneckerGroup.instMeasurableSpace).comap (kroneckerFactorMap Γ μ herg)] =ᵐ[μ]
      g ∘ kroneckerFactorMap Γ μ herg) (γ : Γ) :
    ∫ x, fTil (kroneckerFactorMap Γ μ herg x) * (D.indicator (1 : X → ℝ)) (γ +ᵥ x) ∂μ =
      ∫ z, fTil z * g (z - kroneckerHom Γ μ γ) ∂kroneckerHaar Γ μ := by
  let ρ := kroneckerHom Γ μ
  have hD_mem : MemLp (D.indicator (1 : X → ℝ)) 2 μ :=
    MemLp.of_bound (measurable_const.indicator hD).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; by_cases hx : x ∈ D <;> simp [hx])
  exact @integral_mul_comp_vadd_eq_factor Γ X (GroupRotation (-ρ)) _ _ _ _
    KroneckerGroup.instMeasurableSpace _ (GroupRotation.instMeasurableConstVAdd (-ρ))
    μ (kroneckerHaar Γ μ) _ _ (GroupRotation.vaddInvariantMeasure (-ρ) (kroneckerHaar Γ μ))
    _ (isFactorMap_kroneckerFactorMap Γ μ herg) fTil g hfTil hg_meas
    (D.indicator 1) hD_mem hg_cond γ

/-- **Orthogonality to joint eigenfunctions** (§5.4): if $h : X \to \mathbb{R}$ is measurable,
bounded by $1$, and orthogonal to every bounded $\pi^{-1}(\mathcal{Z})$-measurable function
$\tilde{f} \circ \pi$, then $h \in L^2(\pi^{-1}(\mathcal{Z}))^\perp$ is orthogonal in $L^2(\mu)$
to every joint $\Gamma$-eigenfunction $v \in L^2(\mu)$. -/
theorem inner_eq_zero_of_orthogonal_factor (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ)
    {h : X → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ 1)
    (horth : ∀ fTil : kroneckerGroup Γ μ → ℝ, Measurable fTil → (∀ z, |fTil z| ≤ 1) →
      ∫ x, fTil (kroneckerFactorMap Γ μ herg x) * h x ∂μ = 0)
    (v : Lp ℂ 2 μ)
    (hv_eig : ∀ γ : Γ, ∃ c : ℂ,
      Lp.compMeasurePreservingₗᵢ ℂ ((-γ) +ᵥ ·) (measurePreserving_neg_vadd Γ μ γ) v = c • v) :
    ⟪v, (MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hh_meas.aestronglyMeasurable : AEStronglyMeasurable h μ)) 1 (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hh_bdd x)).toLp
      (fun x ↦ (h x : ℂ))⟫_ℂ = 0 := by
  by_cases hv0 : v = 0
  · subst hv0; exact inner_zero_left _
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  choose c hc using hv_eig
  have hc_norm : ∀ γ : Γ, ‖c γ‖ = 1 := fun γ ↦ by
    have hiso := (Lp.compMeasurePreservingₗᵢ ℂ ((-γ) +ᵥ ·)
      (measurePreserving_neg_vadd Γ μ γ)).norm_map v
    rw [hc γ, norm_smul] at hiso
    exact mul_right_cancel₀ hv_norm_pos.ne' (hiso.trans (one_mul ‖v‖).symm)
  let cCircle : Γ → Circle := fun γ ↦ ⟨c γ, mem_sphere_zero_iff_norm.mpr (hc_norm γ)⟩
  have hc_zero : c 0 = 1 := by
    have h0 := hc 0
    have hcomp : Lp.compMeasurePreservingₗᵢ ℂ ((-(0 : Γ)) +ᵥ ·)
        (measurePreserving_neg_vadd Γ μ 0) v = v := Lp.ext (by
      filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_neg_vadd Γ μ 0)] with x hx
      change (Lp.compMeasurePreserving ((-(0 : Γ)) +ᵥ ·)
        (measurePreserving_neg_vadd Γ μ 0) v : X → ℂ) x = (v : X → ℂ) x
      rw [hx, Function.comp_apply, neg_zero, zero_vadd])
    rw [hcomp] at h0; exact smul_left_injective ℂ hv0 (h0.symm.trans (one_smul ℂ v).symm)
  have hc_add : ∀ γ₁ γ₂ : Γ, c (γ₁ + γ₂) = c γ₁ * c γ₂ := fun γ₁ γ₂ ↦ by
    have h12 := hc (γ₁ + γ₂); have h1 := hc γ₁; have h2 := hc γ₂
    have hcomp : Lp.compMeasurePreservingₗᵢ ℂ ((-(γ₁ + γ₂)) +ᵥ ·)
        (measurePreserving_neg_vadd Γ μ (γ₁ + γ₂)) v =
        Lp.compMeasurePreservingₗᵢ ℂ ((-γ₂) +ᵥ ·) (measurePreserving_neg_vadd Γ μ γ₂)
          (Lp.compMeasurePreservingₗᵢ ℂ ((-γ₁) +ᵥ ·) (measurePreserving_neg_vadd Γ μ γ₁) v) :=
      Lp.ext (by
        have hmp1 := measurePreserving_neg_vadd Γ μ γ₁
        have hmp2 := measurePreserving_neg_vadd Γ μ γ₂
        have hmp12 := measurePreserving_neg_vadd Γ μ (γ₁ + γ₂)
        filter_upwards [Lp.coeFn_compMeasurePreserving v hmp12,
          Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving ((-γ₁) +ᵥ ·) hmp1 v) hmp2,
          hmp2.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving v hmp1)] with x ha hb hc'
        change (Lp.compMeasurePreserving ((-(γ₁ + γ₂)) +ᵥ ·) hmp12 v : X → ℂ) x =
          (Lp.compMeasurePreserving ((-γ₂) +ᵥ ·) hmp2
            (Lp.compMeasurePreserving ((-γ₁) +ᵥ ·) hmp1 v) : X → ℂ) x
        rw [ha, hb, hc', Function.comp_apply, Function.comp_apply, Function.comp_apply,
          neg_add_rev, add_comm (-γ₂) (-γ₁), add_vadd])
    rw [hcomp, h1, map_smul, h2, smul_smul] at h12
    exact (smul_left_injective ℂ hv0 h12).symm
  let χ₀ : Multiplicative Γ →* Circle :=
    { toFun := fun m ↦ cCircle m.toAdd, map_one' := Subtype.ext hc_zero,
      map_mul' := fun m₁ m₂ ↦ Subtype.ext (hc_add m₁.toAdd m₂.toAdd) }
  have hv_ae_eig : ∀ γ : Γ,
      (fun x ↦ (v : X → ℂ) ((-γ) +ᵥ x)) =ᵐ[μ]
        fun x ↦ (χ₀ (Multiplicative.ofAdd γ) : ℂ) * (v : X → ℂ) x := fun γ ↦ by
    have hmp := measurePreserving_neg_vadd Γ μ γ
    have hcγ : Lp.compMeasurePreservingₗᵢ ℂ ((-γ) +ᵥ ·) hmp v = c γ • v := hc γ
    filter_upwards [Lp.coeFn_compMeasurePreserving v hmp, Lp.coeFn_smul (c γ) v] with x hx1 hx2
    have heq : (Lp.compMeasurePreserving ((-γ) +ᵥ ·) hmp v : X → ℂ) x =
        ((c γ • v : Lp ℂ 2 μ) : X → ℂ) x :=
      congrFun (congrArg (fun w : Lp ℂ 2 μ ↦ (w : X → ℂ)) hcγ) x
    rw [hx1, hx2] at heq; exact heq
  have hv_norm_ae : ∀ᵐ x ∂μ, ‖(v : X → ℂ) x‖ = ‖v‖ := by
    obtain ⟨r, hr⟩ := ae_eq_const_of_forall_neg_vadd_ae_eq herg
      (continuous_norm.measurable.comp (Lp.stronglyMeasurable v).measurable) fun γ ↦ by
        filter_upwards [hv_ae_eig γ] with x hx
        change ‖(v : X → ℂ) ((-γ) +ᵥ x)‖ = ‖(v : X → ℂ) x‖
        rw [hx, norm_mul, Circle.norm_coe, one_mul]
    have hr_nonneg : 0 ≤ r := by
      obtain ⟨x, hx⟩ := hr.exists; change ‖(v : X → ℂ) x‖ = r at hx; rw [← hx]; exact norm_nonneg _
    have hsq : r ^ 2 = ‖v‖ ^ 2 := by
      have hinner : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hcalc : ⟪v, v⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hae : (fun x ↦ ⟪(v : X → ℂ) x, (v : X → ℂ) x⟫_ℂ) =ᵐ[μ]
            fun _ ↦ ((r ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hr] with x hx
          change ‖(v : X → ℂ) x‖ = r at hx; rw [inner_self_eq_norm_sq_to_K, hx]; norm_cast
        rw [integral_congr_ae hae]; simp
      exact Complex.ofReal_injective (hinner.trans hcalc).symm
    have hr_eq : r = ‖v‖ := by nlinarith [hv_norm_pos]
    filter_upwards [hr] with x hx; change ‖(v : X → ℂ) x‖ = r at hx; exact hx.trans hr_eq
  have hχ₀_mem : χ₀ ∈ eigenCharacters Γ μ := by
    rw [mem_eigenCharacters_iff]
    refine ⟨fun x ↦ ((‖v‖⁻¹ : ℝ) : ℂ) * (v : X → ℂ) x,
      aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable v), ?_, fun γ ↦ ?_⟩
    · filter_upwards [hv_norm_ae] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
        hx, inv_mul_cancel₀ hv_norm_pos.ne']
    · filter_upwards [hv_ae_eig γ] with x hx; rw [hx]; ring
  let χ : EigenCharacterDual Γ μ := ⟨⟨χ₀, hχ₀_mem⟩⟩
  obtain ⟨u, hu_meas, hu_eig, hπ_eval⟩ := (exists_kroneckerFactorData Γ μ herg).choose_spec.2.2 χ
  have hcircle_unit : ∀ z : Circle, (z : ℂ) * star (z : ℂ) = 1 := fun z ↦ by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  obtain ⟨α, hα⟩ : ∃ α : ℂ, (fun x ↦ (v : X → ℂ) x * star (u x : ℂ)) =ᵐ[μ] fun _ ↦ α := by
    refine ae_eq_const_of_forall_neg_vadd_ae_eq herg
      ((Lp.stronglyMeasurable v).measurable.mul
        (continuous_star.measurable.comp (Measurable.subtype_val hu_meas))) fun γ ↦ ?_
    filter_upwards [hv_ae_eig γ, hu_eig γ] with x h1 h2
    have h2' : (u ((-γ) +ᵥ x) : ℂ) = (χ₀ (Multiplicative.ofAdd γ) : ℂ) * (u x : ℂ) :=
      congrArg Subtype.val h2
    change (v : X → ℂ) ((-γ) +ᵥ x) * star (u ((-γ) +ᵥ x) : ℂ) = (v : X → ℂ) x * star (u x : ℂ)
    rw [h1, h2', star_mul']
    linear_combination ((v : X → ℂ) x * star (u x : ℂ)) * hcircle_unit (χ₀ (Multiplicative.ofAdd γ))
  let π := kroneckerFactorMap Γ μ herg
  have hv_factor : (v : X → ℂ) =ᵐ[μ] fun x ↦ α * ((Additive.toMul (π x)) χ : ℂ) := by
    filter_upwards [hα, hπ_eval] with x hx1 hx2
    change (v : X → ℂ) x * star (u x : ℂ) = α at hx1
    have hx2' : ((Additive.toMul (π x)) χ : ℂ) = (u x : ℂ) := congrArg Subtype.val hx2
    have hunit : star (u x : ℂ) * (u x : ℂ) = 1 := (mul_comm _ _).trans (hcircle_unit (u x))
    linear_combination (v : X → ℂ) x * hunit.symm + (u x : ℂ) * hx1 - α * hx2'
  let hMem : MemLp (fun x ↦ (h x : ℂ)) 2 μ :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hh_meas.aestronglyMeasurable : AEStronglyMeasurable h μ)) 1 (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hh_bdd x)
  rw [L2.inner_def]
  have hae_inner : (fun x ↦ ⟪(v : X → ℂ) x, (hMem.toLp (fun x ↦ (h x : ℂ)) : X → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ star α * (star ((Additive.toMul (π x)) χ : ℂ) * (h x : ℂ)) := by
    filter_upwards [hv_factor, hMem.coeFn_toLp] with x hxv hxh
    rw [hxv, hxh, RCLike.inner_apply, map_mul, ← Complex.star_def]; ring
  rw [integral_congr_ae hae_inner, integral_const_mul]
  let fRe : kroneckerGroup Γ μ → ℝ := fun z ↦ (star ((Additive.toMul z) χ : ℂ)).re
  let fIm : kroneckerGroup Γ μ → ℝ := fun z ↦ (star ((Additive.toMul z) χ : ℂ)).im
  have hchar_meas : Measurable (fun z : kroneckerGroup Γ μ ↦ ((Additive.toMul z) χ : ℂ)) :=
    Measurable.subtype_val ((continuous_apply χ).comp
      (isInducing_kroneckerGroup_eval μ).continuous).measurable
  have hfRe_meas : Measurable fRe :=
    Complex.continuous_re.measurable.comp (continuous_star.measurable.comp hchar_meas)
  have hfIm_meas : Measurable fIm :=
    Complex.continuous_im.measurable.comp (continuous_star.measurable.comp hchar_meas)
  have hfRe_bdd : ∀ z, |fRe z| ≤ 1 := fun z ↦
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe])
  have hfIm_bdd : ∀ z, |fIm z| ≤ 1 := fun z ↦
    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_star, Circle.norm_coe])
  have hint_part : ∀ (f : kroneckerGroup Γ μ → ℝ), Measurable f → (∀ z, |f z| ≤ 1) →
      Integrable (fun x ↦ ((f (π x) * h x : ℝ) : ℂ)) μ := fun f hf_m hf_b ↦
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hf_m.comp (measurable_kroneckerFactorMap Γ μ herg)).mul hh_meas).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        nlinarith [hf_b (π x), hh_bdd x, abs_nonneg (f (π x)), abs_nonneg (h x)])
  have hsplit : (fun x ↦ star ((Additive.toMul (π x)) χ : ℂ) * (h x : ℂ)) =
      fun x ↦ ((fRe (π x) * h x : ℝ) : ℂ) + Complex.I * ((fIm (π x) * h x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp [fRe, fIm]
  rw [hsplit, integral_add (hint_part fRe hfRe_meas hfRe_bdd)
    ((hint_part fIm hfIm_meas hfIm_bdd).const_mul Complex.I),
    integral_const_mul, integral_complex_ofReal (f := fun x ↦ fRe (π x) * h x),
    integral_complex_ofReal (f := fun x ↦ fIm (π x) * h x),
    horth fRe hfRe_meas hfRe_bdd, horth fIm hfIm_meas hfIm_bdd]
  simp

/-- **Existence of the Kronecker factor** (§5.2, line 310): every ergodic probability
$\Gamma$-system $(X, \mathscr{X}, \mu, T)$ on a second-countable Borel space admits a compact
Hausdorff second-countable Borel abelian group $Z$ with normalized Haar probability measure $m$,
a homomorphism $\rho : \Gamma \to+ Z$ with dense range, and a Borel measurable factor map
$\pi : X \to Z$ satisfying $\pi((-\gamma) +_v x) = \pi(x) + \rho(\gamma)$ $\mu$-a.e., Equations
(5.6) and (5.7), and orthogonality of $L^2(\pi^{-1}(\mathcal{Z}))^\perp$ to all joint
$\Gamma$-eigenfunctions. -/
theorem exists_kroneckerFactor (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    [IsProbabilityMeasure μ] (herg : ErgodicVAdd Γ X μ) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (mZ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : SecondCountableTopology Z)
      (m : Measure Z) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (ρ : Γ →+ Z) (π : X → Z),
      DenseRange ρ ∧ Measurable π ∧ MeasurePreserving π μ m ∧
      IsFactorMap Γ (Y := GroupRotation (-ρ)) μ m (GroupRotation.ofZ (-ρ) ∘ π) ∧
      (∀ γ : Γ, (fun x ↦ π ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ γ) ∧
      (∀ {D : Set X}, MeasurableSet D →
        ∃ g : Z → ℝ, Measurable g ∧ (∀ z, g z ∈ Set.Icc 0 1) ∧
          ∫ z, g z ∂m = μ.real D ∧
          μ[D.indicator (1 : X → ℝ) | mZ.comap π] =ᵐ[μ] g ∘ π ∧
          (∀ γ : Γ,
            (fun x ↦ g (π x + ρ γ)) =ᵐ[μ]
              fun x ↦ (μ[D.indicator (1 : X → ℝ) | mZ.comap π]) ((-γ) +ᵥ x)) ∧
          (∀ {fTil : Z → ℝ}, MemLp fTil 2 m → ∀ γ : Γ,
            ∫ x, fTil (π x) * (D.indicator (1 : X → ℝ)) (γ +ᵥ x) ∂μ =
              ∫ z, fTil z * g (z - ρ γ) ∂m)) ∧
      (∀ {h : X → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ 1),
        (∀ fTil : Z → ℝ, Measurable fTil → (∀ z, |fTil z| ≤ 1) →
          ∫ x, fTil (π x) * h x ∂μ = 0) →
        ∀ v : Lp ℂ 2 μ,
          (∀ γ : Γ, ∃ c : ℂ,
            Lp.compMeasurePreservingₗᵢ ℂ ((-γ) +ᵥ ·) (measurePreserving_neg_vadd Γ μ γ) v =
              c • v) →
          ⟪v, (MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hh_meas.aestronglyMeasurable : AEStronglyMeasurable h μ)) 1
            (Eventually.of_forall fun x ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hh_bdd x)).toLp
            (fun x ↦ (h x : ℂ))⟫_ℂ = 0) := by
  refine ⟨kroneckerGroup Γ μ, KroneckerGroup.instAddCommGroup, KroneckerGroup.instTopologicalSpace,
    KroneckerGroup.instIsTopologicalAddGroup, KroneckerGroup.instCompactSpace,
    KroneckerGroup.instT2Space, KroneckerGroup.instMeasurableSpace,
    KroneckerGroup.instBorelSpace, instSecondCountableTopologyKroneckerGroup μ,
    kroneckerHaar Γ μ, instIsAddHaarMeasureKroneckerHaar μ,
    instIsProbabilityMeasureKroneckerHaar μ, kroneckerHom Γ μ, kroneckerFactorMap Γ μ herg,
    denseRange_kroneckerHom Γ μ, measurable_kroneckerFactorMap Γ μ herg,
    measurePreserving_kroneckerFactorMap Γ μ herg, isFactorMap_kroneckerFactorMap Γ μ herg,
    kroneckerFactorMap_ae_vadd Γ μ herg, fun {D} hD ↦ ?_,
    fun {h} hh_meas hh_bdd horth v hv_eig ↦
      inner_eq_zero_of_orthogonal_factor Γ μ herg hh_meas hh_bdd horth v hv_eig⟩
  obtain ⟨g, hg_meas, hg_bounds, hg_int, hg_cond, hg_shift⟩ := eqnKroneckerFactor Γ μ herg hD
  exact ⟨g, hg_meas, hg_bounds, hg_int, hg_cond, hg_shift, fun hfTil γ ↦
    eqnKroneckerIntegrate Γ μ herg hD hfTil hg_meas.aestronglyMeasurable hg_cond γ⟩

end ErgodicSystem

end KroneckerFactorConstruction

end Papers.arxiv_1608_02111
