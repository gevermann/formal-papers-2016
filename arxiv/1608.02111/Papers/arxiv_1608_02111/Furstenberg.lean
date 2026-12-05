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

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_1608_02111.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Measure-Preserving Actions, Factors, Compact Group Rotations, and Furstenberg Correspondence

Measure-preserving additive actions, factor maps and conditional expectation factorizations,
compact Hausdorff abelian group rotations and their ergodicity characterization, and the ergonomic
Furstenberg correspondence principle on arbitrary countable abelian groups $\Gamma$ in Lean with
standard axioms for Griesmer's *Bohr neighborhoods in three-fold difference sets*
(`arXiv:1608.02111v1`, §§5.1–5.3).

## Main declarations

- **Measure-preserving actions & set translates**:
  `measure_preimage_neg_vadd`, `measure_inter_preimage_neg_vadd`, `integral_mul_comp_vadd`,
  `vaddSet`, `vaddSet_def`, `mem_vaddSet`, `mem_vaddSet_iff_neg_vadd_mem`,
  `measurableSet_vaddSet`.
- **Factor maps & conditional expectation**:
  `IsFactorMap`, `isFactorMap_def`, `isFactorMap_iff`, `exists_condExp_factor`,
  `integral_mul_comp_vadd_eq_factor`.
- **Compact group rotations**:
  `GroupRotation`, `GroupRotation.toZ`, `GroupRotation.ofZ`,
  `ergodicVAdd_groupRotation_iff_denseRange`.
- **Ergodic Furstenberg correspondence on countable abelian groups**:
  `indicatorBoolGroup`, `orbitClosureGroup`, `originPointGroup`, `originCylinderGroup`,
  `isClopen_originCylinderGroup`, `dense_orbit_originPointGroup`,
  `furstenberg_correspondence_ergodic`, `exists_ergodic_witness_diff_threefold`.

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Equation (5.1): `measure_preimage_neg_vadd`, `measure_inter_preimage_neg_vadd`.
- Equation (5.3): `integral_mul_comp_vadd`.
- Equation (5.4): `IsFactorMap`, `exists_condExp_factor`.
- Equation (5.5): `integral_mul_comp_vadd_eq_factor`.
- Section 5.2 (group rotations & ergodicity iff dense range): `GroupRotation`,
  `ergodicVAdd_groupRotation_iff_denseRange`.
- Lemma 5.1 (and Section 5.3 `A · D` notation): `vaddSet`, `orbitClosureGroup`,
  `originCylinderGroup`, `furstenberg_correspondence_ergodic`,
  `exists_ergodic_witness_diff_threefold`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise symmDiff

namespace Papers.arxiv_1608_02111

/-! ### 1. Measure-Preserving Actions and Pointwise Action Unions (§5.1, §5.3) -/

section BasicIdentities

section SetAction

variable {Γ X : Type*} [AddGroup Γ] [AddAction Γ X]

/-- Pointwise action union $A \cdot D = \bigcup_{a \in A} (a +_v D)$ (§5.3, line 329). -/
def vaddSet (A : Set Γ) (D : Set X) : Set X :=
  ⋃ a ∈ A, (a +ᵥ ·) '' D

/-- Definitional unfolding of `vaddSet`. -/
theorem vaddSet_def (A : Set Γ) (D : Set X) :
    vaddSet A D = ⋃ a ∈ A, (a +ᵥ ·) '' D := rfl

@[simp, grind =]
theorem mem_vaddSet {A : Set Γ} {D : Set X} {x : X} :
    x ∈ vaddSet A D ↔ ∃ a ∈ A, ∃ d ∈ D, a +ᵥ d = x := by
  simp only [vaddSet_def, Set.mem_iUnion, Set.mem_image, exists_prop]

/-- Equivalence with preimage shifts: $x \in A \cdot D$ iff $((-a) +_v x) \in D$ for some
$a \in A$. -/
theorem mem_vaddSet_iff_neg_vadd_mem {A : Set Γ} {D : Set X} {x : X} :
    x ∈ vaddSet A D ↔ ∃ a ∈ A, (-a) +ᵥ x ∈ D := by
  rw [mem_vaddSet]
  exact ⟨by rintro ⟨a, ha, d, hd, rfl⟩; exact ⟨a, ha, by simpa using hd⟩,
    fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, (-a) +ᵥ x, hx, vadd_neg_vadd a x⟩⟩

/-- Representation of `vaddSet A D` as a union of preimages
$\bigcup_{a \in A} (-a +_v \cdot)^{-1} D$. -/
theorem vaddSet_eq_biUnion_preimage (A : Set Γ) (D : Set X) :
    vaddSet A D = ⋃ a ∈ A, ((-a) +ᵥ ·) ⁻¹' D := by
  ext x
  rw [mem_vaddSet_iff_neg_vadd_mem]
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]

end SetAction

section MeasureIdentities

variable {Γ X : Type*} [AddGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  {μ : Measure X} [VAddInvariantMeasure Γ X μ]

/-- Measurability of $A \cdot D$ when $\Gamma$ is countable and $D$ is measurable. -/
theorem measurableSet_vaddSet [Countable Γ] [MeasurableConstVAdd Γ X]
    (A : Set Γ) {D : Set X} (hD : MeasurableSet D) :
    MeasurableSet (vaddSet A D) := by
  rw [vaddSet_eq_biUnion_preimage]
  exact MeasurableSet.biUnion A.to_countable fun a _ ↦ measurable_const_vadd (-a) hD

/-- Measure preservation of preimages (Equation (5.1)):
$\mu(T^{-\gamma} D) = \mu((-\gamma +_v \cdot)^{-1} D) = \mu(D)$ for measurable $D \subseteq X$. -/
theorem measure_preimage_neg_vadd (γ : Γ) {D : Set X} (hD : MeasurableSet D) :
    μ (((-γ) +ᵥ ·) ⁻¹' D) = μ D :=
  VAddInvariantMeasure.measure_preimage_vadd (-γ) hD

/-- Shifted intersection identity (§5.1): for measurable $C, D \subseteq X$ and $a, \gamma \in
\Gamma$, $\mu(C \cap (-\gamma +_v \cdot)^{-1} D) =
\mu(((-a) +_v \cdot)^{-1} C \cap ((-(a + \gamma)) +_v \cdot)^{-1} D)$. -/
theorem measure_inter_preimage_neg_vadd [MeasurableConstVAdd Γ X] (a γ : Γ) {C D : Set X}
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    μ (C ∩ ((-γ) +ᵥ ·) ⁻¹' D) =
      μ (((-a) +ᵥ ·) ⁻¹' C ∩ ((-(a + γ)) +ᵥ ·) ⁻¹' D) := by
  have hm : MeasurableSet (C ∩ ((-γ) +ᵥ ·) ⁻¹' D) :=
    hC.inter (measurable_const_vadd (-γ) hD)
  rw [← VAddInvariantMeasure.measure_preimage_vadd (-a) hm]
  congr 1
  ext x
  simp [vadd_vadd, neg_add_rev]

/-- $L^2$ adjoint identity for measure-preserving additive actions (Equation (5.3)):
$\int f(x) g(\gamma +_v x)\,d\mu(x) = \int f((-\gamma) +_v x) g(x)\,d\mu(x)$ for strongly
measurable $f, g : X \to \mathbb{K}$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$). -/
theorem integral_mul_comp_vadd [MeasurableConstVAdd Γ X] {𝕜 : Type*} [RCLike 𝕜]
    (γ : Γ) {f g : X → 𝕜} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫ x, f x * g (γ +ᵥ x) ∂μ = ∫ x, f ((-γ) +ᵥ x) * g x ∂μ := by
  have hmp : MeasurePreserving (γ +ᵥ ·) μ μ :=
    ⟨measurable_const_vadd γ, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd γ) hs]
      exact VAddInvariantMeasure.measure_preimage_vadd γ hs⟩
  have hmp_neg : MeasurePreserving ((-γ) +ᵥ ·) μ μ :=
    ⟨measurable_const_vadd (-γ), Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd (-γ)) hs]
      exact VAddInvariantMeasure.measure_preimage_vadd (-γ) hs⟩
  have hf_neg : AEStronglyMeasurable (fun y ↦ f ((-γ) +ᵥ y)) μ :=
    hf.comp_measurePreserving hmp_neg
  have hprod : AEStronglyMeasurable (fun y ↦ f ((-γ) +ᵥ y) * g y) (μ.map (γ +ᵥ ·)) := by
    rw [hmp.map_eq]
    exact hf_neg.mul hg
  calc ∫ x, f x * g (γ +ᵥ x) ∂μ
      = ∫ x, f ((-γ) +ᵥ (γ +ᵥ x)) * g (γ +ᵥ x) ∂μ := by
        congr 1; ext x; rw [neg_vadd_vadd]
    _ = ∫ y, f ((-γ) +ᵥ y) * g y ∂(μ.map (γ +ᵥ ·)) :=
        (integral_map (measurable_const_vadd γ).aemeasurable hprod).symm
    _ = ∫ y, f ((-γ) +ᵥ y) * g y ∂μ := by rw [hmp.map_eq]

end MeasureIdentities

end BasicIdentities

/-! ### 2. Factor Maps and Conditional Expectation Factorization (§5.1) -/

section Factors

/-- Predicate stating that $\pi : X \to Y$ is a **factor map** between $\Gamma$-actions
$(X, \mu)$ and $(Y, \nu)$ (Equation (5.4)): $\pi$ is measure-preserving from $\mu$ to
$\nu$, and $\pi(\gamma +_v x) = \gamma +_v \pi(x)$ for $\mu$-a.e. $x \in X$ and all $\gamma \in
\Gamma$. -/
def IsFactorMap (Γ : Type*) {X Y : Type*} [VAdd Γ X] [VAdd Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (π : X → Y) : Prop :=
  MeasurePreserving π μ ν ∧ ∀ γ : Γ, (fun x ↦ π (γ +ᵥ x)) =ᵐ[μ] fun x ↦ γ +ᵥ π x

/-- Definitional unfolding of `IsFactorMap`. -/
theorem isFactorMap_def (Γ : Type*) {X Y : Type*} [VAdd Γ X] [VAdd Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (π : X → Y) :
    IsFactorMap Γ μ ν π =
      (MeasurePreserving π μ ν ∧ ∀ γ : Γ, (fun x ↦ π (γ +ᵥ x)) =ᵐ[μ] fun x ↦ γ +ᵥ π x) := rfl

@[simp, grind =]
theorem isFactorMap_iff {Γ X Y : Type*} [VAdd Γ X] [VAdd Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {π : X → Y} :
    IsFactorMap Γ μ ν π ↔
      MeasurePreserving π μ ν ∧ ∀ γ : Γ, (fun x ↦ π (γ +ᵥ x)) =ᵐ[μ] fun x ↦ γ +ᵥ π x := Iff.rfl

/-- Conditional expectation factorization along a factor map: for any measure-preserving map
$\pi : X \to Y$ on finite measure spaces and any integrable $g : X \to \mathbb{R}$ with
$0 \le g \le 1$, there exists a measurable function $\tilde{g} : Y \to [0, 1]$ such that
$\mu[g \mid \pi^{-1}(\mathscr{Y})] =^{\mathrm{a.e.}}_\mu \tilde{g} \circ \pi$ and
$\int \tilde{g}\,d\nu = \int g\,d\mu$. -/
theorem exists_condExp_factor {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {π : X → Y} (hπ : MeasurePreserving π μ ν) {g : X → ℝ} (hg_int : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∃ gTil : Y → ℝ, Measurable gTil ∧ (∀ y, 0 ≤ gTil y ∧ gTil y ≤ 1) ∧
      μ[g | mY.comap π] =ᵐ[μ] (gTil ∘ π) ∧ ∫ y, gTil y ∂ν = ∫ x, g x ∂μ := by
  have hm_le : mY.comap π ≤ mX := hπ.measurable.comap_le
  obtain ⟨h, hh_sm, hh_eq⟩ :=
    (stronglyMeasurable_condExp (m := mY.comap π) (μ := μ) (f := g)).exists_eq_measurable_comp
  let gTil : Y → ℝ := fun y ↦ max 0 (min 1 (h y))
  have hgTil_meas : Measurable gTil :=
    measurable_const.max (measurable_const.min hh_sm.measurable)
  have hg_cond0 : (fun _ : X ↦ (0 : ℝ)) ≤ᵐ[μ] μ[g | mY.comap π] :=
    condExp_nonneg (Eventually.of_forall hg0)
  have hg_cond1 : μ[g | mY.comap π] ≤ᵐ[μ] (fun _ : X ↦ (1 : ℝ)) := by
    have hc1 : μ[(fun _ : X ↦ (1 : ℝ)) | mY.comap π] = fun _ ↦ (1 : ℝ) :=
      condExp_const hm_le (1 : ℝ)
    rw [← hc1]
    exact condExp_mono hg_int (integrable_const (1 : ℝ)) (Eventually.of_forall hg1)
  have hae : μ[g | mY.comap π] =ᵐ[μ] (gTil ∘ π) := by
    filter_upwards [hg_cond0, hg_cond1] with x hx0 hx1
    have hx_eq : μ[g | mY.comap π] x = h (π x) := congrFun hh_eq x
    have hx0' : 0 ≤ h (π x) := hx_eq ▸ hx0
    have hx1' : h (π x) ≤ 1 := hx_eq ▸ hx1
    rw [hx_eq]
    dsimp only [Function.comp_apply, gTil]
    rw [min_eq_right hx1', max_eq_right hx0']
  refine ⟨gTil, hgTil_meas, fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    hae, ?_⟩
  calc ∫ y, gTil y ∂ν
      = ∫ y, gTil y ∂(μ.map π) := by rw [← hπ.map_eq]
    _ = ∫ x, gTil (π x) ∂μ :=
        integral_map hπ.measurable.aemeasurable hgTil_meas.aestronglyMeasurable
    _ = ∫ x, μ[g | mY.comap π] x ∂μ := integral_congr_ae hae.symm
    _ = ∫ x, g x ∂μ := integral_condExp hm_le

/-- Factor integration identity (Equation (5.5)): if $\pi : X \to Y$ is a factor map
from $(X, \mu)$ to $(Y, \nu)$, $\tilde{f} \in L^2(\nu)$, $g \in L^2(\mu)$, and
$\mu[g \mid \pi^{-1}(\mathscr{Y})] =^{\mathrm{a.e.}}_\mu \tilde{g} \circ \pi$ for an
a.e.-strongly measurable $\tilde{g} : Y \to \mathbb{R}$, then for every $\gamma \in \Gamma$:
$\int \tilde{f}(\pi(x)) g(\gamma +_v x)\,d\mu(x) =
\int \tilde{f}(y) \tilde{g}(\gamma +_v y)\,d\nu(y)$. -/
theorem integral_mul_comp_vadd_eq_factor {Γ X Y : Type*} [AddGroup Γ]
    [AddAction Γ X] [AddAction Γ Y] [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [MeasurableConstVAdd Γ X] [MeasurableConstVAdd Γ Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [VAddInvariantMeasure Γ X μ] [VAddInvariantMeasure Γ Y ν]
    {π : X → Y} (hπ : IsFactorMap Γ μ ν π)
    {fTil gTil : Y → ℝ} (hfTil : MemLp fTil 2 ν) (hgTil_meas : AEStronglyMeasurable gTil ν)
    {g : X → ℝ} (hg : MemLp g 2 μ) (hg_cond : μ[g | mY.comap π] =ᵐ[μ] (gTil ∘ π)) (γ : Γ) :
    ∫ x, fTil (π x) * g (γ +ᵥ x) ∂μ = ∫ y, fTil y * gTil (γ +ᵥ y) ∂ν := by
  have hm_le : mY.comap π ≤ mX := hπ.1.measurable.comap_le
  have hmp_ν : MeasurePreserving ((-γ) +ᵥ ·) ν ν :=
    ⟨measurable_const_vadd (-γ), Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_vadd (-γ)) hs]
      exact VAddInvariantMeasure.measure_preimage_vadd (-γ) hs⟩
  have hfTil_sub : MemLp (fun y ↦ fTil ((-γ) +ᵥ y)) 2 ν :=
    hfTil.comp_measurePreserving hmp_ν
  let f₀ := hfTil_sub.aestronglyMeasurable.mk (fun y ↦ fTil ((-γ) +ᵥ y))
  have hf₀_sm : StronglyMeasurable[mY.comap π] (fun x ↦ f₀ (π x)) :=
    hfTil_sub.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hf₀_ae : (fun x ↦ fTil ((-γ) +ᵥ π x)) =ᵐ[μ] fun x ↦ f₀ (π x) :=
    hπ.1.quasiMeasurePreserving.ae_eq_comp hfTil_sub.aestronglyMeasurable.ae_eq_mk
  have hf_sub_aem : AEStronglyMeasurable[mY.comap π] (fun x ↦ fTil ((-γ) +ᵥ π x)) μ :=
    ⟨fun x ↦ f₀ (π x), hf₀_sm, hf₀_ae⟩
  have hf_sub_mem : MemLp (fun x ↦ fTil ((-γ) +ᵥ π x)) 2 μ :=
    hfTil_sub.comp_measurePreserving hπ.1
  have hprod_int : Integrable (fun x ↦ fTil ((-γ) +ᵥ π x) * g x) μ :=
    hf_sub_mem.integrable_mul hg
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have heq1 : (fun x ↦ fTil (π ((-γ) +ᵥ x)) * g x) =ᵐ[μ]
      fun x ↦ fTil ((-γ) +ᵥ π x) * g x := by
    filter_upwards [hπ.2 (-γ)] with x hx
    rw [hx]
  have hprodY_meas : AEStronglyMeasurable (fun y ↦ fTil ((-γ) +ᵥ y) * gTil y) (μ.map π) := by
    rw [hπ.1.map_eq]
    exact hfTil_sub.aestronglyMeasurable.mul hgTil_meas
  calc ∫ x, fTil (π x) * g (γ +ᵥ x) ∂μ
      = ∫ x, fTil (π ((-γ) +ᵥ x)) * g x ∂μ :=
        integral_mul_comp_vadd γ (hfTil.aestronglyMeasurable.comp_measurePreserving hπ.1)
          hg.aestronglyMeasurable
    _ = ∫ x, fTil ((-γ) +ᵥ π x) * g x ∂μ := integral_congr_ae heq1
    _ = ∫ x, μ[fun z ↦ fTil ((-γ) +ᵥ π z) * g z | mY.comap π] x ∂μ :=
        (integral_condExp hm_le).symm
    _ = ∫ x, fTil ((-γ) +ᵥ π x) * μ[g | mY.comap π] x ∂μ :=
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hf_sub_aem hprod_int hg_int)
    _ = ∫ x, fTil ((-γ) +ᵥ π x) * gTil (π x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_cond] with x hx
        rw [hx, Function.comp_apply]
    _ = ∫ y, fTil ((-γ) +ᵥ y) * gTil y ∂(μ.map π) :=
        (integral_map hπ.1.measurable.aemeasurable hprodY_meas).symm
    _ = ∫ y, fTil ((-γ) +ᵥ y) * gTil y ∂ν := by rw [hπ.1.map_eq]
    _ = ∫ y, fTil y * gTil (γ +ᵥ y) ∂ν :=
        (integral_mul_comp_vadd γ (μ := ν) hfTil.aestronglyMeasurable hgTil_meas).symm

end Factors

/-! ### 3. Compact Abelian Group Rotations and Ergodicity (§5.2) -/

section GroupRotations

/-- Action carrier synonym for the **group rotation** $R_\rho^\gamma(z) = z + \rho(\gamma)$ of an
additive group $\Gamma$ on an additive abelian group $Z$ via $\rho : \Gamma \to+ Z$ (§5.2). -/
def GroupRotation {Γ Z : Type*} [AddGroup Γ] [AddCommGroup Z] (_ρ : Γ →+ Z) : Type _ := Z

namespace GroupRotation

section Basic

variable {Γ Z : Type*} [AddGroup Γ] [AddCommGroup Z]

/-- Underlying element of $Z$ for a point of `GroupRotation ρ`. -/
def toZ {ρ : Γ →+ Z} (z : GroupRotation ρ) : Z := z

/-- View an element of $Z$ as a point of `GroupRotation ρ`. -/
def ofZ (ρ : Γ →+ Z) (z : Z) : GroupRotation ρ := z

@[simp, grind =]
theorem toZ_ofZ (ρ : Γ →+ Z) (z : Z) : (ofZ ρ z).toZ = z := rfl

@[simp, grind =]
theorem ofZ_toZ {ρ : Γ →+ Z} (z : GroupRotation ρ) : ofZ ρ z.toZ = z := rfl

instance instAddCommGroup (ρ : Γ →+ Z) : AddCommGroup (GroupRotation ρ) :=
  inferInstanceAs (AddCommGroup Z)

instance instTopologicalSpace [TopologicalSpace Z] (ρ : Γ →+ Z) :
    TopologicalSpace (GroupRotation ρ) :=
  inferInstanceAs (TopologicalSpace Z)

instance instIsTopologicalAddGroup [TopologicalSpace Z] [IsTopologicalAddGroup Z] (ρ : Γ →+ Z) :
    IsTopologicalAddGroup (GroupRotation ρ) :=
  inferInstanceAs (IsTopologicalAddGroup Z)

instance instCompactSpace [TopologicalSpace Z] [CompactSpace Z] (ρ : Γ →+ Z) :
    CompactSpace (GroupRotation ρ) :=
  inferInstanceAs (CompactSpace Z)

instance instT2Space [TopologicalSpace Z] [T2Space Z] (ρ : Γ →+ Z) : T2Space (GroupRotation ρ) :=
  inferInstanceAs (T2Space Z)

instance instMeasurableSpace [MeasurableSpace Z] (ρ : Γ →+ Z) :
    MeasurableSpace (GroupRotation ρ) :=
  inferInstanceAs (MeasurableSpace Z)

instance instBorelSpace [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] (ρ : Γ →+ Z) :
    BorelSpace (GroupRotation ρ) :=
  inferInstanceAs (BorelSpace Z)

instance instVAdd (ρ : Γ →+ Z) : VAdd Γ (GroupRotation ρ) where
  vadd γ z := ofZ ρ (z.toZ + ρ γ)

instance instAddAction (ρ : Γ →+ Z) : AddAction Γ (GroupRotation ρ) where
  zero_vadd z := by change ofZ ρ (z.toZ + ρ 0) = z; simp
  add_vadd γ₁ γ₂ z := by
    change ofZ ρ (z.toZ + ρ (γ₁ + γ₂)) = ofZ ρ ((z.toZ + ρ γ₂) + ρ γ₁)
    rw [map_add, add_assoc, add_comm (ρ γ₁) (ρ γ₂)]

@[simp, grind =]
theorem toZ_vadd (ρ : Γ →+ Z) (γ : Γ) (z : GroupRotation ρ) :
    (γ +ᵥ z).toZ = z.toZ + ρ γ := rfl

@[simp, grind =]
theorem vadd_ofZ (ρ : Γ →+ Z) (γ : Γ) (z : Z) :
    γ +ᵥ ofZ ρ z = ofZ ρ (z + ρ γ) := rfl

instance instContinuousConstVAdd [TopologicalSpace Z] [IsTopologicalAddGroup Z] (ρ : Γ →+ Z) :
    ContinuousConstVAdd Γ (GroupRotation ρ) where
  continuous_const_vadd γ := (continuous_id.add continuous_const : Continuous fun z : Z ↦ z + ρ γ)

instance instMeasurableConstVAdd [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] (ρ : Γ →+ Z) :
    MeasurableConstVAdd Γ (GroupRotation ρ) :=
  ⟨fun γ ↦ (continuous_const_vadd γ : Continuous fun z : GroupRotation ρ ↦ γ +ᵥ z).measurable⟩

/-- Right-invariant (in particular Haar) measures on $Z$ are invariant under `GroupRotation ρ`. -/
theorem vaddInvariantMeasure [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] (ρ : Γ →+ Z) (m : Measure Z) [m.IsAddRightInvariant] :
    VAddInvariantMeasure Γ (GroupRotation ρ) m :=
  ⟨fun γ s _ ↦ measure_preimage_add_right m (ρ γ) s⟩

end Basic

end GroupRotation

/-- **Ergodicity characterization of compact group rotations** (§5.2, line 308): for a countable
abelian group $\Gamma$, a compact Hausdorff topological abelian group $Z$ with normalized additive
Haar measure $m$, and a homomorphism $\rho : \Gamma \to+ Z$, the group rotation
`GroupRotation ρ` is ergodic with respect to $m$ if and only if $\rho(\Gamma)$ is dense in $Z$. -/
theorem ergodicVAdd_groupRotation_iff_denseRange {Γ Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (ρ : Γ →+ Z) (m : Measure Z)
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] :
    ErgodicVAdd Γ (GroupRotation ρ) m ↔ DenseRange ρ := by
  let _ : VAddInvariantMeasure Γ (GroupRotation ρ) m := GroupRotation.vaddInvariantMeasure ρ m
  constructor
  · intro herg
    by_contra hnot_dense
    have hcompl_ne : (closure (Set.range ρ))ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      intro hcl
      exact hnot_dense (dense_iff_closure_eq.mpr hcl)
    obtain ⟨z₀, hz₀_not⟩ := hcompl_ne
    let H : AddSubgroup Z :=
      { carrier := closure (Set.range ρ)
        zero_mem' := subset_closure ⟨0, map_zero ρ⟩
        add_mem' := fun hx hy ↦
          map_mem_closure₂ continuous_add hx hy fun _ ⟨γ₁, h₁⟩ _ ⟨γ₂, h₂⟩ ↦
            ⟨γ₁ + γ₂, by rw [map_add, h₁, h₂]⟩
        neg_mem' := fun hx ↦
          map_mem_closure continuous_neg hx fun _ ⟨γ, h⟩ ↦ ⟨-γ, by rw [map_neg, h]⟩ }
    have hH_closed : IsClosed (H : Set Z) := isClosed_closure
    let q := QuotientAddGroup.mk' H
    have hq_cont : Continuous q := QuotientAddGroup.continuous_mk
    have _ : T2Space (Z ⧸ H) := by
      have : IsClosed (H : Set Z) := hH_closed
      infer_instance
    have hqz₀_ne : q z₀ ≠ 0 := fun h0 ↦
      hz₀_not ((QuotientAddGroup.eq_zero_iff z₀).mp h0)
    obtain ⟨W₁, W₂, hW₁_open, hW₂_open, h0_W₁, hqz₀_W₂, hW_disj⟩ :=
      t2_separation hqz₀_ne.symm
    let D : Set (GroupRotation ρ) := q ⁻¹' W₁
    have hD_open : IsOpen (q ⁻¹' W₁ : Set Z) := hW₁_open.preimage hq_cont
    have hD_meas : MeasurableSet D := hD_open.measurableSet
    have hD_pos : 0 < m (q ⁻¹' W₁) := hD_open.measure_pos m ⟨0, by simpa using h0_W₁⟩
    have hDc_open : IsOpen (q ⁻¹' W₂ : Set Z) := hW₂_open.preimage hq_cont
    have hDc_pos : 0 < m (q ⁻¹' W₂) := hDc_open.measure_pos m ⟨z₀, hqz₀_W₂⟩
    have hD_ne_one : m (q ⁻¹' W₁) ≠ 1 := by
      intro hm1
      have hsub : (q ⁻¹' W₂ : Set Z) ⊆ (q ⁻¹' W₁ : Set Z)ᶜ := fun _ hx hxD ↦
        Set.disjoint_left.mp hW_disj hxD hx
      have hcompl0 : m ((q ⁻¹' W₁ : Set Z)ᶜ) = 0 := by
        have hsum : m (q ⁻¹' W₁) + m ((q ⁻¹' W₁ : Set Z)ᶜ) = 1 :=
          (measure_add_measure_compl hD_open.measurableSet).trans measure_univ
        rw [hm1] at hsum
        have h1_ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
        exact (ENNReal.add_right_inj h1_ne).mp (by simpa using hsum)
      exact hDc_pos.ne' (measure_mono_null hsub hcompl0)
    have hD_inv : ∀ γ : Γ, ((γ +ᵥ ·) ⁻¹' D : Set (GroupRotation ρ)) =ᵐ[m] D := fun γ ↦ by
      refine Filter.EventuallyEqSet.of_eq ?_
      ext z
      change q (z.toZ + ρ γ) ∈ W₁ ↔ q z.toZ ∈ W₁
      have hqρ : q (ρ γ) = 0 :=
        (QuotientAddGroup.eq_zero_iff (ρ γ)).mpr (subset_closure ⟨γ, rfl⟩)
      rw [map_add, hqρ, add_zero]
    have haec := herg.aeconst_of_forall_preimage_vadd_ae_eq hD_meas hD_inv
    rw [eventuallyEmptyOrUniv_iff'] at haec
    rcases haec with h0 | huniv
    · exact hD_pos.ne' (ae_eq_empty.mp h0)
    · have hm1 : m (q ⁻¹' W₁) = 1 :=
        (measure_congr (μ := m) (s := q ⁻¹' W₁) (t := Set.univ) huniv).trans measure_univ
      exact hD_ne_one hm1
  · intro hdense
    let G := Multiplicative Γ
    let _ : SMul G Z := ⟨fun g z ↦ z + ρ g.toAdd⟩
    let _ : MulAction G Z :=
      { one_smul := fun z ↦ by change z + ρ (1 : G).toAdd = z; simp [G]
        mul_smul := fun g₁ g₂ z ↦ by
          change z + ρ (g₁ * g₂).toAdd = (z + ρ g₂.toAdd) + ρ g₁.toAdd
          rw [toAdd_mul, map_add]; abel }
    have _ : Countable G := Countable.of_equiv Γ Multiplicative.ofAdd
    have _ : MeasurableConstSMul G Z :=
      ⟨fun g ↦ (continuous_id.add continuous_const :
        Continuous fun z : Z ↦ z + ρ g.toAdd).measurable⟩
    have hm_ext : m ∈ Set.extremePoints ℝ≥0∞
        (TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G Z 1) := by
      rw [mem_extremePoints_iff_left]
      simp only [TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff]
      refine ⟨⟨⟨fun g s _ ↦ measure_preimage_add_right m (ρ g.toAdd) s⟩, measure_univ⟩, ?_⟩
      rintro ν₁ ⟨hinv₁, huniv₁⟩ ν₂ ⟨_, _⟩ ⟨a, b, ha, _, _, hcomb⟩
      have _ : IsProbabilityMeasure ν₁ := ⟨huniv₁⟩
      have hac : Measure.AbsolutelyContinuous ν₁ m :=
        hcomb ▸ (Measure.absolutelyContinuous_smul ha.ne').add_right _
      have _ : ν₁.Regular := hac.regular
      have hmap_add : ∀ k : Z, ν₁.map (· + k) = ν₁ := by
        intro k
        have _ : (ν₁.map (· + k)).Regular := Measure.Regular.map (Homeomorph.addRight k)
        refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
        have hcont : Continuous fun y : Z ↦ ∫ x, f (x + y) ∂ν₁ := by
          have hcomp : Continuous fun y : Z ↦ ∫ x, (f ∘ Neg.neg) (-x + -y) ∂ν₁ :=
            (continuous_integral_apply_neg_add (f.continuous.comp continuous_neg)
              (HasCompactSupport.of_compactSpace _)).comp continuous_neg
          refine hcomp.congr fun y ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [Function.comp_apply, neg_add_rev, neg_neg, add_comm]
        have heq_range : (fun y : Z ↦ ∫ x, f (x + y) ∂ν₁) ∘ ρ =
            (fun _ : Z ↦ ∫ x, f x ∂ν₁) ∘ ρ := by
          ext γ
          have hmeasγ : Measurable (fun x : Z ↦ x + ρ γ) :=
            (continuous_id.add continuous_const).measurable
          have hνγ : ν₁.map (· + ρ γ) = ν₁ := Measure.ext fun s hs ↦ by
            rw [Measure.map_apply hmeasγ hs]
            exact hinv₁.measure_preimage_smul (Multiplicative.ofAdd γ) hs
          calc ∫ x, f (x + ρ γ) ∂ν₁
              = ∫ x, f x ∂(ν₁.map (· + ρ γ)) :=
                (integral_map hmeasγ.aemeasurable f.continuous.aestronglyMeasurable).symm
            _ = ∫ x, f x ∂ν₁ := by rw [hνγ]
        have hall : ∀ y : Z, ∫ x, f (x + y) ∂ν₁ = ∫ x, f x ∂ν₁ :=
          congrFun (hdense.equalizer hcont continuous_const heq_range)
        calc ∫ x, f x ∂(ν₁.map (· + k))
            = ∫ x, f (x + k) ∂ν₁ :=
              integral_map (continuous_id.add continuous_const).aemeasurable
                f.continuous.aestronglyMeasurable
          _ = ∫ x, f x ∂ν₁ := hall k
      have _ : ν₁.IsAddLeftInvariant := ⟨fun k ↦ by
        have hfn : (k + ·) = (· + k) := funext fun x ↦ add_comm k x
        rw [hfn]; exact hmap_add k⟩
      have hsmul : ν₁ = Measure.addHaarScalarFactor ν₁ m • m :=
        Measure.isAddInvariant_eq_smul_of_compactSpace ν₁ m
      have hfac : Measure.addHaarScalarFactor ν₁ m = 1 := by
        have huniv := congrArg (fun μ : Measure Z ↦ μ Set.univ) hsmul
        rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
          mul_one] at huniv
        exact ENNReal.coe_eq_one.mp huniv.symm
      rw [hsmul, hfac, one_smul]
    have herg_smul : ErgodicSMul G Z m := ErgodicSMul.of_mem_extremePoints hm_ext
    refine ⟨fun {s} hs hpre ↦ herg_smul.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ ?_⟩
    exact hpre g.toAdd

end GroupRotations

/-! ### 4. Ergodic Furstenberg Correspondence on Countable Abelian Groups (§5.3) -/

section FurstenbergCorrespondence

section CompactCorrespondenceHelpers

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]

variable (Γ) in
private def groupHittingSet (U : Set X) (x₀ : X) : Set Γ :=
  {a : Γ | a +ᵥ x₀ ∈ U}

omit [Countable Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstVAdd Γ X] in
private lemma mem_groupHittingSet {U : Set X} {x₀ : X} {a : Γ} :
    a ∈ groupHittingSet Γ U x₀ ↔ a +ᵥ x₀ ∈ U := Iff.rfl

omit [AddCommGroup Γ] [Countable Γ] [AddAction Γ X] [ContinuousConstVAdd Γ X] in
private lemma regular_of_compact_secondCountable (ν : Measure X) [IsFiniteMeasure ν] :
    ν.Regular := by
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

omit [AddCommGroup Γ] [Countable Γ] [T2Space X] [SecondCountableTopology X]
  [AddAction Γ X] [ContinuousConstVAdd Γ X] in
private lemma integrable_continuousMap_of_compact {ν : Measure X} [IsFiniteMeasure ν]
    (f : C(X, ℝ)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

omit [Countable Γ] [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
private lemma integral_vadd_continuousMap {ν : Measure X} [VAddInvariantMeasure Γ X ν]
    (b : Γ) (f : C(X, ℝ)) : ∫ x, f (b +ᵥ x) ∂ν = ∫ x, f x ∂ν := by
  have hmp : MeasurePreserving (b +ᵥ ·) ν ν :=
    ⟨(continuous_const_vadd b).measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (continuous_const_vadd b).measurable hs]
      exact VAddInvariantMeasure.measure_preimage_vadd b hs⟩
  calc ∫ x, f (b +ᵥ x) ∂ν
      = ∫ y, f y ∂(ν.map (b +ᵥ ·)) :=
        (integral_map hmp.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂ν := by rw [hmp.map_eq]

private lemma continuousMap_integral_le_upperBanachDensity_hittingSet
    {W : Set X} {x₀ : X} (hdense : Dense (Set.range fun a : Γ ↦ a +ᵥ x₀))
    {ν : Measure X} [VAddInvariantMeasure Γ X ν] [IsProbabilityMeasure ν]
    (f : C(X, ℝ)) (hf1 : ∀ x, f x ≤ 1) (hfW : ∀ x, x ∉ W → f x = 0) :
    ∫ x, f x ∂ν ≤ upperBanachDensity (groupHittingSet Γ W x₀) := by
  obtain ⟨Φ, hΦ⟩ := exists_isFolnerSeq Γ
  have hstep : ∀ n : ℕ, ∃ a : Γ,
      ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        ((((fun b ↦ b + a) ⁻¹' groupHittingSet Γ W x₀ ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) /
          ((Φ n).card : ℝ) := by
    intro n
    have hcard_pos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.1 n).card_pos
    let avg : X → ℝ := fun x ↦ (∑ b ∈ Φ n, f (b +ᵥ x)) / ((Φ n).card : ℝ)
    have havg_cont : Continuous avg := by dsimp only [avg]; fun_prop
    have havg_int : Integrable avg ν :=
      havg_cont.integrable_of_hasCompactSupport (.of_compactSpace avg)
    have havg_eq : ∫ x, avg x ∂ν = ∫ x, f x ∂ν := by
      simp only [avg, integral_div]
      rw [integral_finsetSum (Φ n) (f := fun b x ↦ f (b +ᵥ x)) fun b _ ↦
        (f.continuous.comp (continuous_const_vadd b)).integrable_of_hasCompactSupport
          (.of_compactSpace _)]
      have hsum : ∑ b ∈ Φ n, ∫ x, f (b +ᵥ x) ∂ν = ((Φ n).card : ℝ) * ∫ x, f x ∂ν := by
        rw [Finset.sum_congr rfl fun b _ ↦ integral_vadd_continuousMap (Γ := Γ) b f,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ hcard_pos.ne']
    obtain ⟨y, hy⟩ := exists_integral_le havg_int
    rw [havg_eq] at hy
    have hopen : IsOpen {x : X | ∫ z, f z ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < avg x} :=
      isOpen_lt continuous_const havg_cont
    have hy_mem : y ∈ {x : X | ∫ z, f z ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < avg x} := by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Set.mem_ofPred_eq]; linarith
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hdense.exists_mem_open hopen ⟨y, hy_mem⟩
    refine ⟨a, le_trans (le_of_lt ha) ?_⟩
    classical
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    have hset : (fun b : Γ ↦ b + a) ⁻¹' groupHittingSet Γ W x₀ ∩ (Φ n : Set Γ) =
        (((Φ n).filter (fun b ↦ (b + a) +ᵥ x₀ ∈ W) : Finset Γ) : Set Γ) := by
      ext b; simp [groupHittingSet, and_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    calc ∑ b ∈ Φ n, f (b +ᵥ (a +ᵥ x₀))
        = ∑ b ∈ Φ n, f ((b + a) +ᵥ x₀) := Finset.sum_congr rfl fun b _ ↦ by rw [vadd_vadd]
      _ ≤ ∑ b ∈ Φ n, ((if (b + a) +ᵥ x₀ ∈ W then 1 else 0 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs with hb
          · simpa using hf1 _
          · simp [hfW _ hb]
  choose a ha using hstep
  let emb : ℕ → (Γ ↪ Γ) := fun n ↦ ⟨(· + a n), add_left_injective (a n)⟩
  let Ψ : ℕ → Finset Γ := fun n ↦ (Φ n).map (emb n)
  have hΨ : IsFolnerSeq Ψ := by
    refine ⟨fun n ↦ Finset.map_nonempty.mpr (hΦ.1 n), fun γ ↦ (hΦ.2 γ).congr fun n ↦ ?_⟩
    have hcard : (Ψ n).card = (Φ n).card := Finset.card_map (emb n)
    have hcoe : (Ψ n : Set Γ) = (· + a n) '' (Φ n : Set Γ) := by ext x; simp [Ψ, emb]
    have himg : (· + γ) '' (Ψ n : Set Γ) = (· + a n) '' ((· + γ) '' (Φ n : Set Γ)) := by
      rw [hcoe]; ext x; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + γ, ⟨z, hz, rfl⟩, by abel⟩,
        by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + a n, ⟨z, hz, rfl⟩, by abel⟩⟩
    have hsymm : (Ψ n : Set Γ) ∆ ((· + γ) '' (Ψ n : Set Γ)) =
        (· + a n) '' ((Φ n : Set Γ) ∆ ((· + γ) '' (Φ n : Set Γ))) := by
      rw [himg, hcoe, Set.image_symmDiff (add_left_injective (a n))]
    rw [hcard, hsymm, Set.ncard_image_of_injective _ (add_left_injective (a n))]
  have haΨ : ∀ n : ℕ, ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      (((groupHittingSet Γ W x₀ ∩ (Ψ n : Set Γ)).ncard : ℕ) : ℝ) / ((Ψ n).card : ℝ) := fun n ↦ by
    refine (ha n).trans_eq ?_
    have hcard : (Ψ n).card = (Φ n).card := Finset.card_map (emb n)
    have himg : (· + a n) '' ((fun b ↦ b + a n) ⁻¹' groupHittingSet Γ W x₀ ∩ (Φ n : Set Γ)) =
        groupHittingSet Γ W x₀ ∩ (Ψ n : Set Γ) := by
      ext y
      simp only [Ψ, emb, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨by rintro ⟨b, ⟨hbW, hbΦ⟩, rfl⟩; exact ⟨hbW, b, hbΦ, rfl⟩,
        by rintro ⟨hyW, b, hbΦ, rfl⟩; exact ⟨b, ⟨hyW, hbΦ⟩, rfl⟩⟩
    rw [hcard, ← himg, Set.ncard_image_of_injective _ (add_left_injective (a n))]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x ∂ν)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ x, f x ∂ν)).sub hinv
  calc ∫ x, f x ∂ν
      = Filter.limsup (fun n : ℕ ↦ ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop :=
        hlim.limsup_eq.symm
    _ ≤ folnerUpperDensity Ψ (groupHittingSet Γ W x₀) :=
        Filter.limsup_le_limsup (Eventually.of_forall haΨ) hlim.isCoboundedUnder_le
          (isBoundedUnder_folnerRatio Ψ _)
    _ ≤ upperBanachDensity (groupHittingSet Γ W x₀) :=
        folnerUpperDensity_le_upperBanachDensity hΨ _

private lemma open_measure_le_upperBanachDensity_hittingSet {W : Set X} (hW : IsOpen W)
    {x₀ : X} (hdense : Dense (Set.range fun a : Γ ↦ a +ᵥ x₀))
    (ν : Measure X) [VAddInvariantMeasure Γ X ν] [IsProbabilityMeasure ν] :
    ν.real W ≤ upperBanachDensity (groupHittingSet Γ W x₀) := by
  have _ : ν.Regular := regular_of_compact_secondCountable ν
  have hENN : ν W ≤ ENNReal.ofReal (upperBanachDensity (groupHittingSet Γ W x₀)) := by
    rw [hW.measure_eq_biSup_integral_continuous ν]
    refine iSup_le fun f ↦ iSup_le fun hf_cont ↦ iSup_le fun hfW ↦ iSup_le fun _ ↦
      iSup_le fun hf1 ↦ ENNReal.ofReal_le_ofReal ?_
    exact continuousMap_integral_le_upperBanachDensity_hittingSet hdense ⟨f, hf_cont⟩
      hf1 (fun x hx ↦ hfW hx)
  rw [Measure.real, ← ENNReal.toReal_ofReal (upperBanachDensity_nonneg _)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN

private def translateContMap (g : Γ) (f : C(X, ℝ)) : C(X, ℝ) where
  toFun x := f (g +ᵥ x)
  continuous_toFun := f.continuous.comp (continuous_const_vadd g)

variable (X) in
private def stateSetWeakDual : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ψ f}

variable (Γ X) in
private def invStateSetWeakDual : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ ∈ stateSetWeakDual X | ∀ (g : Γ) (f : C(X, ℝ)), ψ (translateContMap g f) = ψ f}

omit [AddCommGroup Γ] [Countable Γ] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] in
private lemma abs_apply_le_mul_norm_contMap (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) (g : C(X, ℝ)) :
    |L g| ≤ L 1 * ‖g‖ := by
  have hle1 : g ≤ ‖g‖ • (1 : C(X, ℝ)) := fun x ↦ by
    simpa [Real.norm_eq_abs] using (le_abs_self (g x)).trans (g.norm_coe_le_norm x)
  have hle2 : -(‖g‖ • (1 : C(X, ℝ))) ≤ g := fun x ↦ by
    simpa [Real.norm_eq_abs] using neg_le_of_abs_le (g.norm_coe_le_norm x)
  have h1 : 0 ≤ L (‖g‖ • (1 : C(X, ℝ)) - g) := hpos _ (fun x ↦ sub_nonneg.mpr (hle1 x))
  have h2 : 0 ≤ L (g + ‖g‖ • (1 : C(X, ℝ))) := hpos _ (fun x ↦ by
    have := hle2 x; dsimp at this ⊢; linarith)
  rw [map_sub, map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def posLinearToWeakDualState (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual (L.mkContinuous ‖L 1‖ fun g ↦ by
    have habs := abs_apply_le_mul_norm_contMap L hpos g
    simpa [Real.norm_eq_abs] using habs.trans
      (mul_le_mul_of_nonneg_right (le_abs_self (L 1)) (norm_nonneg g)))

omit [AddCommGroup Γ] [Countable Γ] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X] in
private lemma isCompact_stateSetWeakDual : IsCompact (stateSetWeakDual X) := by
  have hsub : stateSetWeakDual X ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ψ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    have habs := abs_apply_le_mul_norm_contMap (WeakDual.toStrongDual ψ).toLinearMap hψpos g
    have h1 : (WeakDual.toStrongDual ψ).toLinearMap 1 = 1 := hψ1
    simpa [Real.norm_eq_abs, h1] using habs
  have hcl_state : IsClosed (stateSetWeakDual X) := by
    have heq : stateSetWeakDual X =
        {ψ : WeakDual ℝ C(X, ℝ) | ψ (1 : C(X, ℝ)) = (1 : ℝ)} ∩
          ⋂ g : C(X, ℝ), ⋂ (_ : 0 ≤ g), {ψ : WeakDual ℝ C(X, ℝ) | 0 ≤ ψ g} := by
      ext ψ; simp [stateSetWeakDual]
    rw [heq]
    exact (isClosed_eq (WeakDual.eval_continuous (1 : C(X, ℝ))) continuous_const).inter <|
      isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.eval_continuous g)
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    hcl_state hsub

omit [Countable Γ] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma isCompact_invStateSetWeakDual :
    IsCompact (invStateSetWeakDual Γ X) := by
  have hc_inv : IsClosed {ψ : WeakDual ℝ C(X, ℝ) |
      ∀ (g : Γ) (f : C(X, ℝ)), ψ (translateContMap g f) = ψ f} := by
    have h2 : {ψ : WeakDual ℝ C(X, ℝ) |
        ∀ (g : Γ) (f : C(X, ℝ)), ψ (translateContMap g f) = ψ f} =
        ⋂ g : Γ, ⋂ f : C(X, ℝ), {ψ : WeakDual ℝ C(X, ℝ) | ψ (translateContMap g f) = ψ f} := by
      ext ψ; simp
    rw [h2]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun f ↦
      isClosed_eq (WeakDual.eval_continuous (translateContMap g f)) (WeakDual.eval_continuous f)
  exact isCompact_stateSetWeakDual.of_isClosed_subset
    (isCompact_stateSetWeakDual.isClosed.inter hc_inv) fun _ h ↦ h.1

omit [AddCommGroup Γ] [Countable Γ] [AddAction Γ X] [ContinuousConstVAdd Γ X] in
private lemma measure_eq_of_forall_cont_integral_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have _ : μ.Regular := regular_of_compact_secondCountable μ
  have _ : ν.Regular := regular_of_compact_secondCountable ν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap

omit [Countable Γ] in
private lemma existsUnique_measure_of_invStateWeakDual {ψ : WeakDual ℝ C(X, ℝ)}
    (hψ : ψ ∈ invStateSetWeakDual Γ X) :
    ∃! ν : Measure X, VAddInvariantMeasure Γ X ν ∧ IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := by
  rcases hψ with ⟨⟨hψ1, hψpos⟩, hψinv⟩
  let L : C(X, ℝ) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual ψ).toLinearMap
  obtain ⟨ν, hprob, _, hν⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by simpa [L] using hψ1 ▸ zero_lt_one)
      (fun f hf ↦ hψpos f hf)
  have hν_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := fun f ↦ by
    have h1 : L 1 = 1 := hψ1
    simpa [L, h1] using hν f
  have hinv : VAddInvariantMeasure Γ X ν := by
    refine ⟨fun g s hs ↦ ?_⟩
    have hmap : ν.map (g +ᵥ ·) = ν := by
      have _ : IsFiniteMeasure (ν.map (g +ᵥ ·)) := Measure.isFiniteMeasure_map ν (g +ᵥ ·)
      refine measure_eq_of_forall_cont_integral_eq fun f ↦ ?_
      calc ∫ x, f x ∂(ν.map (g +ᵥ ·))
          = ∫ x, f (g +ᵥ x) ∂ν :=
            integral_map (continuous_const_vadd g).aemeasurable f.continuous.aestronglyMeasurable
        _ = ∫ x, translateContMap g f x ∂ν := rfl
        _ = ψ (translateContMap g f) := hν_eq (translateContMap g f)
        _ = ψ f := hψinv g f
        _ = ∫ x, f x ∂ν := (hν_eq f).symm
    rw [← Measure.map_apply (continuous_const_vadd g).measurable hs, hmap]
  refine ⟨ν, ⟨hinv, hprob, hν_eq⟩, fun μ ⟨_, _, hμ_eq⟩ ↦ ?_⟩
  exact measure_eq_of_forall_cont_integral_eq fun f ↦ (hμ_eq f).trans (hν_eq f).symm

private def measureToStateWeakDual (ν : Measure X) [IsFiniteMeasure ν] : WeakDual ℝ C(X, ℝ) :=
  posLinearToWeakDualState
    { toFun := fun f ↦ ∫ x, f x ∂ν
      map_add' := fun f g ↦
        integral_add (integrable_continuousMap_of_compact f)
          (integrable_continuousMap_of_compact g)
      map_smul' := fun c f ↦ integral_smul c f }
    (fun _ hf ↦ integral_nonneg fun x ↦ hf x)

omit [Countable Γ] [T2Space X] [SecondCountableTopology X] in
private lemma measureToStateWeakDual_mem (ν : Measure X)
    [VAddInvariantMeasure Γ X ν] [IsProbabilityMeasure ν] :
    measureToStateWeakDual ν ∈ invStateSetWeakDual Γ X := by
  refine ⟨⟨?_, fun _ hf ↦ integral_nonneg fun x ↦ hf x⟩, fun g f ↦ ?_⟩
  · change ∫ _ : X, (1 : ℝ) ∂ν = 1; simp
  · exact integral_vadd_continuousMap (Γ := Γ) g f

private def empiricalFolnerState (x₀ : X) (F : Finset Γ) (hF : F.Nonempty) :
    WeakDual ℝ C(X, ℝ) :=
  posLinearToWeakDualState
    { toFun := fun f ↦ (∑ b ∈ F, f (b +ᵥ x₀)) / (F.card : ℝ)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun _ _ ↦ by simp [← Finset.mul_sum, mul_div_assoc] }
    (fun _ hf ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _)
      (Nat.cast_pos.mpr hF.card_pos).le)

omit [Countable Γ] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ContinuousConstVAdd Γ X] in
private lemma empiricalFolnerState_mem (x₀ : X) (F : Finset Γ) (hF : F.Nonempty) :
    empiricalFolnerState x₀ F hF ∈ stateSetWeakDual X := by
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  refine ⟨?_, fun _ hf ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) hpos.le⟩
  change (∑ _ ∈ F, (1 : ℝ)) / (F.card : ℝ) = 1
  simp [Finset.sum_const, nsmul_eq_mul, div_self hpos.ne']

omit [Countable Γ] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma abs_empiricalFolnerState_translate_sub_le (x₀ : X) (F : Finset Γ) (hF : F.Nonempty)
    (g : Γ) (f : C(X, ℝ)) :
    |empiricalFolnerState x₀ F hF (translateContMap g f) - empiricalFolnerState x₀ F hF f| ≤
      ‖f‖ * ((((F : Set Γ) ∆ ((· + g) '' (F : Set Γ))).ncard : ℕ) : ℝ) / (F.card : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  let φ : Γ → ℝ := fun c ↦ f (c +ᵥ x₀)
  have hphi : ∀ c, |φ c| ≤ ‖f‖ := fun c ↦ by
    simpa [φ, Real.norm_eq_abs] using f.norm_coe_le_norm (c +ᵥ x₀)
  let A : Finset Γ := F.image (· + g)
  have hshift : ∑ b ∈ F, f (g +ᵥ (b +ᵥ x₀)) = ∑ c ∈ A, φ c := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [φ]; rw [vadd_vadd, add_comm g b]
  have hsplitA : ∑ c ∈ A, φ c = (∑ c ∈ A \ F, φ c) + (∑ c ∈ A ∩ F, φ c) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have hsplitF : ∑ c ∈ F, φ c = (∑ c ∈ F \ A, φ c) + (∑ c ∈ A ∩ F, φ c) := by
    rw [Finset.inter_comm A F, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have hdisj : Disjoint (A \ F) (F \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard_sd : ((((F : Set Γ) ∆ ((· + g) '' (F : Set Γ))).ncard : ℕ) : ℝ) =
      ((A \ F).card : ℝ) + ((F \ A).card : ℝ) := by
    rw [symmDiff_comm, ← Finset.coe_image, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
    change (((A \ F) ∪ (F \ A)).card : ℝ) = _
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have habs_diff : |(∑ c ∈ A, φ c) - (∑ c ∈ F, φ c)| ≤
      ‖f‖ * ((((F : Set Γ) ∆ ((· + g) '' (F : Set Γ))).ncard : ℕ) : ℝ) := by
    have hdiff : (∑ c ∈ A, φ c) - (∑ c ∈ F, φ c) = (∑ c ∈ A \ F, φ c) - (∑ c ∈ F \ A, φ c) := by
      rw [hsplitA, hsplitF]; ring
    rw [hdiff]
    calc |(∑ c ∈ A \ F, φ c) - (∑ c ∈ F \ A, φ c)|
        ≤ |∑ c ∈ A \ F, φ c| + |∑ c ∈ F \ A, φ c| := abs_sub _ _
      _ ≤ (∑ c ∈ A \ F, |φ c|) + (∑ c ∈ F \ A, |φ c|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ ∈ A \ F, ‖f‖) + (∑ _ ∈ F \ A, ‖f‖) :=
          add_le_add (Finset.sum_le_sum fun c _ ↦ hphi c) (Finset.sum_le_sum fun c _ ↦ hphi c)
      _ = ‖f‖ * ((((F : Set Γ) ∆ ((· + g) '' (F : Set Γ))).ncard : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_sd]; ring
  change |(∑ b ∈ F, f (g +ᵥ (b +ᵥ x₀))) / (F.card : ℝ) - (∑ c ∈ F, φ c) / (F.card : ℝ)| ≤ _
  rw [hshift, ← sub_div, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right habs_diff hpos.le

omit [AddCommGroup Γ] [Countable Γ] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [AddAction Γ X]
  [ContinuousConstVAdd Γ X] in
private lemma eq_of_clusterPt_and_tendsto {f : ℕ → ℝ} {x y : ℝ}
    (hcl : MapClusterPt x atTop f) (ht : Tendsto f atTop (𝓝 y)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h1 := ht (Metric.ball_mem_nhds y hpos)
  have h2 := mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds x hpos)
  obtain ⟨n, hn2, hn1⟩ := (h2.and_eventually h1).exists
  rw [Metric.mem_ball, Real.dist_eq] at hn1 hn2
  have htri : |x - y| ≤ |f n - x| + |f n - y| := by
    calc |x - y| = |(f n - y) - (f n - x)| := by congr 1; ring
      _ ≤ |f n - y| + |f n - x| := abs_sub _ _
      _ = |f n - x| + |f n - y| := add_comm _ _
  linarith

variable (Γ) in
private lemma exists_vaddInvariant_measure_closure_ge_group (U : Set X) (x₀ : X) :
    ∃ ν : Measure X, VAddInvariantMeasure Γ X ν ∧ IsProbabilityMeasure ν ∧
      upperBanachDensity (groupHittingSet Γ U x₀) ≤ ν.real (closure U) := by
  set d : ℝ := upperBanachDensity (groupHittingSet Γ U x₀)
  have hd0 : 0 ≤ d := upperBanachDensity_nonneg _
  obtain ⟨Φ, ⟨hΦ_ne, hΦ_fol⟩, hΦ_lim⟩ :=
    exists_hasFolnerDensity_upperBanachDensity (groupHittingSet Γ U x₀)
  let μseq : ℕ → WeakDual ℝ C(X, ℝ) := fun k ↦ empiricalFolnerState x₀ (Φ k) (hΦ_ne k)
  obtain ⟨ψ, hψ_state, hψ_cl⟩ := isCompact_stateSetWeakDual.exists_mapClusterPt (f := atTop)
    (u := μseq) (Filter.tendsto_principal.mpr (Eventually.of_forall fun k ↦
      empiricalFolnerState_mem x₀ (Φ k) (hΦ_ne k)))
  have hψ_inv : ψ ∈ invStateSetWeakDual Γ X := by
    refine ⟨hψ_state, fun g f ↦ ?_⟩
    let E : WeakDual ℝ C(X, ℝ) → ℝ := fun φ ↦ φ (translateContMap g f) - φ f
    have hE_cont : Continuous E :=
      (WeakDual.eval_continuous (translateContMap g f)).sub (WeakDual.eval_continuous f)
    have hcl_val : MapClusterPt (E ψ) atTop (E ∘ μseq) :=
      hψ_cl.continuousAt_comp hE_cont.continuousAt
    have hlim0 : Tendsto (E ∘ μseq) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦
          ‖f‖ * ((((Φ k : Set Γ) ∆ ((· + g) '' (Φ k : Set Γ))).ncard : ℕ) : ℝ) /
            ((Φ k).card : ℝ)) atTop (𝓝 0) := by
        simpa [mul_div_assoc] using (hΦ_fol g).const_mul ‖f‖
      refine squeeze_zero_norm (fun k ↦ ?_) hmul
      rw [Real.norm_eq_abs]
      exact abs_empiricalFolnerState_translate_sub_le x₀ (Φ k) (hΦ_ne k) g f
    exact sub_eq_zero.mp (eq_of_clusterPt_and_tendsto hcl_val hlim0)
  obtain ⟨ν, ⟨hinv, hprob, hν_eq⟩, -⟩ := existsUnique_measure_of_invStateWeakDual hψ_inv
  refine ⟨ν, hinv, hprob, ?_⟩
  have _ : ν.Regular := regular_of_compact_secondCountable ν
  have hENN : ENNReal.ofReal d ≤ ν (closure U) := by
    rw [isClosed_closure.isCompact.measure_eq_biInf_integral_hasCompactSupport ν]
    refine le_iInf fun f ↦ le_iInf fun hf_cont ↦ le_iInf fun _ ↦ le_iInf fun hf1 ↦
      le_iInf fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    let fC : C(X, ℝ) := ⟨f, hf_cont⟩
    have hfC_eq : ∫ x, f x ∂ν = ψ fC := hν_eq fC
    rw [hfC_eq]
    have hcl_f : MapClusterPt (ψ fC) atTop (fun k ↦ μseq k fC) :=
      hψ_cl.continuousAt_comp (WeakDual.eval_continuous fC).continuousAt
    have hge_seq : ∀ k : ℕ,
        (((groupHittingSet Γ U x₀ ∩ (Φ k : Set Γ)).ncard : ℕ) : ℝ) / ((Φ k).card : ℝ) ≤
          μseq k fC := fun k ↦ by
      classical
      have hpos : (0 : ℝ) < ((Φ k).card : ℝ) := Nat.cast_pos.mpr (hΦ_ne k).card_pos
      change _ ≤ (∑ b ∈ Φ k, f (b +ᵥ x₀)) / ((Φ k).card : ℝ)
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have hset : groupHittingSet Γ U x₀ ∩ (Φ k : Set Γ) =
          (((Φ k).filter (fun b ↦ b +ᵥ x₀ ∈ U) : Finset Γ) : Set Γ) := by
        ext b; simp [groupHittingSet, and_comm]
      rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs with hb
      · rw [Nat.cast_one]
        exact (hf1 (subset_closure hb)).ge
      · rw [Nat.cast_zero]
        exact hf0 (b +ᵥ x₀)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev1 : ∀ᶠ k in atTop, d - ε / 2 <
        (((groupHittingSet Γ U x₀ ∩ (Φ k : Set Γ)).ncard : ℕ) : ℝ) / ((Φ k).card : ℝ) :=
      hΦ_lim.eventually (lt_mem_nhds (sub_lt_self d (half_pos hε)))
    have hfreq := mapClusterPt_iff_frequently.mp hcl_f _
      (Metric.ball_mem_nhds (ψ fC) (half_pos hε))
    obtain ⟨k, hk_ball, hk_gt⟩ := (hfreq.and_eventually hev1).exists
    rw [Metric.mem_ball, Real.dist_eq] at hk_ball
    linarith [(abs_lt.mp hk_ball).2, hge_seq k]
  rw [Measure.real, ← ENNReal.toReal_ofReal hd0]
  exact ENNReal.toReal_mono (measure_ne_top ν _) hENN

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
private lemma ergodicVAdd_of_mem_extremePoints_group {ν : Measure X}
    (hν : ν ∈ Set.extremePoints ℝ≥0∞
      {μ : Measure X | VAddInvariantMeasure Γ X μ ∧ μ Set.univ = 1}) :
    ErgodicVAdd Γ X ν := by
  let G := Multiplicative Γ
  let _ : SMul G X := ⟨fun g x ↦ g.toAdd +ᵥ x⟩
  let _ : MulAction G X :=
    { one_smul := fun x ↦ by change (0 : Γ) +ᵥ x = x; exact zero_vadd Γ x
      mul_smul := fun g₁ g₂ x ↦ by
        change (g₁.toAdd + g₂.toAdd) +ᵥ x = g₁.toAdd +ᵥ (g₂.toAdd +ᵥ x)
        exact add_vadd g₁.toAdd g₂.toAdd x }
  have _ : Countable G := Countable.of_equiv Γ Multiplicative.ofAdd
  have _ : MeasurableConstSMul G X := ⟨fun g ↦ (continuous_const_vadd g.toAdd).measurable⟩
  have hinv_iff : ∀ μ : Measure X, SMulInvariantMeasure G X μ ↔ VAddInvariantMeasure Γ X μ :=
    fun μ ↦
      ⟨fun h ↦ ⟨fun g s hs ↦ h.measure_preimage_smul (Multiplicative.ofAdd g) hs⟩,
        fun h ↦ ⟨fun g s hs ↦ h.measure_preimage_vadd g.toAdd hs⟩⟩
  have hset_eq : TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G X 1 =
      {μ : Measure X | VAddInvariantMeasure Γ X μ ∧ μ Set.univ = 1} := by
    ext μ; simp [TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff, hinv_iff]
  have herg_smul : ErgodicSMul G X ν := ErgodicSMul.of_mem_extremePoints (hset_eq.symm ▸ hν)
  have _ : VAddInvariantMeasure Γ X ν := hν.1.1
  exact ⟨fun hs hpre ↦ herg_smul.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ hpre g.toAdd⟩

private lemma exists_ergodic_vaddInvariant_measure_eq_upperBanachDensity_clopen
    {U : Set X} (hU : IsClopen U)
    {x₀ : X} (hdense : Dense (Set.range fun a : Γ ↦ a +ᵥ x₀)) :
    ∃ ν : Measure X, ErgodicVAdd Γ X ν ∧ IsProbabilityMeasure ν ∧
      upperBanachDensity (groupHittingSet Γ U x₀) = ν.real U := by
  set d : ℝ := upperBanachDensity (groupHittingSet Γ U x₀)
  have hd0 : 0 ≤ d := upperBanachDensity_nonneg _
  let S : Set (WeakDual ℝ C(X, ℝ)) := invStateSetWeakDual Γ X
  let M : Set (WeakDual ℝ C(X, ℝ)) :=
    {ψ ∈ S | ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ U, 1 ≤ f x) → d ≤ ψ f}
  have hM_mem_iff : ∀ {ψ : WeakDual ℝ C(X, ℝ)} {ν : Measure X},
      VAddInvariantMeasure Γ X ν → IsProbabilityMeasure ν →
      (∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f) → (ψ ∈ M ↔ ν.real U = d) := by
    intro ψ ν _ _ hν_eq
    have hψS : ψ ∈ S := by
      have heq : ψ = measureToStateWeakDual ν := DFunLike.ext _ _ fun f ↦ (hν_eq f).symm
      rw [heq]; exact measureToStateWeakDual_mem ν
    have hle_d : ν.real U ≤ d :=
      open_measure_le_upperBanachDensity_hittingSet hU.isOpen hdense ν
    constructor
    · intro hψM
      have _ : ν.Regular := regular_of_compact_secondCountable ν
      have hENN : ENNReal.ofReal d ≤ ν U := by
        rw [hU.isClosed.isCompact.measure_eq_biInf_integral_hasCompactSupport ν]
        refine le_iInf fun f ↦ le_iInf fun hf_cont ↦ le_iInf fun _ ↦ le_iInf fun hf1 ↦
          le_iInf fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
        have hfC_eq : ∫ x, f x ∂ν = ψ ⟨f, hf_cont⟩ := hν_eq ⟨f, hf_cont⟩
        rw [hfC_eq]
        exact hψM.2 ⟨f, hf_cont⟩ hf0 (fun x hx ↦ (hf1 hx).ge)
      have hge_d : d ≤ ν.real U := by
        rw [Measure.real, ← ENNReal.toReal_ofReal hd0]
        exact ENNReal.toReal_mono (measure_ne_top ν _) hENN
      linarith
    · intro heq_d
      refine ⟨hψS, fun f hf0 hf1 ↦ ?_⟩
      rw [← hν_eq f, ← heq_d]
      have hENN : ν U ≤ ENNReal.ofReal (∫ x, f x ∂ν) :=
        (integrable_continuousMap_of_compact f).measure_le_integral (Eventually.of_forall hf0) hf1
      rw [Measure.real, ← ENNReal.toReal_ofReal (integral_nonneg hf0)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have hS_compact : IsCompact S := isCompact_invStateSetWeakDual
  have hM_closed : IsClosed M := by
    have h2 : M = S ∩ ⋂ f : C(X, ℝ), ⋂ (_ : ∀ x, 0 ≤ f x),
        ⋂ (_ : ∀ x ∈ U, 1 ≤ f x), {ψ : WeakDual ℝ C(X, ℝ) | d ≤ ψ f} := by ext ψ; simp [M]
    rw [h2]
    exact hS_compact.isClosed.inter <|
      isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.eval_continuous f)
  have hM_compact : IsCompact M := hS_compact.of_isClosed_subset hM_closed fun _ h ↦ h.1
  obtain ⟨ν₀, hinv₀, hprob₀, hν₀_ge⟩ :=
    exists_vaddInvariant_measure_closure_ge_group Γ U x₀
  rw [hU.isClosed.closure_eq] at hν₀_ge
  have hν₀_eq : ν₀.real U = d :=
    le_antisymm (open_measure_le_upperBanachDensity_hittingSet hU.isOpen hdense ν₀) hν₀_ge
  have hM_ne : M.Nonempty :=
    ⟨measureToStateWeakDual ν₀, (hM_mem_iff hinv₀ hprob₀ fun _ ↦ rfl).mpr hν₀_eq⟩
  have hM_ext : IsExtreme ℝ S M := by
    refine ⟨fun _ h ↦ h.1, ?_⟩
    rintro ψ₁ hψ₁S ψ₂ hψ₂S ψ hψM ⟨a, b, ha, hb, hab, hcomb⟩
    obtain ⟨ν₁, ⟨hinv₁, hprob₁, hν₁_eq⟩, -⟩ := existsUnique_measure_of_invStateWeakDual hψ₁S
    obtain ⟨ν₂, ⟨hinv₂, hprob₂, hν₂_eq⟩, -⟩ := existsUnique_measure_of_invStateWeakDual hψ₂S
    let ν : Measure X := ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂
    have hinv_ν : VAddInvariantMeasure Γ X ν := by dsimp only [ν]; infer_instance
    have hprob_ν : IsProbabilityMeasure ν := ⟨by
      simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]⟩
    have hν_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := fun f ↦ by
      have _ : IsFiniteMeasure (ENNReal.ofReal a • ν₁) := ⟨by simp⟩
      have _ : IsFiniteMeasure (ENNReal.ofReal b • ν₂) := ⟨by simp⟩
      calc ∫ x, f x ∂ν
          = (∫ x, f x ∂(ENNReal.ofReal a • ν₁)) + (∫ x, f x ∂(ENNReal.ofReal b • ν₂)) :=
            integral_add_measure (integrable_continuousMap_of_compact f)
              (integrable_continuousMap_of_compact f)
        _ = a * ψ₁ f + b * ψ₂ f := by
            simp [integral_smul_measure, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le,
              hν₁_eq f, hν₂_eq f]
        _ = (a • ψ₁ + b • ψ₂) f := rfl
        _ = ψ f := by rw [hcomb]
    have hνU : ν.real U = d := (hM_mem_iff hinv_ν hprob_ν hν_eq).mp hψM
    have hlin : ν.real U = a * ν₁.real U + b * ν₂.real U := by
      simp only [ν, Measure.real, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₁ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₂ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
    have hle₁ : ν₁.real U ≤ d :=
      open_measure_le_upperBanachDensity_hittingSet hU.isOpen hdense ν₁
    have hle₂ : ν₂.real U ≤ d :=
      open_measure_le_upperBanachDensity_hittingSet hU.isOpen hdense ν₂
    have heq₁ : ν₁.real U = d := by
      by_contra hne
      have hmul₁ : a * ν₁.real U < a * d := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₁ hne) ha
      have hmul₂ : b * ν₂.real U ≤ b * d := mul_le_mul_of_nonneg_left hle₂ hb.le
      have hsum_d : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
      linarith
    exact (hM_mem_iff hinv₁ hprob₁ hν₁_eq).mpr heq₁
  obtain ⟨ψ_star, hψ_starM⟩ := hM_compact.extremePoints_nonempty hM_ne
  have hψ_starS : ψ_star ∈ Set.extremePoints ℝ S :=
    hM_ext.extremePoints_subset_extremePoints hψ_starM
  obtain ⟨ν_star, ⟨hinv_star, hprob_star, hν_star_eq⟩, hν_star_uniq⟩ :=
    existsUnique_measure_of_invStateWeakDual hψ_starS.1
  have hν_star_ext : ν_star ∈ Set.extremePoints ℝ≥0∞
      {μ : Measure X | VAddInvariantMeasure Γ X μ ∧ μ Set.univ = 1} := by
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨hinv_star, measure_univ⟩, ?_⟩
    rintro ν₁ ⟨hinv₁, huniv₁⟩ ν₂ ⟨hinv₂, huniv₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have _ : IsProbabilityMeasure ν₁ := ⟨huniv₁⟩
    have _ : IsProbabilityMeasure ν₂ := ⟨huniv₂⟩
    have ha_top : a ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    have hb_top : b ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    have hseg : ψ_star ∈ openSegment ℝ (measureToStateWeakDual ν₁)
        (measureToStateWeakDual ν₂) := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
        ENNReal.toReal_pos hb.ne' hb_top,
        by rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one],
        DFunLike.ext _ _ fun f ↦ ?_⟩
      change a.toReal * (∫ x, f x ∂ν₁) + b.toReal * (∫ x, f x ∂ν₂) = ψ_star f
      have _ : IsFiniteMeasure (a • ν₁) := ⟨by simp [ha_top.lt_top]⟩
      have _ : IsFiniteMeasure (b • ν₂) := ⟨by simp [hb_top.lt_top]⟩
      calc a.toReal * (∫ x, f x ∂ν₁) + b.toReal * (∫ x, f x ∂ν₂)
          = (∫ x, f x ∂(a • ν₁)) + (∫ x, f x ∂(b • ν₂)) := by simp [integral_smul_measure]
        _ = ∫ x, f x ∂(a • ν₁ + b • ν₂) :=
            (integral_add_measure (integrable_continuousMap_of_compact f)
              (integrable_continuousMap_of_compact f)).symm
        _ = ∫ x, f x ∂ν_star := by rw [hcomb]
        _ = ψ_star f := hν_star_eq f
    have hψ₁_eq := hψ_starS.2 (measureToStateWeakDual_mem ν₁) (measureToStateWeakDual_mem ν₂) hseg
    exact hν_star_uniq ν₁ ⟨hinv₁, inferInstance, fun f ↦ DFunLike.congr_fun hψ₁_eq f⟩
  have hν_star_U : ν_star.real U = d :=
    (hM_mem_iff hinv_star hprob_star hν_star_eq).mp (extremePoints_subset hψ_starM)
  exact ⟨ν_star, ergodicVAdd_of_mem_extremePoints_group hν_star_ext, hprob_star, hν_star_U.symm⟩

end CompactCorrespondenceHelpers

section BinarySubshiftGroup

open SymbolicDynamics.FullShift

/-- Boolean indicator configuration $\mathbf{1}_A : \Gamma \to \mathrm{Bool}$ of $A \subseteq
\Gamma$. -/
def indicatorBoolGroup {Γ : Type*} (A : Set Γ) : Γ → Bool := by
  classical exact fun a ↦ decide (a ∈ A)

@[simp, grind =]
theorem indicatorBoolGroup_eq_true {Γ : Type*} (A : Set Γ) (a : Γ) :
    indicatorBoolGroup A a = true ↔ a ∈ A := by
  classical simp [indicatorBoolGroup]

/-- Orbit closure $\overline{\mathcal{O}(\mathbf{1}_A)} \subseteq 2^\Gamma$ of $A \subseteq \Gamma$
as a compact Hausdorff second-countable Borel $\Gamma$-subshift, carrying the shift action
$(a +_v \omega)(x) = \omega(x - a)$ so that $((-a) +_v \omega)(x) = \omega(x + a)$. -/
@[ext]
structure orbitClosureGroup {Γ : Type*} [AddCommGroup Γ] (A : Set Γ) : Type _ where
  /-- Underlying subshift element in `Subshift.hull {indicatorBoolGroup A}`. -/
  toSubshift : Subshift.hull {indicatorBoolGroup A}

namespace OrbitClosureGroup

variable {Γ : Type*} [AddCommGroup Γ] (A : Set Γ)

instance instTopologicalSpace : TopologicalSpace (orbitClosureGroup A) :=
  TopologicalSpace.induced orbitClosureGroup.toSubshift inferInstance

/-- Canonical homeomorphism `orbitClosureGroup A ≃ₜ Subshift.hull {indicatorBoolGroup A}`. -/
def toSubshiftHomeomorph :
    orbitClosureGroup A ≃ₜ Subshift.hull {indicatorBoolGroup A} where
  toFun := orbitClosureGroup.toSubshift
  invFun := orbitClosureGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instCompactSpace : CompactSpace (orbitClosureGroup A) :=
  (toSubshiftHomeomorph A).symm.compactSpace

instance instT2Space : T2Space (orbitClosureGroup A) :=
  (toSubshiftHomeomorph A).symm.t2Space

instance instSecondCountableTopology [Countable Γ] :
    SecondCountableTopology (orbitClosureGroup A) :=
  (Topology.IsInducing.subtypeVal.comp
    (toSubshiftHomeomorph A).isInducing).secondCountableTopology

instance instMeasurableSpace : MeasurableSpace (orbitClosureGroup A) :=
  borel (orbitClosureGroup A)

instance instBorelSpace : BorelSpace (orbitClosureGroup A) := ⟨rfl⟩

instance instAddAction : AddAction Γ (orbitClosureGroup A) where
  vadd a x := ⟨(Subshift.hull {indicatorBoolGroup A}).restrictShift (-a) x.toSubshift⟩
  zero_vadd x := by
    ext : 1
    change (Subshift.hull {indicatorBoolGroup A}).restrictShift (-0) x.toSubshift = _
    rw [neg_zero, Subshift.restrictShift_zero]
  add_vadd a b x := by
    ext : 1
    change (Subshift.hull {indicatorBoolGroup A}).restrictShift (-(a + b)) x.toSubshift =
      (Subshift.hull {indicatorBoolGroup A}).restrictShift (-a)
        ((Subshift.hull {indicatorBoolGroup A}).restrictShift (-b) x.toSubshift)
    rw [neg_add_rev, Subshift.restrictShift_add]

instance instContinuousConstVAdd : ContinuousConstVAdd Γ (orbitClosureGroup A) where
  continuous_const_vadd a := continuous_induced_rng.mpr
    ((Subshift.continuous_restrictShift _ (-a)).comp continuous_induced_dom)

instance instMeasurableConstVAdd : MeasurableConstVAdd Γ (orbitClosureGroup A) :=
  ⟨fun a ↦ (continuous_const_vadd a).measurable⟩

end OrbitClosureGroup

/-- Basepoint $\mathbf{1}_A \in \overline{\mathcal{O}(\mathbf{1}_A)}$. -/
def originPointGroup {Γ : Type*} [AddCommGroup Γ] (A : Set Γ) : orbitClosureGroup A :=
  ⟨⟨indicatorBoolGroup A, Subshift.subset_hull {indicatorBoolGroup A} rfl⟩⟩

/-- Clopen origin cylinder $D = \{\omega \in \overline{\mathcal{O}(\mathbf{1}_A)} : \omega(0) =
\mathrm{true}\}$. -/
def originCylinderGroup {Γ : Type*} [AddCommGroup Γ] (A : Set Γ) : Set (orbitClosureGroup A) :=
  {x | (x.toSubshift : Γ → Bool) 0 = true}

@[simp, grind =]
theorem mem_originCylinderGroup {Γ : Type*} [AddCommGroup Γ] {A : Set Γ}
    {x : orbitClosureGroup A} :
    x ∈ originCylinderGroup A ↔ (x.toSubshift : Γ → Bool) 0 = true := Iff.rfl

/-- `originCylinderGroup A` is clopen in `orbitClosureGroup A`. -/
theorem isClopen_originCylinderGroup {Γ : Type*} [AddCommGroup Γ] (A : Set Γ) :
    IsClopen (originCylinderGroup A) := by
  have hcont : Continuous (fun x : orbitClosureGroup A ↦ (x.toSubshift : Γ → Bool) 0) :=
    (continuous_apply (0 : Γ)).comp (continuous_subtype_val.comp continuous_induced_dom)
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hcont,
    (isOpen_discrete ({true} : Set Bool)).preimage hcont⟩

/-- The $\Gamma$-orbit of `originPointGroup A` is dense in `orbitClosureGroup A`. -/
theorem dense_orbit_originPointGroup {Γ : Type*} [AddCommGroup Γ] (A : Set Γ) :
    Dense (Set.range fun a : Γ ↦ a +ᵥ originPointGroup A) := by
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true, mem_closure_iff]
  intro U hU hxU
  have hV_open : IsOpen ((OrbitClosureGroup.toSubshiftHomeomorph A).symm ⁻¹' U) :=
    hU.preimage (OrbitClosureGroup.toSubshiftHomeomorph A).symm.continuous
  rw [isOpen_induced_iff] at hV_open
  obtain ⟨W, hW_open, hW_eq⟩ := hV_open
  have hxW : (x.toSubshift : Γ → Bool) ∈ W := by
    have : x.toSubshift ∈ (OrbitClosureGroup.toSubshiftHomeomorph A).symm ⁻¹' U := hxU
    rwa [← hW_eq] at this
  obtain ⟨ω, hω_W, hω_mem⟩ := mem_closure_iff.mp x.toSubshift.2 W hW_open hxW
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at hω_mem
  obtain ⟨a, _, rfl, rfl⟩ := hω_mem
  refine ⟨(-a) +ᵥ originPointGroup A, ?_, ⟨-a, rfl⟩⟩
  have hsub_U : ((-a) +ᵥ originPointGroup A).toSubshift ∈
      (OrbitClosureGroup.toSubshiftHomeomorph A).symm ⁻¹' U := by
    rw [← hW_eq]
    change (((-a) +ᵥ originPointGroup A).toSubshift : Γ → Bool) ∈ W
    change shift (- -a) (indicatorBoolGroup A) ∈ W
    rwa [neg_neg]
  exact hsub_U

private lemma upperBanachDensity_neg_eq {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (B : Set Γ) : upperBanachDensity (-B) = upperBanachDensity B := by
  have hneg_le : ∀ C : Set Γ, upperBanachDensity (-C) ≤ upperBanachDensity C := fun C ↦ by
    obtain ⟨Ψ, hΨ, hΨlim⟩ := exists_hasFolnerDensity_upperBanachDensity (-C)
    let negEmb : Γ ↪ Γ := ⟨Neg.neg, neg_injective⟩
    let Ψ' : ℕ → Finset Γ := fun n ↦ (Ψ n).map negEmb
    have hΨ' : IsFolnerSeq Ψ' := by
      refine ⟨fun n ↦ Finset.map_nonempty.mpr (hΨ.1 n), fun γ ↦ (hΨ.2 (-γ)).congr fun n ↦ ?_⟩
      have hc : (Ψ' n).card = (Ψ n).card := Finset.card_map negEmb
      have hcoe : (Ψ' n : Set Γ) = Neg.neg '' (Ψ n : Set Γ) := by ext x; simp [Ψ', negEmb]
      have himg : (· + γ) '' (Ψ' n : Set Γ) = Neg.neg '' ((· + -γ) '' (Ψ n : Set Γ)) := by
        rw [hcoe]; ext x; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + -γ, ⟨z, hz, rfl⟩, by abel⟩,
          by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨-z, ⟨z, hz, rfl⟩, by abel⟩⟩
      have hsymm : (Ψ' n : Set Γ) ∆ ((· + γ) '' (Ψ' n : Set Γ)) =
          Neg.neg '' ((Ψ n : Set Γ) ∆ ((· + -γ) '' (Ψ n : Set Γ))) := by
        rw [himg, hcoe, Set.image_symmDiff neg_injective]
      rw [hc, hsymm, Set.ncard_image_of_injective _ neg_injective]
    have hlim' : Tendsto (fun n ↦ (((C ∩ (Ψ' n : Set Γ)).ncard : ℕ) : ℝ) / ((Ψ' n).card : ℝ))
        atTop (𝓝 (upperBanachDensity (-C))) := by
      refine hΨlim.congr fun n ↦ ?_
      have hc : (Ψ' n).card = (Ψ n).card := Finset.card_map negEmb
      have himg : Neg.neg '' (-C ∩ (Ψ n : Set Γ)) = C ∩ (Ψ' n : Set Γ) := by
        ext y
        simp only [Ψ', negEmb, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Set.mem_inter_iff, Set.mem_neg]
        exact ⟨by rintro ⟨x, ⟨hxC, hxΨ⟩, rfl⟩; exact ⟨hxC, x, hxΨ, rfl⟩,
          by rintro ⟨hyC, x, hxΨ, rfl⟩; exact ⟨x, ⟨by simpa using hyC, hxΨ⟩, rfl⟩⟩
      rw [hc, ← himg, Set.ncard_image_of_injective _ neg_injective]
    exact HasFolnerDensity.le_upperBanachDensity ⟨hΨ', hlim'⟩
  exact le_antisymm (hneg_le B) (by simpa using hneg_le (-B))

/-- **Ergodic Furstenberg correspondence on countable abelian groups** (Lemma 5.1):
let $\Gamma$ be a countable abelian group and $A \subseteq \Gamma$. On the compact metrizable
Borel $\Gamma$-subshift $X = \overline{\mathcal{O}(\mathbf{1}_A)}$ with clopen origin cylinder
$D = \{\omega \in X : \omega(0) = \mathrm{true}\}$, there exists an ergodic $\Gamma$-invariant Borel
probability measure $\mu$ on $X$ such that:
1. $\mu(D) = d^*(A)$,
2. for every finite set $F \subset \Gamma$,
   $\mu(\bigcap_{a \in F} (-a +_v \cdot)^{-1} D) \le d^*(\bigcap_{a \in F} (A - \{a\}))$,
3. in particular, for every $\gamma \in \Gamma$, if $\mu(D \cap (-\gamma +_v \cdot)^{-1} D) > 0$,
   then $\gamma \in A - A$. -/
theorem furstenberg_correspondence_ergodic {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (A : Set Γ) :
    ∃ μ : Measure (orbitClosureGroup A),
      ErgodicVAdd Γ (orbitClosureGroup A) μ ∧ IsProbabilityMeasure μ ∧
      μ.real (originCylinderGroup A) = upperBanachDensity A ∧
      (∀ F : Finset Γ,
        μ.real (⋂ a ∈ F, ((-a) +ᵥ ·) ⁻¹' originCylinderGroup A) ≤
          upperBanachDensity (⋂ a ∈ F, (A - {a}))) ∧
      (∀ γ : Γ, 0 < μ (originCylinderGroup A ∩ ((-γ) +ᵥ ·) ⁻¹' originCylinderGroup A) →
        γ ∈ A - A) := by
  have hclopen : IsClopen (originCylinderGroup A) := isClopen_originCylinderGroup A
  have hdense : Dense (Set.range fun a : Γ ↦ a +ᵥ originPointGroup A) :=
    dense_orbit_originPointGroup A
  obtain ⟨μ, herg, hprob, hEq⟩ :=
    exists_ergodic_vaddInvariant_measure_eq_upperBanachDensity_clopen (Γ := Γ) hclopen hdense
  have hhit_neg : groupHittingSet Γ (originCylinderGroup A) (originPointGroup A) = -A := by
    ext b
    change (shift (-b) (indicatorBoolGroup A)) 0 = true ↔ b ∈ -A
    simp [shift_apply]
  rw [hhit_neg, upperBanachDensity_neg_eq] at hEq
  have hfin : ∀ F : Finset Γ,
      μ.real (⋂ a ∈ F, ((-a) +ᵥ ·) ⁻¹' originCylinderGroup A) ≤
        upperBanachDensity (⋂ a ∈ F, (A - {a})) := fun F ↦ by
    have hopen : IsOpen (⋂ a ∈ F, ((-a) +ᵥ ·) ⁻¹' originCylinderGroup A) :=
      F.finite_toSet.isOpen_biInter fun a _ ↦ hclopen.isOpen.preimage (continuous_const_vadd (-a))
    have hhit_inter : groupHittingSet Γ (⋂ a ∈ F, ((-a) +ᵥ ·) ⁻¹' originCylinderGroup A)
        (originPointGroup A) = -(⋂ a ∈ F, (A - {a})) := by
      ext b
      simp only [groupHittingSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_neg]
      refine forall_congr' fun a ↦ forall_congr' fun _ ↦ ?_
      rw [vadd_vadd, ← mem_groupHittingSet, hhit_neg, Set.mem_neg]
      constructor
      · intro hba
        have ha_mem : a + -b ∈ A := by
          have heq : -((-a) + b) = a + -b := by abel
          rwa [← heq]
        exact ⟨a + -b, ha_mem, a, rfl, by dsimp only; abel⟩
      · rintro ⟨c, hcA, d, hd, hcb⟩
        have hda : d = a := Set.mem_singleton_iff.mp hd
        have heq : -((-a) + b) = c := by
          dsimp only at hcb
          rw [hda] at hcb
          calc -((-a) + b) = a + -b := by abel
            _ = a + (c - a) := by rw [← hcb]
            _ = c := by abel
        rwa [heq]
    have hle := open_measure_le_upperBanachDensity_hittingSet (Γ := Γ) hopen hdense μ
    rwa [hhit_inter, upperBanachDensity_neg_eq] at hle
  refine ⟨μ, herg, hprob, hEq.symm, hfin, fun γ hpos ↦ ?_⟩
  classical
  let F : Finset Γ := {0, γ}
  have hinter_eq : (⋂ a ∈ F, ((-a) +ᵥ ·) ⁻¹' originCylinderGroup A) =
      originCylinderGroup A ∩ ((-γ) +ᵥ ·) ⁻¹' originCylinderGroup A := by
    ext x; simp [F]
  have hreal_pos : 0 < μ.real (originCylinderGroup A ∩ ((-γ) +ᵥ ·) ⁻¹' originCylinderGroup A) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  have hd_pos : 0 < upperBanachDensity (⋂ a ∈ F, (A - {a})) := by
    have hle := hfin F
    rw [hinter_eq] at hle
    exact hreal_pos.trans_le hle
  have hne : (⋂ a ∈ F, (A - {a})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, upperBanachDensity_empty] at hd_pos
    exact lt_irrefl 0 hd_pos
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_iInter₂] at hx
  obtain ⟨a₁, ha₁, b₁, hb₁, hx1⟩ := hx 0 (by simp [F])
  obtain ⟨a₂, ha₂, b₂, hb₂, hx2⟩ := hx γ (by simp [F])
  have hb₁0 : b₁ = 0 := Set.mem_singleton_iff.mp hb₁
  have hb₂γ : b₂ = γ := Set.mem_singleton_iff.mp hb₂
  refine ⟨a₂, ha₂, a₁, ha₁, ?_⟩
  dsimp only at hx1 hx2 ⊢
  rw [hb₁0, sub_zero] at hx1
  rw [hb₂γ, ← hx1] at hx2
  rw [← hx2, sub_sub_cancel]

/-- Direct corollary of Lemma 5.1 in the exact difference-containment form
stated in Section 5.3: for any $A \subseteq \Gamma$ with $d^*(A) > 0$, there exists an ergodic
$\Gamma$-action $(X, \mu)$ on a probability space and a measurable set $D \subseteq X$ with
$\mu(D) = d^*(A)$ such that
$\{\gamma \in \Gamma : \mu(D \cap (-\gamma +_v \cdot)^{-1} D) > 0\} \subseteq A - A$ (and hence the
three-fold iterated difference containment holds automatically). -/
theorem exists_ergodic_witness_diff_threefold {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (A : Set Γ) :
    ∃ (μ : Measure (orbitClosureGroup A)),
      ErgodicVAdd Γ (orbitClosureGroup A) μ ∧ IsProbabilityMeasure μ ∧
      μ.real (originCylinderGroup A) = upperBanachDensity A ∧
      {γ : Γ | 0 < μ (originCylinderGroup A ∩ ((-γ) +ᵥ ·) ⁻¹' originCylinderGroup A)} ⊆ A - A := by
  obtain ⟨μ, herg, hprob, hEq, _, hdiff⟩ := furstenberg_correspondence_ergodic A
  exact ⟨μ, herg, hprob, hEq, fun γ hγ ↦ hdiff γ hγ⟩

end BinarySubshiftGroup

end FurstenbergCorrespondence

end Papers.arxiv_1608_02111
