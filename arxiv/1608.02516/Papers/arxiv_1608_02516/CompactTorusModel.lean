module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fortuné Massamba, Samuel Ssekajja, "Higher
   order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact
   manifolds", arXiv:1608.02516, https://arxiv.org/abs/1608.02516. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02516.MinkowskiModels
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Compact Boundaryless `3`-Torus Half-Lightlike Models `T³ ↪ T⁵`

This module constructs compact boundaryless `3`-torus SAC $\overline{H}$-half-lightlike
submanifolds `T³ ↪ T⁵` inside the flat cosymplectic `5`-torus `(Torus5, torus5Metric,
torus5AlmostContact, torus5LC)` under its semi-symmetric non-metric connection `torus5SSNM`,
providing compact non-vacuous witnesses and counterexamples to the general SSNM Stokes claim
($\int_M \mathrm{div}^\nabla(Y)\, dV = 0$, invoked at `main.tex:766` to deduce Eq. `(5.16)` in
Section 5 of Massamba–Ssekajja, `arXiv:1608.02516v1`). On these cosymplectic torus witnesses,
$\overline{H} = 0$ and the exact-derivative radical flux vanishes for
$Y = T_r(\overline{H} X' + E)$.

All declarations live strictly in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Function Manifold MeasureTheory
  Metric Set TauCeti.Manifold VectorField
open HalfLightlikeSubmanifold IndefiniteAlmostContactMetric
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_1608_02516

/-! ### 3. Compact Boundaryless `3`-Torus Half-Lightlike Models `T³ ↪ T⁵` -/

section TorusModels

/-- Scoped positivity fact `0 < (1 : ℝ)` for the unit circle `AddCircle (1 : ℝ)`. -/
scoped instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Compact boundaryless `3`-torus `T³ = (ℝ / ℤ)³`. -/
abbrev Torus3 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Tangent model vector space `ℝ³` for `Torus3`. -/
abbrev Torus3Model : Type := ℝ × ℝ × ℝ

/-- Product model with corners on `Torus3`. -/
abbrev torus3I := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))

/-- Compact boundaryless `5`-torus `T⁵ = (ℝ / ℤ)⁵`. -/
abbrev Torus5 : Type :=
  AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ×
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Tangent model vector space `ℝ⁵` for `Torus5`. -/
abbrev Torus5Model : Type := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Product model with corners on `Torus5`. -/
abbrev torus5I := 𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))))

private lemma tangentCoordChange_addCircle {p q z : AddCircle (1 : ℝ)}
    (hp : z ∈ (chartAt ℝ p).source) (hq : z ∈ (chartAt ℝ q).source) :
    tangentCoordChange 𝓘(ℝ) p q z = ContinuousLinearMap.id ℝ ℝ := by
  have hc1 : ∀ x ∈ (chartAt ℝ p).source, ((chartAt ℝ p x : ℝ) : AddCircle (1 : ℝ)) = x :=
    fun _ hx ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ p) hx
  have hc2 : ∀ x ∈ (chartAt ℝ q).source, ((chartAt ℝ q x : ℝ) : AddCircle (1 : ℝ)) = x :=
    fun _ hx ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ q) hx
  obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul hc1 hc2 hp hq
  have hmem : chartAt ℝ p z ∈ (chartAt ℝ p).target := (chartAt ℝ p).map_source hp
  have hnhds := ((chartAt ℝ p).continuousAt_symm hmem).tendsto
  rw [(chartAt ℝ p).left_inv hp] at hnhds
  have hev : (chartAt ℝ q ∘ (chartAt ℝ p).symm) =ᶠ[𝓝 (chartAt ℝ p z)]
      fun t : ℝ ↦ t + k • (1 : ℝ) := by
    filter_upwards [hnhds.eventually hk, (chartAt ℝ p).open_target.mem_nhds hmem] with t ht ht'
    simpa only [Function.comp_apply, (chartAt ℝ p).right_inv ht'] using ht
  rw [tangentCoordChange_def]
  have hfun : (extChartAt 𝓘(ℝ) q ∘ (extChartAt 𝓘(ℝ) p).symm) =
      (chartAt ℝ q ∘ (chartAt ℝ p).symm) := rfl
  have hpt : extChartAt 𝓘(ℝ) p z = chartAt ℝ p z := rfl
  rw [hfun, hpt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hev.fderiv_eq]
  exact ((hasFDerivAt_id (chartAt ℝ p z)).add_const (k • (1 : ℝ))).fderiv

private lemma tangentCoordChange_torus3 {p q z : Torus3}
    (hp : z ∈ (extChartAt torus3I p).source) (hq : z ∈ (extChartAt torus3I q).source) :
    tangentCoordChange torus3I p q z = ContinuousLinearMap.id ℝ Torus3Model := by
  rw [TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod 𝓘(ℝ)) ⟨hp, hq⟩]
  rw [extChartAt_source] at hp hq
  rw [TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
        ⟨by simpa [extChartAt_source] using hp.2, by simpa [extChartAt_source] using hq.2⟩,
    tangentCoordChange_addCircle hp.1 hq.1, tangentCoordChange_addCircle hp.2.1 hq.2.1,
    tangentCoordChange_addCircle hp.2.2 hq.2.2]
  refine ContinuousLinearMap.ext fun ⟨a, b, c⟩ ↦ rfl

private lemma tangentCoordChange_torus5 {p q z : Torus5}
    (hp : z ∈ (extChartAt torus5I p).source) (hq : z ∈ (extChartAt torus5I q).source) :
    tangentCoordChange torus5I p q z = ContinuousLinearMap.id ℝ Torus5Model := by
  rw [TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ))
      (J := 𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))) ⟨hp, hq⟩]
  rw [extChartAt_source] at hp hq
  rw [TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ))
        (J := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
        ⟨by simpa [extChartAt_source] using hp.2, by simpa [extChartAt_source] using hq.2⟩,
    TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod 𝓘(ℝ))
        ⟨by simpa [extChartAt_source] using hp.2.2, by simpa [extChartAt_source] using hq.2.2⟩,
    TauCeti.Manifold.tangentCoordChange_prod (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
        ⟨by simpa [extChartAt_source] using hp.2.2.2,
         by simpa [extChartAt_source] using hq.2.2.2⟩,
    tangentCoordChange_addCircle hp.1 hq.1, tangentCoordChange_addCircle hp.2.1 hq.2.1,
    tangentCoordChange_addCircle hp.2.2.1 hq.2.2.1,
    tangentCoordChange_addCircle hp.2.2.2.1 hq.2.2.2.1,
    tangentCoordChange_addCircle hp.2.2.2.2 hq.2.2.2.2]
  refine ContinuousLinearMap.ext fun ⟨a, b, c, d, e⟩ ↦ rfl

private lemma torus5_triv_apply {a x : Torus5} (hx : x ∈ (extChartAt torus5I a).source)
    (v : Torus5Model) :
    (trivializationAt Torus5Model (TangentSpace torus5I) a ⟨x, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange torus5I x a x v = v
  rw [tangentCoordChange_torus5 (mem_extChartAt_source x) hx, ContinuousLinearMap.id_apply]

private lemma torus3_triv_apply {a x : Torus3} (hx : x ∈ (extChartAt torus3I a).source)
    (v : Torus3Model) :
    (trivializationAt Torus3Model (TangentSpace torus3I) a ⟨x, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange torus3I x a x v = v
  rw [tangentCoordChange_torus3 (mem_extChartAt_source x) hx, ContinuousLinearMap.id_apply]

private lemma contMDiff_torus5_section_iff {n : ℕ∞ω} (Y : Π y : Torus5, TangentSpace torus5I y) :
    ContMDiff torus5I torus5I.tangent n (T% Y) ↔
      ContMDiff torus5I 𝓘(ℝ, Torus5Model) n (fun y : Torus5 ↦ (Y y : Torus5Model)) := by
  constructor <;> intro h x
  · exact ((Bundle.contMDiffAt_section_iff (x₀ := x) (s := Y)).mp (h x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ (torus5_triv_apply hy (Y y)).symm)
  · exact (Bundle.contMDiffAt_section_iff (x₀ := x) (s := Y)).mpr ((h x).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ torus5_triv_apply hy (Y y)))

private lemma mdiffAt_torus5_section_iff {Y : Π y : Torus5, TangentSpace torus5I y} {x : Torus5} :
    MDifferentiableAt torus5I torus5I.tangent (T% Y) x ↔
      MDifferentiableAt torus5I 𝓘(ℝ, Torus5Model) (fun y : Torus5 ↦ (Y y : Torus5Model)) x := by
  constructor <;> intro h
  · exact ((mdifferentiableAt_section (IB := torus5I) (F := Torus5Model)
        (E := TangentSpace torus5I) Y).mp h).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ (torus5_triv_apply hy (Y y)).symm)
  · exact (mdifferentiableAt_section (IB := torus5I) (F := Torus5Model)
        (E := TangentSpace torus5I) Y).mpr (h.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ torus5_triv_apply hy (Y y)))

private lemma contMDiff_torus3_section_iff {n : ℕ∞ω} (Y : Π y : Torus3, TangentSpace torus3I y) :
    ContMDiff torus3I torus3I.tangent n (T% Y) ↔
      ContMDiff torus3I 𝓘(ℝ, Torus3Model) n (fun y : Torus3 ↦ (Y y : Torus3Model)) := by
  constructor <;> intro h x
  · exact ((Bundle.contMDiffAt_section_iff (x₀ := x) (s := Y)).mp (h x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ (torus3_triv_apply hy (Y y)).symm)
  · exact (Bundle.contMDiffAt_section_iff (x₀ := x) (s := Y)).mpr ((h x).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ torus3_triv_apply hy (Y y)))

private lemma torus5_symmL {a x : Torus5}
    (hx : x ∈ (trivializationAt Torus5Model (TangentSpace torus5I) a).baseSet) (v : Torus5Model) :
    (trivializationAt Torus5Model (TangentSpace torus5I) a).symmL ℝ x v = v := by
  have hx' : x ∈ (extChartAt torus5I a).source := by simpa [extChartAt_source] using hx
  have h := (trivializationAt Torus5Model (TangentSpace torus5I) a).symmL_continuousLinearMapAt
    (R := ℝ) hx (v : TangentSpace torus5I x)
  have hl : (trivializationAt Torus5Model (TangentSpace torus5I) a).continuousLinearMapAt ℝ x
      (v : TangentSpace torus5I x) = v := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx]
    exact torus5_triv_apply hx' v
  simpa [hl] using h

private def mkConstMetric {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate)
    (hsymmL : ∀ (a x : M),
      x ∈ (trivializationAt E (TangentSpace I) a).baseSet →
      ∀ v : E, (trivializationAt E (TangentSpace I) a).symmL ℝ x v = v) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun _ ↦ B,
      TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := E) (V := TangentSpace I)
        (F₂ := E →L[ℝ] ℝ) (W := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
        (c := fun _ ↦ B) fun a x hx₁ hx₂ ↦ by
          ext u v
          have h1 : (trivializationAt E (TangentSpace I) a).symmL ℝ x u =
              (u : TangentSpace I x) := hsymmL a x hx₁ u
          have h2 : (trivializationAt E (TangentSpace I) a).symmL ℝ x v =
              (v : TangentSpace I x) := hsymmL a x hx₁ v
          let Bx : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := B
          change ((trivializationAt (E →L[ℝ] ℝ)
            (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x
            (Bx ((trivializationAt E (TangentSpace I) a).symmL ℝ x u))) v = B u v
          rw [h1, Trivialization.continuousLinearMapAt_apply,
            Trivialization.coe_linearMapAt_of_mem _ hx₂]
          dsimp only; rw [hom_trivializationAt_apply]
          dsimp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
          have htriv :
              (trivializationAt ℝ (fun _ : M ↦ ℝ) a).continuousLinearMapAt ℝ x =
                ContinuousLinearMap.id ℝ ℝ := by
            change (Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x = _
            exact Trivial.continuousLinearMapAt_trivialization ℝ M ℝ x
          rw [htriv, ContinuousLinearMap.id_apply, h2]
          rfl⟩
  symm _ := hsymm
  nondegenerate _ := hnd

private def torus5BilinCLM : Torus5Model →L[ℝ] Torus5Model →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v : Torus5Model ↦ -u.1 * v.1 - u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 +
      u.2.2.2.1 * v.2.2.2.1 + u.2.2.2.2 * v.2.2.2.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)).toContinuousBilinearMap

private lemma torus5BilinCLM_isSymm : torus5BilinCLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by dsimp [torus5BilinCLM]; ring⟩

private lemma torus5BilinCLM_nondegenerate : torus5BilinCLM.toBilinForm.Nondegenerate := by
  have hsep : torus5BilinCLM.toBilinForm.SeparatingLeft := fun u hu ↦ by
    have h1 := hu (1, 0, 0, 0, 0); have h2 := hu (0, 1, 0, 0, 0)
    have h3 := hu (0, 0, 1, 0, 0); have h4 := hu (0, 0, 0, 1, 0); have h5 := hu (0, 0, 0, 0, 1)
    dsimp [torus5BilinCLM] at h1 h2 h3 h4 h5
    rcases u with ⟨u0, u1, u2, u3, u4⟩
    ext <;> dsimp at h1 h2 h3 h4 h5 ⊢ <;> linarith
  exact ⟨hsep, fun u hu ↦ hsep u fun v ↦ by rw [torus5BilinCLM_isSymm.eq]; exact hu v⟩

/-- Constant flat pseudo-Riemannian metric of signature `(-, -, +, +, +)` on `Torus5`. -/
def torus5Metric : ContMDiffNondegenerateMetric (I := torus5I) (M := Torus5) :=
  mkConstMetric torus5BilinCLM torus5BilinCLM_isSymm torus5BilinCLM_nondegenerate
    (fun _ _ hx v ↦ torus5_symmL hx v)

@[simp, grind =] theorem torus5Metric_apply (x : Torus5) (u v : TangentSpace torus5I x) :
    torus5Metric x u v =
      -(u : Torus5Model).1 * (v : Torus5Model).1 -
        (u : Torus5Model).2.1 * (v : Torus5Model).2.1 +
        (u : Torus5Model).2.2.1 * (v : Torus5Model).2.2.1 +
        (u : Torus5Model).2.2.2.1 * (v : Torus5Model).2.2.2.1 +
        (u : Torus5Model).2.2.2.2 * (v : Torus5Model).2.2.2.2 := by rfl

private def torus5PhiCLM : Torus5Model →L[ℝ] Torus5Model :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (-u.2.1, u.1, -u.2.2.2.1, u.2.2.1, 0)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }

private def torus5PointwiseAC : TauCeti.AlmostContactStructure Torus5Model where
  φ := torus5PhiCLM.toLinearMap
  ξ := (0, 0, 0, 0, 1)
  η := { toFun := fun u ↦ u.2.2.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  η_ξ := rfl
  φ_apply_φ u := by rcases u with ⟨u0, u1, u2, u3, u4⟩; ext <;> simp [torus5PhiCLM]

/-- Constant flat cosymplectic almost contact metric structure on `Torus5`. -/
def torus5AlmostContact : IndefiniteAlmostContactMetric torus5I Torus5 torus5Metric where
  toAlmostContact _ := torus5PointwiseAC
  contMDiff_ξ := (contMDiff_torus5_section_iff _).mpr contMDiff_const
  contMDiff_φ_apply _ hX :=
    (contMDiff_torus5_section_iff _).mpr
      (torus5PhiCLM.contDiff.contMDiff.comp ((contMDiff_torus5_section_iff _).mp hX))
  metric_φ_φ _ u v := by
    rw [torus5Metric_apply, torus5Metric_apply]
    change -(-(u : Torus5Model).2.1) * (-(v : Torus5Model).2.1) -
      (u : Torus5Model).1 * (v : Torus5Model).1 +
      (-(u : Torus5Model).2.2.2.1) * (-(v : Torus5Model).2.2.2.1) +
      (u : Torus5Model).2.2.1 * (v : Torus5Model).2.2.1 + 0 * 0 =
      -(u : Torus5Model).1 * (v : Torus5Model).1 -
      (u : Torus5Model).2.1 * (v : Torus5Model).2.1 +
      (u : Torus5Model).2.2.1 * (v : Torus5Model).2.2.1 +
      (u : Torus5Model).2.2.2.1 * (v : Torus5Model).2.2.2.1 +
      (u : Torus5Model).2.2.2.2 * (v : Torus5Model).2.2.2.2 -
      (u : Torus5Model).2.2.2.2 * (v : Torus5Model).2.2.2.2
    ring

@[simp, grind =] theorem torus5AlmostContact_ξ (x : Torus5) :
    torus5AlmostContact.ξ x = ((0, 0, 0, 0, 1) : Torus5Model) := by
  rw [IndefiniteAlmostContactMetric.ξ_def]; rfl

@[simp, grind =] theorem torus5AlmostContact_η (x : Torus5) (u : TangentSpace torus5I x) :
    torus5AlmostContact.η x u = (u : Torus5Model).2.2.2.2 := by
  rw [IndefiniteAlmostContactMetric.η_def]; rfl

@[simp, grind =] theorem torus5AlmostContact_φ (x : Torus5) (u : TangentSpace torus5I x) :
    torus5AlmostContact.φ x u =
      ((-(u : Torus5Model).2.1, (u : Torus5Model).1, -(u : Torus5Model).2.2.2.1,
        (u : Torus5Model).2.2.1, 0) : Torus5Model) := by
  rw [IndefiniteAlmostContactMetric.φ_def]; rfl

private lemma hasMFDerivAt_prodMk_space {E H M E' E'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {f : M → E'} {g : M → E''} {x : M}
    {df : TangentSpace I x →L[ℝ] E'} {dg : TangentSpace I x →L[ℝ] E''}
    (hf : HasMFDerivAt I 𝓘(ℝ, E') f x df) (hg : HasMFDerivAt I 𝓘(ℝ, E'') g x dg) :
    HasMFDerivAt I 𝓘(ℝ, E' × E'') (fun y ↦ (f y, g y)) x (df.prod dg) :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

/-- Flat directional-derivative Levi-Civita connection on `Torus5`. -/
def torus5LC :
    CovariantDerivative torus5I Torus5Model (fun y : Torus5 ↦ TangentSpace torus5I y) where
  toFun Y x := mvfderiv torus5I (fun y : Torus5 ↦ (Y y : Torus5Model)) x
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Y'} x hY hY' _ ↦ by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        let fY : Torus5 → Torus5Model := fun y ↦ Y y
        let fY' : Torus5 → Torus5Model := fun y ↦ Y' y
        have h := congrArg (fun L : TangentSpace torus5I x →L[ℝ] Torus5Model ↦ L u)
          ((mdiffAt_torus5_section_iff.mp hY).hasMFDerivAt.add
            (mdiffAt_torus5_section_iff.mp hY').hasMFDerivAt).mfderiv
        change mvfderiv torus5I (fY + fY') x u =
          mvfderiv torus5I fY x u + mvfderiv torus5I fY' x u
        rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
          mvfderiv_apply_eq_mfderiv_apply]
        exact h
      leibniz := fun {Y f x} hY hf _ ↦ by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        let Y' : Torus5 → Torus5Model := fun y ↦ Y y
        have hY' : MDifferentiableAt torus5I 𝓘(ℝ, Torus5Model) Y' x :=
          mdiffAt_torus5_section_iff.mp hY
        change mvfderiv torus5I (fun y ↦ f y • Y' y) x u =
          f x • mvfderiv torus5I Y' x u + mvfderiv torus5I f x u • Y' x
        rw [mvfderiv_fun_smul hf hY']
        rfl }

@[simp, grind =] theorem torus5LC_apply (Y : Π y : Torus5, TangentSpace torus5I y) (x : Torus5)
    (u : TangentSpace torus5I x) :
    torus5LC Y x u =
      mfderiv torus5I 𝓘(ℝ, Torus5Model) (fun y : Torus5 ↦ (Y y : Torus5Model)) x u := by
  let fY : Torus5 → Torus5Model := fun y ↦ Y y
  change mvfderiv torus5I fY x u = mfderiv torus5I 𝓘(ℝ, Torus5Model) fY x u
  rw [mvfderiv_apply_eq_mfderiv_apply]

private lemma mvfderiv_extChartAt_torus5 {x y : Torus5} (hy : y ∈ (extChartAt torus5I x).source)
    (u : TangentSpace torus5I y) :
    mvfderiv torus5I (extChartAt torus5I x) y u = (u : Torus5Model) := by
  have hm (p z : AddCircle (1 : ℝ)) (hz : z ∈ (chartAt ℝ p).source) :
      HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ p) z (ContinuousLinearMap.id ℝ ℝ) := by
    have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ p) z :=
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ)) (n := ∞) (x := p) (x' := z)
        (by simpa using hz)).mdifferentiableAt (by simp)
    have hc : ∀ w ∈ (chartAt ℝ p).source, ((chartAt ℝ p w : ℝ) : AddCircle (1 : ℝ)) = w :=
      fun _ hw ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ p) hw
    exact (AddCircle.mfderiv_of_coe_apply hc hz) ▸ hmd.hasMFDerivAt
  rw [extChartAt_source] at hy
  have hs1 := hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))) y
  have hs2 := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) y.2).comp y hs1
  have hs3 := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) y.2.2).comp y hs2
  have h1 := (hm x.1 y.1 hy.1).comp y (hasMFDerivAt_fst (I := 𝓘(ℝ))
    (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))) y)
  have h2 := (hm x.2.1 y.2.1 hy.2.1).comp y
    ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) y.2).comp y hs1)
  have h3 := (hm x.2.2.1 y.2.2.1 hy.2.2.1).comp y
    ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) y.2.2).comp y hs2)
  have h4 := (hm x.2.2.2.1 y.2.2.2.1 hy.2.2.2.1).comp y
    ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) y.2.2.2).comp y hs3)
  have h5 := (hm x.2.2.2.2 y.2.2.2.2 hy.2.2.2.2).comp y
    ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) y.2.2.2).comp y hs3)
  have hmf := (hasMFDerivAt_prodMk_space h1 (hasMFDerivAt_prodMk_space h2
    (hasMFDerivAt_prodMk_space h3 (hasMFDerivAt_prodMk_space h4 h5)))).mfderiv
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact (congrArg (fun L : TangentSpace torus5I y →L[ℝ] Torus5Model ↦ L u) hmf).trans rfl

/-- `torus5LC` is the Levi-Civita connection of `torus5Metric`. -/
theorem isLeviCivitaConnection_torus5LC : torus5Metric.IsLeviCivitaConnection torus5LC where
  isMetricCompatible := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ u
    have hc := (torus5BilinCLM.isBoundedBilinearMap.hasFDerivAt
      (p := (Y x, Z x))).hasMFDerivAt.comp x
      (hasMFDerivAt_prodMk_space (mdiffAt_torus5_section_iff.mp hY).hasMFDerivAt
        (mdiffAt_torus5_section_iff.mp hZ).hasMFDerivAt)
    have h := congrArg (fun L : TangentSpace torus5I x →L[ℝ] ℝ ↦ L u) hc.mfderiv
    have hfun : (fun y ↦ torus5Metric y (Y y) (Z y)) =
        (fun p : Torus5Model × Torus5Model ↦ torus5BilinCLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) := rfl
    rw [mvfderiv_apply_eq_mfderiv_apply, hfun, torus5LC_apply, torus5LC_apply]
    exact h.trans (add_comm _ _)
  torsion := (torsion_eq_zero_iff torus5LC).2 fun {X Y x} hX hY ↦ by
    refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hX hY ?_
    rw [mvfderiv_extChartAt_torus5 (mem_extChartAt_source x)]
    have hcongr (W : Π y : Torus5, TangentSpace torus5I y) :
        (fun y ↦ mvfderiv torus5I (extChartAt torus5I x) y (W y)) =ᶠ[𝓝 x]
          (fun y : Torus5 ↦ (W y : Torus5Model)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
        fun y hy ↦ mvfderiv_extChartAt_torus5 hy (W y)
    have hmv (W : Π y : Torus5, TangentSpace torus5I y) (u : TangentSpace torus5I x) :
        mvfderiv torus5I (fun y ↦ mvfderiv torus5I (extChartAt torus5I x) y (W y)) x u =
          torus5LC W x u := by
      change mvfderiv torus5I (fun y ↦ mvfderiv torus5I (extChartAt torus5I x) y (W y)) x u =
        mvfderiv torus5I (fun y : Torus5 ↦ (W y : Torus5Model)) x u
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact congrArg (fun L : TangentSpace torus5I x →L[ℝ] Torus5Model ↦ L u)
        ((hcongr W).mfderiv_eq (I := torus5I) (I' := 𝓘(ℝ, Torus5Model)))
    rw [hmv Y (X x), hmv X (Y x)]
    rfl

/-- Smoothness of `torus5LC`. -/
scoped instance instContMDiffCovariantDerivativeTorus5LC :
    ContMDiffCovariantDerivative torus5LC ∞ :=
  isLeviCivitaConnection_torus5LC.contMDiffCovariantDerivative le_rfl

/-- `torus5AlmostContact` is cosymplectic with respect to `torus5LC`. -/
theorem isCosymplectic_torus5AlmostContact :
    torus5AlmostContact.IsCosymplectic torus5LC := by
  rw [IndefiniteAlmostContactMetric.isCosymplectic_iff]; intro x u v
  let v' : Torus5Model := v
  let Y : Π y : Torus5, TangentSpace torus5I y := fun _ ↦ v'
  have hY : MDifferentiableAt torus5I torus5I.tangent (T% Y) x :=
    mdiffAt_torus5_section_iff.mpr mdifferentiableAt_const
  change torus5AlmostContact.covDerivPhi torus5LC x u (Y x) = 0
  rw [torus5AlmostContact.covDerivPhi_apply torus5LC hY u]
  have h1 : (fun y : Torus5 ↦ (torus5AlmostContact.φ y (Y y) : Torus5Model)) =
      fun _ ↦ torus5PhiCLM v' := funext fun y ↦ by rw [torus5AlmostContact_φ]; rfl
  have hlc1 : torus5LC (fun y ↦ torus5AlmostContact.φ y (Y y)) x u = 0 := by
    change mvfderiv torus5I (fun y : Torus5 ↦ (torus5AlmostContact.φ y (Y y) : Torus5Model)) x u = 0
    rw [h1, mvfderiv_const, zero_apply]
  have hlc2 : torus5LC Y x u = 0 := by
    change mvfderiv torus5I (fun _ : Torus5 ↦ v') x u = 0
    rw [mvfderiv_const, zero_apply]
  rw [hlc1, hlc2, map_zero, sub_zero]

/-- Ambient semi-symmetric non-metric connection on `Torus5`. -/
def torus5SSNM :
    CovariantDerivative torus5I Torus5Model (fun y : Torus5 ↦ TangentSpace torus5I y) :=
  torus5AlmostContact.semiSymmetricNonMetricConn torus5LC

@[simp] theorem torus5SSNM_apply (Y : Π y : Torus5, TangentSpace torus5I y) (x : Torus5)
    (u : TangentSpace torus5I x) :
    torus5SSNM Y x u = torus5LC Y x u + torus5AlmostContact.η x (Y x) • u :=
  torus5AlmostContact.semiSymmetricNonMetricConn_apply torus5LC Y x u

theorem isSemiSymmetricNonMetricConn_torus5SSNM :
    torus5AlmostContact.IsSemiSymmetricNonMetricConn torus5SSNM :=
  torus5AlmostContact.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    isLeviCivitaConnection_torus5LC

/-- Smoothness of `torus5SSNM`. -/
scoped instance instContMDiffCovariantDerivativeTorus5SSNM :
    ContMDiffCovariantDerivative torus5SSNM ∞ :=
  IndefiniteAlmostContactMetric.instContMDiffCovariantDerivativeSemiSymmetricNonMetricConn
    (S := torus5AlmostContact) (cov₀ := torus5LC)

/-- Smooth periodic cosine $\cos(2\pi t)$ on `AddCircle (1 : ℝ)`. -/
def torusCos (t : AddCircle (1 : ℝ)) : ℝ := (AddCircle.toCircle t : ℂ).re

/-- Smooth periodic sine $\sin(2\pi t)$ on `AddCircle (1 : ℝ)`. -/
def torusSin (t : AddCircle (1 : ℝ)) : ℝ := (AddCircle.toCircle t : ℂ).im

@[simp, grind =] theorem torusCos_coe (t : ℝ) :
    torusCos (t : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * t) := by
  rw [torusCos, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show (2 * Real.pi * t : ℝ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_ofReal_mul_I_re]

@[simp, grind =] theorem torusSin_coe (t : ℝ) :
    torusSin (t : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * t) := by
  rw [torusSin, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show (2 * Real.pi * t : ℝ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_ofReal_mul_I_im]

@[simp] theorem torusCos_zero : torusCos 0 = 1 := by simpa using torusCos_coe 0

@[simp] theorem torusSin_zero : torusSin 0 = 0 := by simpa using torusSin_coe 0

theorem torusSin_add_two_pos (t : AddCircle (1 : ℝ)) : 0 < 2 + torusSin t := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [torusSin_coe]; linarith [Real.neg_one_le_sin (2 * Real.pi * r)]

theorem contMDiff_torusCos : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ torusCos := fun x ↦
  (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt).comp x
    (contMDiffAt_extChartAt (I := 𝓘(ℝ)) (x := x))).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      fun y hy ↦ by
        change torusCos y = Real.cos (2 * Real.pi * extChartAt 𝓘(ℝ) x y)
        rw [← torusCos_coe, AddCircle.coe_extChartAt_apply x hy])

theorem contMDiff_torusSin : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ torusSin := fun x ↦
  (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt).comp x
    (contMDiffAt_extChartAt (I := 𝓘(ℝ)) (x := x))).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      fun y hy ↦ by
        change torusSin y = Real.sin (2 * Real.pi * extChartAt 𝓘(ℝ) x y)
        rw [← torusSin_coe, AddCircle.coe_extChartAt_apply x hy])

theorem mvfderiv_torusSin (x : AddCircle (1 : ℝ)) (v : ℝ) :
    mvfderiv 𝓘(ℝ) torusSin x v = 2 * Real.pi * torusCos x * v := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * r) * (2 * Real.pi)) r :=
    (Real.hasDerivAt_sin (2 * Real.pi * r)).comp r
      (by simpa using (hasDerivAt_id r).const_mul (2 * Real.pi))
  have hcomp := mfderiv_comp r (contMDiff_torusSin.mdifferentiable (by simp) _)
    ((AddCircle.contMDiff_coe (1 : ℝ) ∞).mdifferentiable (by simp) r)
  have heq : (torusSin ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) = fun s : ℝ ↦ Real.sin (2 * Real.pi * s) :=
    funext torusSin_coe
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) (heq ▸ hcomp)
  rw [AddCircle.mfderiv_coe, h1.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  let v' : TangentSpace 𝓘(ℝ) (r : AddCircle (1 : ℝ)) := v
  change v * (Real.cos (2 * Real.pi * r) * (2 * Real.pi)) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) torusSin (r : AddCircle (1 : ℝ)) v' at h
  change mvfderiv 𝓘(ℝ) torusSin (r : AddCircle (1 : ℝ)) v' =
    2 * Real.pi * torusCos (r : AddCircle (1 : ℝ)) * v
  rw [mvfderiv_apply_eq_mfderiv_apply, ← h, torusCos_coe]
  ring

/-- Compact global immersion `T³ ↪ T⁵`, `(t, s, z) ↦ (t, 0, t, s, z)`. -/
def torus3Imm : C^∞⟮torus3I, Torus3; torus5I, Torus5⟯ :=
  ⟨fun x ↦ (x.1, 0, x.1, x.2.1, x.2.2),
    contMDiff_fst.prodMk (contMDiff_const.prodMk (contMDiff_fst.prodMk
      ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_snd))))⟩

private lemma mfderiv_torus3Imm (x : Torus3) (u : TangentSpace torus3I x) :
    mfderiv torus3I torus5I torus3Imm x u =
      (((u : Torus3Model).1, 0, (u : Torus3Model).1,
        (u : Torus3Model).2.1, (u : Torus3Model).2.2) : Torus5Model) := by
  have h1 : HasMFDerivAt torus3I 𝓘(ℝ) (fun y : Torus3 ↦ y.1) x
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) :=
    hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) x
  have h0 : HasMFDerivAt torus3I 𝓘(ℝ) (fun _ : Torus3 ↦ (0 : AddCircle (1 : ℝ))) x 0 :=
    hasMFDerivAt_const (I := torus3I) (I' := 𝓘(ℝ)) (0 : AddCircle (1 : ℝ)) x
  have hs := hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) x
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) x.2).comp x hs
  have h3 := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) x.2).comp x hs
  exact congrArg (fun L : Torus3Model →L[ℝ] Torus5Model ↦ L u)
    (h1.prodMk (h0.prodMk (h1.prodMk (h2.prodMk h3)))).mfderiv

private lemma isImmersion_torus3Imm : IsImmersion torus3I torus5I ∞ torus3Imm := by
  have : FiniteDimensional ℝ Torus5Model := inferInstance
  refine torus3Imm.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
  have h := (mfderiv_torus3Imm x u).symm.trans (huv.trans (mfderiv_torus3Imm x v))
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
  change ((u0, 0, u0, u1, u2) : Torus5Model) = (v0, 0, v0, v1, v2) at h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.2.2.1 h.2.2.2.2)

private lemma contMDiff_pullback_torus3 (f : C^∞⟮torus3I, Torus3; torus5I, Torus5⟯)
    {V : Torus3 → Torus5Model} (hV : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ V) :
    ContMDiff torus3I (torus3I.prod 𝓘(ℝ, Torus5Model)) ∞
      (fun x : Torus3 ↦ TotalSpace.mk' Torus5Model
        (E := (f : Torus3 → Torus5) *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x
        (V x)) := by
  have : IsManifold torus5I (∞ + 1) Torus5 :=
    by simpa using (inferInstance : IsManifold torus5I ∞ Torus5)
  have : ContMDiffVectorBundle ∞ Torus5Model
      (TangentSpace torus5I : Torus5 → Type _) torus5I := TangentBundle.contMDiffVectorBundle
  rw [Bundle.Pullback.contMDiff_iff f f.contMDiff]
  refine ⟨contMDiff_id, fun x ↦ ?_⟩
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨f.contMDiff x, (hV x).congr_of_eventuallyEq ?_⟩
  filter_upwards [(f.contMDiff.continuous.continuousAt).eventually
    ((isOpen_extChartAt_source (I := torus5I) (f x)).mem_nhds
      (mem_extChartAt_source (I := torus5I) _))] with y hy
  exact torus5_triv_apply hy (V y)

/-- Parameterized family of compact boundaryless `3`-torus half-lightlike submanifolds
`T³ ↪ T⁵` with radial scale `u` (`u ≠ 0`) and Reeb tilt `a`. -/
def torus3VarHalfLightlike (u : Torus3 → ℝ) (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u)
    (hu_ne : ∀ x, u x ≠ 0) (a : Torus3 → ℝ) (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) :
    HalfLightlikeSubmanifold torus3I Torus3 torus5I Torus5 torus5Metric :=
  ofNullTransSec torus5Metric torus3Imm isImmersion_torus3Imm
    (fun x ↦ ((u x, 0, 0) : TangentSpace torus3I x))
    ((contMDiff_torus3_section_iff _).mpr
      (hu.prodMk_space
        ((contMDiff_const (c := (0 : ℝ))).prodMk_space (contMDiff_const (c := (0 : ℝ))))))
    (fun x ↦ ((0, 1, 0, 0, 0) : TangentSpace torus5I (torus3Imm x)))
    (contMDiff_pullback_torus3 torus3Imm contMDiff_const)
    (fun x ↦ ((-(1 / u x + u x * a x ^ 2) / 2, 0,
      (1 / u x - u x * a x ^ 2) / 2, 0, a x) : TangentSpace torus5I (torus3Imm x)))
    (contMDiff_pullback_torus3 torus3Imm
      ((((contMDiff_const (c := (1 : ℝ))).div₀ hu hu_ne).add
          (hu.mul (ha.pow 2))).neg.div_const 2 |>.prodMk_space
        ((contMDiff_const (c := (0 : ℝ))).prodMk_space
          ((((contMDiff_const (c := (1 : ℝ))).div₀ hu hu_ne).sub
              (hu.mul (ha.pow 2))).div_const 2 |>.prodMk_space
            ((contMDiff_const (c := (0 : ℝ))).prodMk_space ha)))))
    (-1) (by norm_num) (by simp [Module.finrank_prod])
    (fun x v ↦ by
      have h1 := mfderiv_torus3Imm x ((u x, 0, 0) : TangentSpace torus3I x)
      have h2 := mfderiv_torus3Imm x v
      change torus5Metric (torus3Imm x)
          (mfderiv torus3I torus5I torus3Imm x ((u x, 0, 0) : TangentSpace torus3I x))
          (mfderiv torus3I torus5I torus3Imm x v) = 0
      rw [h1, h2]
      exact (torus5Metric_apply (torus3Imm x) _ _).trans (by dsimp; ring))
    (fun x v ↦ by
      rw [mfderiv_torus3Imm]
      exact (torus5Metric_apply (torus3Imm x) _ _).trans (by dsimp; ring))
    (fun x ↦ (torus5Metric_apply (torus3Imm x) _ _).trans (by dsimp; ring))
    (fun x ↦ by
      have h1 := mfderiv_torus3Imm x ((u x, 0, 0) : TangentSpace torus3I x)
      change torus5Metric (torus3Imm x)
          (mfderiv torus3I torus5I torus3Imm x ((u x, 0, 0) : TangentSpace torus3I x)) _ = 1
      rw [h1]
      refine (torus5Metric_apply (torus3Imm x) _ _).trans ?_; dsimp
      have hne := hu_ne x; field_simp; ring)
    (fun x ↦ by
      refine (torus5Metric_apply (torus3Imm x) _ _).trans ?_; dsimp
      have hne := hu_ne x; field_simp; ring)
    (fun x ↦ (torus5Metric_apply (torus3Imm x) _ _).trans (by dsimp; ring))

private lemma torus3VarHalfLightlike_imm {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) :
    (torus3VarHalfLightlike u hu hu_ne a ha).imm = torus3Imm :=
  ofNullTransSec_imm ..

private lemma torus3VarHalfLightlike_radSec {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) :
    (torus3VarHalfLightlike u hu hu_ne a ha).radSec x =
      ((u x, 0, 0) : TangentSpace torus3I x) :=
  congrFun (ofNullTransSec_radSec ..) x

private lemma mfderiv_torus3Var_imm {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    mfderiv torus3I torus5I (torus3VarHalfLightlike u hu hu_ne a ha).imm x v =
      (((v : Torus3Model).1, 0, (v : Torus3Model).1,
        (v : Torus3Model).2.1, (v : Torus3Model).2.2) :
        TangentSpace torus5I ((torus3VarHalfLightlike u hu hu_ne a ha).imm x)) := by
  have h : ∀ f : C^∞⟮torus3I, Torus3; torus5I, Torus5⟯, f = torus3Imm →
      mfderiv torus3I torus5I f x v =
        (((v : Torus3Model).1, 0, (v : Torus3Model).1,
          (v : Torus3Model).2.1, (v : Torus3Model).2.2) : TangentSpace torus5I (f x)) := by
    rintro _ rfl; exact mfderiv_torus3Imm x v
  exact h _ (torus3VarHalfLightlike_imm hu hu_ne ha)

private lemma torus3VarHalfLightlike_nullTransSec {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) :
    (torus3VarHalfLightlike u hu hu_ne a ha).nullTransSec x =
      ((-(1 / u x + u x * a x ^ 2) / 2, 0,
        (1 / u x - u x * a x ^ 2) / 2, 0, a x) :
        TangentSpace torus5I ((torus3VarHalfLightlike u hu hu_ne a ha).imm x)) :=
  nullTransSec_ofNullTransSec ..

private lemma pullbackConn_torus3Var_ssnm {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) {c0 c1 c2 c3 c4 : Torus3 → ℝ}
    (h0 : ContMDiff torus3I 𝓘(ℝ) ∞ c0) (h1 : ContMDiff torus3I 𝓘(ℝ) ∞ c1)
    (h2 : ContMDiff torus3I 𝓘(ℝ) ∞ c2) (h3 : ContMDiff torus3I 𝓘(ℝ) ∞ c3)
    (h4 : ContMDiff torus3I 𝓘(ℝ) ∞ c4) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).pullbackConn torus5SSNM
        (fun y ↦ ((c0 y, c1 y, c2 y, c3 y, c4 y) :
          TangentSpace torus5I ((torus3VarHalfLightlike u hu hu_ne a ha).imm y))) x v =
      ((mvfderiv torus3I c0 x v + c4 x * (v : Torus3Model).1,
        mvfderiv torus3I c1 x v,
        mvfderiv torus3I c2 x v + c4 x * (v : Torus3Model).1,
        mvfderiv torus3I c3 x v + c4 x * (v : Torus3Model).2.1,
        mvfderiv torus3I c4 x v + c4 x * (v : Torus3Model).2.2) : Torus5Model) := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  let cov := H.pullbackConn torus5SSNM
  let v0 : Torus3Model := v
  let mk (V : Torus3 → Torus5Model) :
      Π y : Torus3, (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) y :=
    fun y ↦ (V y : TangentSpace torus5I (H.imm y))
  have hconst (w : Torus5Model) :
      cov (mk fun _ ↦ w) x v =
        ((w.2.2.2.2 • ((v0.1, 0, v0.1, v0.2.1, v0.2.2) : Torus5Model)) :
          (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) := by
    let W : Π y : Torus5, TangentSpace torus5I y := fun _ ↦ w
    have hw_sm : ContMDiff torus5I torus5I.tangent ∞ (T% W) :=
      (contMDiff_torus5_section_iff W).mpr contMDiff_const
    have hlc : torus5LC W (H.imm x) (mfderiv torus3I torus5I H.imm x v) = 0 := by
      change mvfderiv torus5I (fun _ : Torus5 ↦ w) (H.imm x) _ = 0
      rw [mvfderiv_const, zero_apply]
    rw [H.pullbackConn_comp_apply torus5SSNM (H.imm.contMDiff.mdifferentiable (by simp) x)
      (hw_sm.mdifferentiable (by simp) _), torus5SSNM_apply, hlc, zero_add,
      torus5AlmostContact_η, mfderiv_torus3Var_imm hu hu_ne ha x v]
    rfl
  have hmd_pb {V : Torus3 → Torus5Model} (hV : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ V) :
      MDifferentiableAt torus3I (torus3I.prod 𝓘(ℝ, Torus5Model))
        (fun y : Torus3 ↦ TotalSpace.mk' Torus5Model
          (E := (H.imm : Torus3 → Torus5) *ᵖ (TangentSpace torus5I : Torus5 → Type _)) y
          (mk V y)) x :=
    (contMDiff_pullback_torus3 H.imm hV).mdifferentiable (by simp) x
  have hsc {f : Torus3 → ℝ} (hf : ContMDiff torus3I 𝓘(ℝ) ∞ f) (w : Torus5Model) :
      cov (mk fun y ↦ f y • w) x v =
        (((mvfderiv torus3I f x v * w.1 + f x * w.2.2.2.2 * v0.1,
          mvfderiv torus3I f x v * w.2.1,
          mvfderiv torus3I f x v * w.2.2.1 + f x * w.2.2.2.2 * v0.1,
          mvfderiv torus3I f x v * w.2.2.2.1 + f x * w.2.2.2.2 * v0.2.1,
          mvfderiv torus3I f x v * w.2.2.2.2 + f x * w.2.2.2.2 * v0.2.2) : Torus5Model) :
          (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) := by
    have hleib := congrArg (fun L : Torus3Model →L[ℝ] Torus5Model ↦ L v)
      (cov.isCovariantDerivativeOnUniv.leibniz (hmd_pb (V := fun _ ↦ w) contMDiff_const)
        (hf.mdifferentiable (by simp) x) trivial)
    refine hleib.trans ?_
    let rhs : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x :=
      mvfderiv torus3I f x v • w
    change f x • cov (mk fun _ ↦ w) x v + rhs = _
    rw [hconst w]
    change ((f x * (w.2.2.2.2 * v0.1) + mvfderiv torus3I f x v * w.1,
      f x * (w.2.2.2.2 * 0) + mvfderiv torus3I f x v * w.2.1,
      f x * (w.2.2.2.2 * v0.1) + mvfderiv torus3I f x v * w.2.2.1,
      f x * (w.2.2.2.2 * v0.2.1) + mvfderiv torus3I f x v * w.2.2.2.1,
      f x * (w.2.2.2.2 * v0.2.2) + mvfderiv torus3I f x v * w.2.2.2.2) : Torus5Model) = _
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (by ring))))
  have hadd {V W : Torus3 → Torus5Model} (hV : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ V)
      (hW : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ W) :
      cov (mk fun y ↦ V y + W y) x v = cov (mk V) x v + cov (mk W) x v :=
    congrArg (fun L : Torus3Model →L[ℝ] Torus5Model ↦ L v)
      (cov.isCovariantDerivativeOnUniv.add (hmd_pb hV) (hmd_pb hW) trivial)
  have hdecomp : (mk fun y ↦ (c0 y, c1 y, c2 y, c3 y, c4 y)) =
      mk fun y ↦ c0 y • ((1, 0, 0, 0, 0) : Torus5Model) +
        (c1 y • ((0, 1, 0, 0, 0) : Torus5Model) +
          (c2 y • ((0, 0, 1, 0, 0) : Torus5Model) +
            (c3 y • ((0, 0, 0, 1, 0) : Torus5Model) +
              c4 y • ((0, 0, 0, 0, 1) : Torus5Model)))) :=
    congrArg mk (funext fun y ↦ by ext <;> simp)
  have hs {f : Torus3 → ℝ} (hf : ContMDiff torus3I 𝓘(ℝ) ∞ f) (w : Torus5Model) :
      ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ (fun y ↦ f y • w) := hf.smul contMDiff_const
  have ha2 {V W : Torus3 → Torus5Model} (hV : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ V)
      (hW : ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ W) :
      ContMDiff torus3I 𝓘(ℝ, Torus5Model) ∞ (fun y ↦ V y + W y) := hV.add hW
  have hadd5 (a b c d e : Torus5Model) :
      ((a : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) +
        ((b : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) +
          ((c : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) +
            ((d : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) +
              (e : (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x))))) =
      (((a.1 + b.1 + c.1 + d.1 + e.1,
        a.2.1 + b.2.1 + c.2.1 + d.2.1 + e.2.1,
        a.2.2.1 + b.2.2.1 + c.2.2.1 + d.2.2.1 + e.2.2.1,
        a.2.2.2.1 + b.2.2.2.1 + c.2.2.2.1 + d.2.2.2.1 + e.2.2.2.1,
        a.2.2.2.2 + b.2.2.2.2 + c.2.2.2.2 + d.2.2.2.2 + e.2.2.2.2) : Torus5Model) :
        (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x) := by
    change ((a.1 + (b.1 + (c.1 + (d.1 + e.1))),
      a.2.1 + (b.2.1 + (c.2.1 + (d.2.1 + e.2.1))),
      a.2.2.1 + (b.2.2.1 + (c.2.2.1 + (d.2.2.1 + e.2.2.1))),
      a.2.2.2.1 + (b.2.2.2.1 + (c.2.2.2.1 + (d.2.2.2.1 + e.2.2.2.1))),
      a.2.2.2.2 + (b.2.2.2.2 + (c.2.2.2.2 + (d.2.2.2.2 + e.2.2.2.2)))) : Torus5Model) = _
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (by ring))))
  change cov (mk fun y ↦ (c0 y, c1 y, c2 y, c3 y, c4 y)) x v =
    (((mvfderiv torus3I c0 x v + c4 x * v0.1, mvfderiv torus3I c1 x v,
      mvfderiv torus3I c2 x v + c4 x * v0.1, mvfderiv torus3I c3 x v + c4 x * v0.2.1,
      mvfderiv torus3I c4 x v + c4 x * v0.2.2) : Torus5Model) :
      (H.imm *ᵖ (TangentSpace torus5I : Torus5 → Type _)) x)
  rw [hdecomp, hadd (hs h0 _) (ha2 (hs h1 _) (ha2 (hs h2 _) (ha2 (hs h3 _) (hs h4 _)))),
    hadd (hs h1 _) (ha2 (hs h2 _) (ha2 (hs h3 _) (hs h4 _))),
    hadd (hs h2 _) (ha2 (hs h3 _) (hs h4 _)), hadd (hs h3 _) (hs h4 _),
    hsc h0, hsc h1, hsc h2, hsc h3, hsc h4]
  refine (hadd5 _ _ _ _ _).trans ?_
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring)
    (Prod.ext (by dsimp; ring) (by dsimp; ring))))

theorem torus3VarHalfLightlike_isReebTangent {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) :
    IsReebTangent (torus3VarHalfLightlike u hu hu_ne a ha) torus5AlmostContact := by
  rw [isReebTangent_def]; intro x
  exact ⟨(((0, 0, 1) : Torus3Model) : TangentSpace torus3I x), by
    rw [torus5AlmostContact_ξ]
    exact mfderiv_torus3Var_imm hu hu_ne ha x (((0, 0, 1) : Torus3Model) : TangentSpace torus3I x)⟩

theorem torus3VarHalfLightlike_isHHalfLightlike {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) :
    IsHHalfLightlike (torus3VarHalfLightlike u hu hu_ne a ha) torus5AlmostContact torus5LC :=
  isHHalfLightlike_of_isCosymplectic _ torus5AlmostContact isCosymplectic_torus5AlmostContact

@[simp] theorem torus3VarHalfLightlike_reebA {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) :
    (torus3VarHalfLightlike u hu hu_ne a ha).reebA torus5AlmostContact x = a x := by
  rw [HalfLightlikeSubmanifold.reebA_apply, torus3VarHalfLightlike_nullTransSec]
  exact torus5AlmostContact_η _ _

@[simp] theorem torus3VarHalfLightlike_radForm {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).radForm x v =
      (v : Torus3Model).1 / u x + a x * (v : Torus3Model).2.2 := by
  rw [HalfLightlikeSubmanifold.radForm_apply, torus3VarHalfLightlike_nullTransSec]
  refine (torus5Metric_apply _ _ _).trans ?_
  rw [mfderiv_torus3Var_imm hu hu_ne ha x v]
  dsimp; have hne := hu_ne x; field_simp; ring

@[simp] theorem torus3VarHalfLightlike_screenProj {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).screenProj x v =
      ((-(u x * a x * (v : Torus3Model).2.2), (v : Torus3Model).2.1,
        (v : Torus3Model).2.2) : Torus3Model) := by
  have hsp := eq_sub_of_add_eq
    ((torus3VarHalfLightlike u hu hu_ne a ha).eq_screenProj_add_radForm_smul x v).symm
  rw [hsp, torus3VarHalfLightlike_radForm, torus3VarHalfLightlike_radSec]
  change ((v : Torus3Model).1 - ((v : Torus3Model).1 / u x + a x * (v : Torus3Model).2.2) * u x,
    (v : Torus3Model).2.1 - ((v : Torus3Model).1 / u x + a x * (v : Torus3Model).2.2) * 0,
    (v : Torus3Model).2.2 - ((v : Torus3Model).1 / u x + a x * (v : Torus3Model).2.2) * 0) = _
  have hne := hu_ne x
  exact Prod.ext (by field_simp; ring) (Prod.ext (by ring) (by ring))

theorem torus3VarHalfLightlike_shapeEStar {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).shapeEStar torus5SSNM x v = 0 := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  have hrad (y : Torus3) : mfderiv torus3I torus5I H.imm y (H.radSec y) =
      ((u y, 0, u y, 0, 0) : TangentSpace torus5I (H.imm y)) := by
    rw [torus3VarHalfLightlike_radSec hu hu_ne ha y]
    exact mfderiv_torus3Var_imm hu hu_ne ha y ((u y, 0, 0) : TangentSpace torus3I y)
  have hVeq : (fun y ↦ mfderiv torus3I torus5I H.imm y (H.radSec y)) =
      fun y ↦ ((u y, 0, u y, 0, 0) : TangentSpace torus5I (H.imm y)) := funext hrad
  have hpb : H.pullbackConn torus5SSNM (fun y ↦ mfderiv torus3I torus5I H.imm y (H.radSec y)) x v =
      (mvfderiv torus3I u x v / u x) • mfderiv torus3I torus5I H.imm x (H.radSec x) := by
    rw [hVeq, pullbackConn_torus3Var_ssnm hu hu_ne ha hu contMDiff_const hu contMDiff_const
      contMDiff_const x v, hrad x, mvfderiv_const, zero_apply]
    have hne := hu_ne x
    change ((mvfderiv torus3I u x v + 0 * (v : Torus3Model).1, 0,
        mvfderiv torus3I u x v + 0 * (v : Torus3Model).1, 0 + 0 * (v : Torus3Model).2.1,
        0 + 0 * (v : Torus3Model).2.2) : Torus5Model) =
      ((mvfderiv torus3I u x v / u x) * u x, (mvfderiv torus3I u x v / u x) * 0,
        (mvfderiv torus3I u x v / u x) * u x, (mvfderiv torus3I u x v / u x) * 0,
        (mvfderiv torus3I u x v / u x) * 0)
    exact Prod.ext (by field_simp; ring) (Prod.ext (by ring) (Prod.ext (by field_simp; ring)
      (Prod.ext (by ring) (by ring))))
  rw [HalfLightlikeSubmanifold.shapeEStar_apply, H.inducedConn_apply, hpb, map_smul,
    H.ambientTanProj_mfderiv, map_smul, H.screenProj_radSec, smul_zero, neg_zero]

private lemma mvfderiv_inv_sub_add_aux {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v -
      mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v =
        -(mvfderiv torus3I u x v) / u x ^ 2 := by
  have hc2 : ContMDiff torus3I 𝓘(ℝ) ∞ (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) :=
    ((contMDiff_const.div₀ hu hu_ne).sub (hu.mul (ha.pow 2))).div_const 2
  have hc0 : ContMDiff torus3I 𝓘(ℝ) ∞ (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) :=
    ((contMDiff_const.div₀ hu hu_ne).add (hu.mul (ha.pow 2))).neg.div_const 2
  have hsub := ((hc2.mdifferentiable (by simp) x).hasMFDerivAt.sub
    (hc0.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
  have hfun : ((fun y ↦ (1 / u y - u y * a y ^ 2) / 2) -
      (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2)) = u⁻¹ := funext fun y ↦ by dsimp; ring
  have hinv := ((hu.mdifferentiable (by simp) x).hasMFDerivAt.inv (hu_ne x)).mfderiv
  rw [hfun] at hsub
  have hc := congrArg (fun L : TangentSpace torus3I x →L[ℝ] ℝ ↦ L v) (hsub.symm.trans hinv)
  change mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v -
      mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v =
    -(u x ^ 2)⁻¹ * mvfderiv torus3I u x v at hc
  rw [hc]; ring

private lemma pullbackConn_torus3Var_nullTransSec {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).pullbackConn torus5SSNM
        (torus3VarHalfLightlike u hu hu_ne a ha).nullTransSec x v =
      ((mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v + a x * (v : Torus3Model).1,
        0,
        mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v + a x * (v : Torus3Model).1,
        a x * (v : Torus3Model).2.1,
        mvfderiv torus3I a x v + a x * (v : Torus3Model).2.2) : Torus5Model) := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  have hNeq : H.nullTransSec =
      fun y ↦ ((-(1 / u y + u y * a y ^ 2) / 2, 0,
        (1 / u y - u y * a y ^ 2) / 2, 0, a y) : TangentSpace torus5I (H.imm y)) :=
    funext fun y ↦ torus3VarHalfLightlike_nullTransSec hu hu_ne ha y
  have hc0 : ContMDiff torus3I 𝓘(ℝ) ∞ (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) :=
    ((contMDiff_const.div₀ hu hu_ne).add (hu.mul (ha.pow 2))).neg.div_const 2
  have hc2 : ContMDiff torus3I 𝓘(ℝ) ∞ (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) :=
    ((contMDiff_const.div₀ hu hu_ne).sub (hu.mul (ha.pow 2))).div_const 2
  have hz : ContMDiff torus3I 𝓘(ℝ) ∞ (fun _ : Torus3 ↦ (0 : ℝ)) := contMDiff_const
  have hpb := pullbackConn_torus3Var_ssnm hu hu_ne ha hc0 hz hc2 hz ha x v
  refine (congrArg (fun S ↦ H.pullbackConn torus5SSNM S x v) hNeq).trans (hpb.trans ?_)
  rw [mvfderiv_const, zero_apply]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_add _) rfl)))

theorem torus3VarHalfLightlike_formTau {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).formTau torus5SSNM x v =
      -(mvfderiv torus3I u x v) / u x := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  have hrad : mfderiv torus3I torus5I H.imm x (H.radSec x) =
      ((u x, 0, u x, 0, 0) : TangentSpace torus5I (H.imm x)) := by
    rw [torus3VarHalfLightlike_radSec hu hu_ne ha x]
    exact mfderiv_torus3Var_imm hu hu_ne ha x ((u x, 0, 0) : TangentSpace torus3I x)
  rw [HalfLightlikeSubmanifold.formTau_apply]
  refine (torus5Metric_apply _ _ _).trans ?_
  rw [hrad, pullbackConn_torus3Var_nullTransSec hu hu_ne ha x v]
  have hdiff := mvfderiv_inv_sub_add_aux hu hu_ne ha x v
  have hne := hu_ne x
  dsimp
  calc -(mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v + a x * v.1) * u x -
        0 * 0 + (mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v + a x * v.1) * u x +
        a x * v.2.1 * 0 + (mvfderiv torus3I a x v + a x * v.2.2) * 0
      = u x * (mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v -
          mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v) := by ring
    _ = u x * (-(mvfderiv torus3I u x v) / u x ^ 2) := by rw [hdiff]
    _ = -(mvfderiv torus3I u x v) / u x := by field_simp

theorem torus3VarHalfLightlike_shapeN_of_mul_const {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) {c : ℝ} (hprod : ∀ x, u x * a x = c)
    (x : Torus3) (v : TangentSpace torus3I x) :
    (torus3VarHalfLightlike u hu hu_ne a ha).shapeN torus5SSNM x v = -(a x) • v := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  have hda : mvfderiv torus3I a x v = -(a x) * (mvfderiv torus3I u x v) / u x := by
    have hmul := ((hu.mdifferentiable (by simp) x).hasMFDerivAt.mul
      (ha.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    rw [show u * a = fun _ ↦ c from funext hprod, mfderiv_const] at hmul
    have hc := congrArg (fun L : TangentSpace torus3I x →L[ℝ] ℝ ↦ L v) hmul
    change (0 : ℝ) = u x * mvfderiv torus3I a x v + a x * mvfderiv torus3I u x v at hc
    have hne := hu_ne x; field_simp; linarith
  have hc0 : mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v =
      ((1 + c ^ 2) / 2) * (mvfderiv torus3I u x v / u x ^ 2) := by
    have heq : (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) =
        fun y ↦ -((1 + c ^ 2) / 2) • (u y)⁻¹ := funext fun y ↦ by
      have hne := hu_ne y; rw [smul_eq_mul]; field_simp; rw [← hprod y]; ring
    have hinv := ((hu.mdifferentiable (by simp) x).hasMFDerivAt.inv (hu_ne x)).const_smul
      (-((1 + c ^ 2) / 2))
    rw [heq]
    have h := congrArg (fun L : TangentSpace torus3I x →L[ℝ] ℝ ↦ L v) hinv.mfderiv
    change mvfderiv torus3I (fun y ↦ -((1 + c ^ 2) / 2) • (u y)⁻¹) x v =
      -((1 + c ^ 2) / 2) * (-(u x ^ 2)⁻¹ * mvfderiv torus3I u x v) at h
    rw [h]; ring
  have hdiff := mvfderiv_inv_sub_add_aux hu hu_ne ha x v
  have hdecomp : H.pullbackConn torus5SSNM H.nullTransSec x v =
      a x • mfderiv torus3I torus5I H.imm x v +
        (-(mvfderiv torus3I u x v) / u x) • H.nullTransSec x := by
    rw [pullbackConn_torus3Var_nullTransSec hu hu_ne ha x v,
      torus3VarHalfLightlike_nullTransSec hu hu_ne ha x,
      mfderiv_torus3Var_imm hu hu_ne ha x v, hda]
    have hne := hu_ne x
    have h2 : mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v =
        ((c ^ 2 - 1) / 2) * (mvfderiv torus3I u x v / u x ^ 2) := by
      linear_combination hdiff + hc0
    change ((mvfderiv torus3I (fun y ↦ -(1 / u y + u y * a y ^ 2) / 2) x v +
        a x * (v : Torus3Model).1, 0,
      mvfderiv torus3I (fun y ↦ (1 / u y - u y * a y ^ 2) / 2) x v + a x * (v : Torus3Model).1,
      a x * (v : Torus3Model).2.1,
      -(a x) * mvfderiv torus3I u x v / u x + a x * (v : Torus3Model).2.2) : Torus5Model) =
      (a x * (v : Torus3Model).1 +
          (-(mvfderiv torus3I u x v) / u x) * (-(1 / u x + u x * a x ^ 2) / 2),
        a x * 0 + (-(mvfderiv torus3I u x v) / u x) * 0,
        a x * (v : Torus3Model).1 +
          (-(mvfderiv torus3I u x v) / u x) * ((1 / u x - u x * a x ^ 2) / 2),
        a x * (v : Torus3Model).2.1 + (-(mvfderiv torus3I u x v) / u x) * 0,
        a x * (v : Torus3Model).2.2 + (-(mvfderiv torus3I u x v) / u x) * a x)
    refine Prod.ext ?_ (Prod.ext (by ring) (Prod.ext ?_ (Prod.ext (by ring) (by field_simp; ring))))
    · rw [hc0]; field_simp; rw [← hprod x]; ring
    · rw [h2]; field_simp; rw [← hprod x]; ring
  rw [HalfLightlikeSubmanifold.shapeN_apply, hdecomp, map_add, map_smul, map_smul,
    H.ambientTanProj_mfderiv, H.ambientTanProj_nullTransSec, smul_zero, add_zero, neg_smul]

theorem torus3VarHalfLightlike_isScreenAlmostHomothetic_of_mul_const {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) {c : ℝ} (hprod : ∀ x, u x * a x = c)
    {cφ : ℝ} (hcφ : cφ ≠ 0) :
    IsScreenAlmostHomothetic (torus3VarHalfLightlike u hu hu_ne a ha)
      torus5AlmostContact torus5SSNM cφ := by
  refine ⟨⟨torus3VarHalfLightlike_isReebTangent hu hu_ne ha, contMDiff_const, fun _ ↦ hcφ, ?_⟩⟩
  rw [secondFFC_eq_iff_sub_reebA_of_ssnm _ _ isSemiSymmetricNonMetricConn_torus5SSNM
    (torus3VarHalfLightlike_isReebTangent hu hu_ne ha)]
  intro x v
  rw [torus3VarHalfLightlike_shapeN_of_mul_const hu hu_ne ha hprod,
    torus3VarHalfLightlike_shapeEStar, torus3VarHalfLightlike_reebA, smul_zero, zero_sub, neg_smul]

theorem torus3VarHalfLightlike_volume_pos {u a : Torus3 → ℝ}
    (hu : ContMDiff torus3I 𝓘(ℝ) ∞ u) (hu_ne : ∀ x, u x ≠ 0)
    (ha : ContMDiff torus3I 𝓘(ℝ) ∞ a) :
    0 < (torus3VarHalfLightlike u hu hu_ne a ha).volumeMeasure Set.univ ∧
      (torus3VarHalfLightlike u hu hu_ne a ha).volumeMeasure Set.univ < ⊤ ∧
      0 < (torus3VarHalfLightlike u hu hu_ne a ha).volumeMeasure.real Set.univ := by
  let H := torus3VarHalfLightlike u hu hu_ne a ha
  rw [H.volumeMeasure_def]
  have hpos : 0 < H.screenRadMetric.volume Set.univ :=
    isOpen_univ.measure_pos H.screenRadMetric.volume ⟨(0, 0, 0), Set.mem_univ _⟩
  have hfin : H.screenRadMetric.volume Set.univ < ⊤ := isCompact_univ.measure_lt_top
  exact ⟨hpos, hfin, ENNReal.toReal_pos hpos.ne' hfin.ne⟩

/-- Constant-tilt compact boundaryless SAC `3`-torus half-lightlike submanifold `T³ ↪ T⁵`. -/
def torus3HalfLightlike (a : ℝ) :
    HalfLightlikeSubmanifold torus3I Torus3 torus5I Torus5 torus5Metric :=
  torus3VarHalfLightlike (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero)
    (fun _ ↦ a) contMDiff_const

theorem torus3HalfLightlike_isHHalfLightlike (a : ℝ) :
    IsHHalfLightlike (torus3HalfLightlike a) torus5AlmostContact torus5LC :=
  isHHalfLightlike_of_isCosymplectic _ torus5AlmostContact isCosymplectic_torus5AlmostContact

theorem torus3HalfLightlike_isScreenAlmostHomothetic (a : ℝ) {cφ : ℝ} (hcφ : cφ ≠ 0) :
    IsScreenAlmostHomothetic (torus3HalfLightlike a) torus5AlmostContact torus5SSNM cφ :=
  torus3VarHalfLightlike_isScreenAlmostHomothetic_of_mul_const
    contMDiff_const (fun _ ↦ one_ne_zero) contMDiff_const (c := a) (fun _ ↦ one_mul a) hcφ

/-- **Compact-manifold disproof of the general SSNM Stokes claim for `Y = ξ` on
`torus3HalfLightlike a`**: on the compact boundaryless SAC $\overline{H}$-half-lightlike
`3`-torus `torus3HalfLightlike a`, the smooth Reeb vector field `Y = (0, 0, 1)` satisfies
$\int_{T^3} \mathrm{div}^\nabla(Y)\, dV = 3\,\mathrm{vol}(T^3) > 0 \neq 0$, refuting the general
SSNM Stokes claim $\int_M \mathrm{div}^\nabla(Y)\, dV = 0$ invoked at `main.tex:766` to deduce
Eq. `(5.16)` (on this cosymplectic witness $\overline{H} = 0$ and the exact-derivative radical
flux vanishes for $Y = T_r(\overline{H} X' + E)$). -/
theorem torus3HalfLightlike_integral_divInduced_reeb (a : ℝ) :
    ∫ x, (torus3HalfLightlike a).divInduced torus5SSNM (fun _ ↦ ((0, 0, 1) : Torus3Model)) x
        ∂(torus3HalfLightlike a).volumeMeasure =
      3 * (torus3HalfLightlike a).volumeMeasure.real Set.univ ∧
      ∫ x, (torus3HalfLightlike a).divInduced torus5SSNM (fun _ ↦ ((0, 0, 1) : Torus3Model)) x
        ∂(torus3HalfLightlike a).volumeMeasure ≠ 0 := by
  let H := torus3HalfLightlike a
  let Y : Π y : Torus3, TangentSpace torus3I y := fun _ ↦ ((0, 0, 1) : Torus3Model)
  have hY : ContMDiff torus3I torus3I.tangent ∞ (T% Y) :=
    (contMDiff_torus3_section_iff Y).mpr contMDiff_const
  have hint := H.integral_divInduced_of_ssnm isSemiSymmetricNonMetricConn_torus5SSNM hY
  have hfn : (fun x : Torus3 ↦
      (Module.finrank ℝ Torus3Model : ℝ) *
        torus5AlmostContact.η (H.imm x) (mfderiv torus3I torus5I H.imm x (Y x)) -
        H.formTau torus5SSNM x (Y x)) = fun _ ↦ (3 : ℝ) := by
    funext x
    have htau : H.formTau torus5SSNM x (Y x) = 0 := by
      change (torus3VarHalfLightlike (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero)
        (fun _ ↦ a) contMDiff_const).formTau torus5SSNM x (Y x) = 0
      rw [torus3VarHalfLightlike_formTau, mvfderiv_const, zero_apply]; norm_num
    have hη : torus5AlmostContact.η (H.imm x) (mfderiv torus3I torus5I H.imm x (Y x)) = 1 := by
      have hmf : mfderiv torus3I torus5I H.imm x (Y x) =
          (((Y x : Torus3Model).1, 0, (Y x : Torus3Model).1,
            (Y x : Torus3Model).2.1, (Y x : Torus3Model).2.2) :
            TangentSpace torus5I (H.imm x)) :=
        mfderiv_torus3Var_imm contMDiff_const (fun _ ↦ one_ne_zero) contMDiff_const x (Y x)
      rw [hmf]
      exact (torus5AlmostContact_η _ _).trans rfl
    have hfr : Module.finrank ℝ Torus3Model = 3 := by simp [Module.finrank_prod]
    rw [htau, hη, hfr]; norm_num
  rw [hfn, MeasureTheory.integral_const, smul_eq_mul, mul_comm] at hint
  have hvol : 0 < H.volumeMeasure.real Set.univ :=
    (torus3VarHalfLightlike_volume_pos (u := fun _ ↦ 1) contMDiff_const
      (fun _ ↦ one_ne_zero) (a := fun _ ↦ a) contMDiff_const).2.2
  exact ⟨hint, by rw [hint]; exact mul_ne_zero (by norm_num) hvol.ne'⟩

/-- Rescaled compact boundaryless SAC `3`-torus half-lightlike submanifold `T³ ↪ T⁵` with
$u(t) = 2 + \sin(2\pi t)$ and $a(t) = (2 + \sin(2\pi t))^{-1}$ (so $u a = 1$, hence SAC with
$\varphi = 1$ and non-vanishing $\tau(E') = -2\pi \cos(2\pi t)$). -/
def torus3RescaledHalfLightlike :
    HalfLightlikeSubmanifold torus3I Torus3 torus5I Torus5 torus5Metric :=
  torus3VarHalfLightlike
    (fun x ↦ 2 + torusSin x.1)
    (contMDiff_const.add (contMDiff_torusSin.comp contMDiff_fst))
    (fun x ↦ (torusSin_add_two_pos x.1).ne')
    (fun x ↦ (2 + torusSin x.1)⁻¹)
    ((contMDiff_const.add (contMDiff_torusSin.comp contMDiff_fst)).inv₀
      (fun x : Torus3 ↦ (torusSin_add_two_pos x.1).ne'))

theorem torus3RescaledHalfLightlike_isHHalfLightlike :
    IsHHalfLightlike torus3RescaledHalfLightlike torus5AlmostContact torus5LC :=
  isHHalfLightlike_of_isCosymplectic _ torus5AlmostContact isCosymplectic_torus5AlmostContact

theorem torus3RescaledHalfLightlike_isScreenAlmostHomothetic {cφ : ℝ} (hcφ : cφ ≠ 0) :
    IsScreenAlmostHomothetic torus3RescaledHalfLightlike torus5AlmostContact torus5SSNM cφ :=
  torus3VarHalfLightlike_isScreenAlmostHomothetic_of_mul_const _ _ _ (c := 1)
    (fun x ↦ mul_inv_cancel₀ (torusSin_add_two_pos x.1).ne') hcφ

theorem torus3RescaledHalfLightlike_formTau_radSec (x : Torus3) :
    torus3RescaledHalfLightlike.formTau torus5SSNM x (torus3RescaledHalfLightlike.radSec x) =
      -(2 * Real.pi * torusCos x.1) := by
  have htau : torus3RescaledHalfLightlike.formTau torus5SSNM x
      (torus3RescaledHalfLightlike.radSec x) =
      -(mvfderiv torus3I (fun y : Torus3 ↦ 2 + torusSin y.1) x
        (torus3RescaledHalfLightlike.radSec x)) / (2 + torusSin x.1) :=
    torus3VarHalfLightlike_formTau (u := fun y : Torus3 ↦ 2 + torusSin y.1)
      (contMDiff_const.add (contMDiff_torusSin.comp contMDiff_fst))
      (fun y ↦ (torusSin_add_two_pos y.1).ne')
      ((contMDiff_const.add (contMDiff_torusSin.comp contMDiff_fst)).inv₀
        (fun y : Torus3 ↦ (torusSin_add_two_pos y.1).ne'))
      x (torus3RescaledHalfLightlike.radSec x)
  have hrad : torus3RescaledHalfLightlike.radSec x =
      ((2 + torusSin x.1, 0, 0) : TangentSpace torus3I x) :=
    torus3VarHalfLightlike_radSec _ _ _ x
  have h1 : mvfderiv torus3I (fun y : Torus3 ↦ 2 + torusSin y.1) x
      (torus3RescaledHalfLightlike.radSec x) =
      2 * Real.pi * torusCos x.1 * (2 + torusSin x.1) := by
    have hcomp := (contMDiff_torusSin.mdifferentiable (by simp) x.1).hasMFDerivAt.comp x
      (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) x)
    have hadd := ((hasMFDerivAt_const (2 : ℝ) x).add hcomp).mfderiv
    have hev := congrArg
      (fun L : TangentSpace torus3I x →L[ℝ] ℝ ↦ L (torus3RescaledHalfLightlike.radSec x)) hadd
    rw [hrad] at hev
    change mvfderiv torus3I (fun y : Torus3 ↦ 2 + torusSin y.1) x
        ((2 + torusSin x.1, 0, 0) : TangentSpace torus3I x) =
      0 + mvfderiv 𝓘(ℝ) torusSin x.1 ((2 + torusSin x.1 : ℝ) : TangentSpace 𝓘(ℝ) x.1) at hev
    rw [hrad, hev, zero_add, mvfderiv_torusSin]
  rw [htau, h1]
  have hne := (torusSin_add_two_pos x.1).ne'
  field_simp

/-- **Compact-manifold radical-flux disproof of the general SSNM Stokes claim on
`torus3RescaledHalfLightlike`**: for the smooth radical vector field $Y(x) = \cos(2\pi t)\,E'(x)$
(satisfying $\eta(d\iota Y) = 0$ everywhere) on the compact boundaryless SAC
$\overline{H}$-half-lightlike `3`-torus, $\int_{T^3} \mathrm{div}^\nabla(Y)\, dV =
\int_{T^3} 2\pi \cos^2(2\pi t)\, dV > 0 \neq 0$, refuting the general SSNM Stokes claim
$\int_M \mathrm{div}^\nabla(Y)\, dV = 0$ invoked at `main.tex:766` to deduce Eq. `(5.16)` (on
this cosymplectic witness $\overline{H} = 0$ and the exact-derivative radical flux vanishes for
$Y = T_r(\overline{H} X' + E)$). -/
theorem torus3RescaledHalfLightlike_integral_divInduced_radical_ne_zero :
    ∫ x, torus3RescaledHalfLightlike.divInduced torus5SSNM
        (fun x ↦ torusCos x.1 • torus3RescaledHalfLightlike.radSec x) x
      ∂torus3RescaledHalfLightlike.volumeMeasure ≠ 0 := by
  let H := torus3RescaledHalfLightlike
  let Y : Π x : Torus3, TangentSpace torus3I x := fun x ↦ torusCos x.1 • H.radSec x
  have hY : ContMDiff torus3I torus3I.tangent ∞ (T% Y) :=
    (contMDiff_torusCos.comp contMDiff_fst).smul_section H.contMDiff_radSec
  have hint := H.integral_divInduced_of_ssnm isSemiSymmetricNonMetricConn_torus5SSNM hY
  have hfn : (fun x : Torus3 ↦
      (Module.finrank ℝ Torus3Model : ℝ) *
        torus5AlmostContact.η (H.imm x) (mfderiv torus3I torus5I H.imm x (Y x)) -
        H.formTau torus5SSNM x (Y x)) = fun x ↦ 2 * Real.pi * torusCos x.1 ^ 2 := by
    funext x
    have hη : torus5AlmostContact.η (H.imm x) (mfderiv torus3I torus5I H.imm x (Y x)) = 0 := by
      have hrad : H.radSec x = ((2 + torusSin x.1, 0, 0) : TangentSpace torus3I x) :=
        torus3VarHalfLightlike_radSec _ _ _ x
      have hmf : mfderiv torus3I torus5I H.imm x (H.radSec x) =
          (((2 + torusSin x.1, 0, 2 + torusSin x.1, 0, 0) : Torus5Model) :
            TangentSpace torus5I (H.imm x)) := by
        rw [hrad]; exact mfderiv_torus3Var_imm _ _ _ x _
      rw [show Y x = torusCos x.1 • H.radSec x from rfl, map_smul, map_smul, hmf]
      exact (congrArg (torusCos x.1 • ·) ((torus5AlmostContact_η _ _).trans rfl)).trans
        (smul_zero _)
    have hτ : H.formTau torus5SSNM x (Y x) = -(2 * Real.pi * torusCos x.1 ^ 2) := by
      change H.formTau torus5SSNM x (torusCos x.1 • H.radSec x) = _
      rw [map_smul, smul_eq_mul,
        show H.formTau torus5SSNM x (H.radSec x) = -(2 * Real.pi * torusCos x.1) from
          torus3RescaledHalfLightlike_formTau_radSec x]; ring
    rw [hη, mul_zero, zero_sub, hτ, neg_neg]
  rw [hfn] at hint
  have hcont : Continuous (fun x : Torus3 ↦ 2 * Real.pi * torusCos x.1 ^ 2) :=
    continuous_const.mul ((contMDiff_torusCos.continuous.comp continuous_fst).pow 2)
  have hnn : 0 ≤ fun x : Torus3 ↦ 2 * Real.pi * torusCos x.1 ^ 2 := fun x ↦ by positivity
  have hint_pos : 0 < ∫ x : Torus3, 2 * Real.pi * torusCos x.1 ^ 2 ∂H.volumeMeasure := by
    rw [H.volumeMeasure_def, MeasureTheory.integral_pos_iff_support_of_nonneg hnn
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hsupp : ((0, 0, 0) : Torus3) ∈
        Function.support (fun x : Torus3 ↦ 2 * Real.pi * torusCos x.1 ^ 2) := by
      simp [Function.mem_support, torusCos_zero, Real.pi_ne_zero]
    exact (isOpen_ne_fun hcont continuous_const).measure_pos H.screenRadMetric.volume
      ⟨(0, 0, 0), hsupp⟩
  rw [hint]; exact hint_pos.ne'

end TorusModels

end Papers.arxiv_1608_02516
