module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zipeng Wang, Xianfeng Zhao, "Toeplitz
   operators on the weighted harmonic Bergman spaces", arXiv:1603.06085v1,
   https://arxiv.org/abs/1603.06085v1, DOI: https://doi.org/10.1215/17358787-2017-0049. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_06085.Operators
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Invertibility of Analytic Toeplitz Operators on $L_h^2(\omega_\alpha)$ (`arXiv:1603.06085v1`)

Formalizes the analytic Toeplitz operator decomposition and invertibility criterion from Section 4
of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*
(`arXiv:1603.06085v1`): symbol symmetries $\varphi^\star$ and $\varphi^*$, unitary splitting
$W : L_h^2(\omega_\alpha) \simeq z L_a^2(\omega_\alpha) \oplus L_a^2(\omega_\alpha)$, Bergman
projection $P$, rank-one $1 \otimes g$, Hankel $\mathbb{H}_\varphi$, Lemma 4.7
(`matrix representation` of $W T_\varphi W^*$), and Theorem 4.6 (`Analytic`, part 1: invertible
$\varphi \in H^\infty \Rightarrow T_\varphi$ invertible), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Symbol Symmetries and Conjugation Invariance of `ω_α` -/

/-- Reflected symbol `φ^⋆(z) = φ(\bar{z})`. -/
def symbolReflect (φ : ℂ → ℂ) (z : ℂ) : ℂ := φ (star z)

/-- Definitional expansion of `symbolReflect`. -/
theorem symbolReflect_def (φ : ℂ → ℂ) : symbolReflect φ = fun z ↦ φ (star z) := by
  unfold symbolReflect; rfl

/-- Evaluation of `symbolReflect`. -/
@[simp] theorem symbolReflect_apply (φ : ℂ → ℂ) (z : ℂ) : symbolReflect φ z = φ (star z) := by
  rw [symbolReflect_def]

/-- `symbolReflect` is an involution. -/
@[simp] theorem symbolReflect_symbolReflect (φ : ℂ → ℂ) :
    symbolReflect (symbolReflect φ) = φ := by ext z; simp

/-- Conjugate-reflected symbol `φ^*(z) = \overline{φ(\bar{z})}`. -/
def symbolConjReflect (φ : ℂ → ℂ) (z : ℂ) : ℂ := star (φ (star z))

/-- Definitional expansion of `symbolConjReflect`. -/
theorem symbolConjReflect_def (φ : ℂ → ℂ) :
    symbolConjReflect φ = fun z ↦ star (φ (star z)) := by unfold symbolConjReflect; rfl

/-- Evaluation of `symbolConjReflect`. -/
@[simp] theorem symbolConjReflect_apply (φ : ℂ → ℂ) (z : ℂ) :
    symbolConjReflect φ z = star (φ (star z)) := by rw [symbolConjReflect_def]

/-- `symbolConjReflect` is an involution. -/
@[simp] theorem symbolConjReflect_symbolConjReflect (φ : ℂ → ℂ) :
    symbolConjReflect (symbolConjReflect φ) = φ := by ext z; simp

/-- Complex conjugation preserves `Complex.diskWeightMeasure (Complex.standardRadialWeight α)`. -/
theorem measurePreserving_star_standardRadialWeight (α : ℝ) [Fact (-1 < α)] :
    MeasurePreserving (star : ℂ → ℂ)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α))
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
  rw [Complex.diskWeightMeasure_standardRadialWeight_eq]
  exact (Complex.measurePreserving_star_weightedDiskAreaMeasure α).smul_measure _

/-- Conjugation invariance of integrals against `standardRadialWeight α`. -/
theorem integral_star_standardRadialWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) [Fact (-1 < α)] (g : ℂ → E) :
    ∫ z, g (star z) ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) =
      ∫ z, g z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
  (measurePreserving_star_standardRadialWeight α).integral_comp
    Complex.conjCLE.toHomeomorph.measurableEmbedding g

/-- Symbol reflection preserves `L^p(ω_α)`. -/
theorem memLp_symbolReflect_of_memLp (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ} {p : ℝ≥0∞}
    (hφ : MemLp φ p (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    MemLp (symbolReflect φ) p (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
  hφ.comp_measurePreserving (measurePreserving_star_standardRadialWeight α)

/-- Conjugate reflection preserves `L^p(ω_α)`. -/
theorem memLp_symbolConjReflect_of_memLp (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ} {p : ℝ≥0∞}
    (hφ : MemLp φ p (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    MemLp (symbolConjReflect φ) p (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
  (memLp_symbolReflect_of_memLp α hφ).star

/-- Conjugate reflection preserves holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_symbolConjReflect {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (symbolConjReflect φ) (Metric.ball (0 : ℂ) 1) := by
  simpa only [symbolConjReflect_def] using
    Complex.DiskBergmanSpace.differentiableOn_conj_comp_conj hφ

/-! ### 2. Subspace `A₀ α`, Reflection Isometries, and Unitary `W` -/

/-- The closed subspace `z L_a^2(ω_α) = {f ∈ L_a^2(ω_α) | f(0) = 0}`. -/
noncomputable def analyticZeroSubspace (α : ℝ) [Fact (-1 < α)] :
    Submodule ℂ (Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :=
  (Complex.DiskMeasureBergmanSpace.evalCLM (Complex.standardRadialWeight α) 0
    (Metric.mem_ball_self zero_lt_one)).ker

/-- Definitional expansion of `analyticZeroSubspace`. -/
theorem analyticZeroSubspace_def (α : ℝ) [Fact (-1 < α)] :
    analyticZeroSubspace α =
      (Complex.DiskMeasureBergmanSpace.evalCLM (Complex.standardRadialWeight α) 0
        (Metric.mem_ball_self zero_lt_one)).ker := by unfold analyticZeroSubspace; rfl

/-- Membership characterization for `analyticZeroSubspace`. -/
@[simp] theorem mem_analyticZeroSubspace_iff (α : ℝ) [Fact (-1 < α)]
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    f ∈ analyticZeroSubspace α ↔ f 0 = 0 := by
  rw [analyticZeroSubspace_def, LinearMap.mem_ker]; simp

/-- `analyticZeroSubspace α` is a complete Hilbert subspace. -/
instance instCompleteSpaceAnalyticZeroSubspace (α : ℝ) [Fact (-1 < α)] :
    CompleteSpace ↥(analyticZeroSubspace α) :=
  (analyticZeroSubspace_def α ▸ ContinuousLinearMap.isClosed_ker _).completeSpace_coe

/-- Conjugate-linear isometric involution `f ↦ (z ↦ star (f (star z)))` on `L_a^2(ω_α)`. -/
noncomputable def conjReflectAnalytic (α : ℝ) [Fact (-1 < α)] :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) ≃ₗᵢ⋆[ℂ]
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) where
  toFun f := Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2
    (Complex.standardRadialWeight α) (symbolConjReflect f)
    (differentiableOn_symbolConjReflect f.differentiableOn)
    (by simpa [ENNReal.ofReal_ofNat] using memLp_symbolConjReflect_of_memLp α f.memLp)
  invFun f := Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2
    (Complex.standardRadialWeight α) (symbolConjReflect f)
    (differentiableOn_symbolConjReflect f.differentiableOn)
    (by simpa [ENNReal.ofReal_ofNat] using memLp_symbolConjReflect_of_memLp α f.memLp)
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]
  left_inv f := by
    ext z hz; have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    dsimp only
    rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
      symbolConjReflect_apply,
      Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hsz,
      symbolConjReflect_apply, star_star, star_star]
  right_inv f := by
    ext z hz; have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    dsimp only
    rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
      symbolConjReflect_apply,
      Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hsz,
      symbolConjReflect_apply, star_star, star_star]
  norm_map' f := by
    let F := Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2
      (Complex.standardRadialWeight α) (symbolConjReflect f)
      (differentiableOn_symbolConjReflect f.differentiableOn)
      (by simpa [ENNReal.ofReal_ofNat] using memLp_symbolConjReflect_of_memLp α f.memLp)
    refine (sq_eq_sq₀ (norm_nonneg F) (norm_nonneg f)).mp ?_
    rw [Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral,
      Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral,
      ← integral_star_standardRadialWeight α (fun z ↦ ‖f z‖ ^ 2)]
    exact integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ by
      dsimp only
      rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
        symbolConjReflect_apply, norm_star])

/-- Pointwise evaluation of `conjReflectAnalytic α f` at every `z : ℂ`. -/
@[simp] theorem conjReflectAnalytic_apply (α : ℝ) [Fact (-1 < α)]
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) (z : ℂ) :
    conjReflectAnalytic α f z = star (f (star z)) := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · change Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2 _ _ _ _ z = _
    rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
      symbolConjReflect_apply]
  · have hsz : star z ∉ Metric.ball (0 : ℂ) 1 := by simpa using hz
    change Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2 _ _ _ _ z = _
    rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz,
      f.eq_zero_of_notMem hsz, star_zero]

/-- `conjReflectAnalytic` is its own inverse. -/
@[simp] theorem conjReflectAnalytic_symm (α : ℝ) [Fact (-1 < α)] :
    (conjReflectAnalytic α).symm = conjReflectAnalytic α := by unfold conjReflectAnalytic; rfl

/-- `ℂ`-linear isometric embedding `u ↦ (z ↦ u(\bar{z}))` from `L_a^2(ω_α)` into `L_h^2(ω_α)`. -/
noncomputable def antiAnalyticEmbed (α : ℝ) [Fact (-1 < α)] :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) →ₗᵢ[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) where
  toFun u := (conjReflectAnalytic α u).toHarmonic.«conj»
  map_add' _ _ := by ext z hz; simp
  map_smul' _ _ := by ext z hz; simp
  norm_map' _ := by simp

/-- Pointwise evaluation of `antiAnalyticEmbed α u` at every `z : ℂ`. -/
@[simp] theorem antiAnalyticEmbed_apply (α : ℝ) [Fact (-1 < α)]
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) (z : ℂ) :
    antiAnalyticEmbed α u z = u (star z) := by
  change ((conjReflectAnalytic α u).toHarmonic.«conj») z = _; simp

private noncomputable def bergmanSplitSymmLI (α : ℝ) [Fact (-1 < α)] :
    WithLp 2 (↥(analyticZeroSubspace α) ×
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) →ₗᵢ[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) :=
  LinearMap.isometryOfInner
    { toFun := fun p ↦ (WithLp.ofLp p).1.1.toHarmonic + antiAnalyticEmbed α (WithLp.ofLp p).2
      map_add' := fun _ _ ↦ by simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by simp }
    fun p q ↦ by
      rcases p with ⟨g₁, u₁⟩; rcases q with ⟨g₂, u₂⟩
      have ho1 : ⟪g₁.1.toHarmonic, antiAnalyticEmbed α u₂⟫_ℂ = 0 := by
        change ⟪g₁.1.toHarmonic, (conjReflectAnalytic α u₂).toHarmonic.conj⟫_ℂ = 0
        exact Complex.DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero α
          ((mem_analyticZeroSubspace_iff α g₁).mp g₁.2)
      have ho2 : ⟪antiAnalyticEmbed α u₁, g₂.1.toHarmonic⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        change (starRingEnd ℂ)
          ⟪g₂.1.toHarmonic, (conjReflectAnalytic α u₁).toHarmonic.conj⟫_ℂ = 0
        rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero α
          ((mem_analyticZeroSubspace_iff α g₂).mp g₂.2), map_zero]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
        inner_add_right, ho1, ho2, add_zero, zero_add,
        Complex.DiskMeasureBergmanSpace.inner_toHarmonic, LinearIsometry.inner_map_map,
        WithLp.prod_inner_apply]
      rfl

/-- The unitary equivalence `W : L_h^2(ω_α) ≃ z L_a^2(ω_α) ⊕ L_a^2(ω_α)` (`main.tex:1274`). -/
noncomputable def bergmanSplitEquiv (α : ℝ) [Fact (-1 < α)] :
    Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) ≃ₗᵢ[ℂ]
      WithLp 2 (↥(analyticZeroSubspace α) ×
        Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :=
  (LinearIsometryEquiv.ofSurjective (bergmanSplitSymmLI α) fun f ↦ by
    obtain ⟨g, h, hg0, rfl, _, _⟩ :=
      Complex.DiskMeasureHarmonicBergmanSpace.exists_orthogonal_decomposition α f
    refine ⟨WithLp.toLp 2 (⟨g, (mem_analyticZeroSubspace_iff α g).mpr hg0⟩,
      conjReflectAnalytic α h), ?_⟩
    change g.toHarmonic + antiAnalyticEmbed α (conjReflectAnalytic α h) = _
    congr 1; change (conjReflectAnalytic α (conjReflectAnalytic α h)).toHarmonic.«conj» = _
    congr 2; ext z _; simp).symm

/-- Explicit formula for `W^* (g, u) = g + u(\bar{·})`. -/
theorem bergmanSplitEquiv_symm_apply (α : ℝ) [Fact (-1 < α)]
    (g : ↥(analyticZeroSubspace α))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    (bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)) =
      g.1.toHarmonic + antiAnalyticEmbed α u := by unfold bergmanSplitEquiv; rfl

/-- Pointwise evaluation of `(bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u))`. -/
@[simp] theorem bergmanSplitEquiv_symm_apply_eval (α : ℝ) [Fact (-1 < α)]
    (g : ↥(analyticZeroSubspace α))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) (z : ℂ) :
    (bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)) z = g.1 z + u (star z) := by
  rw [bergmanSplitEquiv_symm_apply, Complex.DiskMeasureHarmonicBergmanSpace.add_apply,
    Complex.DiskMeasureBergmanSpace.toHarmonic_apply, antiAnalyticEmbed_apply]

/-- Forward action of `bergmanSplitEquiv α` on an orthogonal sum `g + antiAnalyticEmbed α u`. -/
theorem bergmanSplitEquiv_apply_add (α : ℝ) [Fact (-1 < α)]
    (g : ↥(analyticZeroSubspace α))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    bergmanSplitEquiv α (g.1.toHarmonic + antiAnalyticEmbed α u) = WithLp.toLp 2 (g, u) := by
  rw [← bergmanSplitEquiv_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-! ### 3. Analytic Projection, Rank-One `1 ⊗ g`, Hankel `ℍ_φ`, and Block Matrices -/

/-- The closed image of `L_a^2(ω_α)` inside `L^2(ω_α)`. -/
noncomputable def analyticSubmoduleLp (α : ℝ) [Fact (-1 < α)] :
    Submodule ℂ (Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :=
  LinearMap.range
    (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α)).toLinearMap

/-- Definitional expansion of `analyticSubmoduleLp`. -/
theorem analyticSubmoduleLp_def (α : ℝ) [Fact (-1 < α)] :
    analyticSubmoduleLp α = LinearMap.range
      (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α)).toLinearMap := by
  unfold analyticSubmoduleLp; rfl

/-- `analyticSubmoduleLp α` is a complete Hilbert subspace of `L^2(ω_α)`. -/
instance instCompleteSpaceAnalyticSubmoduleLp (α : ℝ) [Fact (-1 < α)] :
    CompleteSpace ↥(analyticSubmoduleLp α) := by
  have htop : analyticSubmoduleLp α = Submodule.map
      (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α)).toLinearMap ⊤ := by
    rw [analyticSubmoduleLp_def, Submodule.map_top]
  let _ : CompleteSpace ↥(⊤ : Submodule ℂ
      (Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))) :=
    isClosed_univ.completeSpace_coe
  rw [htop]
  exact (Complex.DiskMeasureBergmanSpace.toLp
    (Complex.standardRadialWeight α)).completeSpace_map ⊤

/-- The Bergman orthogonal projection `P : L^2(ω_α) → L_a^2(ω_α)`. -/
noncomputable def analyticProj (α : ℝ) [Fact (-1 < α)] :
    Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) →L[ℂ]
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) :=
  let e := (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α)).equivRange
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (analyticSubmoduleLp α).orthogonalProjectionOnto

/-- Inner product characterization of `analyticProj α` on the right. -/
@[simp] theorem inner_analyticProj_right (α : ℝ) [Fact (-1 < α)]
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))
    (ψ : Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    ⟪f, analyticProj α ψ⟫_ℂ =
      ⟪Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α) f, ψ⟫_ℂ := by
  let toLp := Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α)
  let e := toLp.equivRange
  rw [← e.inner_map_map f (analyticProj α ψ)]
  have hval : (e (analyticProj α ψ)).1 =
      ((analyticSubmoduleLp α).orthogonalProjectionOnto ψ).1 := by
    unfold analyticProj
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have h1 : ⟪e f, e (analyticProj α ψ)⟫_ℂ =
      ⟪(⟨(e f).1, (e f).2⟩ : ↥(analyticSubmoduleLp α)),
        (analyticSubmoduleLp α).orthogonalProjectionOnto ψ⟫_ℂ := by
    change ⟪(e f).1, (e (analyticProj α ψ)).1⟫_ℂ =
      ⟪(e f).1, ((analyticSubmoduleLp α).orthogonalProjectionOnto ψ).1⟫_ℂ
    rw [hval]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

/-- Inner product characterization of `analyticProj α` on the left. -/
@[simp] theorem inner_analyticProj_left (α : ℝ) [Fact (-1 < α)]
    (ψ : Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    ⟪analyticProj α ψ, f⟫_ℂ =
      ⟪ψ, Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α) f⟫_ℂ := by
  rw [← inner_conj_symm, inner_analyticProj_right, inner_conj_symm]

/-- Embedding an `L^2(ω_α)` function symbol `ψ : ℂ → ℂ` into `L^2(ω_α)` (and `0` otherwise). -/
noncomputable def symbolToLp (α : ℝ) (ψ : ℂ → ℂ) :
    Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
  classical
  exact if h : MemLp ψ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) then
    h.toLp ψ else 0

/-- Almost-everywhere equality of `symbolToLp α ψ` with `ψ` for `ψ ∈ L^2(ω_α)`. -/
theorem symbolToLp_coeFn_ae (α : ℝ) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    (symbolToLp α ψ : ℂ → ℂ) =ᵐ[Complex.diskWeightMeasure (Complex.standardRadialWeight α)]
      ψ := by
  classical
  unfold symbolToLp; rw [dite_eq_left hψ]; exact hψ.coeFn_toLp

/-- Almost-everywhere equality of `symbolToLp α ψ` with `ψ` for `ψ ∈ L^∞(ω_α)`. -/
theorem symbolToLp_coeFn_ae_of_memLp_top (α : ℝ) [Fact (-1 < α)] {ψ : ℂ → ℂ}
    (hψ : MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    (symbolToLp α ψ : ℂ → ℂ) =ᵐ[Complex.diskWeightMeasure (Complex.standardRadialWeight α)] ψ :=
  symbolToLp_coeFn_ae α (hψ.mono_exponent le_top)

/-- The constant function `1` in `L_a^2(ω_α)`. -/
noncomputable def oneElem (α : ℝ) [Fact (-1 < α)] :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) :=
  Complex.DiskMeasureBergmanSpace.monomialStandardRadial α 0

/-- Definitional expansion of `oneElem`. -/
theorem oneElem_def (α : ℝ) [Fact (-1 < α)] :
    oneElem α = Complex.DiskMeasureBergmanSpace.monomialStandardRadial α 0 := by
  unfold oneElem; rfl

/-- Evaluation of `oneElem α` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem oneElem_apply_of_mem (α : ℝ) [Fact (-1 < α)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : oneElem α z = 1 := by
  rw [oneElem_def, Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α 0 hz,
    pow_zero]

/-- Reproducing property of `oneElem α` at the origin `0`. -/
@[simp] theorem inner_oneElem_left (α : ℝ) [Fact (-1 < α)]
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    ⟪oneElem α, f⟫_ℂ = f 0 := by
  rw [Complex.DiskMeasureBergmanSpace.inner_def]
  have heq : (∫ z, star (oneElem α z) * f z
      ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
      ∫ z, f z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
    integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ by
      dsimp only; rw [oneElem_apply_of_mem α hz, star_one, one_mul])
  rw [heq]
  exact Complex.integral_standardRadialWeight_eq_eval_zero α
    (fun z hz ↦ (f.analyticOnNhd z hz).harmonicAt)
    (f.toHarmonic.memLp_two.integrable one_le_two |>.congr (Eventually.of_forall fun _ ↦ by simp))

/-- Rank-one operator `(1 ⊗ ψ)` compressed to `L_a^2(ω_α)`: `f ↦ ⟪P ψ, f⟫_ℂ • 1`. -/
noncomputable def oneTensorAnalytic (α : ℝ) [Fact (-1 < α)] (ψ : ℂ → ℂ) :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) :=
  InnerProductSpace.rankOne ℂ (oneElem α) (analyticProj α (symbolToLp α ψ))

/-- Definitional expansion of `oneTensorAnalytic`. -/
theorem oneTensorAnalytic_def (α : ℝ) [Fact (-1 < α)] (ψ : ℂ → ℂ) :
    oneTensorAnalytic α ψ =
      InnerProductSpace.rankOne ℂ (oneElem α) (analyticProj α (symbolToLp α ψ)) := by
  unfold oneTensorAnalytic; rfl

/-- Evaluation of `oneTensorAnalytic α ψ f`. -/
theorem oneTensorAnalytic_apply (α : ℝ) [Fact (-1 < α)] (ψ : ℂ → ℂ)
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    oneTensorAnalytic α ψ f = ⟪analyticProj α (symbolToLp α ψ), f⟫_ℂ • oneElem α := by
  rw [oneTensorAnalytic_def, InnerProductSpace.rankOne_apply]

/-- Integral formula for `oneTensorAnalytic α ψ f` when `ψ ∈ L^∞(ω_α)`. -/
theorem oneTensorAnalytic_apply_eq_integral (α : ℝ) [Fact (-1 < α)] {ψ : ℂ → ℂ}
    (hψ : MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    oneTensorAnalytic α ψ f =
      (∫ z, star (ψ z) * f z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) • oneElem α := by
  rw [oneTensorAnalytic_apply, inner_analyticProj_left, L2.inner_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [symbolToLp_coeFn_ae_of_memLp_top α hψ, f.toLp_coeFn_ae] with z h1 h2
  rw [RCLike.inner_apply, h1, h2, Complex.star_def, mul_comm]

/-- Compatibility with the rank-one operator `1 ⊗ ψ` on `L^2(ω_α)`. -/
theorem oneTensorAnalytic_eq_analyticProj_rankOne (α : ℝ) [Fact (-1 < α)] (ψ : ℂ → ℂ)
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    oneTensorAnalytic α ψ f = analyticProj α
      (InnerProductSpace.rankOne ℂ
        (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α) (oneElem α))
        (symbolToLp α ψ)
        (Complex.DiskMeasureBergmanSpace.toLp (Complex.standardRadialWeight α) f)) := by
  rw [oneTensorAnalytic_apply, inner_analyticProj_left, InnerProductSpace.rankOne_apply, map_smul]
  congr 1; refine ext_inner_left ℂ fun h ↦ ?_
  rw [inner_analyticProj_right, LinearIsometry.inner_map_map]

private lemma hankelSesquiBound (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f g : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    Integrable (fun z ↦ star (f (star z)) * (φ z * g z))
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
      ‖∫ z, star (f (star z)) * (φ z * g z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)‖ ≤
        (eLpNorm φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))).toReal *
          ‖f‖ * ‖g‖ := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set M : ℝ := (eLpNorm φ ∞ μ).toReal
  have hae : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M := (ae_le_eLpNormEssSup (f := φ) (μ := μ)).mono fun z hz ↦ by
    have ht : eLpNormEssSup φ μ ≠ ∞ := by
      rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable]; exact hφ.eLpNorm_lt_top.ne
    dsimp only [M]; rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
    exact ENNReal.toReal_mono ht hz
  have hfm0 : MemLp (fun z ↦ f (star z)) (ENNReal.ofReal 2) μ :=
    f.memLp.comp_measurePreserving (measurePreserving_star_standardRadialWeight α)
  have hfm : MemLp (fun z ↦ f (star z)) 2 μ := by simpa [ENNReal.ofReal_ofNat] using hfm0
  have hgm : MemLp (fun z ↦ g z) 2 μ := by simpa [ENNReal.ofReal_ofNat] using g.memLp
  have hint : Integrable (fun z ↦ star (f (star z)) * (φ z * g z)) μ := by
    simpa [Pi.mul_def] using hfm.star.integrable_mul (hφ.smul hgm : MemLp (φ • fun z ↦ g z) 2 μ)
  have hfnorm : ‖f‖ ^ 2 = ∫ z, ‖f (star z)‖ ^ 2 ∂μ := by
    rw [Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral,
      ← integral_star_standardRadialWeight α (fun z ↦ ‖f z‖ ^ 2)]
  have hcs : ∫ z, ‖f (star z)‖ * ‖g z‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
    have hrf : (∫ z, ‖f (star z)‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ := by
      simp_rw [Real.rpow_two, ← hfnorm]; rw [← Real.rpow_natCast ‖f‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hgnorm : ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ :=
      Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral g
    have hrg : (∫ z, ‖g z‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖g‖ := by
      simp_rw [Real.rpow_two, ← hgnorm]
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hle := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfm0 g.memLp
    simpa only [← Complex.star_def, hrf, hrg] using hle
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  calc ∫ z, ‖star (f (star z)) * (φ z * g z)‖ ∂μ
    _ ≤ ∫ z, M * (‖f (star z)‖ * ‖g z‖) ∂μ :=
        integral_mono_ae hint.norm ((hfm.norm.integrable_mul hgm.norm).const_mul M)
          (hae.mono fun z hz ↦ by
            dsimp only; rw [norm_mul, norm_mul, norm_star, mul_left_comm]
            exact mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = M * ∫ z, ‖f (star z)‖ * ‖g z‖ ∂μ := integral_const_mul _ _
    _ ≤ M * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg
    _ = M * ‖f‖ * ‖g‖ := by ring

/-- Bounded-symbol Hankel operator `ℍ_φ f = P(φ U f)` on `L_a^2(ω_α)`. -/
noncomputable def analyticHankel (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) := by
  classical
  exact if h : MemLp (fun z ↦ star (φ z)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) then
    InnerProductSpace.continuousLinearMapOfBilin <| LinearMap.mkContinuous₂
      { toFun := fun f ↦
          { toFun := fun g ↦ ∫ z, star (f (star z)) * (star (φ z) * g z)
              ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)
            map_add' := fun g₁ g₂ ↦ by
              simp only [Complex.DiskMeasureBergmanSpace.add_apply, mul_add]
              exact integral_add (hankelSesquiBound α h f g₁).1 (hankelSesquiBound α h f g₂).1
            map_smul' := fun c g ↦ by
              simp only [Complex.DiskMeasureBergmanSpace.smul_apply, RingHom.id_apply,
                smul_eq_mul]
              simp_rw [mul_left_comm (star (φ _)) c, mul_left_comm (star (f _)) c,
                integral_const_mul] }
        map_add' := fun f₁ f₂ ↦ by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            Complex.DiskMeasureBergmanSpace.add_apply, star_add, add_mul,
            integral_add (hankelSesquiBound α h f₁ g).1 (hankelSesquiBound α h f₂ g).1]
        map_smul' := fun c f ↦ by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Complex.DiskMeasureBergmanSpace.smul_apply, star_mul', smul_eq_mul, mul_assoc,
            integral_const_mul]; rfl }
      (eLpNorm (fun z ↦ star (φ z)) ∞
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α))).toReal
      fun f g ↦ (hankelSesquiBound α h f g).2
  else 0

/-- Inner product characterization of `analyticHankel α φ` when `φ ∈ L^∞(ω_α)`. -/
@[simp] theorem inner_analyticHankel (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    ⟪g, analyticHankel α φ f⟫_ℂ =
      ∫ z, star (g z) * φ z * f (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
  classical
  have hstar : MemLp (fun z ↦ star (φ z)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := hφ.star
  unfold analyticHankel
  rw [dite_eq_left hstar, ← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change star (∫ z, star (f (star z)) * (star (φ z) * g z)
    ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) = _
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [map_mul, ← Complex.star_def, star_star]; ring

/-- Identification `ℍ_φ f = P(φ U f)` with the Bergman projection (`main.tex:1291`). -/
theorem analyticHankel_eq_analyticProj (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))
    (ψ : Lp ℂ 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (hψ : (ψ : ℂ → ℂ) =ᵐ[Complex.diskWeightMeasure (Complex.standardRadialWeight α)]
      fun z ↦ φ z * f (star z)) :
    analyticHankel α φ f = analyticProj α ψ := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_analyticHankel α hφ, inner_analyticProj_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.toLp_coeFn_ae, hψ] with z hg hz
  rw [RCLike.inner_apply, hg, hz, Complex.star_def]; ring

/-- Vanishing of `analyticHankel α φ` when `φ ∉ L^∞(ω_α)`. -/
@[simp] theorem analyticHankel_of_not_memLp (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : ¬ MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    analyticHankel α φ = 0 := by
  classical
  unfold analyticHankel; refine dite_eq_right fun hs ↦ hφ ?_
  simpa only [Pi.star_def, star_star] using MemLp.star hs

/-- `2 × 2` block continuous linear map on `WithLp 2 (E₁ × E₂)`. -/
noncomputable def blockCLM {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (A₁₁ : E₁ →L[ℂ] E₁) (A₁₂ : E₂ →L[ℂ] E₁)
    (A₂₁ : E₁ →L[ℂ] E₂) (A₂₂ : E₂ →L[ℂ] E₂) :
    WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
    (((A₁₁.comp (.fst ℂ E₁ E₂) + A₁₂.comp (.snd ℂ E₁ E₂)).prod
      (A₂₁.comp (.fst ℂ E₁ E₂) + A₂₂.comp (.snd ℂ E₁ E₂))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).toContinuousLinearMap)

/-- Application of `blockCLM` to a pair `WithLp.toLp 2 (x, y)`. -/
@[simp] theorem blockCLM_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (A₁₁ : E₁ →L[ℂ] E₁) (A₁₂ : E₂ →L[ℂ] E₁)
    (A₂₁ : E₁ →L[ℂ] E₂) (A₂₂ : E₂ →L[ℂ] E₂) (x : E₁) (y : E₂) :
    blockCLM A₁₁ A₁₂ A₂₁ A₂₂ (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (A₁₁ x + A₁₂ y, A₂₁ x + A₂₂ y) := by unfold blockCLM; rfl

/-! ### 4. Lemma 4.7: Matrix Representation of `W T_φ W^*` -/

private lemma analyticToeplitz_sub_oneTensor_mem_zeroSubspace (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℂ} (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g : ↥(analyticZeroSubspace α)) :
    analyticToeplitz α φ g.1 - oneTensorAnalytic α (fun z ↦ star (φ z)) g.1 ∈
      analyticZeroSubspace α := by
  have hφs : MemLp (fun z ↦ star (φ z)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := hφ.star
  rw [mem_analyticZeroSubspace_iff, Complex.DiskMeasureBergmanSpace.sub_apply,
    ← inner_oneElem_left α (analyticToeplitz α φ g.1), inner_analyticToeplitz α hφ,
    oneTensorAnalytic_apply_eq_integral α hφs, Complex.DiskMeasureBergmanSpace.smul_apply,
    oneElem_apply_of_mem α (Metric.mem_ball_self zero_lt_one), mul_one]
  have heq : (∫ z, star (oneElem α z) * φ z * g.1 z
      ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
      ∫ z, star (star (φ z)) * g.1 z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
    integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ by
      dsimp only; rw [oneElem_apply_of_mem α hz, star_one, one_mul, star_star])
  rw [heq, sub_self]

private lemma analyticHankel_sub_oneTensor_mem_zeroSubspace (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℂ} (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    analyticHankel α φ u - oneTensorAnalytic α (symbolConjReflect φ) u ∈
      analyticZeroSubspace α := by
  rw [mem_analyticZeroSubspace_iff, Complex.DiskMeasureBergmanSpace.sub_apply,
    ← inner_oneElem_left α (analyticHankel α φ u), inner_analyticHankel α hφ,
    oneTensorAnalytic_apply_eq_integral α (memLp_symbolConjReflect_of_memLp α hφ),
    Complex.DiskMeasureBergmanSpace.smul_apply,
    oneElem_apply_of_mem α (Metric.mem_ball_self zero_lt_one), mul_one]
  have heq : (∫ z, star (oneElem α z) * φ z * u (star z)
      ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
      ∫ z, star (symbolConjReflect φ z) * u z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    rw [← integral_star_standardRadialWeight α (fun z ↦ star (symbolConjReflect φ z) * u z)]
    refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    dsimp only; rw [oneElem_apply_of_mem α hz, star_one, one_mul, symbolConjReflect_apply,
      star_star, star_star]
  rw [heq, sub_self]

/-- The `(1, 1)` block entry `𝕋_φ - 1 ⊗ \bar{φ}` on `z L_a^2(ω_α)`. -/
noncomputable def toeplitzSubAnalyticEntry (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    ↥(analyticZeroSubspace α) →L[ℂ] ↥(analyticZeroSubspace α) := by
  classical
  exact if hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) then
    ((analyticToeplitz α φ - oneTensorAnalytic α (fun z ↦ star (φ z))).comp
      (analyticZeroSubspace α).subtypeL).codRestrict (analyticZeroSubspace α)
      (analyticToeplitz_sub_oneTensor_mem_zeroSubspace α hφ)
  else 0

/-- Evaluation of `toeplitzSubAnalyticEntry` inside `L_a^2(ω_α)`. -/
@[simp] theorem coe_toeplitzSubAnalyticEntry (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g : ↥(analyticZeroSubspace α)) :
    (toeplitzSubAnalyticEntry α φ g :
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) =
      analyticToeplitz α φ g.1 - oneTensorAnalytic α (fun z ↦ star (φ z)) g.1 := by
  classical
  unfold toeplitzSubAnalyticEntry; rw [dite_eq_left hφ]; rfl

/-- The `(1, 2)` block entry `ℍ_φ - 1 ⊗ φ^* : L_a^2(ω_α) → z L_a^2(ω_α)`. -/
noncomputable def hankelZeroEntry (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      ↥(analyticZeroSubspace α) := by
  classical
  exact if hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) then
    (analyticHankel α φ - oneTensorAnalytic α (symbolConjReflect φ)).codRestrict
      (analyticZeroSubspace α) (analyticHankel_sub_oneTensor_mem_zeroSubspace α hφ)
  else 0

/-- Evaluation of `hankelZeroEntry` inside `L_a^2(ω_α)`. -/
@[simp] theorem coe_hankelZeroEntry (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    (hankelZeroEntry α φ u :
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) =
      analyticHankel α φ u - oneTensorAnalytic α (symbolConjReflect φ) u := by
  classical
  unfold hankelZeroEntry; rw [dite_eq_left hφ]; rfl

/-- **Lemma 4.7 (`\label{matrix representation}`)**: for `φ ∈ L^∞(ω_α)`,
`W T_φ W^* = [[𝕋_φ - 1 ⊗ \bar{φ}, ℍ_φ - 1 ⊗ φ^*], [ℍ_{φ^⋆}, 𝕋_{φ^⋆}]]` on
`z L_a^2(ω_α) ⊕ L_a^2(ω_α)`. -/
theorem matrixRepresentation_harmonicToeplitz (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    ((bergmanSplitEquiv α).toContinuousLinearEquiv : _ →L[ℂ] _).comp
        ((harmonicToeplitz α φ).comp
          ((bergmanSplitEquiv α).toContinuousLinearEquiv.symm : _ →L[ℂ] _)) =
      blockCLM (toeplitzSubAnalyticEntry α φ) (hankelZeroEntry α φ)
        ((analyticHankel α (symbolReflect φ)).comp (analyticZeroSubspace α).subtypeL)
        (analyticToeplitz α (symbolReflect φ)) := by
  ext ⟨g, u⟩; refine ext_inner_left ℂ fun q ↦ ?_; rcases q with ⟨g', u'⟩
  have h1 : ⟪WithLp.toLp 2 (g', u'),
      ((bergmanSplitEquiv α).toContinuousLinearEquiv : _ →L[ℂ] _)
        (harmonicToeplitz α φ
          (((bergmanSplitEquiv α).toContinuousLinearEquiv.symm : _ →L[ℂ] _)
            (WithLp.toLp 2 (g, u))))⟫_ℂ =
      ⟪(bergmanSplitEquiv α).symm (WithLp.toLp 2 (g', u')),
        harmonicToeplitz α φ ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)))⟫_ℂ := by
    change ⟪WithLp.toLp 2 (g', u'), bergmanSplitEquiv α
        (harmonicToeplitz α φ ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u))))⟫_ℂ = _
    rw [← (bergmanSplitEquiv α).inner_map_map
      ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g', u'))),
      LinearIsometryEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
    inner_harmonicToeplitz α hφ]
  have hgm : MemLp (fun z ↦ g.1 z) 2
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    simpa [ENNReal.ofReal_ofNat] using g.1.memLp
  have hgm' : MemLp (fun z ↦ g'.1 z) 2
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    simpa [ENNReal.ofReal_ofNat] using g'.1.memLp
  have hum0 : MemLp (fun z ↦ u (star z)) (ENNReal.ofReal 2)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
    u.memLp.comp_measurePreserving (measurePreserving_star_standardRadialWeight α)
  have hum : MemLp (fun z ↦ u (star z)) 2
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    simpa [ENNReal.ofReal_ofNat] using hum0
  have hum'0 : MemLp (fun z ↦ u' (star z)) (ENNReal.ofReal 2)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
    u'.memLp.comp_measurePreserving (measurePreserving_star_standardRadialWeight α)
  have hum' : MemLp (fun z ↦ u' (star z)) 2
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    simpa [ENNReal.ofReal_ofNat] using hum'0
  have mkInt {a b : ℂ → ℂ}
      (ha : MemLp a 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
      (hb : MemLp b 2 (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
      Integrable (fun z ↦ star (a z) * φ z * b z)
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    simpa [Pi.mul_def, mul_assoc] using ha.star.integrable_mul (hφ.smul hb : MemLp (φ • b) 2 _)
  have igg : Integrable (fun z ↦ star (g'.1 z) * φ z * g.1 z)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := mkInt hgm' hgm
  have igu : Integrable (fun z ↦ star (g'.1 z) * φ z * u (star z))
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := mkInt hgm' hum
  have iug : Integrable (fun z ↦ star (u' (star z)) * φ z * g.1 z)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := mkInt hum' hgm
  have iuu : Integrable (fun z ↦ star (u' (star z)) * φ z * u (star z))
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := mkInt hum' hum
  have hL : (∫ z, star ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g', u')) z) * φ z *
      (bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)) z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
      (∫ z, star (g'.1 z) * φ z * g.1 z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) +
      (∫ z, star (g'.1 z) * φ z * u (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) +
      ((∫ z, star (u' (star z)) * φ z * g.1 z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) +
      (∫ z, star (u' (star z)) * φ z * u (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α))) := by
    have ig_left : Integrable (fun z ↦ star (g'.1 z) * φ z * g.1 z +
        star (g'.1 z) * φ z * u (star z))
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := igg.add igu
    have ig_right : Integrable (fun z ↦ star (u' (star z)) * φ z * g.1 z +
        star (u' (star z)) * φ z * u (star z))
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := iug.add iuu
    have hexp : (fun z ↦ star ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g', u')) z) * φ z *
        (bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)) z) =
        fun z ↦ (star (g'.1 z) * φ z * g.1 z + star (g'.1 z) * φ z * u (star z)) +
          (star (u' (star z)) * φ z * g.1 z + star (u' (star z)) * φ z * u (star z)) := by
      funext z; simp only [bergmanSplitEquiv_symm_apply_eval, star_add]; ring
    rw [hexp, integral_add ig_left ig_right, integral_add igg igu, integral_add iug iuu]
  have hφs : MemLp (fun z ↦ star (φ z)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := hφ.star
  have h11 : ⟪g', toeplitzSubAnalyticEntry α φ g⟫_ℂ =
      ∫ z, star (g'.1 z) * φ z * g.1 z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    change ⟪g'.1, (toeplitzSubAnalyticEntry α φ g : _)⟫_ℂ = _
    rw [coe_toeplitzSubAnalyticEntry α hφ, inner_sub_right, inner_analyticToeplitz α hφ,
      oneTensorAnalytic_apply_eq_integral α hφs, inner_smul_right, ← inner_conj_symm,
      inner_oneElem_left, (mem_analyticZeroSubspace_iff α g').mp g'.2, map_zero, mul_zero,
      sub_zero]
  have h12 : ⟪g', hankelZeroEntry α φ u⟫_ℂ =
      ∫ z, star (g'.1 z) * φ z * u (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    change ⟪g'.1, (hankelZeroEntry α φ u : _)⟫_ℂ = _
    rw [coe_hankelZeroEntry α hφ, inner_sub_right, inner_analyticHankel α hφ,
      oneTensorAnalytic_apply_eq_integral α (memLp_symbolConjReflect_of_memLp α hφ),
      inner_smul_right, ← inner_conj_symm, inner_oneElem_left,
      (mem_analyticZeroSubspace_iff α g').mp g'.2, map_zero, mul_zero, sub_zero]
  have h21 : ⟪u', analyticHankel α (symbolReflect φ) g.1⟫_ℂ =
      ∫ z, star (u' (star z)) * φ z * g.1 z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    rw [inner_analyticHankel α (memLp_symbolReflect_of_memLp α hφ),
      ← integral_star_standardRadialWeight α (fun z ↦ star (u' (star z)) * φ z * g.1 z)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp)
  have h22 : ⟪u', analyticToeplitz α (symbolReflect φ) u⟫_ℂ =
      ∫ z, star (u' (star z)) * φ z * u (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
    rw [inner_analyticToeplitz α (memLp_symbolReflect_of_memLp α hφ),
      ← integral_star_standardRadialWeight α (fun z ↦ star (u' (star z)) * φ z * u (star z))]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp)
  rw [hL, ← h11, ← h12, ← h21, ← h22]
  simp only [blockCLM_apply, WithLp.prod_inner_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- Applied form of Lemma 4.7 on `(g, u) ∈ z L_a^2(ω_α) × L_a^2(ω_α)`. -/
theorem matrixRepresentation_harmonicToeplitz_apply (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g : ↥(analyticZeroSubspace α))
    (u : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    bergmanSplitEquiv α
        (harmonicToeplitz α φ ((bergmanSplitEquiv α).symm (WithLp.toLp 2 (g, u)))) =
      WithLp.toLp 2 (toeplitzSubAnalyticEntry α φ g + hankelZeroEntry α φ u,
        analyticHankel α (symbolReflect φ) g.1 + analyticToeplitz α (symbolReflect φ) u) := by
  have h := congrArg (fun T ↦ T (WithLp.toLp 2 (g, u)))
    (matrixRepresentation_harmonicToeplitz α hφ)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, blockCLM_apply,
    Submodule.subtypeL_apply] using h

/-! ### 5. Theorem 4.6 (Part a): Invertible `φ ∈ H^∞` Implies `T_φ` Invertible -/

/-- Bounded analytic symbols `H^∞(𝔻)`: holomorphic on `𝔻` and in `L^∞(ω_α)`. -/
def IsBoundedAnalyticSymbol (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
    MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))

/-- Definitional expansion of `IsBoundedAnalyticSymbol`. -/
theorem isBoundedAnalyticSymbol_def (α : ℝ) (φ : ℂ → ℂ) :
    IsBoundedAnalyticSymbol α φ =
      (DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) := by
  unfold IsBoundedAnalyticSymbol; rfl

/-- Equivalence characterization for `IsBoundedAnalyticSymbol`. -/
@[simp] theorem isBoundedAnalyticSymbol_iff (α : ℝ) (φ : ℂ → ℂ) :
    IsBoundedAnalyticSymbol α φ ↔
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
  (isBoundedAnalyticSymbol_def α φ).to_iff

/-- Continuous functions on `Metric.ball (0 : ℂ) 1` that agree `diskWeightMeasure w`-a.e. agree
everywhere on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_ball_of_ae_eq_diskWeightMeasure {w : ℂ → ℝ≥0∞}
    [Complex.IsAdmissibleDiskWeight w] {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1))
    (h : f =ᵐ[Complex.diskWeightMeasure w] g) :
    Set.EqOn f g (Metric.ball (0 : ℂ) 1) := by
  have hae : f =ᵐ[Complex.diskAreaMeasure] g := by
    obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    rw [Complex.diskWeightMeasure_def, withDensity_apply _ hSm] at hS0
    have hw0 : ∀ᵐ z ∂Complex.diskAreaMeasure.restrict S, w z = 0 :=
      (lintegral_eq_zero_iff' Complex.IsAdmissibleDiskWeight.aemeasurable.restrict).mp hS0
    have hfalse : ∀ᵐ _ : ℂ ∂Complex.diskAreaMeasure.restrict S, False := by
      filter_upwards [hw0,
        ae_restrict_of_ae (Complex.IsAdmissibleDiskWeight.ae_pos (w := w))] with _ hz0 hzp
      exact hzp.ne' hz0
    have hS_area : Complex.diskAreaMeasure S = 0 := by
      have hu : (Complex.diskAreaMeasure.restrict S) {z : ℂ | ¬ False} = 0 := ae_iff.mp hfalse
      simpa [Measure.restrict_apply MeasurableSet.univ] using hu
    exact ae_iff.mpr (measure_mono_null hsub hS_area)
  rw [Complex.diskAreaMeasure_def] at hae
  exact Measure.eqOn_open_of_ae_eq
    (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hae)
    isOpen_ball hf hg

/-- Uniform bound on `Metric.ball (0 : ℂ) 1` for every `φ ∈ H^∞(𝔻)`. -/
theorem IsBoundedAnalyticSymbol.exists_norm_le (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : IsBoundedAnalyticSymbol α φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ M := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set M : ℝ := (eLpNorm φ ∞ μ).toReal
  have hae : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M := (ae_le_eLpNormEssSup (f := φ) (μ := μ)).mono fun z hz ↦ by
    have ht : eLpNormEssSup φ μ ≠ ∞ := by
      rw [← eLpNorm_exponent_top hφ.2.aestronglyMeasurable]; exact hφ.2.eLpNorm_lt_top.ne
    dsimp only [M]; rw [eLpNorm_exponent_top hφ.2.aestronglyMeasurable]
    exact ENNReal.toReal_mono ht hz
  have hcont : ContinuousOn (fun z : ℂ ↦ max (‖φ z‖ - M) 0) (Metric.ball (0 : ℂ) 1) :=
    (hφ.1.continuousOn.norm.sub continuousOn_const).sup continuousOn_const
  have heq := eqOn_ball_of_ae_eq_diskWeightMeasure hcont continuousOn_const
    (hae.mono fun z hz ↦ max_eq_right (sub_nonpos.mpr hz))
  refine ⟨M, ENNReal.toReal_nonneg, fun z hz ↦ ?_⟩
  have hz0 := heq hz
  exact sub_nonpos.mp (max_eq_right_iff.mp hz0)

/-- Constructor for `IsBoundedAnalyticSymbol` from holomorphicity and a uniform disc bound. -/
theorem IsBoundedAnalyticSymbol.of_bound (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ M) :
    IsBoundedAnalyticSymbol α φ :=
  ⟨hdiff, MemLp.of_bound (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
    hdiff.continuousOn) M ((Complex.ae_mem_ball_diskWeightMeasure _).mono hM)⟩

/-- Conjugate reflection preserves `H^∞(𝔻)`. -/
theorem IsBoundedAnalyticSymbol.symbolConjReflect (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : IsBoundedAnalyticSymbol α φ) : IsBoundedAnalyticSymbol α (symbolConjReflect φ) :=
  ⟨differentiableOn_symbolConjReflect hφ.1, memLp_symbolConjReflect_of_memLp α hφ.2⟩

/-- Invertibility of `φ ∈ H^∞(𝔻)` in the Banach algebra `H^∞(𝔻)`. -/
def IsInvertibleAnalyticSymbol (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  IsBoundedAnalyticSymbol α φ ∧
    ∃ ψ : ℂ → ℂ, IsBoundedAnalyticSymbol α ψ ∧
      ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), φ z * ψ z = 1

/-- Definitional expansion of `IsInvertibleAnalyticSymbol`. -/
theorem isInvertibleAnalyticSymbol_def (α : ℝ) (φ : ℂ → ℂ) :
    IsInvertibleAnalyticSymbol α φ =
      (IsBoundedAnalyticSymbol α φ ∧
        ∃ ψ : ℂ → ℂ, IsBoundedAnalyticSymbol α ψ ∧
          ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), φ z * ψ z = 1) := by
  unfold IsInvertibleAnalyticSymbol; rfl

/-- Equivalence characterization for `IsInvertibleAnalyticSymbol`. -/
@[simp] theorem isInvertibleAnalyticSymbol_iff (α : ℝ) (φ : ℂ → ℂ) :
    IsInvertibleAnalyticSymbol α φ ↔
      IsBoundedAnalyticSymbol α φ ∧
        ∃ ψ : ℂ → ℂ, IsBoundedAnalyticSymbol α ψ ∧
          ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), φ z * ψ z = 1 :=
  (isInvertibleAnalyticSymbol_def α φ).to_iff

/-- Pointwise inverse identity on `Metric.ball (0 : ℂ) 1` for invertible `φ ∈ H^∞`. -/
theorem IsInvertibleAnalyticSymbol.forall_mem_ball_mul_eq_one (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℂ} (hφ : IsInvertibleAnalyticSymbol α φ) :
    ∃ ψ : ℂ → ℂ, IsBoundedAnalyticSymbol α ψ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z * ψ z = 1 := by
  rcases hφ with ⟨hφ_b, ψ, hψ_b, hmul⟩
  exact ⟨ψ, hψ_b, fun z hz ↦ eqOn_ball_of_ae_eq_diskWeightMeasure
    (hφ_b.1.continuousOn.mul hψ_b.1.continuousOn) continuousOn_const hmul hz⟩

/-- Equivalence of `IsInvertibleAnalyticSymbol α φ` with uniform lower boundedness on `𝔻`. -/
theorem isInvertibleAnalyticSymbol_iff_bddBelow (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ} :
    IsInvertibleAnalyticSymbol α φ ↔
      IsBoundedAnalyticSymbol α φ ∧
        ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, c ≤ ‖φ z‖ := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hφ_b, c, hc, hlow⟩ ↦ ⟨hφ_b, fun z ↦ (φ z)⁻¹, ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ_b, hmul⟩ := IsInvertibleAnalyticSymbol.forall_mem_ball_mul_eq_one α h
    obtain ⟨M, _, hM⟩ := IsBoundedAnalyticSymbol.exists_norm_le α hψ_b
    have hMpos : 0 < M := by
      have h0 : 1 = ‖φ 0‖ * ‖ψ 0‖ := by
        simpa [norm_mul] using congrArg norm (hmul 0 (Metric.mem_ball_self zero_lt_one)).symm
      nlinarith [norm_nonneg (φ 0), hM 0 (Metric.mem_ball_self zero_lt_one)]
    refine ⟨M⁻¹, inv_pos.mpr hMpos, fun z hz ↦ ?_⟩
    have h1 : 1 = ‖φ z‖ * ‖ψ z‖ := by simpa [norm_mul] using congrArg norm (hmul z hz).symm
    have hle : 1 ≤ ‖φ z‖ * M := h1 ▸ mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)
    rw [← one_div, div_le_iff₀ hMpos]; exact hle
  · exact IsBoundedAnalyticSymbol.of_bound α
      (hφ_b.1.inv fun z hz ↦ norm_pos_iff.mp (hc.trans_le (hlow z hz))) fun z hz ↦ by
      rw [norm_inv]; exact (inv_le_inv₀ (hc.trans_le (hlow z hz)) hc).mpr (hlow z hz)
  · exact (Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦
      mul_inv_cancel₀ (norm_pos_iff.mp (hc.trans_le (hlow z hz)))

private lemma analyticToeplitz_apply_eq_mul {α : ℝ} [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : IsBoundedAnalyticSymbol α φ)
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    analyticToeplitz α φ f = Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn 2
      (Complex.standardRadialWeight α) (fun z ↦ φ z * f z)
      (hφ.1.mul f.differentiableOn)
      (by simpa [ENNReal.ofReal_ofNat, Pi.mul_def] using
        hφ.2.mul (by simpa [ENNReal.ofReal_ofNat] using f.memLp)) := by
  refine ext_inner_left ℂ fun h ↦ ?_
  rw [inner_analyticToeplitz α hφ.2, Complex.DiskMeasureBergmanSpace.inner_def]
  refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
  dsimp only
  rw [Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz, mul_assoc]

private lemma analyticToeplitz_apply_eval_of_analytic {α : ℝ} [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : IsBoundedAnalyticSymbol α φ)
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticToeplitz α φ f z = φ z * f z := by
  rw [analyticToeplitz_apply_eq_mul hφ f,
    Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]

private lemma analyticToeplitz_symbolReflect_eq_adjoint {α : ℝ} [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    analyticToeplitz α (symbolReflect φ) =
      (analyticToeplitz α (symbolConjReflect φ)).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [← inner_conj_symm, inner_analyticToeplitz α (memLp_symbolReflect_of_memLp α hφ),
    inner_analyticToeplitz α (memLp_symbolConjReflect_of_memLp α hφ), Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [map_mul, ← Complex.star_def, symbolReflect_apply, symbolConjReflect_apply, star_star]
  ring

private lemma isInvertible_blockCLM_upper {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {A₁₁ : E₁ →L[ℂ] E₁} {A₁₂ : E₂ →L[ℂ] E₁} {A₂₂ : E₂ →L[ℂ] E₂}
    (h₁₁ : A₁₁.IsInvertible) (h₂₂ : A₂₂.IsInvertible) :
    (blockCLM A₁₁ A₁₂ 0 A₂₂).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := blockCLM A₁₁.inverse (-(A₁₁.inverse.comp (A₁₂.comp A₂₂.inverse))) 0 A₂₂.inverse) ?_ ?_
  · ext ⟨x, y⟩; simp [h₁₁.self_apply_inverse, h₂₂.self_apply_inverse]
  · ext ⟨x, y⟩; simp [h₁₁.inverse_apply_self, h₂₂.inverse_apply_self]

/-- **Theorem 4.6 (`\label{Analytic}`, part 1)**: if `φ ∈ H^∞(𝔻)` is invertible in `H^∞(𝔻)`,
then `T_φ` is invertible on `L_h^2(ω_α)`. -/
theorem harmonicToeplitz_isInvertible_of_analytic_invertible (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℂ} (hφ : IsInvertibleAnalyticSymbol α φ) :
    (harmonicToeplitz α φ).IsInvertible := by
  obtain ⟨ψ, hψ_b, hmul⟩ := IsInvertibleAnalyticSymbol.forall_mem_ball_mul_eq_one α hφ
  have hmul' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z * φ z = 1 := fun z hz ↦ by
    rw [mul_comm]; exact hmul z hz
  have h21_zero :
      (analyticHankel α (symbolReflect φ)).comp (analyticZeroSubspace α).subtypeL = 0 := by
    ext g : 1; refine ext_inner_left ℂ fun u' ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, zero_apply, inner_zero_right,
      inner_analyticHankel α (memLp_symbolReflect_of_memLp α hφ.1.2)]
    have hstar : (∫ z, star (u' z) * symbolReflect φ z * g.1 (star z)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
        star (∫ z, u' z * symbolConjReflect φ z * conjReflectAnalytic α g.1 z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z _ ↦ ?_)
      simp only [map_mul, ← Complex.star_def, symbolReflect_apply, symbolConjReflect_apply,
        conjReflectAnalytic_apply, star_star]
    have hharm : HarmonicOnNhd
        (fun z ↦ u' z * symbolConjReflect φ z * conjReflectAnalytic α g.1 z)
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      (((u'.analyticOnNhd z hz).mul
        ((differentiableOn_symbolConjReflect hφ.1.1).analyticOnNhd isOpen_ball z hz)).mul
        ((conjReflectAnalytic α g.1).analyticOnNhd z hz)).harmonicAt
    have hint : Integrable
        (fun z ↦ u' z * symbolConjReflect φ z * conjReflectAnalytic α g.1 z)
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
      (hankelSesquiBound α (memLp_symbolConjReflect_of_memLp α hφ.1.2)
        (conjReflectAnalytic α u') (conjReflectAnalytic α g.1)).1.congr
        (Eventually.of_forall fun z ↦ by
          dsimp only; rw [conjReflectAnalytic_apply, star_star, star_star, mul_assoc])
    rw [hstar, Complex.integral_standardRadialWeight_eq_eval_zero α hharm hint]
    simp [(mem_analyticZeroSubspace_iff α g).mp g.2]
  have h11_inv : (toeplitzSubAnalyticEntry α φ).IsInvertible := by
    have hφs : MemLp (fun z ↦ star (φ z)) ∞
        (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := hφ.1.2.star
    have hone_zero : ∀ f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α),
        f 0 = 0 → oneTensorAnalytic α (fun z ↦ star (φ z)) f = 0 := fun f hf0 ↦ by
      rw [oneTensorAnalytic_apply_eq_integral α hφs]
      have hharm : HarmonicOnNhd (fun z ↦ φ z * f z) (Metric.ball (0 : ℂ) 1) :=
        fun z hz ↦ ((hφ.1.1.analyticOnNhd isOpen_ball z hz).mul
          (f.analyticOnNhd z hz)).harmonicAt
      have hint : Integrable (fun z ↦ φ z * f z)
          (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
        (hankelSesquiBound α hφ.1.2 (oneElem α) f).1.congr
          ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ by
            have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
            dsimp only; rw [oneElem_apply_of_mem α hsz, star_one, one_mul])
      have heq : (∫ z, star (star (φ z)) * f z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          ∫ z, φ z * f z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [star_star])
      rw [heq, Complex.integral_standardRadialWeight_eq_eval_zero α hharm hint, hf0, mul_zero,
        zero_smul]
    have hψ_mem : ∀ g : ↥(analyticZeroSubspace α),
        ((analyticToeplitz α ψ).comp (analyticZeroSubspace α).subtypeL) g ∈
          analyticZeroSubspace α := fun g ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, mem_analyticZeroSubspace_iff,
        analyticToeplitz_apply_eval_of_analytic hψ_b _ (Metric.mem_ball_self zero_lt_one),
        (mem_analyticZeroSubspace_iff α g).mp g.2, mul_zero]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := ((analyticToeplitz α ψ).comp (analyticZeroSubspace α).subtypeL).codRestrict
        (analyticZeroSubspace α) hψ_mem) ?_ ?_
    · ext g z hz
      simp only [ContinuousLinearMap.comp_apply, coe_toeplitzSubAnalyticEntry α hφ.1.2,
        ContinuousLinearMap.coe_codRestrict_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.coe_id', id_eq]
      rw [hone_zero _ (by simp [analyticToeplitz_apply_eval_of_analytic hψ_b _
        (Metric.mem_ball_self zero_lt_one), (mem_analyticZeroSubspace_iff α g).mp g.2]),
        Complex.DiskMeasureBergmanSpace.sub_apply, Complex.DiskMeasureBergmanSpace.zero_apply,
        sub_zero, analyticToeplitz_apply_eval_of_analytic hφ.1 _ hz,
        analyticToeplitz_apply_eval_of_analytic hψ_b _ hz, ← mul_assoc, hmul z hz, one_mul]
    · ext g z hz
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_codRestrict_apply,
        Submodule.subtypeL_apply, coe_toeplitzSubAnalyticEntry α hφ.1.2,
        ContinuousLinearMap.coe_id', id_eq]
      rw [hone_zero _ ((mem_analyticZeroSubspace_iff α g).mp g.2), sub_zero,
        analyticToeplitz_apply_eval_of_analytic hψ_b _ hz,
        analyticToeplitz_apply_eval_of_analytic hφ.1 _ hz, ← mul_assoc, hmul' z hz, one_mul]
  have h22_inv : (analyticToeplitz α (symbolReflect φ)).IsInvertible := by
    have hcomp {a b : ℂ → ℂ} (ha : IsBoundedAnalyticSymbol α a) (hb : IsBoundedAnalyticSymbol α b)
        (hab : ∀ z ∈ Metric.ball (0 : ℂ) 1, a z * b z = 1) :
        (analyticToeplitz α (symbolConjReflect a)).comp
          (analyticToeplitz α (symbolConjReflect b)) = ContinuousLinearMap.id ℂ _ := by
      ext u z hz
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
      rw [analyticToeplitz_apply_eval_of_analytic (IsBoundedAnalyticSymbol.symbolConjReflect α ha)
          _ hz,
        analyticToeplitz_apply_eval_of_analytic (IsBoundedAnalyticSymbol.symbolConjReflect α hb)
          _ hz,
        ← mul_assoc]
      have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
      simp only [symbolConjReflect_apply]
      rw [← star_mul, mul_comm (b (star z)), hab (star z) hsz, star_one, one_mul]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := analyticToeplitz α (symbolReflect ψ)) ?_ ?_
    · rw [analyticToeplitz_symbolReflect_eq_adjoint hφ.1.2,
        analyticToeplitz_symbolReflect_eq_adjoint hψ_b.2,
        ← ContinuousLinearMap.adjoint_comp, hcomp hψ_b hφ.1 hmul', ContinuousLinearMap.adjoint_id]
    · rw [analyticToeplitz_symbolReflect_eq_adjoint hφ.1.2,
        analyticToeplitz_symbolReflect_eq_adjoint hψ_b.2,
        ← ContinuousLinearMap.adjoint_comp, hcomp hφ.1 hψ_b hmul, ContinuousLinearMap.adjoint_id]
  have hblock := isInvertible_blockCLM_upper (A₁₂ := hankelZeroEntry α φ) h11_inv h22_inv
  rw [← h21_zero, ← matrixRepresentation_harmonicToeplitz α hφ.1.2] at hblock
  exact ContinuousLinearMap.isInvertible_comp_equiv.mp
    (ContinuousLinearMap.isInvertible_equiv_comp.mp hblock)

end Papers.arxiv_1603_06085
