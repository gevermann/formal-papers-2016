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

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_1608_02111.Defs

import PaperLib.Dynamics.NilfactorGowers.KroneckerFactor
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Weak* Density Limits and Følner van der Corput Vanishing

Analytic ergodic-theoretic engines for Section 5.4 of Griesmer's *Bohr neighborhoods in
three-fold difference sets* (`arXiv:1608.02111v1`, Lemmas 5.4 and 5.5),
formalized in Lean with standard axioms:
- **Følner equidistribution on compact abelian groups**: unique ergodicity of dense-image group
  homomorphisms $\rho : \Gamma \to Z$ along Følner sequences via Pontryagin characters and
  Stone–Weierstrass density.
- **Weak* density limits (Lemma 5.5)**: weak* cluster points (and
  subsequential limits when $Z$ is second-countable) of normalized empirical averages
  $\nu_n = |\Phi_n|^{-1} \sum_{\gamma \in A \cap \Phi_n} \delta_{\rho(\gamma)}$ are absolutely
  continuous with respect to normalized Haar measure $m$ on $Z$, with Radon–Nikodym density
  $f : Z \to [0, 1]$ supported in $\overline{\rho(A)}$ and satisfying $\int_Z f\,dm = d$.
- **Følner Hilbert-space Mean Ergodic Theorem**: convergence of Følner averages of unitary
  abelian group representations to the minimal-norm invariant vector in the closed convex hull of
  the orbit.
- **Spectral vanishing and Følner van der Corput lemma**: for any measure-preserving action of a
  countable abelian group $\Gamma$ on a probability space $(X, \mu)$ and any $w \in L^2(\mu;
  \mathbb{C})$ orthogonal to all joint $L^2$-eigenfunctions of $\Gamma$, Følner averages of
  $|\langle U_\gamma w, w \rangle|$ vanish and subset-restricted Følner averages
  $\||\Phi_n|^{-1} \sum_{a \in A \cap \Phi_n} U_a w\|_{L^2(\mu)}$ converge to $0$.

## Main declarations

- `tendsto_folnerAvg_character`, `tendsto_folnerAvg_continuousMap_complex`,
  `tendsto_folnerAvg_continuousMap`.
- `folnerSetFunctional`, `folnerSetFunctional_apply`,
  `exists_weakStar_density_of_hasFolnerDensity`, `exists_subseq_tendsto_integral_density`,
  `tendsto_integral_density_complex_of_real`.
- `tendsto_folnerAvg_unitary`.
- `measurePreserving_vadd_const`, `koopmanVAdd`, `koopmanVAdd_def`, `koopmanVAdd_apply`,
  `koopmanActionHom`, `koopmanActionHom_apply`, `tendsto_folnerAvg_norm_sq_inner_zero`,
  `tendsto_folnerAvg_abs_inner_zero`, `tendsto_norm_folnerSubsetAvg_zero`,
  `tendsto_norm_folnerSubsetAvg_ofReal_zero`.

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Lemma 5.5: `folnerSetFunctional`, `exists_weakStar_density_of_hasFolnerDensity`,
  `exists_subseq_tendsto_integral_density`.
- Lemma 5.4: `tendsto_folnerAvg_unitary`, `tendsto_folnerAvg_norm_sq_inner_zero`,
  `tendsto_folnerAvg_abs_inner_zero`, `tendsto_norm_folnerSubsetAvg_zero`,
  `tendsto_norm_folnerSubsetAvg_ofReal_zero`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise symmDiff

namespace Papers.arxiv_1608_02111

/-! ### 1. Følner Equidistribution on Compact Abelian Groups with Dense Image -/

section FolnerEquidistribution

private instance instMeasurableSpaceMultiplicativeWL {Z : Type*} [MeasurableSpace Z] :
    MeasurableSpace (Multiplicative Z) := ‹MeasurableSpace Z›

private instance instBorelSpaceMultiplicativeWL {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] : BorelSpace (Multiplicative Z) := ‹BorelSpace Z›

private lemma addHaar_eq_haarProb_wl {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m] :
    (m : Measure (Multiplicative Z)) = TauCeti.haarProb (Multiplicative Z) := by
  let mM : Measure (Multiplicative Z) := m
  have _ : mM.IsHaarMeasure :=
    { map_mul_left_eq_self := fun g ↦ map_add_left_eq_self m g.toAdd
      lt_top_of_isCompact := fun K _ ↦ measure_lt_top m K
      open_pos := fun U hU hne ↦ (hU.measure_pos m hne).ne' }
  have _ : IsProbabilityMeasure mM := ‹IsProbabilityMeasure m›
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure mM (TauCeti.haarProb (Multiplicative Z))

private lemma norm_sum_sub_sum_image_add_le {Γ E : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    [SeminormedAddCommGroup E] (F : Finset Γ) (h : Γ) (f : Γ → E) {C : ℝ}
    (hf : ∀ x : Γ, ‖f x‖ ≤ C) :
    ‖(∑ γ ∈ F, f (γ + h)) - (∑ γ ∈ F, f γ)‖ ≤
      ((symmDiff F (F.image (· + h))).card : ℝ) * C := by
  have hinj : Function.Injective (· + h : Γ → Γ) := add_left_injective h
  have himg : ∑ γ ∈ F, f (γ + h) = ∑ x ∈ F.image (· + h), f x :=
    (Finset.sum_image (fun _ _ _ _ hxy ↦ hinj hxy)).symm
  rw [himg]
  let A := F.image (· + h)
  have hsplitA : ∑ x ∈ A, f x = (∑ x ∈ A \ F, f x) + (∑ x ∈ A ∩ F, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (s := A) (t := F)),
      Finset.sdiff_union_inter]
  have hsplitF : ∑ x ∈ F, f x = (∑ x ∈ F \ A, f x) + (∑ x ∈ F ∩ A, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (s := F) (t := A)),
      Finset.sdiff_union_inter]
  rw [hsplitA, hsplitF, Finset.inter_comm F A, add_sub_add_right_eq_sub]
  calc ‖(∑ x ∈ A \ F, f x) - (∑ x ∈ F \ A, f x)‖
      ≤ ‖∑ x ∈ A \ F, f x‖ + ‖∑ x ∈ F \ A, f x‖ := norm_sub_le _ _
    _ ≤ (∑ _ ∈ A \ F, C) + (∑ _ ∈ F \ A, C) :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hf x))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hf x))
    _ = (((A \ F).card + (F \ A).card : ℕ) : ℝ) * C := by
        simp [Finset.sum_const, nsmul_eq_mul, add_mul, Nat.cast_add]
    _ = ((symmDiff F A).card : ℝ) * C := by
        congr 2
        rw [symmDiff_comm, symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

variable {Γ : Type*} [AddCommGroup Γ]
variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

omit [T2Space Z] in
/-- **Character Følner equidistribution** (Lemma 5.5 ingredient): if $\rho : \Gamma \to Z$ has
dense range in a compact abelian group $Z$ with normalized Haar measure $m$, then along any
Følner sequence $\mathbf{\Phi}$, the Følner average of $\chi \circ \rho$ converges to
$\int_Z \chi\,dm$ for every continuous character $\chi \in \widehat{Z}$. -/
theorem tendsto_folnerAvg_character (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ)
    (χ : PontryaginDual (Multiplicative Z)) :
    Tendsto (fun n : ℕ ↦
      ((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ γ)) : ℂ))
      atTop (𝓝 (∫ z : Z, (χ (Multiplicative.ofAdd z) : ℂ) ∂m)) := by
  classical
  have hint_eq : ∫ z : Z, (χ (Multiplicative.ofAdd z) : ℂ) ∂m =
      if χ = 1 then 1 else 0 := by
    have h1 : ∫ z : Z, (χ (Multiplicative.ofAdd z) : ℂ) ∂m =
        ∫ g : Multiplicative Z, (χ g : ℂ) ∂TauCeti.haarProb (Multiplicative Z) := by
      rw [← addHaar_eq_haarProb_wl m]; rfl
    rw [h1, PontryaginDual.integral_eq_ite]
  rw [hint_eq]
  split_ifs with hχ1
  · subst hχ1
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : ((Φ n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hΦ.1 n).card_pos.ne'
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hpos]
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Z, χ (Multiplicative.ofAdd z₀) ≠ 1 := by
      by_contra! hall
      exact hχ1 (DFunLike.ext _ _ fun g ↦ hall g.toAdd)
    have hopen : IsOpen {z : Z | χ (Multiplicative.ofAdd z) ≠ 1} :=
      isOpen_ne.preimage (map_continuous χ)
    obtain ⟨h, hh_ne⟩ := hρ_dense.exists_mem_open hopen ⟨z₀, hz₀⟩
    let c : ℂ := (χ (Multiplicative.ofAdd (ρ h)) : ℂ)
    have hc_ne : c - 1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hh_ne)
    let S : ℕ → ℂ := fun n ↦
      ((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ γ)) : ℂ)
    have hmul_lim : Tendsto (fun n : ℕ ↦ (c - 1) * S n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) ((isFolnerSeq_iff_finset Φ).mp hΦ |>.2 h)
      have hdiff : (c - 1) * S n = ((Φ n).card : ℂ)⁻¹ *
          ((∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ (γ + h))) : ℂ)) -
           (∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ γ)) : ℂ))) := by
        dsimp only [S, c]
        rw [← mul_assoc, mul_comm ((χ (Multiplicative.ofAdd (ρ h)) : ℂ) - 1), mul_assoc,
          sub_mul, one_mul, Finset.mul_sum]
        congr 1
        refine congrArg (· - _) (Finset.sum_congr rfl fun γ _ ↦ ?_)
        rw [map_add, ofAdd_add, map_mul, Circle.coe_mul, mul_comm]
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      have hbound := norm_sum_sub_sum_image_add_le (Φ n) h
        (fun γ : Γ ↦ (χ (Multiplicative.ofAdd (ρ γ)) : ℂ))
        (fun γ ↦ by rw [Circle.norm_coe])
      rw [mul_one] at hbound
      calc (((Φ n).card : ℝ)⁻¹ * ‖(∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ (γ + h))) : ℂ)) -
              (∑ γ ∈ Φ n, (χ (Multiplicative.ofAdd (ρ γ)) : ℂ))‖)
          ≤ ((Φ n).card : ℝ)⁻¹ * ((symmDiff (Φ n) ((Φ n).image (· + h))).card : ℝ) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (((symmDiff (Φ n) ((Φ n).image (· + h))).card : ℕ) : ℝ) / ((Φ n).card : ℝ) := by
            rw [div_eq_inv_mul]
    simpa [hc_ne] using (tendsto_const_nhds (x := (c - 1)⁻¹)).mul hmul_lim

/-- **Complex continuous Følner equidistribution**: for every $\psi \in C(Z, \mathbb{C})$,
$\lim_{n \to \infty} |\Phi_n|^{-1} \sum_{\gamma \in \Phi_n} \psi(\rho(\gamma)) =
\int_Z \psi\,dm$. -/
theorem tendsto_folnerAvg_continuousMap_complex (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {ρ : Γ →+ Z}
    (hρ_dense : DenseRange ρ) (ψ : C(Z, ℂ)) :
    Tendsto (fun n : ℕ ↦ ((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, ψ (ρ γ))
      atTop (𝓝 (∫ z : Z, ψ z ∂m)) := by
  let _ : T2Space (Multiplicative Z) := ‹T2Space Z›
  let L : ℕ → C(Z, ℂ) →ₗ[ℂ] ℂ := fun n ↦
    { toFun := fun φ ↦ ((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, φ (ρ γ)
      map_add' := fun φ₁ φ₂ ↦ by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c φ ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }
  let I : C(Z, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ z : Z, φ z ∂m
      map_add' := fun φ₁ φ₂ ↦ integral_add
        (φ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (φ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c φ ↦ by
        simp only [ContinuousMap.coe_smul, RingHom.id_apply]
        exact integral_smul c (φ : Z → ℂ) }
  have hL_norm : ∀ (n : ℕ) (φ : C(Z, ℂ)), ‖L n φ‖ ≤ ‖φ‖ := fun n φ ↦ by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.1 n).card_pos
    calc ((Φ n).card : ℝ)⁻¹ * ‖∑ γ ∈ Φ n, φ (ρ γ)‖
        ≤ ((Φ n).card : ℝ)⁻¹ * ∑ _ ∈ Φ n, ‖φ‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ φ.norm_coe_le_norm (ρ γ)))
            (inv_nonneg.mpr hpos.le)
      _ = ‖φ‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hI_norm : ∀ φ : C(Z, ℂ), ‖I φ‖ ≤ ‖φ‖ := fun φ ↦ by
    dsimp only [I, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖∫ z : Z, φ z ∂m‖ ≤ ∫ z : Z, ‖φ z‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, ‖φ‖ ∂m :=
          integral_mono (φ.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
            (integrable_const _) (fun z ↦ φ.norm_coe_le_norm z)
      _ = ‖φ‖ := by simp
  let pullback : C(Multiplicative Z, ℂ) →ₗ[ℂ] C(Z, ℂ) :=
    { toFun := fun f ↦ ⟨fun z ↦ f (Multiplicative.ofAdd z), f.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpull_cont : Continuous pullback :=
    continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {v} hv ↦ (ContinuousMap.dist_lt_iff hε).mpr fun z ↦
        (ContinuousMap.dist_lt_iff hε).mp hv (Multiplicative.ofAdd z)⟩
  let trigSpan : Submodule ℂ C(Z, ℂ) :=
    (Submodule.span ℂ
      (Set.range (PontryaginDual.toContinuousMap (G := Multiplicative Z)))).map pullback
  have htrig_lim : ∀ φ ∈ trigSpan, Tendsto (fun n ↦ L n φ) atTop (𝓝 (I φ)) := by
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction (p := fun f _ ↦ Tendsto (fun n ↦ L n (pullback f)) atTop
      (𝓝 (I (pullback f)))) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨χ, rfl⟩
      have heq : pullback (PontryaginDual.toContinuousMap χ) =
          ⟨fun z : Z ↦ (χ (Multiplicative.ofAdd z) : ℂ),
            continuous_subtype_val.comp (map_continuous χ)⟩ := by
        ext z
        simp [pullback, PontryaginDual.toContinuousMap_apply]
      rw [heq]
      exact tendsto_folnerAvg_character m hΦ hρ_dense χ
    · simp [L, I, pullback]
    · intro f₁ f₂ _ _ h1 h2
      simpa only [map_add] using h1.add h2
    · intro c f₁ _ h1
      simpa only [map_smul] using h1.const_smul c
  have htrig_dense : Dense (trigSpan : Set C(Z, ℂ)) := by
    have hsurj : Function.Surjective pullback := fun φ ↦
      ⟨⟨fun g ↦ φ g.toAdd, φ.continuous⟩, by ext z; rfl⟩
    have hdense₀ : Dense ((Submodule.span ℂ
        (Set.range (PontryaginDual.toContinuousMap (G := Multiplicative Z))) :
        Submodule ℂ C(Multiplicative Z, ℂ)) : Set C(Multiplicative Z, ℂ)) :=
      PontryaginDual.dense_span_toContinuousMap
    rw [Submodule.map_coe]
    exact hsurj.denseRange.dense_image hpull_cont hdense₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨φ, hφ_dist, hφ_mem⟩ := Metric.dense_iff.mp htrig_dense ψ (ε / 3) hε3
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htrig_lim φ hφ_mem) (ε / 3) hε3
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hφ_dist
  rw [dist_eq_norm]
  have h1 : ‖L n ψ - L n φ‖ < ε / 3 := by
    rw [← map_sub]
    exact (hL_norm n (ψ - φ)).trans_lt hφ_dist
  have h2 : ‖L n φ - I φ‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have h3 : ‖I φ - I ψ‖ < ε / 3 := by
    rw [← map_sub, ← neg_sub ψ φ, map_neg, norm_neg]
    exact (hI_norm (ψ - φ)).trans_lt hφ_dist
  have htri1 := norm_add_le (L n ψ - L n φ + (L n φ - I φ)) (I φ - I ψ)
  have htri2 := norm_add_le (L n ψ - L n φ) (L n φ - I φ)
  rw [show (L n ψ - L n φ) + (L n φ - I φ) + (I φ - I ψ) = L n ψ - I ψ by ring] at htri1
  change ‖L n ψ - I ψ‖ < ε
  linarith

/-- **Real continuous Følner equidistribution**: for $\psi \in C(Z, \mathbb{R})$, the Følner
averages of $\psi \circ \rho$ converge to $\int_Z \psi\,dm$. -/
theorem tendsto_folnerAvg_continuousMap (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {ρ : Γ →+ Z}
    (hρ_dense : DenseRange ρ) (ψ : C(Z, ℝ)) :
    Tendsto (fun n : ℕ ↦ ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, ψ (ρ γ))
      atTop (𝓝 (∫ z : Z, ψ z ∂m)) := by
  let ψC : C(Z, ℂ) := ⟨fun z ↦ (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
  have hlimC := tendsto_folnerAvg_continuousMap_complex m hΦ hρ_dense ψC
  have hre : Tendsto (fun n : ℕ ↦
      Complex.re (((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, ψC (ρ γ)))
      atTop (𝓝 (Complex.re (∫ z : Z, ψC z ∂m))) :=
    (Complex.continuous_re.tendsto _).comp hlimC
  have hlim_eq : Complex.re (∫ z : Z, ψC z ∂m) = ∫ z : Z, ψ z ∂m := by
    rw [show (∫ z : Z, ψC z ∂m) = ((∫ z : Z, ψ z ∂m : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re]
  rw [hlim_eq] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [ψC, ContinuousMap.coe_mk]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end FolnerEquidistribution

/-! ### 2. Weak* Density Limits on Compact Abelian Groups (Lemma 5.5) -/

section WeakStarDensity

variable {Γ : Type*} [AddCommGroup Γ]
variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

omit [IsTopologicalAddGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma folnerSetAvg_norm_le (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ)
    (ψ : C(Z, ℝ)) :
    |((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ| ≤ ‖ψ‖ := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rcases (Φ n).eq_empty_or_nonempty with he | hne
  · simp [he, norm_nonneg]
  · have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    calc ((Φ n).card : ℝ)⁻¹ * |∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ|
        ≤ ((Φ n).card : ℝ)⁻¹ * ∑ _ ∈ Φ n, ‖ψ‖ := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun γ _ ↦ ?_)) (inv_nonneg.mpr hpos.le)
          by_cases hγ : γ ∈ A
          · simp [hγ, ← Real.norm_eq_abs, ψ.norm_coe_le_norm]
          · simp [hγ, norm_nonneg]
      _ = ‖ψ‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

omit [IsTopologicalAddGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- The normalized empirical linear functional on $C(Z, \mathbb{R})$ associated to $A \cap \Phi_n$
under $\rho : \Gamma \to Z$: $\psi \mapsto |\Phi_n|^{-1} \sum_{\gamma \in A \cap \Phi_n}
\psi(\rho(\gamma))$ (§5.4, Lemma 5.5). -/
@[expose] def folnerSetFunctional (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) :
    WeakDual ℝ C(Z, ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun ψ ↦ ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ
        map_add' := fun ψ₁ ψ₂ ↦ by
          have hind : ∀ γ : Γ, Set.indicator A (fun x ↦ (ψ₁ + ψ₂) (ρ x)) γ =
              Set.indicator A (fun x ↦ ψ₁ (ρ x)) γ + Set.indicator A (fun x ↦ ψ₂ (ρ x)) γ :=
            fun γ ↦ by by_cases hγ : γ ∈ A <;> simp [hγ]
          simp_rw [hind, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c ψ ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hind : ∀ γ : Γ, Set.indicator A (fun x ↦ c * ψ (ρ x)) γ =
              c * Set.indicator A (fun x ↦ ψ (ρ x)) γ := fun γ ↦ by
            by_cases hγ : γ ∈ A <;> simp [hγ]
          simp_rw [hind, ← Finset.mul_sum]
          ring }
      1
      fun ψ ↦ by simpa [Real.norm_eq_abs] using folnerSetAvg_norm_le Φ A ρ n ψ)

omit [IsTopologicalAddGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] in
@[simp, grind =]
theorem folnerSetFunctional_apply (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ)
    (ψ : C(Z, ℝ)) :
    folnerSetFunctional Φ A ρ n ψ =
      ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ := rfl

omit [IsTopologicalAddGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma folnerSetFunctional_mem_closedBall (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z)
    (n : ℕ) :
    folnerSetFunctional Φ A ρ n ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Z, ℝ)) 1 := by
  rw [Set.mem_preimage]
  refine (mem_closedBall_zero_iff (E := StrongDual ℝ C(Z, ℝ))).mpr ?_
  rw [folnerSetFunctional, StrongDual.toStrongDual_toWeakDual]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [IsTopologicalAddGroup Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma folnerSetFunctional_one (Φ : ℕ → Finset Γ) (A : Set Γ) (ρ : Γ →+ Z) (n : ℕ) :
    folnerSetFunctional Φ A ρ n 1 =
      (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) := by
  classical
  rw [folnerSetFunctional_apply, div_eq_inv_mul]
  congr 1
  have hsum : ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ (1 : C(Z, ℝ)) (ρ x)) γ =
      (((Φ n).filter (· ∈ A)).card : ℝ) := by
    simp [Set.indicator_apply, Finset.sum_boole]
  rw [hsum]
  congr 1
  have hset : (((Φ n).filter (· ∈ A) : Finset Γ) : Set Γ) = A ∩ (Φ n : Set Γ) := by
    ext x
    simp [and_comm]
  rw [← hset, Set.ncard_coe_finset]

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private lemma mapClusterPt_eval_le_lim {α : Type*} {L : WeakDual ℝ C(Z, ℝ)}
    {l : Filter α} {u : α → WeakDual ℝ C(Z, ℝ)} (hL : MapClusterPt L l u)
    (ψ : C(Z, ℝ)) {v : α → ℝ} {b : ℝ} (hle : ∀ i, u i ψ ≤ v i) (hb : Tendsto v l (𝓝 b)) :
    L ψ ≤ b := by
  by_contra! hgt
  let ε : ℝ := (L ψ - b) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcl : MapClusterPt (L ψ) l (fun i ↦ u i ψ) :=
    hL.map (WeakDual.eval_continuous ψ).continuousAt tendsto_map
  have hfreq : ∃ᶠ i in l, u i ψ ∈ Metric.ball (L ψ) ε :=
    hcl.frequently (Metric.ball_mem_nhds _ hε)
  have hev : ∀ᶠ i in l, v i ∈ Metric.ball b ε := hb.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hev).exists
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hi1 hi2
  dsimp only [ε] at hi1 hi2
  linarith [hle i]

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private lemma mapClusterPt_eval_eq_of_tendsto {α : Type*} {L : WeakDual ℝ C(Z, ℝ)}
    {l : Filter α} {u : α → WeakDual ℝ C(Z, ℝ)} (hL : MapClusterPt L l u)
    (ψ : C(Z, ℝ)) {b : ℝ} (hb : Tendsto (fun i ↦ u i ψ) l (𝓝 b)) :
    L ψ = b :=
  le_antisymm (mapClusterPt_eval_le_lim hL ψ (fun _ ↦ le_rfl) hb) <| by
    have h := mapClusterPt_eval_le_lim hL (-ψ) (v := fun i ↦ -(u i ψ))
      (fun i ↦ by simp) hb.neg
    simpa using h

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] in
private lemma mapClusterPt_eval_nonneg {α : Type*} {L : WeakDual ℝ C(Z, ℝ)}
    {l : Filter α} {u : α → WeakDual ℝ C(Z, ℝ)} (hL : MapClusterPt L l u)
    (ψ : C(Z, ℝ)) (h0 : ∀ i, 0 ≤ u i ψ) :
    0 ≤ L ψ := by
  have h := mapClusterPt_eval_le_lim hL (-ψ) (v := fun _ ↦ 0) (fun i ↦ by simpa using h0 i)
    tendsto_const_nhds
  simpa using h

/-- **Lemma 5.5**: let $\mathbf{\Phi}$ be a Følner sequence in $\Gamma$,
$A \subseteq \Gamma$ have convergent $\mathbf{\Phi}$-density $d$, and $\rho : \Gamma \to Z$ have
dense image in the compact Hausdorff abelian group $Z$ with normalized Haar measure $m$. Then
there exist a weak* cluster point $L$ of the empirical functionals
$\psi \mapsto |\Phi_n|^{-1} \sum_{\gamma \in A \cap \Phi_n} \psi(\rho(\gamma))$ and a
measurable function $f : Z \to [0, 1]$ supported in $\overline{\rho(A)}$ with $\int_Z f\,dm = d$
such that $L(\psi) = \int_Z \psi f\,dm$ for every $\psi \in C(Z, \mathbb{R})$. -/
theorem exists_weakStar_density_of_hasFolnerDensity (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ) :
    ∃ (L : WeakDual ℝ C(Z, ℝ)) (f : Z → ℝ),
      MapClusterPt L atTop (folnerSetFunctional Φ A ρ) ∧
      Measurable f ∧
      (∀ z : Z, f z ∈ Set.Icc 0 1) ∧
      (∫ z : Z, f z ∂m = d) ∧
      ({z : Z | 0 < f z} ⊆ closure (ρ '' A)) ∧
      (∀ ψ : C(Z, ℝ), L ψ = ∫ z : Z, ψ z * f z ∂m) := by
  let K : Set (WeakDual ℝ C(Z, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Z, ℝ)) 1
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(Z, ℝ)) 1
  have hmem : ∀ᶠ n in atTop, folnerSetFunctional Φ A ρ n ∈ K :=
    Eventually.of_forall (folnerSetFunctional_mem_closedBall Φ A ρ)
  obtain ⟨L, _, hL⟩ := hK_comp.exists_clusterPt (Filter.tendsto_principal.mpr hmem)
  have hL_nonneg : ∀ ψ : C(Z, ℝ), 0 ≤ ψ → 0 ≤ L ψ := fun ψ hψ ↦
    mapClusterPt_eval_nonneg hL ψ fun n ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun γ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hψ _) _)
  have hL_le_haar : ∀ ψ : C(Z, ℝ), 0 ≤ ψ → L ψ ≤ ∫ z : Z, ψ z ∂m := fun ψ hψ ↦
    mapClusterPt_eval_le_lim hL ψ
      (v := fun n ↦ ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, ψ (ρ γ))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun γ _ ↦ by
          by_cases hγ : γ ∈ A
          · simp [hγ]
          · rw [Set.indicator_of_notMem hγ]; exact hψ (ρ γ))
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (tendsto_folnerAvg_continuousMap m hΦ hρ_dense ψ)
  have hL_one : L 1 = d := mapClusterPt_eval_eq_of_tendsto hL 1
    (hd_lim.congr fun n ↦ (folnerSetFunctional_one Φ A ρ n).symm)
  have hL_vanish : ∀ ψ : C(Z, ℝ), (∀ z ∈ closure (ρ '' A), ψ z = 0) → L ψ = 0 := fun ψ hψ ↦ by
    refine mapClusterPt_eval_eq_of_tendsto hL ψ (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [folnerSetFunctional_apply]
    have hsum0 : ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        by_cases hγ : γ ∈ A
        · rw [Set.indicator_of_mem hγ]
          exact hψ (ρ γ) (subset_closure ⟨γ, hγ, rfl⟩)
        · exact Set.indicator_of_notMem hγ _
    rw [hsum0, mul_zero]
  obtain ⟨ν, hν_reg, hν_int⟩ := LinearMap.exists_regular_integral_eq
    (WeakDual.toStrongDual L).toLinearMap (fun ψ hψ ↦ hL_nonneg ψ hψ)
  have hν_int' : ∀ ψ : C(Z, ℝ), ∫ z : Z, ψ z ∂ν = L ψ := fun ψ ↦ hν_int ψ
  have _ : ν.Regular := hν_reg
  have _ : IsFiniteMeasure ν := ⟨by simp⟩
  have _ : m.Regular := by
    have _ : (TauCeti.haarProb (Multiplicative Z)).Regular := inferInstance
    change (m : Measure (Multiplicative Z)).Regular
    rwa [addHaar_eq_haarProb_wl m]
  have hν_le_m : ν ≤ m := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν S)]
    refine iSup₂_le fun K hKS ↦ iSup_le fun hK ↦ ?_
    refine le_trans ?_ (measure_mono hKS)
    rw [hK.measure_eq_biInf_integral_hasCompactSupport ν,
      hK.measure_eq_biInf_integral_hasCompactSupport m]
    refine iInf_mono fun f ↦ iInf_mono fun hf ↦ iInf_mono fun _ ↦
      iInf_mono fun _ ↦ iInf_mono fun hf0 ↦ ?_
    let ψ : C(Z, ℝ) := ⟨f, hf⟩
    have hψ0 : 0 ≤ ψ := fun z ↦ hf0 z
    exact ENNReal.ofReal_le_ofReal ((hν_int' ψ).trans_le (hL_le_haar ψ hψ0))
  have hν_ac : ν ≪ m := Measure.absolutelyContinuous_of_le hν_le_m
  have hν_compl : ν (closure (ρ '' A))ᶜ = 0 := by
    have hopen : IsOpen (closure (ρ '' A))ᶜ := isClosed_closure.isOpen_compl
    rw [hopen.measurableSet.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKU hK
    have hdisj : Disjoint (closure (ρ '' A)) K :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ hKU hz2 hz1
    obtain ⟨ψ, hψ0, hψ1, hψ_mem⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      hK.isClosed hdisj
    have hψ_int0 : ∫ z : Z, ψ z ∂ν = 0 := (hν_int' ψ).trans (hL_vanish ψ hψ0)
    have hψ_nonneg : 0 ≤ᵐ[ν] ψ := Eventually.of_forall fun z ↦ (hψ_mem z).1
    have hψ_int : Integrable ψ ν :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hK_le : ∫ z in K, ψ z ∂ν ≤ ∫ z : Z, ψ z ∂ν :=
      setIntegral_le_integral hψ_int hψ_nonneg
    have hK_eq : ∫ z in K, ψ z ∂ν = ν.real K := by
      rw [setIntegral_congr_fun hK.measurableSet (fun z hz ↦ show ψ z = (1 : ℝ) from hψ1 hz),
        setIntegral_const, smul_eq_mul, mul_one]
    have hreal0 : ν.real K = 0 := by linarith [measureReal_nonneg (μ := ν) (s := K)]
    exact (measureReal_eq_zero_iff (measure_ne_top ν K)).mp hreal0
  let f₀ : Z → ℝ := fun z ↦ (ν.rnDeriv m z).toReal
  have hf₀_meas : Measurable f₀ := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hrn_le_one : ν.rnDeriv m ≤ᵐ[m] 1 := Measure.rnDeriv_le_one_of_le hν_le_m
  have hf₀_le_one : ∀ᵐ z ∂m, f₀ z ≤ 1 := by
    filter_upwards [hrn_le_one] with z hz
    exact ENNReal.toReal_mono ENNReal.one_ne_top hz
  have hf₀_zero_compl : ∀ᵐ z ∂m, z ∈ (closure (ρ '' A))ᶜ → f₀ z = 0 := by
    have hlint : ∫⁻ z in (closure (ρ '' A))ᶜ, ν.rnDeriv m z ∂m = 0 := by
      rw [Measure.setLIntegral_rnDeriv hν_ac, hν_compl]
    have hae := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν m)).mp hlint
    rw [EventuallyEq, ae_restrict_iff' isClosed_closure.isOpen_compl.measurableSet] at hae
    filter_upwards [hae] with z hz hzU
    simp [f₀, hz hzU]
  classical
  let f : Z → ℝ := fun z ↦ if z ∈ closure (ρ '' A) then max 0 (min 1 (f₀ z)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite isClosed_closure.measurableSet
      (measurable_const.max (measurable_const.min hf₀_meas)) measurable_const
  have hf_Icc : ∀ z : Z, f z ∈ Set.Icc 0 1 := fun z ↦ by
    dsimp only [f]
    split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_supp : {z : Z | 0 < f z} ⊆ closure (ρ '' A) := fun z hz ↦ by
    by_contra hz_not
    have h0 : f z = 0 := by simp [f, hz_not]
    exact lt_irrefl (0 : ℝ) (h0 ▸ hz)
  have hf_ae_f₀ : f =ᵐ[m] f₀ := by
    filter_upwards [hf₀_le_one, hf₀_zero_compl] with z hz1 hzU
    by_cases hzA : z ∈ closure (ρ '' A)
    · have h0 : 0 ≤ f₀ z := ENNReal.toReal_nonneg
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hzA h, min_eq_right hz1,
        max_eq_right h0]
    · simp [f, hzA, hzU hzA]
  have h_int_eq : ∀ ψ : C(Z, ℝ), ∫ z : Z, ψ z * f z ∂m = L ψ := fun ψ ↦ by
    have hrn_nnreal_ae : (fun z ↦ (((ν.rnDeriv m z).toNNReal : ℝ≥0) : ℝ≥0∞)) =ᵐ[m]
        ν.rnDeriv m := by
      filter_upwards [hrn_le_one] with z hz
      exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hz)
    have hwd : m.withDensity (fun z ↦ (((ν.rnDeriv m z).toNNReal : ℝ≥0) : ℝ≥0∞)) = ν := by
      rw [withDensity_congr_ae hrn_nnreal_ae, Measure.withDensity_rnDeriv_eq ν m hν_ac]
    have h1 : ∫ z : Z, ψ z ∂ν = ∫ z : Z, ψ z * f₀ z ∂m := by
      rw [← hwd, integral_withDensity_eq_integral_smul
        (Measure.measurable_rnDeriv ν m).ennreal_toNNReal]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [f₀, NNReal.smul_def, smul_eq_mul, mul_comm, ENNReal.coe_toNNReal_eq_toReal]
    have h2 : ∫ z : Z, ψ z * f z ∂m = ∫ z : Z, ψ z * f₀ z ∂m :=
      integral_congr_ae (hf_ae_f₀.mono fun _ hz ↦ by dsimp only; rw [hz])
    rw [h2, ← h1, hν_int' ψ]
  refine ⟨L, f, hL, hf_meas, hf_Icc, ?_, hf_supp, fun ψ ↦ (h_int_eq ψ).symm⟩
  have h1 := h_int_eq 1
  simpa [hL_one] using h1

/-- **Subsequential Lemma 5.5 (on second-countable compact abelian groups)**:
when $Z$ is second-countable, there is a single strictly increasing subsequence $\sigma : \mathbb{N}
\to \mathbb{N}$ along which $|\Phi_{\sigma(k)}|^{-1} \sum_{\gamma \in A \cap \Phi_{\sigma(k)}}
\psi(\rho(\gamma)) \to \int_Z \psi f\,dm$ for every $\psi \in C(Z, \mathbb{R})$. -/
theorem exists_subseq_tendsto_integral_density [SecondCountableTopology Z]
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) {A : Set Γ} {d : ℝ}
    (hd_lim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 d))
    {ρ : Γ →+ Z} (hρ_dense : DenseRange ρ) :
    ∃ (σ : ℕ → ℕ) (f : Z → ℝ),
      StrictMono σ ∧
      Measurable f ∧
      (∀ z : Z, f z ∈ Set.Icc 0 1) ∧
      (∫ z : Z, f z ∂m = d) ∧
      ({z : Z | 0 < f z} ⊆ closure (ρ '' A)) ∧
      (∀ ψ : C(Z, ℝ),
        Tendsto (fun k : ℕ ↦
          ((Φ (σ k)).card : ℝ)⁻¹ * ∑ γ ∈ Φ (σ k), Set.indicator A (fun x ↦ ψ (ρ x)) γ)
          atTop (𝓝 (∫ z : Z, ψ z * f z ∂m))) := by
  obtain ⟨L, f, hL, hf_meas, hf_Icc, hf_int, hf_supp, hL_int⟩ :=
    exists_weakStar_density_of_hasFolnerDensity m hΦ hd_lim hρ_dense
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq C(Z, ℝ)
  have hfreq : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop,
      ∀ j ∈ Finset.range (k + 1),
        |folnerSetFunctional Φ A ρ n (seq j) - L (seq j)| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let U : Set (WeakDual ℝ C(Z, ℝ)) :=
      ⋂ j ∈ Finset.range (k + 1),
        {M : WeakDual ℝ C(Z, ℝ) | |M (seq j) - L (seq j)| < 1 / ((k : ℝ) + 1)}
    have hU_open : IsOpen U := isOpen_biInter_finset fun j _ ↦
      isOpen_lt ((continuous_abs.comp ((WeakDual.eval_continuous (seq j)).sub continuous_const)))
        continuous_const
    have hL_mem : L ∈ U := Set.mem_iInter₂.mpr fun j _ ↦ by simpa using hpos
    exact (hL.frequently (hU_open.mem_nhds hL_mem)).mono fun n hn j hj ↦ Set.mem_iInter₂.mp hn j hj
  obtain ⟨σ, hσ_mono, hσ_spec⟩ := Filter.extraction_forall_of_frequently hfreq
  have hL_norm : ‖WeakDual.toStrongDual L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    rw [WeakDual.toStrongDual_apply, one_mul, hL_int ψ]
    have hint_ψf : Integrable (fun z : Z ↦ ‖ψ z * f z‖) m :=
      (((ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
        hf_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc z).1]; exact (hf_Icc z).2)).congr
        (Eventually.of_forall fun z ↦ mul_comm _ _)).norm
    calc ‖∫ z : Z, ψ z * f z ∂m‖ ≤ ∫ z : Z, ‖ψ z * f z‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, ‖ψ‖ ∂m := integral_mono hint_ψf (integrable_const _) fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_Icc z).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hf_Icc z).2).trans (ψ.norm_coe_le_norm z)
      _ = ‖ψ‖ := by simp
  refine ⟨σ, f, hσ_mono, hf_meas, hf_Icc, hf_int, hf_supp, fun ψ ↦ ?_⟩
  rw [← hL_int ψ, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj_dist⟩ := Metric.denseRange_iff.mp hseq_dense ψ (ε / 3) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 / ε)
  refine ⟨max j K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |folnerSetFunctional Φ A ρ (σ k) ψ - folnerSetFunctional Φ A ρ (σ k) (seq j)| <
      ε / 3 := by
    have hnorm1 : ‖WeakDual.toStrongDual (folnerSetFunctional Φ A ρ (σ k))‖ ≤ 1 :=
      (mem_closedBall_zero_iff (E := StrongDual ℝ C(Z, ℝ))).mp
        (folnerSetFunctional_mem_closedBall Φ A ρ (σ k))
    rw [show folnerSetFunctional Φ A ρ (σ k) ψ - folnerSetFunctional Φ A ρ (σ k) (seq j) =
        WeakDual.toStrongDual (folnerSetFunctional Φ A ρ (σ k)) (ψ - seq j) from
      by rw [WeakDual.toStrongDual_apply, map_sub], ← Real.norm_eq_abs]
    calc ‖WeakDual.toStrongDual (folnerSetFunctional Φ A ρ (σ k)) (ψ - seq j)‖
        ≤ ‖WeakDual.toStrongDual (folnerSetFunctional Φ A ρ (σ k))‖ * ‖ψ - seq j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ψ - seq j‖ := mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)
      _ = dist ψ (seq j) := by rw [one_mul, ← dist_eq_norm]
      _ < ε / 3 := hj_dist
  have h2 : |folnerSetFunctional Φ A ρ (σ k) (seq j) - L (seq j)| < ε / 3 := by
    have hspec := hσ_spec k j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left j K₀).trans hk)))
    have hk1 : 3 / ε < ((k : ℝ) + 1) := by
      have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right j K₀).trans hk)
      linarith
    exact hspec.trans ((div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hk1]))
  have h3 : |L (seq j) - L ψ| < ε / 3 := by
    rw [show L (seq j) - L ψ = WeakDual.toStrongDual L (seq j - ψ) from
      by rw [WeakDual.toStrongDual_apply, map_sub], ← Real.norm_eq_abs]
    calc ‖WeakDual.toStrongDual L (seq j - ψ)‖
        ≤ ‖WeakDual.toStrongDual L‖ * ‖seq j - ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖seq j - ψ‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
      _ = dist ψ (seq j) := by rw [one_mul, ← dist_eq_norm, dist_comm]
      _ < ε / 3 := hj_dist
  rw [← folnerSetFunctional_apply Φ A ρ (σ k) ψ]
  have h12 := abs_sub_le (folnerSetFunctional Φ A ρ (σ k) ψ)
    (folnerSetFunctional Φ A ρ (σ k) (seq j)) (L ψ)
  have h23 := abs_sub_le (folnerSetFunctional Φ A ρ (σ k) (seq j)) (L (seq j)) (L ψ)
  linarith

omit [IsTopologicalAddGroup Z] [T2Space Z] in
/-- Complex-valued continuous function corollary of `exists_subseq_tendsto_integral_density`
(used in Lemma 5.4). -/
theorem tendsto_integral_density_complex_of_real (m : Measure Z) [IsProbabilityMeasure m]
    {Φ : ℕ → Finset Γ} {A : Set Γ} {ρ : Γ →+ Z} {f : Z → ℝ}
    (hf_meas : Measurable f) (hf_Icc : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hreal : ∀ ψ : C(Z, ℝ),
      Tendsto (fun n : ℕ ↦
        ((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ)
        atTop (𝓝 (∫ z : Z, ψ z * f z ∂m)))
    (ψ : C(Z, ℂ)) :
    Tendsto (fun n : ℕ ↦
      ((Φ n).card : ℂ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ)
      atTop (𝓝 (∫ z : Z, ψ z * (f z : ℂ) ∂m)) := by
  let ψre : C(Z, ℝ) := ⟨fun z ↦ (ψ z).re, Complex.continuous_re.comp ψ.continuous⟩
  let ψim : C(Z, ℝ) := ⟨fun z ↦ (ψ z).im, Complex.continuous_im.comp ψ.continuous⟩
  have hlimC : Tendsto (fun n : ℕ ↦
      Complex.ofReal (((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψre (ρ x)) γ) +
      Complex.I * Complex.ofReal
        (((Φ n).card : ℝ)⁻¹ * ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψim (ρ x)) γ))
      atTop (𝓝 (Complex.ofReal (∫ z : Z, ψre z * f z ∂m) +
        Complex.I * Complex.ofReal (∫ z : Z, ψim z * f z ∂m))) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp (hreal ψre)).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp (hreal ψim)))
  have hint : ∀ g : C(Z, ℝ), Integrable (fun z : Z ↦ g z * f z) m := fun g ↦
    ((g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc z).1]; exact (hf_Icc z).2)).congr
      (Eventually.of_forall fun z ↦ mul_comm _ _)
  have hlim_val : Complex.ofReal (∫ z : Z, ψre z * f z ∂m) +
      Complex.I * Complex.ofReal (∫ z : Z, ψim z * f z ∂m) =
      ∫ z : Z, ψ z * (f z : ℂ) ∂m := by
    have hre : Complex.ofReal (∫ z : Z, ψre z * f z ∂m) =
        ∫ z : Z, ((ψre z * f z : ℝ) : ℂ) ∂m := integral_ofReal.symm
    have him : Complex.ofReal (∫ z : Z, ψim z * f z ∂m) =
        ∫ z : Z, ((ψim z * f z : ℝ) : ℂ) ∂m := integral_ofReal.symm
    calc Complex.ofReal (∫ z : Z, ψre z * f z ∂m) +
          Complex.I * Complex.ofReal (∫ z : Z, ψim z * f z ∂m)
        = (∫ z : Z, ((ψre z * f z : ℝ) : ℂ) ∂m) +
            ∫ z : Z, Complex.I * ((ψim z * f z : ℝ) : ℂ) ∂m := by
          rw [hre, him, ← integral_const_mul]
      _ = ∫ z : Z, (((ψre z * f z : ℝ) : ℂ) + Complex.I * ((ψim z * f z : ℝ) : ℂ)) ∂m :=
          (integral_add (hint ψre).ofReal ((hint ψim).ofReal.const_mul Complex.I)).symm
      _ = ∫ z : Z, ψ z * (f z : ℂ) ∂m :=
          integral_congr_ae (Eventually.of_forall fun z ↦ by apply Complex.ext <;> simp [ψre, ψim])
  rw [hlim_val] at hlimC
  refine hlimC.congr fun n ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hre : (∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ).re =
        ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψre (ρ x)) γ := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by by_cases hγ : γ ∈ A <;> simp [hγ, ψre]
    rw [hre]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add]
    have him : (∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψ (ρ x)) γ).im =
        ∑ γ ∈ Φ n, Set.indicator A (fun x ↦ ψim (ρ x)) γ := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by by_cases hγ : γ ∈ A <;> simp [hγ, ψim]
    rw [him]; ring

end WeakStarDensity

/-! ### 3. Hilbert-Space Følner Mean Ergodic Theorem -/

section FolnerMeanErgodic

/-- **Hilbert-space Følner Mean Ergodic Theorem**: for any unitary representation $U$ of an
abelian group $\Gamma$ on a complex Hilbert space $H$, any Følner sequence $\mathbf{\Psi}$ of
$\Gamma$, and any $y \in H$, the Følner averages $|\Psi_m|^{-1} \sum_{\gamma \in \Psi_m}
U_\gamma y$ converge in norm to a $U$-invariant vector $p \in H$. -/
theorem tendsto_folnerAvg_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Γ : Type*} [AddCommGroup Γ]
    (U : Multiplicative Γ →* (H →ₗᵢ[ℂ] H))
    {Ψ : ℕ → Finset Γ} (hΨ : IsFolnerSeq Ψ) (y : H) :
    ∃ p : H, (∀ γ : Γ, U (Multiplicative.ofAdd γ) p = p) ∧
      Tendsto (fun m : ℕ ↦ ((Ψ m).card : ℝ)⁻¹ • ∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) y)
        atTop (𝓝 p) := by
  classical
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let orbit : Set H := Set.range fun γ : Γ ↦ U (Multiplicative.ofAdd γ) y
  let C : Set H := closure (convexHull ℝ orbit)
  have hy_mem_hull : y ∈ convexHull ℝ orbit := subset_convexHull ℝ orbit ⟨0, by simp⟩
  have hC_ne : C.Nonempty := ⟨y, subset_closure hy_mem_hull⟩
  have hC_comp : IsComplete C := isClosed_closure.isComplete
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ orbit).closure
  obtain ⟨p, hp_mem, hp_min⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv (0 : H)
  have hp_inner : ∀ w ∈ C, ‖p‖ ^ 2 ≤ ⟪p, w⟫_ℝ := fun w hw ↦ by
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hC_conv hp_mem).mp hp_min w hw
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
    linarith
  have hU_maps_C : ∀ γ : Γ, ∀ w ∈ C, U (Multiplicative.ofAdd γ) w ∈ C := fun γ w hw ↦ by
    let Tγ : H →ₗ[ℝ] H := (U (Multiplicative.ofAdd γ)).toLinearMap.restrictScalars ℝ
    have hT_orbit : Tγ '' orbit ⊆ orbit := by
      rintro _ ⟨_, ⟨γ', rfl⟩, rfl⟩
      refine ⟨γ + γ', ?_⟩
      change U (Multiplicative.ofAdd (γ + γ')) y =
        (U (Multiplicative.ofAdd γ) * U (Multiplicative.ofAdd γ')) y
      rw [ofAdd_add, map_mul]
    have hT_hull : Tγ '' convexHull ℝ orbit ⊆ convexHull ℝ orbit := by
      rw [Tγ.image_convexHull]
      exact convexHull_mono hT_orbit
    exact ((image_closure_subset_closure_image (U (Multiplicative.ofAdd γ)).continuous).trans
      (closure_mono hT_hull)) ⟨w, hw, rfl⟩
  have hp_inv : ∀ γ : Γ, U (Multiplicative.ofAdd γ) p = p := fun γ ↦ by
    let q : H := U (Multiplicative.ofAdd γ) p
    have hq_norm : ‖q‖ = ‖p‖ := (U (Multiplicative.ofAdd γ)).norm_map p
    have hmid_inner := hp_inner _ (hC_conv hp_mem (hU_maps_C γ p hp_mem)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num))
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hmid_inner
    have hpq_inner : ‖p‖ ^ 2 ≤ ⟪p, q⟫_ℝ := by linarith
    have hpara := parallelogram_law_with_norm ℝ p q
    have hsum_sq : ‖p + q‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ⟪p, q⟫_ℝ := by
      rw [norm_add_sq_real, hq_norm]; ring
    rw [hq_norm] at hpara
    have hsub0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hsub0)).symm
  let avg : ℕ → H → H := fun m w ↦
    ((Ψ m).card : ℝ)⁻¹ • ∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) w
  have hshift_zero : ∀ h : Γ,
      Tendsto (fun m : ℕ ↦ avg m (U (Multiplicative.ofAdd h) y - y)) atTop (𝓝 0) := fun h ↦ by
    have hfol : Tendsto (fun m : ℕ ↦
        (((symmDiff (Ψ m) ((Ψ m).image (· + h))).card : ℕ) : ℝ) / ((Ψ m).card : ℝ) * ‖y‖)
        atTop (𝓝 0) := by
      rw [← zero_mul ‖y‖]
      exact (((isFolnerSeq_iff_finset Ψ).mp hΨ).2 h).mul_const ‖y‖
    refine squeeze_zero_norm (fun m ↦ ?_) hfol
    dsimp only [avg]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_eq : ∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) (U (Multiplicative.ofAdd h) y - y) =
        (∑ γ ∈ Ψ m, U (Multiplicative.ofAdd (γ + h)) y) -
        (∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_sub, ofAdd_add, map_mul]; rfl
    rw [hsum_eq]
    have hbound := norm_sum_sub_sum_image_add_le (Ψ m) h
      (fun γ : Γ ↦ U (Multiplicative.ofAdd γ) y)
      (fun γ ↦ ((U (Multiplicative.ofAdd γ)).norm_map y).le)
    calc ((Ψ m).card : ℝ)⁻¹ * ‖(∑ γ ∈ Ψ m, U (Multiplicative.ofAdd (γ + h)) y) -
            (∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) y)‖
        ≤ ((Ψ m).card : ℝ)⁻¹ * (((symmDiff (Ψ m) ((Ψ m).image (· + h))).card : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((((symmDiff (Ψ m) ((Ψ m).image (· + h))).card : ℕ) : ℝ) / ((Ψ m).card : ℝ)) * ‖y‖ := by
          rw [div_eq_inv_mul, mul_assoc]
  let V : Set H := {w : H | Tendsto (fun m : ℕ ↦ avg m (w - y)) atTop (𝓝 0)}
  have hV_conv : Convex ℝ V := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change Tendsto (fun m : ℕ ↦ avg m ((a • w₁ + b • w₂) - y)) atTop (𝓝 0)
    have hcomb : (a • w₁ + b • w₂) - y = a • (w₁ - y) + b • (w₂ - y) := by
      calc (a • w₁ + b • w₂) - y = (a • w₁ + b • w₂) - (a + b) • y := by rw [hab, one_smul]
        _ = a • (w₁ - y) + b • (w₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    have havg_comb : ∀ m : ℕ, avg m ((a • w₁ + b • w₂) - y) =
        a • avg m (w₁ - y) + b • avg m (w₂ - y) := fun m ↦ by
      rw [hcomb]; dsimp only [avg]
      have hterm : ∀ γ : Γ, U (Multiplicative.ofAdd γ) (a • (w₁ - y) + b • (w₂ - y)) =
          a • U (Multiplicative.ofAdd γ) (w₁ - y) + b • U (Multiplicative.ofAdd γ) (w₂ - y) :=
        fun γ ↦ by
          rw [map_add, RCLike.real_smul_eq_coe_smul (K := ℂ) a,
            RCLike.real_smul_eq_coe_smul (K := ℂ) b, map_smul, map_smul,
            ← RCLike.real_smul_eq_coe_smul (K := ℂ) a, ← RCLike.real_smul_eq_coe_smul (K := ℂ) b]
      simp_rw [hterm, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum,
        smul_comm ((Ψ m).card : ℝ)⁻¹]
    simp_rw [havg_comb]
    simpa using (hw₁.const_smul a).add (hw₂.const_smul b)
  have hhull_sub_V : convexHull ℝ orbit ⊆ V :=
    convexHull_min (by rintro _ ⟨h, rfl⟩; exact hshift_zero h) hV_conv
  have havg_norm_le : ∀ (m : ℕ) (v : H), ‖avg m v‖ ≤ ‖v‖ := fun m v ↦ by
    dsimp only [avg]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpos : (0 : ℝ) < ((Ψ m).card : ℝ) := Nat.cast_pos.mpr (hΨ.1 m).card_pos
    calc ((Ψ m).card : ℝ)⁻¹ * ‖∑ γ ∈ Ψ m, U (Multiplicative.ofAdd γ) v‖
        ≤ ((Ψ m).card : ℝ)⁻¹ * ∑ _ ∈ Ψ m, ‖v‖ := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦
            ((U (Multiplicative.ofAdd γ)).norm_map v).le)) (inv_nonneg.mpr hpos.le)
      _ = ‖v‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨p, hp_inv, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨w, hw_hull, hw_dist⟩ := Metric.mem_closure_iff.mp hp_mem (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hhull_sub_V hw_hull) (ε / 2) (by positivity)
  refine ⟨M, fun m hm ↦ ?_⟩
  have havg_p : avg m p = p := by
    dsimp only [avg]
    have hpos : ((Ψ m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hΨ.1 m).card_pos.ne'
    simp_rw [hp_inv]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hsub_eq : avg m y - avg m p = -avg m (w - y) + avg m (w - p) := by
    dsimp only [avg]
    rw [← smul_neg, ← smul_sub, ← smul_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← map_sub, ← map_neg, ← map_add]
    congr 1
    abel
  rw [dist_eq_norm, ← havg_p, hsub_eq]
  have h1 : ‖-avg m (w - y)‖ < ε / 2 := by
    rw [norm_neg]; simpa [dist_eq_norm] using hM m hm
  have h2 : ‖avg m (w - p)‖ < ε / 2 :=
    (havg_norm_le m (w - p)).trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hw_dist)
  exact (norm_add_le _ _).trans_lt (by linarith)

end FolnerMeanErgodic

/-! ### 4. Spectral Vanishing Orthogonal to Kronecker and Følner van der Corput Lemma -/

section SpectralVanishingAndVdC

/-- Translation by a group element preserves a `VAddInvariantMeasure`. -/
theorem measurePreserving_vadd_const {Γ X : Type*} [VAdd Γ X] [MeasurableSpace X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] (γ : Γ) :
    MeasurePreserving (fun x : X ↦ γ +ᵥ x) μ μ where
  measurable := measurable_const_vadd γ
  map_eq := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (measurable_const_vadd γ) hs]
    exact VAddInvariantMeasure.measure_preimage_vadd γ hs

/-- The unitary Koopman operator $U_\gamma : L^2(\mu; \mathbb{C}) \to_{\mathrm{li}} L^2(\mu;
\mathbb{C})$ induced by $x \mapsto \gamma +ᵥ x$ for a measure-preserving additive action of
$\Gamma$ on $(X, \mu)$. -/
@[expose] def koopmanVAdd {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] (γ : Γ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ γ +ᵥ x) (measurePreserving_vadd_const μ γ)

/-- Definitional unfolding of `koopmanVAdd`. -/
theorem koopmanVAdd_def {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] (γ : Γ) :
    koopmanVAdd μ γ =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ γ +ᵥ x) (measurePreserving_vadd_const μ γ) := rfl

@[simp, grind =]
theorem koopmanVAdd_apply {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] (γ : Γ)
    (w : Lp ℂ 2 μ) :
    koopmanVAdd μ γ w =
      Lp.compMeasurePreserving (fun x : X ↦ γ +ᵥ x) (measurePreserving_vadd_const μ γ) w := rfl

/-- The Koopman unitary representation `Multiplicative Γ →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)` of an
additive measure-preserving action. -/
@[expose] def koopmanActionHom {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] :
    Multiplicative Γ →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun g := koopmanVAdd μ g.toAdd
  map_one' := LinearIsometry.ext fun w ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving w (measurePreserving_vadd_const μ (0 : Γ))] with
      x hx
    change (koopmanVAdd μ (0 : Γ) w : X → ℂ) x = (w : X → ℂ) x
    rw [koopmanVAdd_apply, hx, Function.comp_apply, zero_vadd]
  map_mul' g₁ g₂ := LinearIsometry.ext fun w ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving w
        (measurePreserving_vadd_const μ (g₁.toAdd + g₂.toAdd)),
      (Lp.coeFn_compMeasurePreserving (koopmanVAdd μ g₂.toAdd w)
        (measurePreserving_vadd_const μ g₁.toAdd)).trans
        ((measurePreserving_vadd_const μ g₁.toAdd).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving w (measurePreserving_vadd_const μ g₂.toAdd)))] with
      x hx1 hx2
    change (koopmanVAdd μ (g₁.toAdd + g₂.toAdd) w : X → ℂ) x =
      (koopmanVAdd μ g₁.toAdd (koopmanVAdd μ g₂.toAdd w) : X → ℂ) x
    rw [koopmanVAdd_apply, koopmanVAdd_apply, hx1, hx2, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, add_comm g₁.toAdd g₂.toAdd, add_vadd]

@[simp, grind =]
theorem koopmanActionHom_apply {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    (g : Multiplicative Γ) (w : Lp ℂ 2 μ) :
    koopmanActionHom μ g w = koopmanVAdd μ g.toAdd w := rfl

private lemma koopmanVAdd_add {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ]
    (γ₁ γ₂ : Γ) (w : Lp ℂ 2 μ) :
    koopmanVAdd μ (γ₁ + γ₂) w = koopmanVAdd μ γ₁ (koopmanVAdd μ γ₂ w) :=
  DFunLike.congr_fun ((koopmanActionHom μ).map_mul (Multiplicative.ofAdd γ₁)
    (Multiplicative.ofAdd γ₂)) w

private lemma koopmanVAdd_zero {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] (μ : Measure X) [VAddInvariantMeasure Γ X μ] (w : Lp ℂ 2 μ) :
    koopmanVAdd μ (0 : Γ) w = w :=
  DFunLike.congr_fun (koopmanActionHom μ).map_one w

private lemma tendsto_finset_sum_zero {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_star_star_lp_wl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℂ 2 μ) :
    ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]
  simp [RCLike.inner_apply, map_mul]

private lemma compMeasurePreserving_prod_prodMul_wl {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    (u v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (Prod.map T T) (hT.prod hT) (Lp.prodMul u v) =
      Lp.prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (Lp.prodMul u v) (hT.prod hT)).trans
      ((hT.prod hT).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v)),
    Lp.coeFn_prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving T hT v),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (Lp.coeFn_compMeasurePreserving u hT),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (Lp.coeFn_compMeasurePreserving v hT)] with
    z hz1 hz2 hzu hzv
  rw [hz1, hz2, hzu, hzv]; rfl

private lemma compMeasurePreserving_star_wl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving T hT (star v) = star (Lp.compMeasurePreserving T hT v) := by
  apply Lp.ext
  filter_upwards [(Lp.coeFn_compMeasurePreserving (star v) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)),
    (Lp.coeFn_star (Lp.compMeasurePreserving T hT v)).trans
      ((Lp.coeFn_compMeasurePreserving v hT).mono fun _ hx ↦ congrArg star hx)] with x hx1 hx2
  rw [hx1, hx2]; rfl

private lemma exists_common_eigenvector_of_commute
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {ι : Type*} (R : ι → Module.End ℂ V) (hcomm : ∀ i j, Commute (R i) (R j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i : ι, ∃ c : ℂ, R i v = c • v := by
  induction hn : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall_top : ∀ i : ι, ∃ c : ℂ, Module.End.eigenspace (R i) c = ⊤
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hall_top i
      exact ⟨c, Module.End.mem_eigenspace_iff.mp (hc ▸ Submodule.mem_top)⟩
    · push Not at hall_top
      obtain ⟨i₀, hi₀⟩ := hall_top
      obtain ⟨c₀, hc₀_ev⟩ := Module.End.exists_eigenvalue (R i₀)
      let W : Submodule ℂ V := Module.End.eigenspace (R i₀) c₀
      have hW_nt : Nontrivial W :=
        Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hc₀_ev)
      have hW_lt : W < ⊤ := lt_top_iff_ne_top.mpr (hi₀ c₀)
      have hW_finrank : Module.finrank ℂ W < n := hn ▸ Submodule.finrank_lt hW_lt.ne
      have hW_inv : ∀ (i : ι) (x : V), x ∈ W → R i x ∈ W := fun i x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc R i₀ (R i x) = R i (R i₀ x) := DFunLike.congr_fun (hcomm i₀ i) x
          _ = R i (c₀ • x) := by rw [hx]
          _ = c₀ • R i x := map_smul (R i) c₀ x
      let R' : ι → Module.End ℂ W := fun i ↦ (R i).restrict (hW_inv i)
      have hcomm' : ∀ i j, Commute (R' i) (R' j) := fun i j ↦ LinearMap.ext fun ⟨x, hx⟩ ↦
        Subtype.ext (DFunLike.congr_fun (hcomm i j) x)
      obtain ⟨⟨v, hvW⟩, hv_ne, hv_eig⟩ := ih (Module.finrank ℂ W) hW_finrank R' hcomm' rfl
      refine ⟨v, fun h0 ↦ hv_ne (Subtype.ext h0), fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hv_eig i
      exact ⟨c, congrArg Subtype.val hc⟩

/-- **Mean-square spectral vanishing orthogonal to Kronecker** (Lemma 5.4 ingredient): for a
measure-preserving action of a countable abelian group $\Gamma$ on a probability space $(X, \mu)$,
if $w \in L^2(\mu; \mathbb{C})$ is orthogonal to every joint $L^2$-eigenfunction of $\Gamma$, then
$\lim_{m \to \infty} |\Psi_m|^{-1} \sum_{\gamma \in \Psi_m} |\langle U_\gamma w, w \rangle|^2 = 0$
along every Følner sequence $\mathbf{\Psi}$. -/
theorem tendsto_folnerAvg_norm_sq_inner_zero
    {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    {w : Lp ℂ 2 μ}
    (hw_orth : ∀ v : Lp ℂ 2 μ, (∀ γ : Γ, ∃ c : ℂ, koopmanVAdd μ γ v = c • v) → ⟪v, w⟫_ℂ = 0)
    {Ψ : ℕ → Finset Γ} (hΨ : IsFolnerSeq Ψ) :
    Tendsto (fun m : ℕ ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖ ^ 2)
      atTop (𝓝 0) := by
  let diagU : Multiplicative Γ →* (Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ)) :=
    { toFun := fun g ↦ Lp.compMeasurePreservingₗᵢ ℂ
        (Prod.map (fun x : X ↦ g.toAdd +ᵥ x) (fun x : X ↦ g.toAdd +ᵥ x))
        ((measurePreserving_vadd_const μ g.toAdd).prod (measurePreserving_vadd_const μ g.toAdd))
      map_one' := LinearIsometry.ext fun F ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving F
          ((measurePreserving_vadd_const μ (0 : Γ)).prod
            (measurePreserving_vadd_const μ (0 : Γ)))] with z hz
        change (Lp.compMeasurePreserving (Prod.map (fun x : X ↦ (0 : Γ) +ᵥ x)
          (fun x : X ↦ (0 : Γ) +ᵥ x)) _ F : X × X → ℂ) z = (F : X × X → ℂ) z
        rw [hz, Function.comp_apply, Prod.map_apply, zero_vadd, zero_vadd]
      map_mul' := fun g₁ g₂ ↦ LinearIsometry.ext fun F ↦ by
        apply Lp.ext
        let T₁ := Prod.map (fun x : X ↦ g₁.toAdd +ᵥ x) (fun x : X ↦ g₁.toAdd +ᵥ x)
        let T₂ := Prod.map (fun x : X ↦ g₂.toAdd +ᵥ x) (fun x : X ↦ g₂.toAdd +ᵥ x)
        let T₁₂ := Prod.map (fun x : X ↦ (g₁.toAdd + g₂.toAdd) +ᵥ x)
          (fun x : X ↦ (g₁.toAdd + g₂.toAdd) +ᵥ x)
        have hmp₁ := (measurePreserving_vadd_const μ g₁.toAdd).prod
          (measurePreserving_vadd_const μ g₁.toAdd)
        have hmp₂ := (measurePreserving_vadd_const μ g₂.toAdd).prod
          (measurePreserving_vadd_const μ g₂.toAdd)
        have hmp₁₂ := (measurePreserving_vadd_const μ (g₁.toAdd + g₂.toAdd)).prod
          (measurePreserving_vadd_const μ (g₁.toAdd + g₂.toAdd))
        filter_upwards [Lp.coeFn_compMeasurePreserving F hmp₁₂,
          (Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving T₂ hmp₂ F) hmp₁).trans
            (hmp₁.quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving F hmp₂))] with z hz1 hz2
        change (Lp.compMeasurePreserving T₁₂ hmp₁₂ F : X × X → ℂ) z =
          (Lp.compMeasurePreserving T₁ hmp₁ (Lp.compMeasurePreserving T₂ hmp₂ F) : X × X → ℂ) z
        rw [hz1, hz2, Function.comp_apply, Function.comp_apply]
        congr 1
        ext <;> simp [add_comm g₁.toAdd g₂.toAdd, add_vadd] }
  have hdiag_prodMul : ∀ (γ : Γ) (u v : Lp ℂ 2 μ),
      diagU (Multiplicative.ofAdd γ) (Lp.prodMul u v) =
        Lp.prodMul (koopmanVAdd μ γ u) (koopmanVAdd μ γ v) := fun γ u v ↦ by
    dsimp only [diagU, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    exact compMeasurePreserving_prod_prodMul_wl (measurePreserving_vadd_const μ γ) u v
  let K₀ : Lp ℂ 2 (μ.prod μ) := Lp.prodMul w (star w)
  obtain ⟨P, hP_inv, hP_lim⟩ := tendsto_folnerAvg_unitary diagU hΨ K₀
  let TP : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := MeasureTheory.hilbertSchmidtKernelOp P
  have hTP_limC : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun m : ℕ ↦
        Complex.ofReal (((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪u, koopmanVAdd μ γ w⟫_ℂ‖ ^ 2))
        atTop (𝓝 ⟪TP u, u⟫_ℂ) := fun u ↦ by
    have hlim := ((innerSL ℂ (Lp.prodMul u (star u))).continuous.tendsto P).comp hP_lim
    have heq : innerSL ℂ (Lp.prodMul u (star u)) P = ⟪TP u, u⟫_ℂ := by
      simp [TP, MeasureTheory.inner_hilbertSchmidtKernelOp]
    rw [heq] at hlim
    refine hlim.congr fun m ↦ ?_
    change innerSL ℂ (Lp.prodMul u (star u))
      (((Ψ m).card : ℝ)⁻¹ • ∑ γ ∈ Ψ m, diagU (Multiplicative.ofAdd γ) K₀) = _
    have hstar : ∀ x : Γ, koopmanVAdd μ x (star w) = star (koopmanVAdd μ x w) := fun x ↦
      compMeasurePreserving_star_wl (measurePreserving_vadd_const μ x) w
    rw [innerSL_apply_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_sum]
    simp only [K₀, hdiag_prodMul, Lp.inner_prodMul, hstar, inner_star_star_lp_wl, Complex.mul_conj']
    push_cast
    rfl
  have hTP_inner_lim : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun m : ℕ ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪u, koopmanVAdd μ γ w⟫_ℂ‖ ^ 2)
        atTop (𝓝 (Complex.re ⟪TP u, u⟫_ℂ)) := fun u ↦
    ((Complex.continuous_re.tendsto _).comp (hTP_limC u)).congr fun m ↦ Complex.ofReal_re _
  have hTP_real : ∀ u : Lp ℂ 2 μ, conj ⟪TP u, u⟫_ℂ = ⟪TP u, u⟫_ℂ := fun u ↦
    tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (hTP_limC u))
      ((hTP_limC u).congr fun m ↦ by simp only [Function.comp_apply, Complex.conj_ofReal])
  have hTP_symm : (TP : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric :=
    (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr hTP_real
  have hTP_comp : IsCompactOperator TP := MeasureTheory.isCompactOperator_hilbertSchmidtKernelOp P
  have hTP_comm : ∀ (γ : Γ) (u : Lp ℂ 2 μ),
      TP (koopmanVAdd μ γ u) = koopmanVAdd μ γ (TP u) := fun γ u ↦ by
    refine ext_inner_right ℂ fun v ↦ ?_
    have hv_eq : v = koopmanVAdd μ γ (koopmanVAdd μ (-γ) v) := by
      rw [← koopmanVAdd_add, add_neg_cancel, koopmanVAdd_zero]
    have hstar : star (koopmanVAdd μ γ (koopmanVAdd μ (-γ) v)) =
        koopmanVAdd μ γ (star (koopmanVAdd μ (-γ) v)) := by
      rw [koopmanVAdd_apply, koopmanVAdd_apply]
      exact (compMeasurePreserving_star_wl (measurePreserving_vadd_const μ γ) _).symm
    calc ⟪TP (koopmanVAdd μ γ u), v⟫_ℂ
        = ⟪Lp.prodMul (koopmanVAdd μ γ u) (star v), P⟫_ℂ := by
          simp [TP, MeasureTheory.inner_hilbertSchmidtKernelOp]
      _ = ⟪diagU (Multiplicative.ofAdd γ) (Lp.prodMul u (star (koopmanVAdd μ (-γ) v))),
            diagU (Multiplicative.ofAdd γ) P⟫_ℂ := by
          rw [hP_inv γ, hdiag_prodMul]
          congr 2; conv_lhs => rw [hv_eq]
          exact hstar
      _ = ⟪Lp.prodMul u (star (koopmanVAdd μ (-γ) v)), P⟫_ℂ :=
          (diagU (Multiplicative.ofAdd γ)).inner_map_map _ _
      _ = ⟪TP u, koopmanVAdd μ (-γ) v⟫_ℂ := by
          simp [TP, MeasureTheory.inner_hilbertSchmidtKernelOp]
      _ = ⟪koopmanVAdd μ γ (TP u), koopmanVAdd μ γ (koopmanVAdd μ (-γ) v)⟫_ℂ :=
          ((koopmanVAdd μ γ).inner_map_map _ _).symm
      _ = ⟪koopmanVAdd μ γ (TP u), v⟫_ℂ := by rw [← hv_eq]
  have hTP_w0 : Complex.re ⟪TP w, w⟫_ℂ = 0 := by
    by_contra hne
    have hTP_ne : TP ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hex_ev : ¬ ∀ α : ℂ, Module.End.HasEigenvalue (TP : Module.End ℂ (Lp ℂ 2 μ)) α → α = 0 :=
      (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hTP_comp hTP_symm).not.mpr hTP_ne
    push Not at hex_ev
    obtain ⟨α, hα_ev, hα_ne⟩ := hex_ev
    let Eα := Module.End.eigenspace (TP : Module.End ℂ (Lp ℂ 2 μ)) α
    have : FiniteDimensional ℂ Eα :=
      ContinuousLinearMap.finite_dimensional_eigenspace hTP_comp α hα_ne
    have : Nontrivial Eα :=
      Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hα_ev)
    have hEα_inv : ∀ (γ : Γ) (x : Lp ℂ 2 μ), x ∈ Eα → (koopmanVAdd μ γ).toLinearMap x ∈ Eα :=
      fun γ x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        change TP (koopmanVAdd μ γ x) = α • koopmanVAdd μ γ x
        rw [hTP_comm γ x, show TP x = α • x from hx, map_smul]
    let R : Γ → Module.End ℂ Eα := fun γ ↦ (koopmanVAdd μ γ).toLinearMap.restrict (hEα_inv γ)
    have hR_comm : ∀ γ₁ γ₂ : Γ, Commute (R γ₁) (R γ₂) := fun γ₁ γ₂ ↦ LinearMap.ext fun ⟨x, _⟩ ↦ by
      refine Subtype.ext ?_
      change koopmanVAdd μ γ₁ (koopmanVAdd μ γ₂ x) = koopmanVAdd μ γ₂ (koopmanVAdd μ γ₁ x)
      rw [← koopmanVAdd_add, ← koopmanVAdd_add, add_comm]
    obtain ⟨⟨v, hv_Eα⟩, hv_ne_sub, hv_joint⟩ := exists_common_eigenvector_of_commute R hR_comm
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_ne_sub (Subtype.ext h0)
    have hv_orth : ⟪v, w⟫_ℂ = 0 := hw_orth v fun γ ↦ by
      obtain ⟨c, hc⟩ := hv_joint γ
      exact ⟨c, congrArg Subtype.val hc⟩
    have hv_inner0 : ∀ γ : Γ, ⟪v, koopmanVAdd μ γ w⟫_ℂ = 0 := fun γ ↦ by
      obtain ⟨c, hc⟩ := hv_joint (-γ)
      have hc' : koopmanVAdd μ (-γ) v = c • v := congrArg Subtype.val hc
      calc ⟪v, koopmanVAdd μ γ w⟫_ℂ
          = ⟪koopmanVAdd μ (-γ) v, koopmanVAdd μ (-γ) (koopmanVAdd μ γ w)⟫_ℂ :=
            ((koopmanVAdd μ (-γ)).inner_map_map _ _).symm
        _ = ⟪koopmanVAdd μ (-γ) v, w⟫_ℂ := by
            rw [← koopmanVAdd_add, neg_add_cancel, koopmanVAdd_zero]
        _ = conj c * ⟪v, w⟫_ℂ := by rw [hc', inner_smul_left]
        _ = 0 := by rw [hv_orth, mul_zero]
    have hlim_v := hTP_inner_lim v
    simp_rw [hv_inner0, norm_zero, sq, mul_zero, Finset.sum_const_zero, mul_zero] at hlim_v
    have hre_v0 : Complex.re ⟪TP v, v⟫_ℂ = 0 := tendsto_nhds_unique hlim_v tendsto_const_nhds
    have hTPv_eq : ⟪TP v, v⟫_ℂ = 0 := by
      rw [← Complex.conj_eq_iff_re.mp (hTP_real v), hre_v0, Complex.ofReal_zero]
    have hTPv_eig : TP v = α • v := Module.End.mem_eigenspace_iff.mp hv_Eα
    rw [hTPv_eig, inner_smul_left, inner_self_eq_norm_sq_to_K, mul_eq_zero] at hTPv_eq
    rcases hTPv_eq with hconj0 | hnorm0
    · exact hα_ne ((map_eq_zero (starRingEnd ℂ)).mp hconj0)
    · exact hv_ne (by simpa using hnorm0)
  have hlim_w := hTP_inner_lim w
  rw [hTP_w0] at hlim_w
  refine hlim_w.congr fun m ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [norm_inner_symm]

/-- **Mean-absolute spectral vanishing orthogonal to Kronecker**: under the hypotheses of
`tendsto_folnerAvg_norm_sq_inner_zero`,
$\lim_{m \to \infty} |\Psi_m|^{-1} \sum_{\gamma \in \Psi_m} |\langle U_\gamma w, w \rangle| = 0$. -/
theorem tendsto_folnerAvg_abs_inner_zero
    {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    {w : Lp ℂ 2 μ}
    (hw_orth : ∀ v : Lp ℂ 2 μ, (∀ γ : Γ, ∃ c : ℂ, koopmanVAdd μ γ v = c • v) → ⟪v, w⟫_ℂ = 0)
    {Ψ : ℕ → Finset Γ} (hΨ : IsFolnerSeq Ψ) :
    Tendsto (fun m : ℕ ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖)
      atTop (𝓝 0) := by
  have hsq := tendsto_folnerAvg_norm_sq_inner_zero hw_orth hΨ
  have hsqrt : Tendsto (fun m : ℕ ↦
      Real.sqrt (((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖ ^ 2))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    rwa [Real.sqrt_zero] at h
  refine squeeze_zero (fun m ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun m ↦ ?_) hsqrt
  have hpos : (0 : ℝ) < ((Ψ m).card : ℝ) := Nat.cast_pos.mpr (hΨ.1 m).card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ψ m) (fun γ ↦ ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖) 1
  simp only [Pi.one_apply, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow]
  calc (((Ψ m).card : ℝ) ^ 2)⁻¹ * (∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖) ^ 2
      ≤ (((Ψ m).card : ℝ) ^ 2)⁻¹ *
          ((∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖ ^ 2) * ((Ψ m).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
    _ = ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ‖⟪koopmanVAdd μ γ w, w⟫_ℂ‖ ^ 2 := by field_simp [hpos.ne']

private lemma exists_finTuple_norm_inner_sub_lt
    {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    {w : Lp ℂ 2 μ}
    (hw_orth : ∀ v : Lp ℂ 2 μ, (∀ γ : Γ, ∃ c : ℂ, koopmanVAdd μ γ v = c • v) → ⟪v, w⟫_ℂ = 0)
    {η : ℝ} (hη : 0 < η) (K : ℕ) :
    ∃ f : Fin K → Γ, ∀ i j : Fin K, i < j →
      ‖⟪koopmanVAdd μ (f j - f i) w, w⟫_ℂ‖ < η := by
  classical
  obtain ⟨Ψ, hΨ⟩ := exists_isFolnerSeq Γ
  let φ : Γ → ℝ := fun δ ↦ ‖⟪koopmanVAdd μ δ w, w⟫_ℂ‖
  have hφ_nonneg : ∀ δ : Γ, 0 ≤ φ δ := fun _ ↦ norm_nonneg _
  have hφ_bdd : ∀ δ : Γ, φ δ ≤ ‖w‖ ^ 2 := fun δ ↦ by
    dsimp only [φ]
    calc ‖⟪koopmanVAdd μ δ w, w⟫_ℂ‖ ≤ ‖koopmanVAdd μ δ w‖ * ‖w‖ := norm_inner_le_norm _ _
      _ = ‖w‖ ^ 2 := by rw [(koopmanVAdd μ δ).norm_map, sq]
  have hφ_shift_zero : ∀ h : Γ,
      Tendsto (fun m : ℕ ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, φ (γ - h)) atTop (𝓝 0) := fun h ↦ by
    have h0 := tendsto_folnerAvg_abs_inner_zero hw_orth hΨ
    have hfol : Tendsto (fun m : ℕ ↦
        (((symmDiff (Ψ m) ((Ψ m).image (· + -h))).card : ℕ) : ℝ) / ((Ψ m).card : ℝ) *
          ‖w‖ ^ 2) atTop (𝓝 0) := by
      rw [← zero_mul (‖w‖ ^ 2)]
      exact (((isFolnerSeq_iff_finset Ψ).mp hΨ).2 (-h)).mul_const (‖w‖ ^ 2)
    have hdiff : Tendsto (fun m : ℕ ↦
        (((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, φ (γ - h)) -
          (((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, φ γ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_) hfol
      rw [← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.norm_eq_abs]
      simp_rw [sub_eq_add_neg]
      exact (mul_le_mul_of_nonneg_left (norm_sum_sub_sum_image_add_le (Ψ m) (-h) φ
        (fun δ ↦ by rw [Real.norm_of_nonneg (hφ_nonneg δ)]; exact hφ_bdd δ))
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by rw [div_eq_inv_mul, mul_assoc])
    rw [← add_zero (0 : ℝ)]
    refine (hdiff.add h0).congr fun m ↦ ?_
    dsimp only [φ]; ring
  induction K with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    have hsum_lim : Tendsto (fun m : ℕ ↦
        ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, ∑ i : Fin k, φ (γ - f i)) atTop (𝓝 0) := by
      have h1 := tendsto_finset_sum_zero (Finset.univ : Finset (Fin k))
        (fun i m ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ γ ∈ Ψ m, φ (γ - f i))
        (fun i _ ↦ hφ_shift_zero (f i))
      refine h1.congr fun m ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsum_lim η hη
    have hm := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hφ_nonneg _)),
      inv_mul_lt_iff₀ (Nat.cast_pos.mpr (hΨ.1 M₀).card_pos)] at hm
    have hex_γ : ∃ γ ∈ Ψ M₀, ∑ i : Fin k, φ (γ - f i) < η := by
      by_contra! hall
      have hge : ((Ψ M₀).card : ℝ) * η ≤ ∑ γ ∈ Ψ M₀, ∑ i : Fin k, φ (γ - f i) :=
        (by simp [Finset.sum_const, nsmul_eq_mul] :
          ((Ψ M₀).card : ℝ) * η = ∑ _ ∈ Ψ M₀, η).trans_le (Finset.sum_le_sum hall)
      linarith
    obtain ⟨γ, _, hγ_lt⟩ := hex_γ
    refine ⟨Fin.snoc f γ, fun i j hij ↦ ?_⟩
    cases j using Fin.lastCases with
    | last =>
      let i' : Fin k := ⟨i.val, hij⟩
      rw [show i = i'.castSucc from Fin.ext rfl, Fin.snoc_last, Fin.snoc_castSucc]
      exact (Finset.single_le_sum (fun r _ ↦ hφ_nonneg (γ - f r)) (Finset.mem_univ i')).trans_lt
        hγ_lt
    | cast j' =>
      cases i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
      | cast i' => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hf i' j' hij

/-- **Følner van der Corput vanishing lemma** (Lemma 5.4 ingredient): for a measure-preserving
action of a countable abelian group $\Gamma$ on a probability space $(X, \mu)$, if $w \in L^2(\mu;
\mathbb{C})$ is orthogonal to every joint $L^2$-eigenfunction of $\Gamma$, then for any Følner
sequence $\mathbf{\Phi}$ of $\Gamma$ and any subset $A \subseteq \Gamma$,
$\lim_{n \to \infty} \||\Phi_n|^{-1} \sum_{a \in A \cap \Phi_n} U_a w\|_{L^2(\mu)} = 0$. -/
theorem tendsto_norm_folnerSubsetAvg_zero
    {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    {w : Lp ℂ 2 μ}
    (hw_orth : ∀ v : Lp ℂ 2 μ, (∀ γ : Γ, ∃ c : ℂ, koopmanVAdd μ γ v = c • v) → ⟪v, w⟫_ℂ = 0)
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) (A : Set Γ) :
    Tendsto (fun n : ℕ ↦
      ‖((Φ n).card : ℝ)⁻¹ • ∑ γ ∈ Φ n, Set.indicator A (fun a ↦ koopmanVAdd μ a w) γ‖)
      atTop (𝓝 0) := by
  classical
  let g : Γ → Lp ℂ 2 μ := fun a ↦ Set.indicator A (fun x ↦ koopmanVAdd μ x w) a
  have hg_norm : ∀ a : Γ, ‖g a‖ ≤ ‖w‖ := fun a ↦ by
    dsimp only [g]
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, (koopmanVAdd μ a).norm_map]
    · simp [ha, norm_nonneg]
  let φ : Γ → ℝ := fun δ ↦ ‖⟪koopmanVAdd μ δ w, w⟫_ℂ‖
  have hφ_nonneg : ∀ δ : Γ, 0 ≤ φ δ := fun _ ↦ norm_nonneg _
  have hφ_bdd : ∀ δ : Γ, φ δ ≤ ‖w‖ ^ 2 := fun δ ↦ by
    dsimp only [φ]
    calc ‖⟪koopmanVAdd μ δ w, w⟫_ℂ‖ ≤ ‖koopmanVAdd μ δ w‖ * ‖w‖ := norm_inner_le_norm _ _
      _ = ‖w‖ ^ 2 := by rw [(koopmanVAdd μ δ).norm_map, sq]
  have hφ_neg : ∀ δ : Γ, φ (-δ) = φ δ := fun δ ↦ by
    have heq := ((koopmanVAdd μ δ).inner_map_map (koopmanVAdd μ (-δ) w) w).symm
    rw [← koopmanVAdd_add, add_neg_cancel, koopmanVAdd_zero] at heq
    dsimp only [φ]; rw [heq, norm_inner_symm]
  have hinner_g_le : ∀ a δ : Γ, ‖⟪g a, g (a + δ)⟫_ℂ‖ ≤ φ δ := fun a δ ↦ by
    dsimp only [g]
    by_cases ha : a ∈ A
    · by_cases haδ : a + δ ∈ A
      · simp only [ha, haδ, Set.indicator_of_mem]
        rw [koopmanVAdd_add, (koopmanVAdd μ a).inner_map_map, norm_inner_symm]
      · simp [ha, haδ, hφ_nonneg]
    · simp [ha, hφ_nonneg]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₂ : ℝ := ε ^ 2 / 4
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * ‖w‖ ^ 2 / ε₂)
  let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by dsimp only [K]; omega)
  have hK_diag : ‖w‖ ^ 2 / (K : ℝ) < ε₂ / 2 := by
    have h1 : 2 * ‖w‖ ^ 2 / ε₂ < (K : ℝ) := hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
    rw [div_lt_iff₀ hK_pos]
    linarith [(div_lt_iff₀ hε₂).mp h1]
  obtain ⟨f, hf⟩ := exists_finTuple_norm_inner_sub_lt hw_orth (half_pos hε₂) K
  let S : ℕ → Lp ℂ 2 μ := fun n ↦ ((Φ n).card : ℝ)⁻¹ • ∑ a ∈ Φ n, g a
  let M : ℕ → Lp ℂ 2 μ := fun n ↦
    ((Φ n).card : ℝ)⁻¹ • ∑ a ∈ Φ n, ((K : ℝ)⁻¹ • ∑ i : Fin K, g (a + f i))
  have hM_bound : ∀ n : ℕ, ‖M n‖ ≤ ε / 2 := fun n ↦ by
    have hpt : ∀ a : Γ, ‖(K : ℝ)⁻¹ • ∑ i : Fin K, g (a + f i)‖ ≤ ε / 2 := fun a ↦ by
      have hsq_lt : ‖(K : ℝ)⁻¹ • ∑ i : Fin K, g (a + f i)‖ ^ 2 < ε₂ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK_pos.le), mul_pow, inv_pow]
        have hnorm_inner : ((‖∑ i : Fin K, g (a + f i)‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin K, ∑ j : Fin K, ⟪g (a + f i), g (a + f j)⟫_ℂ := by
          have hself : ⟪∑ i : Fin K, g (a + f i), ∑ i : Fin K, g (a + f i)⟫_ℂ =
              ((‖∑ i : Fin K, g (a + f i)‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
          rw [← hself, sum_inner]; simp_rw [inner_sum]
        have hsum_le : ‖∑ i : Fin K, g (a + f i)‖ ^ 2 ≤
            ∑ i : Fin K, ∑ j : Fin K, φ (f j - f i) := by
          have hre := congrArg Complex.re hnorm_inner
          rw [Complex.ofReal_re] at hre
          rw [hre, Complex.re_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Complex.re_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [show a + f j = (a + f i) + (f j - f i) by abel]
          exact (Complex.re_le_norm _).trans (hinner_g_le (a + f i) (f j - f i))
        have hsplit_sum : ∑ i : Fin K, ∑ j : Fin K, φ (f j - f i) =
            (∑ i : Fin K, φ (f i - f i)) +
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, φ (f j - f i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hdiag_le : ∑ i : Fin K, φ (f i - f i) ≤ (K : ℝ) * ‖w‖ ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ hφ_bdd _).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hoff_lt : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, φ (f j - f i) <
            (K : ℝ) ^ 2 * (ε₂ / 2) := by
          have hterm : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i, φ (f j - f i) < ε₂ / 2 :=
            fun i j hj ↦ by
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hf i j hij
              · exact absurd rfl (Finset.mem_erase.mp hj).1
              · rw [show f j - f i = -(f i - f j) by abel, hφ_neg]; exact hf j i hji
          have hinner_le : ∀ i : Fin K,
              ∑ j ∈ Finset.univ.erase i, φ (f j - f i) ≤ (K : ℝ) * (ε₂ / 2) := fun i ↦
            (Finset.sum_le_sum fun j hj ↦ (hterm i j hj).le).trans
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ by positivity)).trans_eq
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
          obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty_iff.mpr
            (Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)))
          refine (Finset.sum_lt_sum (fun i _ ↦ hinner_le i) ⟨i₀, hi₀, ?_⟩).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq,
              mul_assoc])
          rcases (Finset.univ.erase i₀).eq_empty_or_nonempty with hemp | hne_er
          · rw [hemp, Finset.sum_empty]; positivity
          · exact (Finset.sum_lt_sum_of_nonempty hne_er (hterm i₀)).trans_le
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ by positivity)).trans_eq
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        calc ((K : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin K, g (a + f i)‖ ^ 2
            ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ i : Fin K, ∑ j : Fin K, φ (f j - f i) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))
          _ < ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ‖w‖ ^ 2 + (K : ℝ) ^ 2 * (ε₂ / 2)) := by
              rw [hsplit_sum]
              exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hdiag_le hoff_lt)
                (inv_pos.mpr (sq_pos_of_pos hK_pos))
          _ = ‖w‖ ^ 2 / (K : ℝ) + ε₂ / 2 := by field_simp [hK_pos.ne']
          _ < ε₂ / 2 + ε₂ / 2 := add_lt_add_left hK_diag (ε₂ / 2)
          _ = ε₂ := by ring
      rw [show ε₂ = (ε / 2) ^ 2 by dsimp only [ε₂]; ring] at hsq_lt
      nlinarith [norm_nonneg ((K : ℝ)⁻¹ • ∑ i : Fin K, g (a + f i))]
    dsimp only [M]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.1 n).card_pos
    calc ((Φ n).card : ℝ)⁻¹ * ‖∑ a ∈ Φ n, ((K : ℝ)⁻¹ • ∑ i : Fin K, g (a + f i))‖
        ≤ ((Φ n).card : ℝ)⁻¹ * ∑ _ ∈ Φ n, (ε / 2) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ hpt a)) (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have herr_lim : Tendsto (fun n : ℕ ↦ ‖S n - M n‖) atTop (𝓝 0) := by
    have hfol_sum : Tendsto (fun n : ℕ ↦
        ∑ i : Fin K, ((((symmDiff (Φ n) ((Φ n).image (· + f i))).card : ℕ) : ℝ) /
          ((Φ n).card : ℝ)) * ‖w‖) atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.univ : Finset (Fin K)) _ fun i _ ↦ by
        rw [← zero_mul ‖w‖]
        exact (((isFolnerSeq_iff_finset Φ).mp hΦ).2 (f i)).mul_const ‖w‖
    have hlim_sum := hfol_sum.const_mul (K : ℝ)⁻¹
    rw [mul_zero] at hlim_sum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_sum
    have hdiff_eq : S n - M n = (K : ℝ)⁻¹ • ∑ i : Fin K,
        ((Φ n).card : ℝ)⁻¹ • ((∑ a ∈ Φ n, g a) - (∑ a ∈ Φ n, g (a + f i))) := by
      dsimp only [S, M]
      have h1 : ∑ a ∈ Φ n, g a = (K : ℝ)⁻¹ • ∑ a ∈ Φ n, ∑ _ : Fin K, g a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
      conv_lhs => rw [h1]
      simp_rw [← Finset.smul_sum]
      rw [← smul_sub, ← smul_sub, smul_comm ((Φ n).card : ℝ)⁻¹ (K : ℝ)⁻¹]
      congr 1
      rw [Finset.sum_comm (s := Φ n), Finset.sum_comm (s := Φ n), ← Finset.sum_sub_distrib]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (inv_nonneg.mpr hK_pos.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (norm_sum_sub_sum_image_add_le (Φ n) (f i) g hg_norm)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by rw [div_eq_inv_mul, mul_assoc])
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have herr_lt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at herr_lt
  linarith [hM_bound n, show ‖S n‖ ≤ ‖S n - M n‖ + ‖M n‖ by
    simpa [sub_add_cancel] using norm_add_le (S n - M n) (M n)]

/-- Real-valued bounded measurable specialization of `tendsto_norm_folnerSubsetAvg_zero`
(Section 5.4, Lemma 5.4). -/
theorem tendsto_norm_folnerSubsetAvg_ofReal_zero {Γ X : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] {μ : Measure X}
    [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] {h : X → ℝ}
    (hh : MemLp (fun x ↦ (h x : ℂ)) ⊤ μ) (hh_orth : ∀ v : Lp ℂ 2 μ,
      (∀ γ : Γ, ∃ c : ℂ, koopmanVAdd μ γ v = c • v) →
        ⟪v, (hh.mono_exponent le_top).toLp (fun x ↦ (h x : ℂ))⟫_ℂ = 0)
    {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) (A : Set Γ) :
    Tendsto (fun n : ℕ ↦ ‖((Φ n).card : ℝ)⁻¹ • ∑ γ ∈ Φ n, Set.indicator A
      (fun a ↦ koopmanVAdd μ a ((hh.mono_exponent le_top).toLp (fun x ↦ (h x : ℂ)))) γ‖)
      atTop (𝓝 0) :=
  tendsto_norm_folnerSubsetAvg_zero hh_orth hΦ A

end SpectralVanishingAndVdC
end Papers.arxiv_1608_02111
