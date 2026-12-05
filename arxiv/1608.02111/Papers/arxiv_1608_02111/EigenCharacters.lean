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

public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_1608_02111.Furstenberg

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Sumset Correspondence, Eigencharacters, and Coherent Eigenfunctions

Sumset containment (Lemma 5.2) for countable abelian groups,
countable subgroups of unimodular eigencharacters on second-countable Borel probability
$\Gamma$-spaces, cocycle splitting in $\mathbb{T}$, and selection of strictly multiplicative
coherent families of measurable circle-valued eigenfunctions for Griesmer's *Bohr neighborhoods in
three-fold difference sets* (`arXiv:1608.02111v1`, §§5.2–5.3).

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Lemma 5.2: `lemCorrespondence2`, `exists_ergodic_witness_sumset_threefold`.
- Section 5.2: `eigenCharacters`, `countable_eigenCharacters`, `exists_coherent_eigenfunctions`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_1608_02111

/-! ### 1. Sumset Containment from Ergodic Correspondence (Lemma 5.2) -/

section SumsetCorrespondence

/-- **Sumset containment from ergodic correspondence** (Lemma 5.2, line 332):
if $(X, \mathscr{X}, \mu, T)$ is the ergodic $\Gamma$-system on $X = \overline{\mathcal{O}(1_B)}$
with clopen origin cylinder $D = \{\omega \in X : \omega(0) = 1\}$ from Lemma 5.1 satisfying
$\{\gamma \in \Gamma : \mu(D \cap T^\gamma D) > 0\} \subseteq B - B$, then for every
$A \subseteq \Gamma$,
$\{\gamma \in \Gamma : \mu((A \cdot D) \cap T^\gamma D) > 0\} \subseteq A + B - B$. -/
theorem lemCorrespondence2 {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (A B : Set Γ) (μ : Measure (orbitClosureGroup B))
    [ErgodicVAdd Γ (orbitClosureGroup B) μ]
    (hB : ∀ γ : Γ,
      0 < μ (originCylinderGroup B ∩ ((-γ) +ᵥ ·) ⁻¹' originCylinderGroup B) → γ ∈ B - B) :
    {γ : Γ | 0 < μ (vaddSet (-A) (originCylinderGroup B) ∩
      (γ +ᵥ ·) ⁻¹' originCylinderGroup B)} ⊆ A + B - B := by
  intro γ hγ
  let D : Set (orbitClosureGroup B) := originCylinderGroup B
  have hD_meas : MeasurableSet D := (isClopen_originCylinderGroup B).isOpen.measurableSet
  have hunion : vaddSet (-A) D ∩ (γ +ᵥ ·) ⁻¹' D =
      ⋃ a ∈ A, ((a +ᵥ ·) ⁻¹' D ∩ (γ +ᵥ ·) ⁻¹' D) := by
    rw [vaddSet_eq_biUnion_preimage (-A) D]; ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨by rintro ⟨⟨b, hb, hxb⟩, hxγ⟩; exact ⟨-b, Set.mem_neg.mp hb, by simpa using hxb, hxγ⟩,
      by rintro ⟨a, ha, hxa, hxγ⟩; exact ⟨⟨-a, Set.neg_mem_neg.mpr ha, by simpa using hxa⟩, hxγ⟩⟩
  have hnot_all_null : ¬ ∀ a ∈ A, μ ((a +ᵥ ·) ⁻¹' D ∩ (γ +ᵥ ·) ⁻¹' D) = 0 := fun hall ↦ by
    have hne0 : μ (vaddSet (-A) D ∩ (γ +ᵥ ·) ⁻¹' D) ≠ 0 := hγ.ne'
    rw [hunion] at hne0
    exact hne0 ((measure_biUnion_null_iff A.to_countable).mpr hall)
  push Not at hnot_all_null; obtain ⟨a, haA, ha_pos⟩ := hnot_all_null
  have ha_pos' : 0 < μ ((a +ᵥ ·) ⁻¹' D ∩ (γ +ᵥ ·) ⁻¹' D) := pos_iff_ne_zero.mpr ha_pos
  have hshift : μ (D ∩ ((-(a - γ)) +ᵥ ·) ⁻¹' D) =
      μ ((a +ᵥ ·) ⁻¹' D ∩ (γ +ᵥ ·) ⁻¹' D) := by
    have h1 := measure_inter_preimage_neg_vadd (μ := μ) (-a) (a - γ) hD_meas hD_meas
    rwa [neg_neg, show -((-a) + (a - γ)) = γ by abel] at h1
  obtain ⟨b₁, hb₁, b₂, hb₂, hdiff⟩ := hB (a - γ) (hshift.symm ▸ ha_pos')
  refine ⟨a + b₂, Set.add_mem_add haA hb₂, b₁, hb₁, ?_⟩
  dsimp only at hdiff ⊢
  calc (a + b₂) - b₁ = a - (b₁ - b₂) := by abel
    _ = a - (a - γ) := by rw [hdiff]
    _ = γ := sub_sub_cancel a γ

/-- Combined ergodic Furstenberg correspondence for three-fold sumsets $A + B - B$: for any
subsets $A, B \subseteq \Gamma$ of a countable abelian group $\Gamma$, there exists an ergodic
$\Gamma$-invariant Borel probability measure $\mu$ on $X = \overline{\mathcal{O}(1_B)}$ such that
$\mu(D) = d^*(B)$ and $\{\gamma \in \Gamma : \mu((A \cdot D) \cap T^\gamma D) > 0\} \subseteq
A + B - B$. -/
theorem exists_ergodic_witness_sumset_threefold {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (A B : Set Γ) :
    ∃ μ : Measure (orbitClosureGroup B),
      ErgodicVAdd Γ (orbitClosureGroup B) μ ∧ IsProbabilityMeasure μ ∧
      μ.real (originCylinderGroup B) = upperBanachDensity B ∧
      {γ : Γ | 0 < μ (vaddSet (-A) (originCylinderGroup B) ∩
        (γ +ᵥ ·) ⁻¹' originCylinderGroup B)} ⊆ A + B - B := by
  obtain ⟨μ, herg, hprob, hEq, _, hB⟩ := furstenberg_correspondence_ergodic B
  exact ⟨μ, herg, hprob, hEq, lemCorrespondence2 A B μ hB⟩

end SumsetCorrespondence

/-! ### 2. Unimodular Eigencharacters and Countability -/

section EigenCharacters

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X]

/-- The subgroup of characters $\chi \in \widehat{\Gamma}$ admitting a unimodular measurable
eigenfunction $u : X \to \mathbb{C}$ satisfying $u((-\gamma) +_v x) = \chi(\gamma) u(x)$ for
$\mu$-a.e. $x \in X$ and all $\gamma \in \Gamma$. -/
def eigenCharacters (μ : Measure X) : Subgroup (Multiplicative Γ →* Circle) where
  carrier := {χ : Multiplicative Γ →* Circle |
    ∃ u : X → ℂ, AEStronglyMeasurable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
      ∀ γ : Γ, (fun x ↦ u ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ (χ (Multiplicative.ofAdd γ) : ℂ) * u x}
  one_mem' := ⟨fun _ ↦ 1, aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ norm_one,
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  mul_mem' := by
    rintro χ₁ χ₂ ⟨u₁, hm₁, hn₁, he₁⟩ ⟨u₂, hm₂, hn₂, he₂⟩
    refine ⟨fun x ↦ u₁ x * u₂ x, hm₁.mul hm₂, ?_, fun γ ↦ ?_⟩
    · filter_upwards [hn₁, hn₂] with x h1 h2; rw [norm_mul, h1, h2, mul_one]
    · filter_upwards [he₁ γ, he₂ γ] with x h1 h2
      simp only [MonoidHom.mul_apply, Circle.coe_mul, h1, h2]; ring
  inv_mem' := by
    rintro χ ⟨u, hm, hn, he⟩
    refine ⟨fun x ↦ star (u x), continuous_star.comp_aestronglyMeasurable hm, ?_, fun γ ↦ ?_⟩
    · filter_upwards [hn] with x h1; rw [norm_star, h1]
    · filter_upwards [he γ] with x h1
      simp only [MonoidHom.inv_apply, Circle.coe_inv_eq_conj, h1, star_mul', Complex.star_def]

omit [MeasurableConstVAdd Γ X] in
@[simp, grind =]
theorem mem_eigenCharacters_iff {μ : Measure X} {χ : Multiplicative Γ →* Circle} :
    χ ∈ eigenCharacters Γ μ ↔
      ∃ u : X → ℂ, AEStronglyMeasurable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
        ∀ γ : Γ, (fun x ↦ u ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ (χ (Multiplicative.ofAdd γ) : ℂ) * u x :=
  Iff.rfl

/-- Translation `((-γ) +ᵥ ·)` preserves a `VAddInvariantMeasure`. -/
theorem measurePreserving_neg_vadd (μ : Measure X) [VAddInvariantMeasure Γ X μ] (γ : Γ) :
    MeasurePreserving ((-γ) +ᵥ ·) μ μ :=
  ⟨measurable_const_vadd (-γ), Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (measurable_const_vadd (-γ)) hs]
    exact VAddInvariantMeasure.measure_preimage_vadd (-γ) hs⟩

private lemma inner_eigenfun_eq_zero_of_ne {μ : Measure X} [VAddInvariantMeasure Γ X μ]
    {χ₁ χ₂ : Multiplicative Γ →* Circle} (hne : χ₁ ≠ χ₂)
    {u₁ u₂ : X → ℂ} (hm₁ : AEStronglyMeasurable u₁ μ) (hm₂ : AEStronglyMeasurable u₂ μ)
    (he₁ : ∀ γ : Γ, (fun x ↦ u₁ ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ (χ₁ (Multiplicative.ofAdd γ) : ℂ) * u₁ x)
    (he₂ : ∀ γ : Γ,
      (fun x ↦ u₂ ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ (χ₂ (Multiplicative.ofAdd γ) : ℂ) * u₂ x) :
    ∫ x, star (u₁ x) * u₂ x ∂μ = 0 := by
  obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp hne; let γ : Γ := Multiplicative.toAdd m
  have hγ_ne : (χ₁ (Multiplicative.ofAdd γ) : ℂ) ≠ (χ₂ (Multiplicative.ofAdd γ) : ℂ) :=
    fun h ↦ hm (Subtype.ext h)
  let c : ℂ := star (χ₁ (Multiplicative.ofAdd γ) : ℂ) * (χ₂ (Multiplicative.ofAdd γ) : ℂ)
  have hc_ne : c ≠ 1 := fun hc1 ↦ by
    have hmul := congrArg ((χ₁ (Multiplicative.ofAdd γ) : ℂ) * ·) hc1
    have hunit : (χ₁ (Multiplicative.ofAdd γ) : ℂ) *
        star (χ₁ (Multiplicative.ofAdd γ) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    have hcalc : (χ₁ (Multiplicative.ofAdd γ) : ℂ) * c = (χ₂ (Multiplicative.ofAdd γ) : ℂ) := by
      dsimp only [c]; rw [← mul_assoc, hunit, one_mul]
    rw [hcalc, mul_one] at hmul; exact hγ_ne hmul.symm
  have hmp := measurePreserving_neg_vadd Γ μ γ
  have hprod_meas : AEStronglyMeasurable (fun x ↦ star (u₁ x) * u₂ x) (μ.map ((-γ) +ᵥ ·)) := by
    rw [hmp.map_eq]; exact (continuous_star.comp_aestronglyMeasurable hm₁).mul hm₂
  have hshift : ∫ x, star (u₁ x) * u₂ x ∂μ = c * ∫ x, star (u₁ x) * u₂ x ∂μ := by
    calc ∫ x, star (u₁ x) * u₂ x ∂μ
        = ∫ x, star (u₁ x) * u₂ x ∂(μ.map ((-γ) +ᵥ ·)) := by rw [hmp.map_eq]
      _ = ∫ x, star (u₁ ((-γ) +ᵥ x)) * u₂ ((-γ) +ᵥ x) ∂μ :=
          integral_map hmp.measurable.aemeasurable hprod_meas
      _ = ∫ x, c * (star (u₁ x) * u₂ x) ∂μ := integral_congr_ae (by
          filter_upwards [he₁ γ, he₂ γ] with x h1 h2
          rw [h1, h2, star_mul']; dsimp only [c]; ring)
      _ = c * ∫ x, star (u₁ x) * u₂ x ∂μ := integral_const_mul c _
  have hzero : (1 - c) * ∫ x, star (u₁ x) * u₂ x ∂μ = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc_ne.symm)

/-- On a second-countable Borel probability $\Gamma$-space, the group of unimodular
eigencharacters `eigenCharacters Γ μ` is countable. -/
theorem countable_eigenCharacters [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] :
    Countable (eigenCharacters Γ μ) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  choose u hu_meas hu_norm hu_eig using fun χ : eigenCharacters Γ μ ↦ χ.2
  have hmemLp : ∀ χ : eigenCharacters Γ μ, MemLp (u χ) 2 μ := fun χ ↦
    MemLp.of_bound (hu_meas χ) 1 ((hu_norm χ).mono fun _ h ↦ le_of_eq h)
  let f : eigenCharacters Γ μ → Lp ℂ 2 μ := fun χ ↦ (hmemLp χ).toLp (u χ)
  have hnorm_sq : ∀ χ : eigenCharacters Γ μ, ‖f χ‖ ^ 2 = 1 := fun χ ↦ by
    have hinner : ((‖f χ‖ ^ 2 : ℝ) : ℂ) = ⟪f χ, f χ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hcalc : ⟪f χ, f χ⟫_ℂ = 1 := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(f χ : X → ℂ) x, (f χ : X → ℂ) x⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [(hmemLp χ).coeFn_toLp, hu_norm χ] with x hx1 hx2
        rw [hx1, inner_self_eq_norm_sq_to_K, hx2]; norm_num
      rw [integral_congr_ae hae]; simp
    exact Complex.ofReal_injective (hinner.trans hcalc)
  have horth : ∀ {χ₁ χ₂ : eigenCharacters Γ μ}, χ₁ ≠ χ₂ → ⟪f χ₁, f χ₂⟫_ℂ = 0 := by
    intro χ₁ χ₂ hne
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(f χ₁ : X → ℂ) x, (f χ₂ : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        fun x ↦ star (u χ₁ x) * u χ₂ x := by
      filter_upwards [(hmemLp χ₁).coeFn_toLp, (hmemLp χ₂).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [integral_congr_ae hae]
    exact inner_eigenfun_eq_zero_of_ne Γ (Subtype.coe_ne_coe.mpr hne)
      (hu_meas χ₁) (hu_meas χ₂) (hu_eig χ₁) (hu_eig χ₂)
  have hdist : ∀ {χ₁ χ₂ : eigenCharacters Γ μ}, χ₁ ≠ χ₂ → 1 ≤ dist (f χ₁) (f χ₂) := by
    intro χ₁ χ₂ hne
    rw [dist_eq_norm]
    have hsq : ‖f χ₁ - f χ₂‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), horth hne, map_zero, hnorm_sq χ₁, hnorm_sq χ₂]; ring
    nlinarith [norm_nonneg (f χ₁ - f χ₂)]
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 μ)
  have hex : ∀ χ : eigenCharacters Γ μ, ∃ n : ℕ, dist (f χ) (d n) < 1 / 2 := fun χ ↦ by
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd (f χ) (1 / 2) (by norm_num)
    exact ⟨n, by simpa [dist_comm] using hn⟩
  classical
  let idx : eigenCharacters Γ μ → ℕ := fun χ ↦ Nat.find (hex χ)
  refine Function.Injective.countable (f := idx) fun χ₁ χ₂ hidx ↦ ?_
  by_contra hne
  have h1 : dist (f χ₁) (d (idx χ₁)) < 1 / 2 := Nat.find_spec (hex χ₁)
  have h2 : dist (f χ₂) (d (idx χ₂)) < 1 / 2 := Nat.find_spec (hex χ₂)
  rw [← hidx] at h2
  have htri : dist (f χ₁) (f χ₂) ≤ dist (f χ₁) (d (idx χ₁)) + dist (f χ₂) (d (idx χ₁)) :=
    dist_triangle_right (f χ₁) (f χ₂) (d (idx χ₁))
  linarith [hdist hne]

end EigenCharacters

/-! ### 3. Coherent Unimodular Eigenfunctions via Cocycle Splitting -/

section CoherentEigenfunctions

private lemma exists_measurable_circle_eigenfun {Γ X : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
    {μ : Measure X} [VAddInvariantMeasure Γ X μ] {χ : Multiplicative Γ →* Circle}
    (hχ : χ ∈ eigenCharacters Γ μ) :
    ∃ u₀ : X → Circle, Measurable u₀ ∧
      ∀ γ : Γ, (fun x ↦ u₀ ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ χ (Multiplicative.ofAdd γ) * u₀ x := by
  obtain ⟨u, hm, hn, he⟩ := hχ
  let u' : X → ℂ := hm.mk u
  have hu'_meas : Measurable u' := hm.measurable_mk
  have hu'_ae : u' =ᵐ[μ] u := hm.ae_eq_mk.symm
  let S : Set X := {x : X | ‖u' x‖ = 1}
  have hS_meas : MeasurableSet S :=
    (continuous_norm.measurable.comp hu'_meas) (isClosed_singleton.measurableSet)
  let u₀ : X → Circle := fun x ↦
    if h : ‖u' x‖ = 1 then ⟨u' x, mem_sphere_zero_iff_norm.mpr h⟩ else 1
  have hu₀_coe_eq : (fun x ↦ (u₀ x : ℂ)) = fun x ↦ if x ∈ S then u' x else 1 := by
    ext x; dsimp only [u₀]
    by_cases hx : ‖u' x‖ = 1
    · rw [ite_eq_left (show x ∈ S from hx)]; exact congrArg Subtype.val (dite_eq_left hx)
    · rw [ite_eq_right (show x ∉ S from hx)]; exact congrArg Subtype.val (dite_eq_right hx)
  have hu₀_meas : Measurable u₀ :=
    Measurable.subtype_mk (hu₀_coe_eq ▸ hu'_meas.ite hS_meas measurable_const)
  have hu₀_coe : (fun x ↦ (u₀ x : ℂ)) =ᵐ[μ] u := by
    filter_upwards [hu'_ae, hn] with x hx1 hx2
    have hnorm : ‖u' x‖ = 1 := by rw [hx1]; exact hx2
    rw [congrFun hu₀_coe_eq x, ite_eq_left (show x ∈ S from hnorm)]; exact hx1
  refine ⟨u₀, hu₀_meas, fun γ ↦ ?_⟩
  have hmp := measurePreserving_neg_vadd Γ μ γ
  filter_upwards [he γ, hu₀_coe, hmp.quasiMeasurePreserving.ae_eq_comp hu₀_coe] with x h1 h2 h3
  have h3' : (u₀ ((-γ) +ᵥ x) : ℂ) = u ((-γ) +ᵥ x) := h3
  apply Subtype.ext
  change (u₀ ((-γ) +ᵥ x) : ℂ) = (χ (Multiplicative.ofAdd γ) : ℂ) * (u₀ x : ℂ)
  rw [h3', h1, h2]

/-- An $L^0$ measurable function into a second-countable T2 Borel space that is a.e. invariant
under an ergodic $\Gamma$-action is $\mu$-a.e. constant. -/
theorem ae_eq_const_of_forall_neg_vadd_ae_eq {Γ X Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace X] [AddAction Γ X] {μ : Measure X} [IsProbabilityMeasure μ]
    (herg : ErgodicVAdd Γ X μ)
    [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf_meas : Measurable f)
    (hinv : ∀ γ : Γ, (fun x ↦ f ((-γ) +ᵥ x)) =ᵐ[μ] f) :
    ∃ c : Y, f =ᵐ[μ] fun _ ↦ c := by
  let B : Set (Set Y) := TopologicalSpace.countableBasis Y
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis Y
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis Y
  have hpre_ae : ∀ U ∈ B, (μ (f ⁻¹' U) = 0) ∨ (f ⁻¹' U =ᵐ[μ] Set.univ) := fun U hU ↦ by
    have hU_meas : MeasurableSet (f ⁻¹' U) := (hB_basis.isOpen hU).measurableSet.preimage hf_meas
    have hU_inv : ∀ γ : Γ, ((γ +ᵥ ·) ⁻¹' (f ⁻¹' U)) =ᵐ[μ] (f ⁻¹' U) := fun γ ↦ by
      have heq := hinv (-γ); rw [neg_neg] at heq
      filter_upwards [heq] with x hx
      change f (γ +ᵥ x) ∈ U ↔ f x ∈ U; rw [hx]
    have haec := herg.aeconst_of_forall_preimage_vadd_ae_eq hU_meas hU_inv
    rw [eventuallyEmptyOrUniv_iff'] at haec
    exact haec.imp ae_eq_empty.mp id
  let B₀ : Set (Set Y) := {U : Set Y | U ∈ B ∧ μ (f ⁻¹' U) = 0}
  have hB₀_count : B₀.Countable := hB_count.mono fun _ hU ↦ hU.1
  have hB₀_null : μ (⋃ U ∈ B₀, f ⁻¹' U) = 0 :=
    (measure_biUnion_null_iff hB₀_count).mpr fun _ hU ↦ hU.2
  have hgood_ne : ((⋃ U ∈ B₀, f ⁻¹' U)ᶜ).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have huniv1 : μ Set.univ = 1 := measure_univ
    rw [← hempty, hB₀_null] at huniv1; exact zero_ne_one huniv1
  obtain ⟨x₀, hx₀⟩ := hgood_ne; refine ⟨f x₀, ?_⟩
  have hgood_sub : (⋃ U ∈ B₀, f ⁻¹' U)ᶜ ⊆ {x : X | f x = f x₀} := fun x hx ↦ by
    change f x = f x₀; by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hx₀V₂, hdisj⟩ := t2_separation hne
    obtain ⟨U, hUB, hx₀U, hUV₂⟩ := hB_basis.exists_subset_of_mem_open hx₀V₂ hV₂
    have hU_univ : f ⁻¹' U =ᵐ[μ] Set.univ := (hpre_ae U hUB).resolve_left fun h0 ↦
      hx₀ (Set.mem_iUnion₂.mpr ⟨U, ⟨hUB, h0⟩, hx₀U⟩)
    have hV₁_not_null : μ (f ⁻¹' V₁) ≠ 0 := fun h0 ↦ by
      obtain ⟨W, hWB, hxW, hWV₁⟩ := hB_basis.exists_subset_of_mem_open hxV₁ hV₁
      exact hx (Set.mem_iUnion₂.mpr ⟨W, ⟨hWB, measure_mono_null (Set.preimage_mono hWV₁) h0⟩, hxW⟩)
    have hnonempty : (f ⁻¹' V₁ ∩ f ⁻¹' U).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hV₁_not_null (measure_mono_null (t := (f ⁻¹' U)ᶜ)
        (fun z hz₁ hz₂ ↦ Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hz₁, hz₂⟩)
        (ae_eq_univ.mp hU_univ))
    obtain ⟨y, hy₁, hy₂⟩ := hnonempty
    exact Set.disjoint_left.mp hdisj hy₁ (hUV₂ hy₂)
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun x (hx : f x ≠ f x₀) ↦ by
    by_contra hnot; exact hx (hgood_sub hnot)) hB₀_null

private structure PartialCocycleTriv (Λ : Type*) [CommGroup Λ]
    (ω : Λ → Λ → UnitAddCircle) where
  H : Subgroup Λ
  t : H → UnitAddCircle
  map_mul' : ∀ a b : H, t (a * b) = t a + t b + ω a.1 b.1

private instance instPreorderPartialCocycleTriv {Λ : Type*} [CommGroup Λ]
    (ω : Λ → Λ → UnitAddCircle) : Preorder (PartialCocycleTriv Λ ω) where
  le p₁ p₂ := ∃ hH : p₁.H ≤ p₂.H, ∀ a : p₁.H, p₂.t ⟨a.1, hH a.2⟩ = p₁.t a
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p₁ p₂ p₃ h12 h23 := ⟨h12.1.trans h23.1, fun a ↦
    (h23.2 ⟨a.1, h12.1 a.2⟩).trans (h12.2 a)⟩

private lemma exists_unitAddCircle_nsmul_eq (n : ℕ) (hn : 0 < n) (z : UnitAddCircle) :
    ∃ y : UnitAddCircle, n • y = z := by
  induction z using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨((r / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hn.ne')]

private def cocycleNatPow {Λ : Type*} [CommGroup Λ] (ω : Λ → Λ → UnitAddCircle) (g : Λ) :
    ℕ → UnitAddCircle
  | 0 => -ω 1 1
  | n + 1 => cocycleNatPow ω g n + ω (g ^ n) g

private def cocycleZPow {Λ : Type*} [CommGroup Λ] (ω : Λ → Λ → UnitAddCircle) (g : Λ) :
    ℤ → UnitAddCircle
  | Int.ofNat n => cocycleNatPow ω g n
  | Int.negSucc n =>
      -ω 1 1 - cocycleNatPow ω g (n + 1) - ω (g ^ (Int.negSucc n)) (g ^ (n + 1))

private lemma cocycleZPow_add {Λ : Type*} [CommGroup Λ] (ω : Λ → Λ → UnitAddCircle)
    (hsym : ∀ a b : Λ, ω a b = ω b a)
    (hcoc : ∀ a b c : Λ, ω a b + ω (a * b) c = ω b c + ω a (b * c))
    (g : Λ) (m n : ℤ) :
    cocycleZPow ω g (m + n) =
      cocycleZPow ω g m + cocycleZPow ω g n + ω (g ^ m) (g ^ n) := by
  have hω_one_left : ∀ a : Λ, ω 1 a = ω 1 1 := fun a ↦ by
    have h := hcoc 1 1 a; rw [one_mul, one_mul] at h; exact add_right_cancel h.symm
  let D : ℤ → ℤ → UnitAddCircle := fun a b ↦
    cocycleZPow ω g (a + b) - (cocycleZPow ω g a + cocycleZPow ω g b + ω (g ^ a) (g ^ b))
  have hD_sym : ∀ a b : ℤ, D a b = D b a := fun a b ↦ by
    dsimp only [D]
    rw [add_comm a b, add_comm (cocycleZPow ω g a) (cocycleZPow ω g b), hsym (g ^ a) (g ^ b)]
  have hD_coc : ∀ a b c : ℤ, D a b + D (a + b) c = D b c + D a (b + c) := fun a b c ↦ by
    dsimp only [D]; have hc := hcoc (g ^ a) (g ^ b) (g ^ c)
    rw [← zpow_add, ← zpow_add] at hc
    rw [add_assoc a b c]
    calc (cocycleZPow ω g (a + b) - (cocycleZPow ω g a + cocycleZPow ω g b + ω (g ^ a) (g ^ b))) +
          (cocycleZPow ω g (a + (b + c)) -
            (cocycleZPow ω g (a + b) + cocycleZPow ω g c + ω (g ^ (a + b)) (g ^ c)))
        = (cocycleZPow ω g (a + (b + c)) - cocycleZPow ω g a - cocycleZPow ω g b -
            cocycleZPow ω g c) - (ω (g ^ a) (g ^ b) + ω (g ^ (a + b)) (g ^ c)) := by abel
      _ = (cocycleZPow ω g (a + (b + c)) - cocycleZPow ω g a - cocycleZPow ω g b -
            cocycleZPow ω g c) - (ω (g ^ b) (g ^ c) + ω (g ^ a) (g ^ (b + c))) := by rw [hc]
      _ = (cocycleZPow ω g (b + c) - (cocycleZPow ω g b + cocycleZPow ω g c + ω (g ^ b) (g ^ c))) +
            (cocycleZPow ω g (a + (b + c)) -
              (cocycleZPow ω g a + cocycleZPow ω g (b + c) + ω (g ^ a) (g ^ (b + c)))) := by abel
  have hD_one : ∀ k : ℤ, D k 1 = 0 := fun k ↦ by
    dsimp only [D]
    have h1_val : cocycleZPow ω g 1 = 0 := by
      change cocycleNatPow ω g 1 = 0
      rw [cocycleNatPow, cocycleNatPow, pow_zero, hω_one_left g]; abel
    rw [h1_val, zpow_one]
    cases k with
    | ofNat a =>
      have ha : (Int.ofNat a + 1 : ℤ) = Int.ofNat (a + 1) := rfl
      rw [ha, show cocycleZPow ω g (Int.ofNat (a + 1)) = cocycleNatPow ω g (a + 1) from rfl,
        show cocycleZPow ω g (Int.ofNat a) = cocycleNatPow ω g a from rfl,
        show g ^ Int.ofNat a = g ^ a from zpow_natCast g a, cocycleNatPow]
      abel
    | negSucc a =>
      cases a with
      | zero =>
        rw [show (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 from rfl]
        change cocycleNatPow ω g 0 - ((-ω 1 1 - cocycleNatPow ω g 1 -
          ω (g ^ Int.negSucc 0) (g ^ (1 : ℕ))) + 0 + ω (g ^ Int.negSucc 0) g) = 0
        rw [cocycleNatPow, cocycleNatPow, cocycleNatPow, pow_zero, pow_one, hω_one_left g]; abel
      | succ a =>
        have hs : Int.negSucc (a + 1) + 1 = Int.negSucc a := rfl; rw [hs]
        change (-ω 1 1 - cocycleNatPow ω g (a + 1) - ω (g ^ Int.negSucc a) (g ^ (a + 1))) -
          ((-ω 1 1 - cocycleNatPow ω g (a + 2) - ω (g ^ Int.negSucc (a + 1)) (g ^ (a + 2))) + 0 +
            ω (g ^ Int.negSucc (a + 1)) g) = 0
        have hc := hcoc (g ^ Int.negSucc (a + 1)) g (g ^ (a + 1))
        rw [show g ^ Int.negSucc (a + 1) * g = g ^ Int.negSucc a by
              rw [← zpow_add_one, hs],
            show g * g ^ (a + 1) = g ^ (a + 2) by rw [← pow_succ'],
            hsym g (g ^ (a + 1))] at hc
        have hnat : cocycleNatPow ω g (a + 2) = cocycleNatPow ω g (a + 1) + ω (g ^ (a + 1)) g := rfl
        rw [hnat]
        calc -ω 1 1 - cocycleNatPow ω g (a + 1) - ω (g ^ Int.negSucc a) (g ^ (a + 1)) -
              (-ω 1 1 - (cocycleNatPow ω g (a + 1) + ω (g ^ (a + 1)) g) -
                ω (g ^ Int.negSucc (a + 1)) (g ^ (a + 2)) + 0 + ω (g ^ Int.negSucc (a + 1)) g)
            = (ω (g ^ (a + 1)) g + ω (g ^ Int.negSucc (a + 1)) (g ^ (a + 2))) -
                (ω (g ^ Int.negSucc (a + 1)) g + ω (g ^ Int.negSucc a) (g ^ (a + 1))) := by abel
          _ = 0 := by rw [← hc]; abel
  have hD_step : ∀ a b : ℤ, D (a + 1) b = D a (b + 1) := fun a b ↦ by
    have h := hD_coc a 1 b
    rw [hD_one a, zero_add, hD_sym 1 b, hD_one b, zero_add, add_comm 1 b] at h; exact h
  have hD_zero : ∀ a : ℤ, D a 0 = 0 := fun a ↦ by
    dsimp only [D]; have h0 : cocycleZPow ω g 0 = -ω 1 1 := rfl
    rw [add_zero, h0, zpow_zero, hsym (g ^ a) 1, hω_one_left (g ^ a)]; abel
  have hD_all : ∀ b a : ℤ, D a b = 0 := fun b ↦ by
    induction b using Int.induction_on with
    | zero => exact hD_zero
    | succ b ih => intro a; rw [← hD_step a b]; exact ih (a + 1)
    | pred b ih =>
      intro a; have h1 := hD_step (a - 1) (-(b : ℤ) - 1)
      rw [sub_add_cancel a 1, sub_add_cancel (-(b : ℤ)) 1] at h1; rw [h1]; exact ih (a - 1)
  exact sub_eq_zero.mp (hD_all n m)

private lemma exists_cocycle_splitting_unitAddCircle {Λ : Type*} [CommGroup Λ]
    (ω : Λ → Λ → UnitAddCircle)
    (hsym : ∀ a b : Λ, ω a b = ω b a)
    (hcoc : ∀ a b c : Λ, ω a b + ω (a * b) c = ω b c + ω a (b * c)) :
    ∃ t : Λ → UnitAddCircle, ∀ a b : Λ, t (a * b) = t a + t b + ω a b := by
  have hω_one_left : ∀ a : Λ, ω 1 a = ω 1 1 := fun a ↦ by
    have h := hcoc 1 1 a; rw [one_mul, one_mul] at h; exact add_right_cancel h.symm
  have hω_one_right : ∀ a : Λ, ω a 1 = ω 1 1 := fun a ↦ (hsym a 1).trans (hω_one_left a)
  let p₀ : PartialCocycleTriv Λ ω :=
    { H := ⊥, t := fun _ ↦ -ω 1 1
      map_mul' := fun a b ↦ by rw [Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2]; abel }
  have hzorn : ∀ c : Set (PartialCocycleTriv Λ ω), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p_base, hp_base⟩
    · exact ⟨p₀, fun _ h ↦ False.elim h⟩
    · classical
      let H_sup : Subgroup Λ :=
        { carrier := ⋃ p ∈ c, (p.H : Set Λ)
          one_mem' := Set.mem_iUnion₂.mpr ⟨p_base, hp_base, p_base.H.one_mem⟩
          mul_mem' := by
            rintro x y hx hy
            obtain ⟨p₁, hp₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨p₂, hp₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
            rcases hc.total hp₁ hp₂ with h12 | h21
            · exact Set.mem_iUnion₂.mpr ⟨p₂, hp₂, p₂.H.mul_mem (h12.1 hx₁) hy₂⟩
            · exact Set.mem_iUnion₂.mpr ⟨p₁, hp₁, p₁.H.mul_mem hx₁ (h21.1 hy₂)⟩
          inv_mem' := by
            rintro x hx; obtain ⟨p₁, hp₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨p₁, hp₁, p₁.H.inv_mem hx₁⟩ }
      have hex : ∀ x : H_sup, ∃ p : PartialCocycleTriv Λ ω, p ∈ c ∧ x.1 ∈ p.H := fun x ↦ by
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.2; exact ⟨p, hp, hxp⟩
      let p_sup : PartialCocycleTriv Λ ω :=
        { H := H_sup
          t := fun x ↦ (Classical.choose (hex x)).t ⟨x.1, (Classical.choose_spec (hex x)).2⟩
          map_mul' := fun x y ↦ by
            let p₁ := Classical.choose (hex x); have hp₁ := Classical.choose_spec (hex x)
            let p₂ := Classical.choose (hex y); have hp₂ := Classical.choose_spec (hex y)
            let p₃ := Classical.choose (hex (x * y))
            have hp₃ := Classical.choose_spec (hex (x * y))
            have hcmp : ∀ (q₁ q₂ : PartialCocycleTriv Λ ω) (hq₁ : q₁ ∈ c) (hq₂ : q₂ ∈ c)
                (z : Λ) (hz₁ : z ∈ q₁.H) (hz₂ : z ∈ q₂.H),
                q₁.t ⟨z, hz₁⟩ = q₂.t ⟨z, hz₂⟩ := fun q₁ q₂ hq₁ hq₂ z hz₁ hz₂ ↦ by
              rcases hc.total hq₁ hq₂ with h12 | h21
              · exact (h12.2 ⟨z, hz₁⟩).symm
              · exact h21.2 ⟨z, hz₂⟩
            rcases hc.total hp₁.1 hp₂.1 with h12 | h21
            · rw [hcmp p₃ p₂ hp₃.1 hp₂.1 (x * y).1 hp₃.2 (p₂.H.mul_mem (h12.1 hp₁.2) hp₂.2),
                hcmp p₁ p₂ hp₁.1 hp₂.1 x.1 hp₁.2 (h12.1 hp₁.2)]
              exact p₂.map_mul' ⟨x.1, h12.1 hp₁.2⟩ ⟨y.1, hp₂.2⟩
            · rw [hcmp p₃ p₁ hp₃.1 hp₁.1 (x * y).1 hp₃.2 (p₁.H.mul_mem hp₁.2 (h21.1 hp₂.2)),
                hcmp p₂ p₁ hp₂.1 hp₁.1 y.1 hp₂.2 (h21.1 hp₂.2)]
              exact p₁.map_mul' ⟨x.1, hp₁.2⟩ ⟨y.1, h21.1 hp₂.2⟩ }
      refine ⟨p_sup, fun p hp ↦ ⟨fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩, fun a ↦ ?_⟩⟩
      let q := Classical.choose (hex ⟨a.1, Set.mem_iUnion₂.mpr ⟨p, hp, a.2⟩⟩)
      have hq := Classical.choose_spec (hex ⟨a.1, Set.mem_iUnion₂.mpr ⟨p, hp, a.2⟩⟩)
      dsimp only [p_sup]; rcases hc.total hp hq.1 with hpq | hqp
      · exact hpq.2 a
      · exact (hqp.2 ⟨a.1, hq.2⟩).symm
  obtain ⟨p, hp_max⟩ := zorn_le hzorn
  have hp_one : p.t 1 = -ω 1 1 := by
    have h := p.map_mul' 1 1; rw [mul_one, OneMemClass.coe_one] at h
    calc p.t 1 = (p.t 1 + p.t 1 + ω 1 1) - p.t 1 - ω 1 1 := by abel
      _ = -ω 1 1 := by rw [← h]; abel
  have hp_top : p.H = ⊤ := by
    by_contra hnot_top; rw [Subgroup.eq_top_iff'] at hnot_top; push Not at hnot_top
    obtain ⟨g, hg_not⟩ := hnot_top
    let K : AddSubgroup ℤ :=
      { carrier := {n : ℤ | g ^ n ∈ p.H}
        zero_mem' := by change g ^ (0 : ℤ) ∈ p.H; rw [zpow_zero]; exact p.H.one_mem
        add_mem' := fun hm hn ↦ by change g ^ (_ + _) ∈ p.H; rw [zpow_add]; exact p.H.mul_mem hm hn
        neg_mem' := fun hn ↦ by change g ^ (-_) ∈ p.H; rw [zpow_neg]; exact p.H.inv_mem hn }
    have _ : IsAddCyclic K := AddSubgroup.isAddCyclic K
    obtain ⟨d₀, hd₀⟩ := IsAddCyclic.exists_generator (α := K)
    let d : ℤ := d₀.1; have hd_mem : g ^ d ∈ p.H := d₀.2
    let rhs : UnitAddCircle := p.t ⟨g ^ d, hd_mem⟩ - cocycleZPow ω g d
    have hy₀ : ∃ y₀ : UnitAddCircle, d • y₀ = rhs := by
      rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
      · obtain ⟨y₀, hy₀⟩ :=
          exists_unitAddCircle_nsmul_eq d.natAbs (Int.natAbs_pos.mpr hd_neg.ne) (-rhs)
        refine ⟨y₀, ?_⟩
        have hd_eq : d = -(d.natAbs : ℤ) := by have := Int.ofNat_natAbs_of_nonpos hd_neg.le; omega
        rw [hd_eq, neg_smul, natCast_zsmul, hy₀, neg_neg]
      · refine ⟨0, ?_⟩
        have hsub0 : (⟨g ^ d, hd_mem⟩ : p.H) = 1 :=
          Subtype.ext (by dsimp only; rw [hd_zero, zpow_zero]; rfl)
        dsimp only [rhs]; rw [hsub0, hd_zero, zero_zsmul]
        have hz0 : cocycleZPow ω g 0 = -ω 1 1 := rfl; rw [hz0, hp_one, sub_self]
      · obtain ⟨y₀, hy₀⟩ :=
          exists_unitAddCircle_nsmul_eq d.natAbs (Int.natAbs_pos.mpr hd_pos.ne') rhs
        refine ⟨y₀, ?_⟩
        rw [← Int.ofNat_natAbs_of_nonneg hd_pos.le, natCast_zsmul, hy₀]
    obtain ⟨y₀, hy₀⟩ := hy₀
    let φ : ℤ → UnitAddCircle := fun n ↦ n • y₀ + cocycleZPow ω g n
    have hφ_add : ∀ m n : ℤ, φ (m + n) = φ m + φ n + ω (g ^ m) (g ^ n) := fun m n ↦ by
      dsimp only [φ]; rw [add_zsmul, cocycleZPow_add ω hsym hcoc g m n]; abel
    have hφ_zero : φ 0 = p.t 1 := by
      dsimp only [φ]; have hz0 : cocycleZPow ω g 0 = -ω 1 1 := rfl
      rw [zero_zsmul, zero_add, hz0, hp_one]
    have hφ_d : φ d = p.t ⟨g ^ d, hd_mem⟩ := by dsimp only [φ, rhs] at hy₀ ⊢; rw [hy₀]; abel
    have hφ_zpow : ∀ n : ℤ, (hn : g ^ n ∈ p.H) → φ n = p.t ⟨g ^ n, hn⟩ := by
      intro n hn
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd₀ ⟨n, hn⟩)
      have hn_eq : n = k * d := by
        have hval := congrArg Subtype.val hk
        simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul] at hval; exact hval.symm
      have hφ_mul :
          ∀ r : ℤ, ∀ hr : g ^ (r * d) ∈ p.H, φ (r * d) = p.t ⟨g ^ (r * d), hr⟩ := fun r ↦ by
        induction r using Int.induction_on with
        | zero =>
          intro hr; have hsub : (⟨g ^ ((0 : ℤ) * d), hr⟩ : p.H) = 1 :=
            Subtype.ext (show g ^ ((0 : ℤ) * d) = 1 by simp)
          rw [hsub, zero_mul, hφ_zero]
        | succ r ih =>
          intro hr
          have hmul : ((r : ℤ) + 1) * d = (r : ℤ) * d + d := by ring
          have hr1 : g ^ ((r : ℤ) * d) ∈ p.H := by
            rw [show g ^ ((r : ℤ) * d) = g ^ (((r : ℤ) + 1) * d) * (g ^ d)⁻¹ by
              rw [hmul, zpow_add, mul_inv_cancel_right]]
            exact p.H.mul_mem hr (p.H.inv_mem hd_mem)
          have hsub : (⟨g ^ (((r : ℤ) + 1) * d), hr⟩ : p.H) =
              ⟨g ^ ((r : ℤ) * d), hr1⟩ * ⟨g ^ d, hd_mem⟩ :=
            Subtype.ext (by dsimp only; rw [hmul, zpow_add]; rfl)
          rw [hsub, p.map_mul', ← ih hr1, ← hφ_d, ← hφ_add, hmul]
        | pred r ih =>
          intro hr
          have hmul : (-(r : ℤ)) * d = (-(r : ℤ) - 1) * d + d := by ring
          have hr0 : g ^ ((-(r : ℤ)) * d) ∈ p.H := by
            rw [hmul, zpow_add]; exact p.H.mul_mem hr hd_mem
          have hsub : (⟨g ^ ((-(r : ℤ)) * d), hr0⟩ : p.H) =
              ⟨g ^ ((-(r : ℤ) - 1) * d), hr⟩ * ⟨g ^ d, hd_mem⟩ :=
            Subtype.ext (by dsimp only; rw [hmul, zpow_add]; rfl)
          have hstep := ih hr0; rw [hsub, p.map_mul', ← hφ_d] at hstep
          have hstep2 := hφ_add ((-(r : ℤ) - 1) * d) d
          rw [← hmul] at hstep2; rw [hstep2] at hstep
          exact add_right_cancel (add_right_cancel hstep)
      subst hn_eq; exact hφ_mul k hn
    let H' : Subgroup Λ := p.H ⊔ Subgroup.zpowers g
    have hH'_mem : ∀ x : H', ∃ (h : p.H) (n : ℤ), x.1 = h.1 * g ^ n := fun x ↦ by
      have hx : x.1 ∈ p.H ⊔ Subgroup.zpowers g := x.2; rw [Subgroup.mem_sup] at hx
      obtain ⟨h, hh, z, hz, hxz⟩ := hx; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      exact ⟨⟨h, hh⟩, n, hxz.symm⟩
    have hwell : ∀ (h₁ h₂ : p.H) (n₁ n₂ : ℤ), h₁.1 * g ^ n₁ = h₂.1 * g ^ n₂ →
        p.t h₁ + φ n₁ + ω h₁.1 (g ^ n₁) = p.t h₂ + φ n₂ + ω h₂.1 (g ^ n₂) := by
      intro h₁ h₂ n₁ n₂ heq
      have hgm_eq : g ^ (n₁ - n₂) = h₁.1⁻¹ * h₂.1 := by
        calc g ^ (n₁ - n₂) = h₁.1⁻¹ * (h₁.1 * g ^ n₁) * (g ^ n₂)⁻¹ := by
              rw [zpow_sub, inv_mul_cancel_left]
          _ = h₁.1⁻¹ * (h₂.1 * g ^ n₂) * (g ^ n₂)⁻¹ := by rw [heq]
          _ = h₁.1⁻¹ * h₂.1 := by rw [mul_assoc, mul_inv_cancel_right]
      have hgm : g ^ (n₁ - n₂) ∈ p.H := by rw [hgm_eq]; exact p.H.mul_mem (p.H.inv_mem h₁.2) h₂.2
      have hh₂ : h₂ = h₁ * ⟨g ^ (n₁ - n₂), hgm⟩ := Subtype.ext (by
        change h₂.1 = h₁.1 * g ^ (n₁ - n₂); rw [hgm_eq, mul_inv_cancel_left])
      have hn₁ : n₁ = (n₁ - n₂) + n₂ := (sub_add_cancel n₁ n₂).symm
      have hc := hcoc h₁.1 (g ^ (n₁ - n₂)) (g ^ n₂)
      have hprod1 : h₁.1 * g ^ (n₁ - n₂) = h₂.1 := by rw [hgm_eq, mul_inv_cancel_left]
      have hprod2 : g ^ (n₁ - n₂) * g ^ n₂ = g ^ n₁ := by rw [← zpow_add, ← hn₁]
      rw [hprod1, hprod2] at hc; rw [hh₂, p.map_mul', ← hφ_zpow (n₁ - n₂) hgm]
      have hφn₁ : φ n₁ = φ (n₁ - n₂) + φ n₂ + ω (g ^ (n₁ - n₂)) (g ^ n₂) := by
        calc φ n₁ = φ ((n₁ - n₂) + n₂) := by rw [← hn₁]
          _ = φ (n₁ - n₂) + φ n₂ + ω (g ^ (n₁ - n₂)) (g ^ n₂) := hφ_add (n₁ - n₂) n₂
      rw [hφn₁]
      change p.t h₁ + (φ (n₁ - n₂) + φ n₂ + ω (g ^ (n₁ - n₂)) (g ^ n₂)) + ω h₁.1 (g ^ n₁) =
        p.t h₁ + φ (n₁ - n₂) + ω h₁.1 (g ^ (n₁ - n₂)) + φ n₂ + ω (h₁.1 * g ^ (n₁ - n₂)) (g ^ n₂)
      rw [hprod1]
      calc p.t h₁ + (φ (n₁ - n₂) + φ n₂ + ω (g ^ (n₁ - n₂)) (g ^ n₂)) + ω h₁.1 (g ^ n₁)
          = p.t h₁ + φ (n₁ - n₂) + φ n₂ + (ω (g ^ (n₁ - n₂)) (g ^ n₂) + ω h₁.1 (g ^ n₁)) := by abel
        _ = p.t h₁ + φ (n₁ - n₂) + φ n₂ + (ω h₁.1 (g ^ (n₁ - n₂)) + ω h₂.1 (g ^ n₂)) := by rw [← hc]
        _ = p.t h₁ + φ (n₁ - n₂) + ω h₁.1 (g ^ (n₁ - n₂)) + φ n₂ + ω h₂.1 (g ^ n₂) := by abel
    let p' : PartialCocycleTriv Λ ω :=
      { H := H'
        t := fun x ↦
          let h := Classical.choose (hH'_mem x)
          let n := Classical.choose (Classical.choose_spec (hH'_mem x))
          p.t h + φ n + ω h.1 (g ^ n)
        map_mul' := fun x y ↦ by
          let hx := Classical.choose (hH'_mem x)
          let nx := Classical.choose (Classical.choose_spec (hH'_mem x))
          have hxeq := Classical.choose_spec (Classical.choose_spec (hH'_mem x))
          let hy := Classical.choose (hH'_mem y)
          let ny := Classical.choose (Classical.choose_spec (hH'_mem y))
          have hyeq := Classical.choose_spec (Classical.choose_spec (hH'_mem y))
          let hxy := Classical.choose (hH'_mem (x * y))
          let nxy := Classical.choose (Classical.choose_spec (hH'_mem (x * y)))
          have hxyeq := Classical.choose_spec (Classical.choose_spec (hH'_mem (x * y)))
          have hmul_eq : hxy.1 * g ^ nxy = (hx * hy).1 * g ^ (nx + ny) := by
            rw [← hxyeq, Subgroup.coe_mul, hxeq, hyeq, zpow_add]
            change hx.1 * g ^ nx * (hy.1 * g ^ ny) = hx.1 * hy.1 * (g ^ nx * g ^ ny); ac_rfl
          dsimp only
          rw [hwell hxy (hx * hy) nxy (nx + ny) hmul_eq, p.map_mul', hφ_add]
          have hca := hcoc hx.1 hy.1 (g ^ nx * g ^ ny)
          have hcb := hcoc hy.1 (g ^ nx) (g ^ ny)
          have hcd := hcoc (g ^ nx) hy.1 (g ^ ny)
          have hcc := hcoc hx.1 (g ^ nx) (hy.1 * g ^ ny)
          rw [show hy.1 * (g ^ nx * g ^ ny) = g ^ nx * (hy.1 * g ^ ny) by ac_rfl] at hca
          rw [hsym hy.1 (g ^ nx), mul_comm hy.1 (g ^ nx)] at hcb
          have hω_id : ω hx.1 hy.1 + ω (g ^ nx) (g ^ ny) + ω (hx * hy).1 (g ^ (nx + ny)) =
              ω hx.1 (g ^ nx) + ω hy.1 (g ^ ny) + ω (hx.1 * g ^ nx) (hy.1 * g ^ ny) := by
            change ω hx.1 hy.1 + ω (g ^ nx) (g ^ ny) + ω (hx.1 * hy.1) (g ^ (nx + ny)) = _
            rw [zpow_add]
            calc ω hx.1 hy.1 + ω (g ^ nx) (g ^ ny) + ω (hx.1 * hy.1) (g ^ nx * g ^ ny)
                = (ω hx.1 hy.1 + ω (hx.1 * hy.1) (g ^ nx * g ^ ny)) + ω (g ^ nx) (g ^ ny) := by abel
              _ = ω hx.1 (g ^ nx * (hy.1 * g ^ ny)) +
                    (ω (g ^ nx) (g ^ ny) + ω hy.1 (g ^ nx * g ^ ny)) := by rw [hca]; abel
              _ = ω hx.1 (g ^ nx * (hy.1 * g ^ ny)) +
                    (ω hy.1 (g ^ ny) + ω (g ^ nx) (hy.1 * g ^ ny)) := by rw [← hcb, ← hcd]
              _ = (ω (g ^ nx) (hy.1 * g ^ ny) + ω hx.1 (g ^ nx * (hy.1 * g ^ ny))) +
                    ω hy.1 (g ^ ny) := by abel
              _ = ω hx.1 (g ^ nx) + ω hy.1 (g ^ ny) + ω (hx.1 * g ^ nx) (hy.1 * g ^ ny) := by
                    rw [← hcc]; abel
          calc p.t hx + p.t hy + ω hx.1 hy.1 + (φ nx + φ ny + ω (g ^ nx) (g ^ ny)) +
                  ω (hx * hy).1 (g ^ (nx + ny))
              = p.t hx + p.t hy + φ nx + φ ny +
                  (ω hx.1 hy.1 + ω (g ^ nx) (g ^ ny) + ω (hx * hy).1 (g ^ (nx + ny))) := by abel
            _ = p.t hx + φ nx + ω hx.1 (g ^ nx) + (p.t hy + φ ny + ω hy.1 (g ^ ny)) +
                  ω (hx.1 * g ^ nx) (hy.1 * g ^ ny) := by rw [hω_id]; abel
            _ = p.t hx + φ nx + ω hx.1 (g ^ nx) + (p.t hy + φ ny + ω hy.1 (g ^ ny)) +
                  ω x.1 y.1 := by rw [← hxeq, ← hyeq] }
    have hle : p ≤ p' := by
      refine ⟨le_sup_left, fun a ↦ ?_⟩; dsimp only [p']
      let a' : H' := ⟨a.1, (le_sup_left : p.H ≤ H') a.2⟩
      have heq : (Classical.choose (hH'_mem a')).1 *
          g ^ Classical.choose (Classical.choose_spec (hH'_mem a')) = a.1 * g ^ (0 : ℤ) :=
        (Classical.choose_spec (Classical.choose_spec (hH'_mem a'))).symm.trans (by simp [a'])
      rw [hwell _ a _ 0 heq, hφ_zero, zpow_zero, hω_one_right, hp_one]; abel
    exact hg_not ((hp_max hle).1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers g)))
  refine ⟨fun a ↦ p.t ⟨a, hp_top.symm ▸ Subgroup.mem_top a⟩, fun a b ↦ ?_⟩
  have hmul : (⟨a * b, hp_top.symm ▸ Subgroup.mem_top (a * b)⟩ : p.H) =
      ⟨a, hp_top.symm ▸ Subgroup.mem_top a⟩ * ⟨b, hp_top.symm ▸ Subgroup.mem_top b⟩ := rfl
  change p.t ⟨a * b, hp_top.symm ▸ Subgroup.mem_top (a * b)⟩ =
    p.t ⟨a, hp_top.symm ▸ Subgroup.mem_top a⟩ + p.t ⟨b, hp_top.symm ▸ Subgroup.mem_top b⟩ + ω a b
  rw [hmul, p.map_mul']

/-- **Coherent unimodular eigenfunctions** (§5.2): for an ergodic probability $\Gamma$-system
$(X, \mu)$ on a topological Borel space with continuous shift action, there exists a coherent choice
of measurable eigenfunctions $u_\chi : X \to \mathcal{S}^1$ for all
$\chi \in \mathrm{eigenCharacters}(\Gamma, \mu)$ satisfying
$u_{\chi_1} u_{\chi_2} = u_{\chi_1 \chi_2}$ $\mu$-a.e. and $u_1 = 1$ $\mu$-a.e. -/
theorem exists_coherent_eigenfunctions {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [AddAction Γ X]
    [ContinuousConstVAdd Γ X]
    (μ : Measure X) [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ]
    (herg : ErgodicVAdd Γ X μ) :
    ∃ u : eigenCharacters Γ μ → X → Circle,
      (∀ χ, Measurable (u χ)) ∧
      (∀ χ (γ : Γ), (fun x ↦ u χ ((-γ) +ᵥ x)) =ᵐ[μ] fun x ↦ χ.1 (Multiplicative.ofAdd γ) * u χ x) ∧
      (∀ χ₁ χ₂, (fun x ↦ u χ₁ x * u χ₂ x) =ᵐ[μ] fun x ↦ u (χ₁ * χ₂) x) ∧
      ((fun x ↦ u 1 x) =ᵐ[μ] fun _ ↦ 1) := by
  let Λ := eigenCharacters Γ μ
  choose u₀ hu₀_meas hu₀_eig using fun χ : Λ ↦ exists_measurable_circle_eigenfun (μ := μ) χ.2
  have hc_ex : ∀ χ₁ χ₂ : Λ, ∃ c : Circle,
      (fun x ↦ u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹) =ᵐ[μ] fun _ ↦ c := fun χ₁ χ₂ ↦ by
    refine ae_eq_const_of_forall_neg_vadd_ae_eq herg
      (((hu₀_meas χ₁).mul (hu₀_meas χ₂)).mul (hu₀_meas (χ₁ * χ₂)).inv) fun γ ↦ ?_
    filter_upwards [hu₀_eig χ₁ γ, hu₀_eig χ₂ γ, hu₀_eig (χ₁ * χ₂) γ] with x h1 h2 h3
    rw [h1, h2, h3, Subgroup.coe_mul, MonoidHom.mul_apply, mul_inv, mul_inv]
    calc (χ₁.1 (Multiplicative.ofAdd γ) * u₀ χ₁ x) * (χ₂.1 (Multiplicative.ofAdd γ) * u₀ χ₂ x) *
          ((χ₁.1 (Multiplicative.ofAdd γ))⁻¹ * (χ₂.1 (Multiplicative.ofAdd γ))⁻¹ *
            (u₀ (χ₁ * χ₂) x)⁻¹)
        = (u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹) *
            ((χ₁.1 (Multiplicative.ofAdd γ) * (χ₁.1 (Multiplicative.ofAdd γ))⁻¹) *
            (χ₂.1 (Multiplicative.ofAdd γ) * (χ₂.1 (Multiplicative.ofAdd γ))⁻¹)) := by ac_rfl
      _ = u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹ := by simp
  choose c hc using hc_ex
  have hpoint : ∀ s : Set X, s =ᵐ[μ] Set.univ → ∃ x ∈ s, True := fun s hs ↦ by
    by_contra hempty; push Not at hempty
    have huniv0 : μ Set.univ = 0 :=
      measure_mono_null (t := sᶜ) (fun x _ hxs ↦ hempty x hxs) (ae_eq_univ.mp hs)
    rw [measure_univ] at huniv0; exact one_ne_zero huniv0
  have hcsym : ∀ χ₁ χ₂ : Λ, c χ₁ χ₂ = c χ₂ χ₁ := fun χ₁ χ₂ ↦ by
    have hae : {x : X | u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹ = c χ₁ χ₂ ∧
        u₀ χ₂ x * u₀ χ₁ x * (u₀ (χ₂ * χ₁) x)⁻¹ = c χ₂ χ₁} =ᵐ[μ] Set.univ := by
      rw [ae_eq_univ]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hc χ₁ χ₂) (hc χ₂ χ₁))
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Set.mem_union] at hx ⊢
      exact hx
    obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hpoint _ hae
    rw [← hx1, ← hx2, mul_comm (u₀ χ₁ x) (u₀ χ₂ x), mul_comm χ₁ χ₂]
  have hccoc : ∀ χ₁ χ₂ χ₃ : Λ, c χ₁ χ₂ * c (χ₁ * χ₂) χ₃ = c χ₂ χ₃ * c χ₁ (χ₂ * χ₃) := by
    intro χ₁ χ₂ χ₃
    have hae : {x : X | u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹ = c χ₁ χ₂ ∧
        u₀ (χ₁ * χ₂) x * u₀ χ₃ x * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹ = c (χ₁ * χ₂) χ₃ ∧
        u₀ χ₂ x * u₀ χ₃ x * (u₀ (χ₂ * χ₃) x)⁻¹ = c χ₂ χ₃ ∧
        u₀ χ₁ x * u₀ (χ₂ * χ₃) x * (u₀ (χ₁ * (χ₂ * χ₃)) x)⁻¹ = c χ₁ (χ₂ * χ₃)} =ᵐ[μ]
        Set.univ := by
      rw [ae_eq_univ]
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (hc χ₁ χ₂)
          (measure_union_null (hc (χ₁ * χ₂) χ₃)
            (measure_union_null (hc χ₂ χ₃) (hc χ₁ (χ₂ * χ₃)))))
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Set.mem_union] at hx ⊢
      tauto
    obtain ⟨x, ⟨hx1, hx2, hx3, hx4⟩, _⟩ := hpoint _ hae
    rw [← mul_assoc χ₁ χ₂ χ₃] at hx4
    rw [← hx1, ← hx2, ← hx3, ← hx4]
    calc (u₀ χ₁ x * u₀ χ₂ x * (u₀ (χ₁ * χ₂) x)⁻¹) *
            (u₀ (χ₁ * χ₂) x * u₀ χ₃ x * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹)
        = (u₀ χ₁ x * u₀ χ₂ x) * ((u₀ (χ₁ * χ₂) x)⁻¹ * u₀ (χ₁ * χ₂) x) *
            u₀ χ₃ x * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹ := by ac_rfl
      _ = u₀ χ₁ x * (u₀ χ₂ x * u₀ χ₃ x) * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹ := by
            rw [inv_mul_cancel, mul_one]; ac_rfl
      _ = u₀ χ₁ x * (u₀ χ₂ x * u₀ χ₃ x) *
            ((u₀ (χ₂ * χ₃) x)⁻¹ * u₀ (χ₂ * χ₃) x) * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹ := by
            rw [inv_mul_cancel, mul_one]
      _ = (u₀ χ₂ x * u₀ χ₃ x * (u₀ (χ₂ * χ₃) x)⁻¹) *
            (u₀ χ₁ x * u₀ (χ₂ * χ₃) x * (u₀ (χ₁ * χ₂ * χ₃) x)⁻¹) := by ac_rfl
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have he_add : ∀ x y : UnitAddCircle, e (x + y) = e x * e y := fun x y ↦ by
    simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  have he_symm_mul : ∀ u v : Circle, e.symm (u * v) = e.symm u + e.symm v := fun u v ↦
    e.injective (by rw [e.apply_symm_apply, he_add, e.apply_symm_apply, e.apply_symm_apply])
  let ω : Λ → Λ → UnitAddCircle := fun χ₁ χ₂ ↦ e.symm (c χ₁ χ₂)
  obtain ⟨t, ht⟩ := exists_cocycle_splitting_unitAddCircle ω
    (fun χ₁ χ₂ ↦ by dsimp only [ω]; rw [hcsym])
    (fun χ₁ χ₂ χ₃ ↦ by dsimp only [ω]; rw [← he_symm_mul, hccoc, he_symm_mul])
  let s : Λ → Circle := fun χ ↦ AddCircle.toCircle (t χ)
  have hs_mul : ∀ χ₁ χ₂ : Λ, s (χ₁ * χ₂) = s χ₁ * s χ₂ * c χ₁ χ₂ := fun χ₁ χ₂ ↦ by
    dsimp only [s]; rw [ht, AddCircle.toCircle_add, AddCircle.toCircle_add]
    congr 1
    exact (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans (e.apply_symm_apply _)
  let u : Λ → X → Circle := fun χ x ↦ s χ * u₀ χ x
  have hu_mul : ∀ χ₁ χ₂ : Λ, (fun x ↦ u χ₁ x * u χ₂ x) =ᵐ[μ] fun x ↦ u (χ₁ * χ₂) x :=
    fun χ₁ χ₂ ↦ by
      filter_upwards [hc χ₁ χ₂] with x hx
      dsimp only [u] at hx ⊢
      have hprod : u₀ χ₁ x * u₀ χ₂ x = c χ₁ χ₂ * u₀ (χ₁ * χ₂) x := by rw [← hx]; group
      rw [hs_mul]; apply Subtype.ext; push_cast
      have hprod' : (u₀ χ₁ x : ℂ) * (u₀ χ₂ x : ℂ) = (c χ₁ χ₂ : ℂ) * (u₀ (χ₁ * χ₂) x : ℂ) :=
        congrArg Subtype.val hprod
      linear_combination ((s χ₁ : ℂ) * (s χ₂ : ℂ)) * hprod'
  refine ⟨u, fun χ ↦ measurable_const.mul (hu₀_meas χ), fun χ γ ↦ ?_, hu_mul, ?_⟩
  · filter_upwards [hu₀_eig χ γ] with x hx
    dsimp only [u]; rw [hx]; apply Subtype.ext; push_cast; ring
  · filter_upwards [hu_mul 1 1] with x hx
    rw [mul_one] at hx; exact mul_right_cancel (hx.trans (one_mul (u 1 x)).symm)

end CoherentEigenfunctions

end Papers.arxiv_1608_02111
