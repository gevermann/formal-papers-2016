module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.BesselAndProjection

/-!
# Frequency Cutoffs and Negative-Scale Frame Energy Decay

Formalization of the frequency cutoff functions `f_ρ` and `f_{\overline{ρ}}` (`\label{lem:rho}`),
the high-frequency energy limit (`\label{eq:y}`), and the negative-scale frame energy decay
`\lim_{J \to +\infty} L_{-J}(f) = 0` (`\label{prop:go0}`) in Section 9 and the Appendix of
Xingde Dai, *Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`, https://arxiv.org/abs/1608.00208).

## Main declarations

* `Papers.arxiv_1608_00208.cutoffLow`, `Papers.arxiv_1608_00208.cutoffHigh`,
  `Papers.arxiv_1608_00208.fourierL2_cutoffLow`,
  `Papers.arxiv_1608_00208.fourierL2_cutoffHigh`: Fourier ball frequency cutoffs `f_ρ` and
  `f_{\overline{ρ}}`.
* `Papers.arxiv_1608_00208.cutoffLow_add_cutoffHigh`,
  `Papers.arxiv_1608_00208.inner_cutoffLow_cutoffHigh_eq_zero`,
  `Papers.arxiv_1608_00208.norm_sq_eq_cutoffLow_add_cutoffHigh`,
  `Papers.arxiv_1608_00208.tendsto_norm_cutoffLow_sq`,
  `Papers.arxiv_1608_00208.tendsto_norm_cutoffHigh_sq`: Lemma `lem:rho` on orthogonal
  frequency splitting and norm convergence.
* `Papers.arxiv_1608_00208.LJ_cutoffHigh_le`,
  `Papers.arxiv_1608_00208.tendsto_iSup_LJ_cutoffHigh`,
  `Papers.arxiv_1608_00208.eventually_forall_LJ_cutoffHigh_lt`: uniform-in-scale decay of
  `L_J(f_{\overline{ρ}})` as `ρ → ∞` (`\label{eq:y}`).
* `Papers.arxiv_1608_00208.tendsto_LJ_neg_atTop`: Proposition `prop:go0`,
  `lim_{J → ∞} L_{-J}(f) = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9 (`\label{lem:rho}`, lines 1436–1454; `\label{prop:go0}`, lines 1506–1513).
* Appendix (`\label{eq:y}` and `\textsc{Proof of Proposition \ref{prop:go0}}`, lines 2730–2800).

## Formalization notes

* Lines 2780, 2785, and 2786 of `main.tex` print `[-N, N]^2` instead of `[-N, N]^d`; the
  formalization uses the `d`-dimensional cube `halfOpenCube d (-N) N`. Also lines 2712, 2720, and
  2728 print `(2B+1)^2` instead of `(2B+1)^d` (`eq:x`), already corrected in
  `BesselAndProjection.lean`.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. Frequency Cutoffs and Lemma `lem:rho` -/

section FrequencyCutoff

variable {d : ℕ}

private lemma fc_norm_sq_eq_integral (f : L2Space d) :
    ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private lemma fc_tendsto_integral_compl_indicator_zero {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g volume)
    (hnn : ∀ x, 0 ≤ g x) {S : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ i, MeasurableSet (S i)) (hev : ∀ x, ∀ᶠ i in l, x ∈ S i) :
    Tendsto (fun i ↦ ∫ x in (S i)ᶜ, g x) l (𝓝 0) := by
  have heq : ∀ i, ∫ x in (S i)ᶜ, g x = ∫ x, (S i)ᶜ.indicator g x :=
    fun i ↦ (integral_indicator (hS i).compl).symm
  simp_rw [heq]
  have hlim : Tendsto (fun i ↦ ∫ x, (S i)ᶜ.indicator g x) l
      (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (.of_forall fun i ↦ hg.aestronglyMeasurable.indicator (hS i).compl)
      (.of_forall fun i ↦ .of_forall fun x ↦ ?_) hg (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ (S i)ᶜ
      · simp [hx, abs_of_nonneg (hnn x)]
      · simp [hx, hnn x]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with i hi
      simp [hi]
  simpa using hlim

/-- Low-frequency cutoff `f_ρ` defined in Fourier space by
`𝓕(f_ρ) = χ_{closedBall 0 ρ} · 𝓕 f`. -/
@[expose] def cutoffLow (f : L2Space d) (ρ : ℝ) : L2Space d :=
  (fourierL2 d).symm
    (((Lp.memLp (fourierL2 d f)).indicator measurableSet_closedBall.nullMeasurableSet).toLp
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator ⇑(fourierL2 d f)))

/-- Definitional equation for `cutoffLow`. -/
theorem cutoffLow_def (f : L2Space d) (ρ : ℝ) :
    cutoffLow f ρ = (fourierL2 d).symm
      (((Lp.memLp (fourierL2 d f)).indicator measurableSet_closedBall.nullMeasurableSet).toLp
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator ⇑(fourierL2 d f))) :=
  rfl

/-- High-frequency cutoff `f_{\overline{ρ}}` defined in Fourier space by
`𝓕(f_{\overline{ρ}}) = χ_{(closedBall 0 ρ)ᶜ} · 𝓕 f`. -/
@[expose] def cutoffHigh (f : L2Space d) (ρ : ℝ) : L2Space d :=
  (fourierL2 d).symm
    (((Lp.memLp (fourierL2 d f)).indicator
      measurableSet_closedBall.compl.nullMeasurableSet).toLp
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator ⇑(fourierL2 d f)))

/-- Definitional equation for `cutoffHigh`. -/
theorem cutoffHigh_def (f : L2Space d) (ρ : ℝ) :
    cutoffHigh f ρ = (fourierL2 d).symm
      (((Lp.memLp (fourierL2 d f)).indicator
        measurableSet_closedBall.compl.nullMeasurableSet).toLp
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator ⇑(fourierL2 d f))) :=
  rfl

/-- Almost-everywhere Fourier representation `𝓕(cutoffLow f ρ) = χ_{closedBall 0 ρ} · 𝓕 f`. -/
theorem fourierL2_cutoffLow (f : L2Space d) (ρ : ℝ) :
    (⇑(fourierL2 d (cutoffLow f ρ)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator ⇑(fourierL2 d f) := by
  rw [cutoffLow_def, LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere Fourier representation
`𝓕(cutoffHigh f ρ) = χ_{(closedBall 0 ρ)ᶜ} · 𝓕 f`. -/
theorem fourierL2_cutoffHigh (f : L2Space d) (ρ : ℝ) :
    (⇑(fourierL2 d (cutoffHigh f ρ)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator ⇑(fourierL2 d f) := by
  rw [cutoffHigh_def, LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

/-- Orthogonal decomposition `f_ρ + f_{\overline{ρ}} = f`. -/
theorem cutoffLow_add_cutoffHigh (f : L2Space d) (ρ : ℝ) :
    cutoffLow f ρ + cutoffHigh f ρ = f := by
  apply (fourierL2 d).injective
  rw [map_add]
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_add (fourierL2 d (cutoffLow f ρ)) (fourierL2 d (cutoffHigh f ρ)),
    fourierL2_cutoffLow f ρ, fourierL2_cutoffHigh f ρ] with ξ hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ <;> simp [hmem]

/-- Orthogonality of `cutoffLow f ρ` and `cutoffHigh f ρ`. -/
theorem inner_cutoffLow_cutoffHigh_eq_zero (f : L2Space d) (ρ : ℝ) :
    ⟪cutoffLow f ρ, cutoffHigh f ρ⟫_ℂ = 0 := by
  rw [← (fourierL2 d).inner_map_map (cutoffLow f ρ) (cutoffHigh f ρ), L2.inner_def]
  have hae : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ⟪(fourierL2 d (cutoffLow f ρ)) ξ, (fourierL2 d (cutoffHigh f ρ)) ξ⟫_ℂ) =ᵐ[volume]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [fourierL2_cutoffLow f ρ, fourierL2_cutoffHigh f ρ] with ξ h1 h2
    rw [h1, h2]
    by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ <;> simp [hmem]
  rw [integral_congr_ae hae, integral_zero]

/-- Parseval and Pythagorean norm identities `‖f‖² = ‖𝓕 f‖² = ‖f_ρ‖² + ‖f_{\overline{ρ}}‖²`. -/
theorem norm_sq_eq_cutoffLow_add_cutoffHigh (f : L2Space d) (ρ : ℝ) :
    ‖f‖ ^ 2 = ‖fourierL2 d f‖ ^ 2 ∧
      ‖f‖ ^ 2 = ‖cutoffLow f ρ‖ ^ 2 + ‖cutoffHigh f ρ‖ ^ 2 := by
  refine ⟨by rw [(fourierL2 d).norm_map], ?_⟩
  conv_lhs => rw [← cutoffLow_add_cutoffHigh f ρ]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_cutoffLow_cutoffHigh_eq_zero f ρ)

/-- High-frequency energy decay `‖f_{\overline{ρ}}‖² → 0` as `ρ → ∞`. -/
theorem tendsto_norm_cutoffHigh_sq (f : L2Space d) :
    Tendsto (fun ρ : ℝ ↦ ‖cutoffHigh f ρ‖ ^ 2) atTop (𝓝 0) := by
  have heq : ∀ ρ : ℝ, ‖cutoffHigh f ρ‖ ^ 2 =
      ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ, ‖(fourierL2 d f) ξ‖ ^ 2 :=
    fun ρ ↦ by
      rw [← (fourierL2 d).norm_map (cutoffHigh f ρ), fc_norm_sq_eq_integral, ← integral_indicator
        measurableSet_closedBall.compl]
      refine integral_congr_ae ?_
      filter_upwards [fourierL2_cutoffHigh f ρ] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ <;> simp [hmem]
  simp_rw [heq]
  have hfi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖(fourierL2 d f) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (fourierL2 d f))).mp
      (Lp.memLp (fourierL2 d f))
  exact fc_tendsto_integral_compl_indicator_zero hfi (fun _ ↦ sq_nonneg _)
    (fun _ ↦ measurableSet_closedBall) fun ξ ↦ eventually_atTop.mpr
      ⟨‖ξ‖, fun ρ hρ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hρ⟩

/-- Low-frequency energy convergence `‖f_ρ‖² → ‖f‖²` as `ρ → ∞`. -/
theorem tendsto_norm_cutoffLow_sq (f : L2Space d) :
    Tendsto (fun ρ : ℝ ↦ ‖cutoffLow f ρ‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
  have heq : (fun ρ : ℝ ↦ ‖cutoffLow f ρ‖ ^ 2) = fun ρ ↦ ‖f‖ ^ 2 - ‖cutoffHigh f ρ‖ ^ 2 := by
    funext ρ; linarith [(norm_sq_eq_cutoffLow_add_cutoffHigh f ρ).2]
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_norm_cutoffHigh_sq f)

end FrequencyCutoff

/-! ### 2. High-Frequency Energy Bound (`eq:y`) -/

section HighFreqDecay

variable {d : ℕ}

/-- Scale-uniform Bessel bound on `L_J(f_{\overline{ρ}})`. -/
theorem LJ_cutoffHigh_le {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) (ρ : ℝ) (J : ℤ) :
    LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ) ≤
      ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
        ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2 * ‖cutoffHigh f ρ‖ ^ 2 :=
  LJ_le hAexp hAdet hpart hlaw J (cutoffHigh f ρ)

/-- Uniform-in-scale decay `⨆ J : ℤ, L_J(f_{\overline{ρ}}) → 0` as `ρ → ∞`. -/
theorem tendsto_iSup_LJ_cutoffHigh {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    Tendsto (fun ρ : ℝ ↦ ⨆ J : ℤ, LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ))
      atTop (𝓝 0) := by
  let C : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  have hlim : Tendsto (fun ρ : ℝ ↦ C * ‖cutoffHigh f ρ‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_norm_cutoffHigh_sq f).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro ρ
    have hbdd : BddAbove (Set.range fun J : ℤ ↦ LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ)) :=
      ⟨C * ‖cutoffHigh f ρ‖ ^ 2, by
        rintro _ ⟨J, rfl⟩; exact LJ_cutoffHigh_le hAexp hAdet hpart hlaw f ρ J⟩
    have h0 : 0 ≤ LJ hAexp hAdet hpart hlaw 0 (cutoffHigh f ρ) := by
      rw [LJ_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _
    exact h0.trans (le_ciSup hbdd 0)
  · exact fun ρ ↦ ciSup_le fun J ↦ LJ_cutoffHigh_le hAexp hAdet hpart hlaw f ρ J

/-- Eventually in `ρ`, `L_J(f_{\overline{ρ}}) < ε` uniformly for all `J : ℤ`. -/
theorem eventually_forall_LJ_cutoffHigh_lt {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    ∀ ε > 0, ∀ᶠ ρ in atTop, ∀ J : ℤ, LJ hAexp hAdet hpart hlaw J (cutoffHigh f ρ) < ε := by
  intro ε hε
  filter_upwards [(tendsto_iSup_LJ_cutoffHigh hAexp hAdet hpart hlaw f).eventually
    (gt_mem_nhds hε)] with ρ hρ J
  have hbdd : BddAbove (Set.range fun J' : ℤ ↦ LJ hAexp hAdet hpart hlaw J' (cutoffHigh f ρ)) :=
    ⟨_, by rintro _ ⟨J', rfl⟩; exact LJ_cutoffHigh_le hAexp hAdet hpart hlaw f ρ J'⟩
  exact (le_ciSup hbdd J).trans_lt hρ

end HighFreqDecay

/-! ### 3. Negative-Scale Decay (`prop:go0`) -/

section NegativeScaleDecay

variable {d : ℕ}

private noncomputable def fc_modCubeEquiv (d B : ℕ) :
    cubeLattice d B × (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun p i := (2 * (B : ℤ) + 1) * p.2 i + p.1.1 i
  invFun n :=
    (⟨fun i ↦ (n i + B) % (2 * (B : ℤ) + 1) - B, mem_cubeLattice_iff.mpr fun i ↦ by
      have hm : 0 < (2 * (B : ℤ) + 1) := by positivity
      have h0 : 0 ≤ (n i + B) % (2 * (B : ℤ) + 1) := Int.emod_nonneg _ hm.ne'
      have h1 : (n i + B) % (2 * (B : ℤ) + 1) < 2 * (B : ℤ) + 1 := Int.emod_lt_of_pos _ hm
      omega⟩,
     fun i ↦ (n i + B) / (2 * (B : ℤ) + 1))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, l⟩
    have hr' := mem_cubeLattice_iff.mp hr
    have hm : 0 < (2 * (B : ℤ) + 1) := by positivity
    ext i
    · dsimp only
      have hri := hr' i
      have h1 : (2 * (B : ℤ) + 1) * l i + r i + (B : ℤ) =
          (r i + B) + (2 * (B : ℤ) + 1) * l i := by ring
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; ring
    · dsimp only
      have hri := hr' i
      have h1 : (2 * (B : ℤ) + 1) * l i + r i + (B : ℤ) =
          (r i + B) + (2 * (B : ℤ) + 1) * l i := by ring
      rw [h1, Int.add_mul_ediv_left _ _ hm.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add]
  right_inv n := by
    ext i; dsimp only; have h := Int.emod_def (n i + B) (2 * (B : ℤ) + 1); omega

private noncomputable def fc_unitSumNonzeroEquiv (d : ℕ) :
    Unit ⊕ {l : Fin d → ℤ // l ≠ 0} ≃ (Fin d → ℤ) where
  toFun
    | Sum.inl () => 0
    | Sum.inr l => l.1
  invFun l := if hl : l = 0 then Sum.inl () else Sum.inr ⟨l, hl⟩
  left_inv x := by cases x with | inl u => cases u; simp | inr l => simp [l.2]
  right_inv l := by by_cases hl : l = 0 <;> simp [hl]

private lemma fc_tsum_modCube_split (B : ℕ) (g : (Fin d → ℤ) → ℝ) (hnn : ∀ k, 0 ≤ g k)
    (hg : Summable g) :
    (∑' k : Fin d → ℤ, g k) =
      (∑ r : cubeLattice d B, g r.1) +
      ∑ r : cubeLattice d B, ∑' l : {l : Fin d → ℤ // l ≠ 0},
        g ((2 * (B : ℤ) + 1) • l.1 + r.1) := by
  have hev : ∀ p : cubeLattice d B × (Fin d → ℤ),
      fc_modCubeEquiv d B p = (2 * (B : ℤ) + 1) • p.2 + p.1.1 := fun p ↦ funext fun i ↦ by
    simp [fc_modCubeEquiv, Pi.smul_def, add_comm]
  have hsum_prod : Summable (fun p : cubeLattice d B × (Fin d → ℤ) ↦
      g ((2 * (B : ℤ) + 1) • p.2 + p.1.1)) :=
    ((fc_modCubeEquiv d B).summable_iff.mpr hg).congr fun p ↦ by
      dsimp only [Function.comp_apply]; rw [hev p]
  have hrow : ∀ r : cubeLattice d B,
      Summable (fun l : Fin d → ℤ ↦ g ((2 * (B : ℤ) + 1) • l + r.1)) :=
    ((summable_prod_of_nonneg (fun _ ↦ hnn _)).mp hsum_prod).1
  have hcongr : (∑' p : cubeLattice d B × (Fin d → ℤ), g (fc_modCubeEquiv d B p)) =
      ∑' p : cubeLattice d B × (Fin d → ℤ), g ((2 * (B : ℤ) + 1) • p.2 + p.1.1) :=
    tsum_congr fun p ↦ by rw [hev p]
  rw [← (fc_modCubeEquiv d B).tsum_eq, hcongr, hsum_prod.tsum_prod' hrow,
    tsum_fintype (fun r : cubeLattice d B ↦ ∑' l : Fin d → ℤ, g ((2 * (B : ℤ) + 1) • l + r.1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let hr_fn : (Fin d → ℤ) → ℝ := fun l ↦ g ((2 * (B : ℤ) + 1) • l + r.1)
  have h1 : Summable ((hr_fn ∘ fc_unitSumNonzeroEquiv d) ∘ Sum.inl) := Summable.of_finite
  have h2 : Summable ((hr_fn ∘ fc_unitSumNonzeroEquiv d) ∘ Sum.inr) :=
    (hrow r).comp_injective Subtype.val_injective
  calc (∑' l : Fin d → ℤ, hr_fn l)
      = ∑' x : Unit ⊕ {l : Fin d → ℤ // l ≠ 0}, (hr_fn ∘ fc_unitSumNonzeroEquiv d) x :=
        ((fc_unitSumNonzeroEquiv d).tsum_eq hr_fn).symm
    _ = (∑' u : Unit, (hr_fn ∘ fc_unitSumNonzeroEquiv d) (Sum.inl u)) +
          ∑' x : {l : Fin d → ℤ // l ≠ 0}, (hr_fn ∘ fc_unitSumNonzeroEquiv d) (Sum.inr x) :=
        (h1.hasSum.sum h2.hasSum).tsum_eq
    _ = g r.1 + ∑' l : {l : Fin d → ℤ // l ≠ 0}, g ((2 * (B : ℤ) + 1) • l.1 + r.1) := by
        rw [tsum_fintype]; simp [hr_fn, fc_unitSumNonzeroEquiv]

private lemma fc_quasiMeasurePreserving_matEquiv_zpow (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.det ≠ 0) (J : ℤ) :
    QuasiMeasurePreserving (⇑(matEquiv M hM ^ J))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) volume := by
  refine Measure.ContinuousLinearMap.quasiMeasurePreserving volume
    ((matEquiv M hM ^ J : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ?_
  change LinearMap.det ((matEquiv M hM ^ J).toLinearEquiv.toLinearMap) ≠ 0
  rw [det_toLinearMap_matEquiv_zpow M hM J]
  exact zpow_ne_zero J hM

private lemma fc_matEquiv_neg_natCast_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (J : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    (matEquiv M hM ^ (-(J : ℤ))) t = matLin (M⁻¹ ^ J) t := by
  have hMinv : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM
  rw [zpow_neg, zpow_natCast, ← inv_pow, matEquiv_inv M hM hMinv]
  induction J generalizing t with
  | zero => rw [pow_zero, pow_zero, matLin_one]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (matEquiv M⁻¹ hMinv) ((matEquiv M⁻¹ hMinv ^ n) t) = matLin (M⁻¹ * M⁻¹ ^ n) t
    rw [matEquiv_apply, ih, ← matLin_mul_apply]

private lemma fc_E_pairwise_disjoint (B : ℕ) (r : Fin d → ℤ) :
    Pairwise (Disjoint on fun l : Fin d → ℤ ↦
      {t : EuclideanSpace ℝ (Fin d) | t - intVec ((2 * (B : ℤ) + 1) • l + r) ∈
        halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)}) := by
  have hBpos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  intro l₁ l₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro t ht1 ht2
  rw [Set.mem_ofPred_eq, mem_halfOpenCube_iff] at ht1 ht2
  apply hne; ext i
  obtain ⟨h1a, h1b⟩ := ht1 i; obtain ⟨h2a, h2b⟩ := ht2 i
  simp only [PiLp.sub_apply, intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1a h1b h2a h2b
  have hdiff : |((l₁ i : ℝ) - (l₂ i : ℝ)) * (2 * (B : ℝ) + 1)| < 2 * (B : ℝ) + 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hBpos] at hdiff
  have hr1 : |(l₁ i : ℝ) - (l₂ i : ℝ)| < 1 := by
    nlinarith [abs_nonneg ((l₁ i : ℝ) - (l₂ i : ℝ))]
  have hi1 : |l₁ i - l₂ i| < (1 : ℤ) := by exact_mod_cast hr1
  obtain ⟨_, _⟩ := abs_lt.mp hi1; omega

private lemma fc_E_disj (B : ℕ) {r l : Fin d → ℤ} (hr : r ∈ cubeLattice d B) (hl : l ≠ 0) :
    Disjoint
      {t : EuclideanSpace ℝ (Fin d) | t - intVec ((2 * (B : ℤ) + 1) • l + r) ∈
        halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)}
      (halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2)) := by
  rw [Set.disjoint_left]
  intro t htB ht0
  rw [Set.mem_ofPred_eq, mem_halfOpenCube_iff] at htB
  rw [mem_halfOpenCube_iff] at ht0
  obtain ⟨i, hli⟩ := Function.ne_iff.mp hl
  simp only [Pi.zero_apply] at hli
  obtain ⟨htB1, htB2⟩ := htB i; obtain ⟨ht01, ht02⟩ := ht0 i
  simp only [PiLp.sub_apply, intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at htB1 htB2
  have hloZ : -((B : ℤ) + 1) < (2 * (B : ℤ) + 1) * l i + r i := by
    exact_mod_cast (show -((B : ℝ) + 1) < (((2 * (B : ℤ) + 1) * l i + r i : ℤ) : ℝ) by
      push_cast; linarith)
  have hhiZ : (2 * (B : ℤ) + 1) * l i + r i < (B : ℤ) + 1 := by
    exact_mod_cast (show (((2 * (B : ℤ) + 1) * l i + r i : ℤ) : ℝ) < (B : ℝ) + 1 by
      push_cast; linarith)
  obtain ⟨hr1, hr2⟩ := mem_cubeLattice_iff.mp hr i
  rcases lt_or_gt_of_ne hli with hneg | hpos
  · have : l i ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ l i := by omega
    nlinarith

private lemma fc_inner_dilate_neg_translate_sq_le {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (hAℝ : (A.map (Int.castRingHom ℝ)).det ≠ 0)
    (φ₀ : L2Space d) (B : ℕ)
    (hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (φ₀ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0)
    (J : ℕ) (k : Fin d → ℤ) (f : L2Space d) :
    ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 (intVec k) φ₀)⟫_ℂ‖ ^ 2 ≤
      (∫ t in (matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (-(J : ℤ))) ⁻¹'
        {u | u - intVec k ∈ halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)}, ‖f t‖ ^ 2) *
        ‖φ₀‖ ^ 2 := by
  let Aℝ := A.map (Int.castRingHom ℝ)
  let E_B := halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)
  let F := (matEquiv Aℝ hAℝ ^ (-(J : ℤ))) ⁻¹' {u | u - intVec k ∈ E_B}
  have hsub_EB : halfOpenCube d (-(B : ℝ)) B ⊆ E_B := fun t ht ↦ by
    rw [mem_halfOpenCube_iff] at ht ⊢; intro i; obtain ⟨h1, h2⟩ := ht i
    exact ⟨by linarith, by linarith⟩
  have hF_meas : MeasurableSet F :=
    (measurableSet_halfOpenCube d _ _).preimage
      ((continuous_id.sub continuous_const).comp
        (matEquiv Aℝ hAℝ ^ (-(J : ℤ))).continuous).measurable
  let g := (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 (intVec k) φ₀)
  have hqmp := fc_quasiMeasurePreserving_matEquiv_zpow Aℝ hAℝ (-(J : ℤ))
  have hqmp_sub := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (intVec k)).quasiMeasurePreserving.comp hqmp
  have hg_ind : (⇑g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] F.indicator ⇑g := by
    filter_upwards [coeFn_dilateIntL2_zpow_natAbs_two hAdet (-(J : ℤ)) (translateL2 (intVec k) φ₀),
      hqmp.ae_eq_comp (coeFn_translateL2 (intVec k) φ₀), hqmp_sub.ae hsupp] with t ht1 ht2 ht3
    by_cases htF : t ∈ F
    · rw [Set.indicator_of_mem htF]
    · rw [Set.indicator_of_notMem htF]; dsimp only [Function.comp_apply] at ht2 ht3
      rw [ht1, ht2, ht3 (fun hmem ↦ htF (hsub_EB hmem)), mul_zero]
  have hf_memLp : MemLp (F.indicator ⇑f) 2 volume :=
    (Lp.memLp f).indicator hF_meas.nullMeasurableSet
  let f_F : L2Space d := hf_memLp.toLp (F.indicator ⇑f)
  have hinner_eq : ⟪f, g⟫_ℂ = ⟪f_F, g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg_ind, hf_memLp.coeFn_toLp] with t hg hfF
    rw [hfF]; by_cases htF : t ∈ F
    · rw [Set.indicator_of_mem htF]
    · have hg0 : g t = 0 := by rw [hg, Set.indicator_of_notMem htF]
      simp [hg0, htF]
  have hfF_norm_sq : ‖f_F‖ ^ 2 = ∫ t in F, ‖f t‖ ^ 2 := by
    have hae : (fun t ↦ ‖f_F t‖ ^ 2) =ᵐ[volume] F.indicator (fun t ↦ ‖f t‖ ^ 2) := by
      filter_upwards [hf_memLp.coeFn_toLp] with t ht
      rw [ht]; by_cases htF : t ∈ F <;> simp [htF]
    rw [fc_norm_sq_eq_integral f_F, integral_congr_ae hae, integral_indicator hF_meas]
  calc ‖⟪f, g⟫_ℂ‖ ^ 2
      = ‖⟪f_F, g⟫_ℂ‖ ^ 2 := by rw [hinner_eq]
    _ ≤ (‖f_F‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖f_F‖ ^ 2 * ‖φ₀‖ ^ 2 := by
        dsimp only [g]; rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring
    _ = (∫ t in F, ‖f t‖ ^ 2) * ‖φ₀‖ ^ 2 := by rw [hfF_norm_sq]

private lemma fc_tendsto_integral_compl_dilate_E0 {A : Matrix (Fin d) (Fin d) ℤ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAℝ : (A.map (Int.castRingHom ℝ)).det ≠ 0) (f : L2Space d) :
    Tendsto (fun J : ℕ ↦
      ∫ t in ((matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (-(J : ℤ))) ⁻¹'
        halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2))ᶜ, ‖f t‖ ^ 2) atTop (𝓝 0) := by
  let Aℝ := A.map (Int.castRingHom ℝ)
  have hfi : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  obtain ⟨C, r, _, hr0, hr1, hbound⟩ := exists_norm_inv_pow_le_of_isExpansive hAexp
  refine fc_tendsto_integral_compl_indicator_zero hfi (fun _ ↦ sq_nonneg _)
    (fun J ↦ (measurableSet_halfOpenCube d _ _).preimage
      (matEquiv Aℝ hAℝ ^ (-(J : ℤ))).continuous.measurable) fun t ↦ ?_
  have hpow : Tendsto (fun J : ℕ ↦ (C * ‖t‖) * r ^ J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * ‖t‖)
  filter_upwards [hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with J hJ
  have hnorm : ‖(matEquiv Aℝ hAℝ ^ (-(J : ℤ))) t‖ < 1 / 2 := by
    calc ‖(matEquiv Aℝ hAℝ ^ (-(J : ℤ))) t‖
        = ‖matLin (Aℝ⁻¹ ^ J) t‖ := by rw [fc_matEquiv_neg_natCast_apply]
      _ ≤ ‖matLin (Aℝ⁻¹ ^ J)‖ * ‖t‖ := (matLin (Aℝ⁻¹ ^ J)).le_opNorm t
      _ ≤ (C * r ^ J) * ‖t‖ := mul_le_mul_of_nonneg_right (hbound J) (norm_nonneg t)
      _ = (C * ‖t‖) * r ^ J := by ring
      _ < 1 / 2 := hJ
  rw [Set.mem_preimage, mem_halfOpenCube_iff]
  intro i
  have hi : |((matEquiv Aℝ hAℝ ^ (-(J : ℤ))) t) i| < 1 / 2 :=
    (PiLp.norm_apply_le _ i).trans_lt hnorm
  exact ⟨by linarith [abs_lt.mp hi], (abs_lt.mp hi).2⟩

private lemma fc_tendsto_norm_sub_cubeIndicator_sq (f : L2Space d) :
    Tendsto (fun N : ℕ ↦ ‖f - ((Lp.memLp f).indicator
      (measurableSet_halfOpenCube d (-(N : ℝ)) N).nullMeasurableSet).toLp
      ((halfOpenCube d (-(N : ℝ)) N).indicator ⇑f)‖ ^ 2) atTop (𝓝 0) := by
  let Q : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ halfOpenCube d (-(N : ℝ)) N
  let fN : ℕ → L2Space d := fun N ↦ ((Lp.memLp f).indicator
    (measurableSet_halfOpenCube d (-(N : ℝ)) N).nullMeasurableSet).toLp ((Q N).indicator ⇑f)
  have hnorm : ∀ N : ℕ, ‖f - fN N‖ ^ 2 = ∫ t in (Q N)ᶜ, ‖f t‖ ^ 2 := fun N ↦ by
    rw [fc_norm_sq_eq_integral, ← integral_indicator (measurableSet_halfOpenCube d _ _).compl]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (fN N),
      ((Lp.memLp f).indicator
        (measurableSet_halfOpenCube d (-(N : ℝ)) N).nullMeasurableSet).coeFn_toLp]
      with t hsub hfN
    rw [hsub, Pi.sub_apply, hfN]
    change _ = (halfOpenCube d (-(N : ℝ)) N)ᶜ.indicator (fun t ↦ ‖f t‖ ^ 2) t
    by_cases ht : t ∈ halfOpenCube d (-(N : ℝ)) N <;> simp [ht]
  change Tendsto (fun N : ℕ ↦ ‖f - fN N‖ ^ 2) atTop (𝓝 0)
  simp_rw [hnorm]
  have hfi : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine fc_tendsto_integral_compl_indicator_zero hfi (fun _ ↦ sq_nonneg _)
    (fun N ↦ measurableSet_halfOpenCube d _ _) fun t ↦ eventually_atTop.mpr
      ⟨⌈‖t‖⌉₊ + 1, fun N hN ↦ ?_⟩
  have hlt : ‖t‖ < (N : ℝ) := by
    have h1 : ‖t‖ ≤ (⌈‖t‖⌉₊ : ℝ) := Nat.le_ceil ‖t‖
    have h2 : (⌈‖t‖⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hN
    linarith
  exact closedBall_subset_halfOpenCube hlt (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))

private lemma fc_tendsto_setIntegral_preimage_cube {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (hAℝ : (A.map (Int.castRingHom ℝ)).det ≠ 0)
    (g : L2Space d) (N : ℕ) :
    Tendsto (fun J : ℕ ↦
      ∫ t in (matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (J : ℤ)) ⁻¹'
        halfOpenCube d (-(N : ℝ)) N, ‖g t‖ ^ 2)
      atTop (𝓝 0) := by
  let Aℝ := A.map (Int.castRingHom ℝ)
  let Q := halfOpenCube d (-(N : ℝ)) N
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun J ↦ (matEquiv Aℝ hAℝ ^ (J : ℤ)) ⁻¹' Q
  have hQ_meas : MeasurableSet Q := measurableSet_halfOpenCube d _ _
  have hQ_lt_top : volume Q < ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (Real.sqrt d * N)) (fun t ht ↦ ?_)).trans_lt
      measure_closedBall_lt_top
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_halfOpenCube_iff] at ht
    refine (sq_le_sq₀ (norm_nonneg t) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖t i‖ ^ 2
        ≤ ∑ _ : Fin d, (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨h1, h2⟩ := ht i
          rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg N)]
          exact abs_le.mpr ⟨h1, h2.le⟩
      _ = (d : ℝ) * (N : ℝ) ^ 2 := by simp
  have hvol_S : ∀ J : ℕ, volume (S J) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ J) * volume Q := fun J ↦ by
    let eJ := matEquiv Aℝ hAℝ ^ (J : ℤ)
    have hdetJ : LinearMap.det eJ.toLinearEquiv.toLinearMap ≠ 0 := by
      rw [det_toLinearMap_matEquiv_zpow]; exact zpow_ne_zero _ hAℝ
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hdetJ
    have hdet_eq : |(LinearMap.det eJ.toLinearEquiv.toLinearMap)⁻¹| = (2⁻¹ : ℝ) ^ J := by
      rw [det_toLinearMap_matEquiv_zpow]
      have hdetA : Aℝ.det = (A.det : ℝ) := by
        have h := RingHom.map_det (Int.castRingHom ℝ) A
        rw [RingHom.mapMatrix_apply] at h; exact h.symm
      have habs : |Aℝ.det| = 2 := by
        rw [hdetA, ← Int.cast_abs, Int.abs_eq_natAbs, hAdet]; norm_num
      rw [abs_inv, abs_zpow, habs, zpow_natCast, inv_pow]
    have hS_eq : volume (S J) = (Measure.map (⇑eJ.toLinearEquiv.toLinearMap) volume) Q :=
      (Measure.map_apply eJ.continuous.measurable hQ_meas).symm
    rw [hS_eq, hmap, hdet_eq, smul_apply, smul_eq_mul]
  have hS_lt_top : ∀ J : ℕ, volume (S J) < ⊤ := fun J ↦ by
    rw [hvol_S J]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ_lt_top
  have hvol_toReal : Tendsto (fun J : ℕ ↦ (volume (S J)).toReal) atTop (𝓝 0) := by
    have heq : (fun J : ℕ ↦ (volume (S J)).toReal) =
        fun J ↦ (2⁻¹ : ℝ) ^ J * (volume Q).toReal := funext fun J ↦ by
      rw [hvol_S J, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).mul_const (volume Q).toReal
  have hgi : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖g t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hAK_meas : ∀ K : ℕ, MeasurableSet {t : EuclideanSpace ℝ (Fin d) | ‖g t‖ ^ 2 ≤ (K : ℝ)} :=
    fun _ ↦ measurableSet_le ((Lp.stronglyMeasurable g).measurable.norm.pow_const 2)
      measurable_const
  have hAK_lim : Tendsto (fun K : ℕ ↦
      ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖g t‖ ^ 2 ≤ (K : ℝ)}ᶜ, ‖g t‖ ^ 2) atTop (𝓝 0) :=
    fc_tendsto_integral_compl_indicator_zero hgi (fun _ ↦ sq_nonneg _) hAK_meas fun t ↦
      eventually_atTop.mpr ⟨⌈‖g t‖ ^ 2⌉₊, fun K hK ↦
        (Nat.le_ceil (‖g t‖ ^ 2)).trans (by exact_mod_cast hK)⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨K, hK⟩ := (hAK_lim.eventually (gt_mem_nhds (half_pos hη))).exists
  have hvol_K : Tendsto (fun J : ℕ ↦ (K : ℝ) * (volume (S J)).toReal) atTop (𝓝 0) := by
    simpa using hvol_toReal.const_mul (K : ℝ)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hvol_K.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  have hS_meas : MeasurableSet (S J) :=
    hQ_meas.preimage (matEquiv Aℝ hAℝ ^ (J : ℤ)).continuous.measurable
  let AK : Set (EuclideanSpace ℝ (Fin d)) := {t | ‖g t‖ ^ 2 ≤ (K : ℝ)}ᶜ
  have hle_pt : ∀ t : EuclideanSpace ℝ (Fin d),
      (S J).indicator (fun t ↦ ‖g t‖ ^ 2) t ≤
        AK.indicator (fun t ↦ ‖g t‖ ^ 2) t + (S J).indicator (fun _ ↦ (K : ℝ)) t := fun t ↦ by
    by_cases htS : t ∈ S J <;> by_cases htK : t ∈ AK
    · simp only [Set.indicator_of_mem htS, Set.indicator_of_mem htK]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    · simp only [Set.indicator_of_mem htS, Set.indicator_of_notMem htK, zero_add]
      exact not_not.mp htK
    · simp only [Set.indicator_of_notMem htS, Set.indicator_of_mem htK, add_zero]
      exact sq_nonneg _
    · simp [htS, htK]
  have hint1 : Integrable ((S J).indicator (fun t ↦ ‖g t‖ ^ 2)) volume := hgi.indicator hS_meas
  have hint2 : Integrable (AK.indicator (fun t ↦ ‖g t‖ ^ 2)) volume :=
    hgi.indicator (hAK_meas K).compl
  have hint3 : Integrable ((S J).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (K : ℝ))) volume :=
    (integrableOn_const (hs := (hS_lt_top J).ne)).integrable_indicator hS_meas
  have hmono : ∫ t, (S J).indicator (fun t ↦ ‖g t‖ ^ 2) t ≤
      ∫ t, (AK.indicator (fun t ↦ ‖g t‖ ^ 2) t + (S J).indicator (fun _ ↦ (K : ℝ)) t) :=
    integral_mono hint1 (hint2.add hint3) hle_pt
  rw [integral_add hint2 hint3, integral_indicator hS_meas, integral_indicator (hAK_meas K).compl,
    integral_indicator hS_meas, setIntegral_const, Measure.real, smul_eq_mul,
    mul_comm (volume (S J)).toReal] at hmono
  have hnonneg : 0 ≤ ∫ t in S J, ‖g t‖ ^ 2 := setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change ∫ t in S J, ‖g t‖ ^ 2 < η
  linarith [hJ₀ J hJ]

private lemma fc_tendsto_inner_dilate_neg_translate {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (φ f : L2Space d) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun J : ℕ ↦
      ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖) atTop (𝓝 0) := by
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let Aℝ := A.map (Int.castRingHom ℝ)
  have hAℝ : Aℝ.det ≠ 0 := det_map_intCast_ne_zero.mpr hAne
  rw [Metric.tendsto_atTop]
  intro ε hε
  let fN : ℕ → L2Space d := fun N ↦ ((Lp.memLp f).indicator
    (measurableSet_halfOpenCube d (-(N : ℝ)) N).nullMeasurableSet).toLp
    ((halfOpenCube d (-(N : ℝ)) N).indicator ⇑f)
  have hnorm_sub : Tendsto (fun N : ℕ ↦ ‖f - fN N‖ * ‖φ‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ‖f - fN N‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (fc_tendsto_norm_sub_cubeIndicator_sq f).sqrt
    simpa using h0.mul_const ‖φ‖
  obtain ⟨N, hN⟩ := (hnorm_sub.eventually (gt_mem_nhds (half_pos hε))).exists
  let Q := halfOpenCube d (-(N : ℝ)) N
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun J ↦ (matEquiv Aℝ hAℝ ^ (J : ℤ)) ⁻¹' Q
  have hS_lim : Tendsto (fun J : ℕ ↦ ‖fN N‖ * Real.sqrt (∫ t in S J, ‖(translateL2 v φ) t‖ ^ 2))
      atTop (𝓝 0) := by
    change Tendsto (fun J : ℕ ↦ ‖fN N‖ * Real.sqrt
      (∫ t in (matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (J : ℤ)) ⁻¹'
        halfOpenCube d (-(N : ℝ)) N, ‖(translateL2 v φ) t‖ ^ 2)) atTop (𝓝 0)
    simpa only [Real.sqrt_zero, mul_zero] using
      (fc_tendsto_setIntegral_preimage_cube hAdet hAℝ (translateL2 v φ) N).sqrt.const_mul ‖fN N‖
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hS_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  have htri : ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ ≤
      ‖f - fN N‖ * ‖φ‖ + ‖⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ := by
    rw [show ⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ =
        ⟪f - fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ +
          ⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ by
      rw [← inner_add_left, sub_add_cancel]]
    calc ‖⟪f - fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ +
            ⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖
        ≤ ‖⟪f - fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ +
            ‖⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖f - fN N‖ * ‖(dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)‖ +
            ‖⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ := by
          gcongr; exact norm_inner_le_norm _ _
      _ = ‖f - fN N‖ * ‖φ‖ +
            ‖⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hadj : ⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ =
      ⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), translateL2 v φ⟫_ℂ := by
    calc ⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ
        = ⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), (dilateIntL2 A ^ (J : ℤ))
            ((dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ))⟫_ℂ :=
          ((dilateIntL2 A ^ (J : ℤ)).inner_map_map _ _).symm
      _ = ⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), translateL2 v φ⟫_ℂ := by
          congr 1; change ((dilateIntL2 A ^ (J : ℤ)) * (dilateIntL2 A ^ (-(J : ℤ)))) _ = _
          rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
  have hS_meas : MeasurableSet (S J) :=
    (measurableSet_halfOpenCube d _ _).preimage (matEquiv Aℝ hAℝ ^ (J : ℤ)).continuous.measurable
  let ψJ : L2Space d := ((Lp.memLp (translateL2 v φ)).indicator hS_meas.nullMeasurableSet).toLp
    ((S J).indicator ⇑(translateL2 v φ))
  have hqmp := fc_quasiMeasurePreserving_matEquiv_zpow Aℝ hAℝ (J : ℤ)
  have hfNJ_ind : (⇑((dilateIntL2 A ^ (J : ℤ)) (fN N)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (S J).indicator ⇑((dilateIntL2 A ^ (J : ℤ)) (fN N)) := by
    filter_upwards [coeFn_dilateIntL2_zpow_natAbs_two hAdet (J : ℤ) (fN N),
      hqmp.ae_eq_comp (((Lp.memLp f).indicator
        (measurableSet_halfOpenCube d (-(N : ℝ)) N).nullMeasurableSet).coeFn_toLp)]
      with t ht1 ht2
    by_cases htS : t ∈ S J
    · rw [Set.indicator_of_mem htS]
    · rw [Set.indicator_of_notMem htS]; dsimp only [Function.comp_apply] at ht2
      have hnotQ : (matEquiv Aℝ hAℝ ^ (J : ℤ)) t ∉ Q := htS
      rw [ht1, ht2, Set.indicator_of_notMem hnotQ, mul_zero]
  have hinner_ψ : ⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), translateL2 v φ⟫_ℂ =
      ⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), ψJ⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfNJ_ind, ((Lp.memLp (translateL2 v φ)).indicator
      hS_meas.nullMeasurableSet).coeFn_toLp] with t ht1 ht2
    rw [ht2]; by_cases htS : t ∈ S J
    · rw [Set.indicator_of_mem htS]
    · have h0 : ((dilateIntL2 A ^ (J : ℤ)) (fN N)) t = 0 := by rw [ht1, Set.indicator_of_notMem htS]
      rw [Set.indicator_of_notMem htS, h0, inner_zero_left, inner_zero_left]
  have hψJ_norm : ‖ψJ‖ = Real.sqrt (∫ t in S J, ‖(translateL2 v φ) t‖ ^ 2) := by
    have hsq : ‖ψJ‖ ^ 2 = ∫ t in S J, ‖(translateL2 v φ) t‖ ^ 2 := by
      have hae : (fun t ↦ ‖ψJ t‖ ^ 2) =ᵐ[volume]
          (S J).indicator (fun t ↦ ‖(translateL2 v φ) t‖ ^ 2) := by
        filter_upwards [((Lp.memLp (translateL2 v φ)).indicator
          hS_meas.nullMeasurableSet).coeFn_toLp] with t ht
        rw [ht]; by_cases htS : t ∈ S J <;> simp [htS]
      rw [fc_norm_sq_eq_integral ψJ, integral_congr_ae hae, integral_indicator hS_meas]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hbound2 : ‖⟪fN N, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 v φ)⟫_ℂ‖ ≤
      ‖fN N‖ * Real.sqrt (∫ t in S J, ‖(translateL2 v φ) t‖ ^ 2) := by
    rw [hadj, hinner_ψ, ← hψJ_norm]
    calc ‖⟪(dilateIntL2 A ^ (J : ℤ)) (fN N), ψJ⟫_ℂ‖
        ≤ ‖(dilateIntL2 A ^ (J : ℤ)) (fN N)‖ * ‖ψJ‖ := norm_inner_le_norm _ _
      _ = ‖fN N‖ * ‖ψJ‖ := by rw [LinearIsometryEquiv.norm_map]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [hJ₀ J hJ]

private lemma fc_tail_le {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (hAℝ : (A.map (Int.castRingHom ℝ)).det ≠ 0)
    (φ : L2Space d) (B : ℕ)
    (hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (φ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0)
    (f : L2Space d) (J : ℕ) :
    (∑ r : cubeLattice d B, ∑' l : {l : Fin d → ℤ // l ≠ 0},
      ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
        (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2) ≤
      ((2 * (B : ℝ) + 1) ^ d) * ‖φ‖ ^ 2 *
        ∫ t in ((matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (-(J : ℤ))) ⁻¹'
          halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2))ᶜ, ‖f t‖ ^ 2 := by
  let Aℝ := A.map (Int.castRingHom ℝ)
  let E₀ : Set (EuclideanSpace ℝ (Fin d)) := halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2)
  let E_B : Set (EuclideanSpace ℝ (Fin d)) := halfOpenCube d (-(B : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)
  let F₀ := (matEquiv Aℝ hAℝ ^ (-(J : ℤ))) ⁻¹' E₀
  have hfi : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hrow_le : ∀ r : cubeLattice d B,
      (∑' l : {l : Fin d → ℤ // l ≠ 0},
        ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
          (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2) ≤
      ‖φ‖ ^ 2 * ∫ t in F₀ᶜ, ‖f t‖ ^ 2 := fun r ↦ by
    let F : {l : Fin d → ℤ // l ≠ 0} → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦
      (matEquiv Aℝ hAℝ ^ (-(J : ℤ))) ⁻¹'
        {u | u - intVec ((2 * (B : ℤ) + 1) • l.1 + r.1) ∈ E_B}
    have hF_meas : ∀ l : {l : Fin d → ℤ // l ≠ 0}, MeasurableSet (F l) := fun _ ↦
      (measurableSet_halfOpenCube d _ _).preimage
        ((continuous_id.sub continuous_const).comp
          (matEquiv Aℝ hAℝ ^ (-(J : ℤ))).continuous).measurable
    have hF_disj : Pairwise (Disjoint on F) := fun l₁ l₂ hne ↦
      (fc_E_pairwise_disjoint B r.1 (Subtype.coe_ne_coe.mpr hne)).preimage _
    have hF_sub : (⋃ l : {l : Fin d → ℤ // l ≠ 0}, F l) ⊆ F₀ᶜ :=
      Set.iUnion_subset fun l _ ht hmem ↦ Set.disjoint_left.mp (fc_E_disj B r.2 l.2) ht hmem
    have hhs := hasSum_integral_iUnion hF_meas hF_disj hfi.integrableOn
    have hterm : ∀ l : {l : Fin d → ℤ // l ≠ 0},
        ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
          (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2 ≤
        (∫ t in F l, ‖f t‖ ^ 2) * ‖φ‖ ^ 2 := fun l ↦
      fc_inner_dilate_neg_translate_sq_le hAdet hAℝ φ B hsupp J
        ((2 * (B : ℤ) + 1) • l.1 + r.1) f
    have hs_mul := hhs.summable.mul_right (‖φ‖ ^ 2)
    have hs_lhs : Summable (fun l : {l : Fin d → ℤ // l ≠ 0} ↦
        ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
          (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2) :=
      hs_mul.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
    calc ∑' l : {l : Fin d → ℤ // l ≠ 0},
            ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
              (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2
        ≤ ∑' l : {l : Fin d → ℤ // l ≠ 0}, (∫ t in F l, ‖f t‖ ^ 2) * ‖φ‖ ^ 2 :=
          hs_lhs.tsum_le_tsum hterm hs_mul
      _ = (∑' l : {l : Fin d → ℤ // l ≠ 0}, ∫ t in F l, ‖f t‖ ^ 2) * ‖φ‖ ^ 2 := tsum_mul_right
      _ = (∫ t in ⋃ l : {l : Fin d → ℤ // l ≠ 0}, F l, ‖f t‖ ^ 2) * ‖φ‖ ^ 2 := by rw [hhs.tsum_eq]
      _ ≤ (∫ t in F₀ᶜ, ‖f t‖ ^ 2) * ‖φ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set hfi.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
              hF_sub.eventuallySubset)
            (sq_nonneg _)
      _ = ‖φ‖ ^ 2 * ∫ t in F₀ᶜ, ‖f t‖ ^ 2 := mul_comm _ _
  calc (∑ r : cubeLattice d B, ∑' l : {l : Fin d → ℤ // l ≠ 0},
        ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
          (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2)
      ≤ ∑ _ : cubeLattice d B, ‖φ‖ ^ 2 * ∫ t in F₀ᶜ, ‖f t‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hrow_le r
    _ = ((2 * (B : ℝ) + 1) ^ d) * ‖φ‖ ^ 2 * ∫ t in F₀ᶜ, ‖f t‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cubeLattice,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring

/-- Negative-scale frame energy decay: for every `f ∈ L²(ℝ^d)`, `lim_{J → +∞} L_{-J}(f) = 0`. -/
theorem tendsto_LJ_neg_atTop {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    Tendsto (fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f) atTop (𝓝 0) := by
  let B := scalingBesselCubeRadius hAexp hAdet hpart hlaw
  let φ := scalingPhi hAexp hAdet hpart hlaw
  let Aℝ := A.map (Int.castRingHom ℝ)
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hAℝ : Aℝ.det ≠ 0 := det_map_intCast_ne_zero.mpr hAne
  have hsupp : ∀ᵐ t ∂volume, t ∉ halfOpenCube d (-(B : ℝ)) B →
      (φ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
    have hdef : B = ⌈scalingSupportRadius hAexp hAdet hpart hlaw⌉₊ + 1 := rfl
    have hlt : scalingSupportRadius hAexp hAdet hpart hlaw < (B : ℝ) := by
      rw [hdef]; push_cast
      linarith [Nat.le_ceil (scalingSupportRadius hAexp hAdet hpart hlaw)]
    filter_upwards [ae_eq_zero_of_lt_norm_scalingPhi hAexp hAdet hpart hlaw] with t ht hnot
    refine ht ?_
    by_contra hle
    exact hnot (closedBall_subset_halfOpenCube hlt (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact not_lt.mp hle)))
  let head : ℕ → ℝ := fun J ↦ ∑ r : cubeLattice d B,
    ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 (intVec r.1) φ)⟫_ℂ‖ ^ 2
  let tail : ℕ → ℝ := fun J ↦ ∑ r : cubeLattice d B, ∑' l : {l : Fin d → ℤ // l ≠ 0},
    ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ)))
      (translateL2 (intVec ((2 * (B : ℤ) + 1) • l.1 + r.1)) φ)⟫_ℂ‖ ^ 2
  have hhead : Tendsto head atTop (𝓝 0) := by
    have h0 : ∑ _ ∈ (Finset.univ : Finset (cubeLattice d B)), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_finsetSum _ fun r _ ↦ ?_
    simpa using (fc_tendsto_inner_dilate_neg_translate hAdet φ f (intVec r.1)).pow 2
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun J : ℕ ↦ ((2 * (B : ℝ) + 1) ^ d) * ‖φ‖ ^ 2 *
        ∫ t in ((matEquiv Aℝ hAℝ ^ (-(J : ℤ))) ⁻¹'
          halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2))ᶜ, ‖f t‖ ^ 2) atTop (𝓝 0) := by
      change Tendsto (fun J : ℕ ↦ ((2 * (B : ℝ) + 1) ^ d) * ‖φ‖ ^ 2 *
        ∫ t in ((matEquiv (A.map (Int.castRingHom ℝ)) hAℝ ^ (-(J : ℤ))) ⁻¹'
          halfOpenCube d (-(1 / 2 : ℝ)) (1 / 2))ᶜ, ‖f t‖ ^ 2) atTop (𝓝 0)
      simpa only [mul_zero] using
        (fc_tendsto_integral_compl_dilate_E0 hAexp hAℝ f).const_mul
          (((2 * (B : ℝ) + 1) ^ d) * ‖φ‖ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs (fun _ ↦ ?_)
      (fun J ↦ fc_tail_le hAdet hAℝ φ B hsupp f J)
    exact Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hsplit : ∀ J : ℕ, LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f = head J + tail J := fun J ↦ by
    have hbes := besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw (-(J : ℤ))
    have hsum_all : Summable (fun k : Fin d → ℤ ↦
        ‖⟪f, (dilateIntL2 A ^ (-(J : ℤ))) (translateL2 (intVec k) φ)⟫_ℂ‖ ^ 2) := by
      simpa only [norm_inner_symm] using hbes.summable f
    rw [LJ_def]
    exact fc_tsum_modCube_split B _ (fun _ ↦ sq_nonneg _) hsum_all
  rw [show (fun J : ℕ ↦ LJ hAexp hAdet hpart hlaw (-(J : ℤ)) f) = fun J ↦ head J + tail J from
    funext hsplit]
  simpa using hhead.add htail

end NegativeScaleDecay

end Papers.arxiv_1608_00208
