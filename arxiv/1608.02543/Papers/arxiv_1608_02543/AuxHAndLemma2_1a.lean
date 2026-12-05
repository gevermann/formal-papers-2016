module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02543.CountingDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.Contour.Argument.Principle
import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers

/-!
# Auxiliary Function H and Lemma 2.1a

Defines the auxiliary Nevanlinna difference function `auxiliaryH F G` (`H` of `(2.1)` in
`main.tex:180`) and proves Lemma 2.1a (`main.tex:181`), bounding the pole counting function
`N(r, ∞; H)` by reduced zero, pole, `1`-point, and critical-zero counting functions under
standard Lean axioms.

## Main declarations

* `auxiliaryH`, `auxiliaryH_def`, `auxiliaryH_apply`, `meromorphic_auxiliaryH`: the auxiliary
  meromorphic function `H = (F'' / F' - 2 F' / (F - 1)) - (G'' / G' - 2 G' / (G - 1))`.
* `lemma2_1a_ge_one`, `lemma2_1a`, `lemma2_1a_nat_ge_one`, `lemma2_1a_nat`: upper bound for
  `logCounting (auxiliaryH F G) ⊤ r` in terms of the nine restricted reduced counting functions.

## Source correspondence

* `main.tex`, Section 2, equation `(2.1)` (line 180) and
  Lemma 2.1a (lines 181–182).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Auxiliary Function `H` -/

/-- Auxiliary meromorphic function `H = (F'' / F' - 2 F' / (F - 1)) - (G'' / G' - 2 G' / (G - 1))`
(`main.tex:180`, equation `(2.1)`). -/
noncomputable def auxiliaryH (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
  (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1))

/-- Unapplied definitional formula for `auxiliaryH`. -/
theorem auxiliaryH_def (F G : ℂ → ℂ) :
    auxiliaryH F G = fun z ↦
      (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
      (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)) := by rfl

/-- Pointwise definitional formula for `auxiliaryH`. -/
@[simp]
theorem auxiliaryH_apply (F G : ℂ → ℂ) (z : ℂ) :
    auxiliaryH F G z =
      (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
      (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)) := by rfl

/-- `auxiliaryH F G` is meromorphic on `ℂ` whenever `F` and `G` are meromorphic. -/
theorem meromorphic_auxiliaryH {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (auxiliaryH F G) := by
  have heq : auxiliaryH F G =
      (deriv (deriv F) / deriv F - (fun _ ↦ (2 : ℂ)) * deriv F / (F - fun _ ↦ 1)) -
      (deriv (deriv G) / deriv G - (fun _ ↦ (2 : ℂ)) * deriv G / (G - fun _ ↦ 1)) := by
    ext z
    simp only [auxiliaryH_apply, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  rw [heq]
  exact ((hF.deriv.deriv.div hF.deriv).sub
      (((Meromorphic.const 2).mul hF.deriv).div (hF.sub (Meromorphic.const 1)))).sub
    ((hG.deriv.deriv.div hG.deriv).sub
      (((Meromorphic.const 2).mul hG.deriv).div (hG.sub (Meromorphic.const 1))))

/-! ### Local Principal-Part Helpers for `Lemma 2.1a` -/

private lemma auxiliaryH_eq_logDeriv (F G : ℂ → ℂ) (z : ℂ) :
    auxiliaryH F G z =
      (logDeriv (deriv F) z - 2 * logDeriv (fun w ↦ F w - 1) z) -
      (logDeriv (deriv G) z - 2 * logDeriv (fun w ↦ G w - 1) z) := by
  simp only [auxiliaryH_apply, logDeriv_apply, deriv_sub_const]
  ring

private lemma meromorphicOrderAt_sub_one_ne_top {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - 1) z ≠ ⊤ := by
  intro htop
  have hm : Meromorphic (fun w ↦ f w - 1) := hf.meromorphic.sub (Meromorphic.const 1)
  have hev : (fun w ↦ f w - 1) =ᶠ[codiscrete ℂ] 0 :=
    (hm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
  exact hf.2 ⟨1, hev.mono fun w hw ↦ sub_eq_zero.mp hw⟩

private lemma not_deriv_eventuallyEq_zero {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) :
    ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := by
  intro hd0
  have hnn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hneg
    lift meromorphicOrderAt f z to ℤ using (hf.meromorphicOrderAt_ne_top z) with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hdord : meromorphicOrderAt (deriv f) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hn_neg.ne) hn.symm
    have hcod : deriv f =ᶠ[𝓝[≠] z] 0 := hd0.filter_mono (nhdsNE_le_codiscrete z)
    have htop : meromorphicOrderAt (deriv f) z = ⊤ := by
      rw [meromorphicOrderAt_congr hcod]
      simp
    rw [hdord] at htop
    exact WithTop.coe_ne_top htop
  set f₀ := toMeromorphicNFOn f univ
  have hf_eq : f =ᶠ[codiscrete ℂ] f₀ :=
    toMeromorphicNFOn_eqOn_codiscrete hf.meromorphic.meromorphicOn
  have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hf₀_an : ∀ z : ℂ, AnalyticAt ℂ f₀ z := fun z ↦ by
    rw [← (hf₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphic.meromorphicOn (mem_univ z)]
    exact hnn z
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hderiv_zero : ∀ z : ℂ, deriv f₀ z = 0 := fun z ↦ by
    have hnhds : f₀ =ᶠ[𝓝[≠] z] f :=
      hf.meromorphic.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
    have hd_eq : deriv f₀ =ᶠ[𝓝[≠] z] 0 :=
      hnhds.nhdsNE_deriv.trans (hd0.filter_mono (nhdsNE_le_codiscrete z))
    have hlim1 : Tendsto (deriv f₀) (𝓝[≠] z) (𝓝 (deriv f₀ z)) :=
      (hf₀_an z).deriv.continuousAt.continuousWithinAt
    have hlim2 : Tendsto (deriv f₀) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' hd_eq.symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hconst : ∀ z : ℂ, f₀ z = f₀ 0 := fun z ↦ is_const_of_deriv_eq_zero hf₀_diff hderiv_zero z 0
  exact hf.2 ⟨f₀ 0, hf_eq.mono fun z hz ↦ hz.trans (hconst z)⟩

private lemma meromorphicOrderAt_deriv_ne_top {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (z : ℂ) :
    meromorphicOrderAt (deriv f) z ≠ ⊤ := fun htop ↦
  not_deriv_eventuallyEq_zero hf
    ((hf.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

private lemma meromorphicOrderAt_deriv_nonneg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hnn : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (deriv f) z := by
  obtain ⟨g, hg_an, hg_eq⟩ := hf.meromorphicOrderAt_nonneg_iff.mp hnn
  rw [meromorphicOrderAt_congr hg_eq.nhdsNE_deriv]
  exact hg_an.deriv.meromorphicOrderAt_nonneg

private noncomputable def auxResidue (f : ℂ → ℂ) (z : ℂ) : ℤ :=
  (meromorphicOrderAt (deriv f) z).untop₀ -
    2 * (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀

private lemma logDeriv_block_eventuallyEq_principalPart {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) (z : ℂ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z ∧
      (fun w ↦ logDeriv (deriv f) w - 2 * logDeriv (fun u ↦ f u - 1) w) =ᶠ[𝓝[≠] z]
        fun w ↦ (auxResidue f z : ℂ) * (w - z)⁻¹ + r w := by
  have hd_ne : meromorphicOrderAt (deriv f) z ≠ ⊤ := meromorphicOrderAt_deriv_ne_top hf z
  have h1_ne : meromorphicOrderAt (fun w ↦ f w - 1) z ≠ ⊤ :=
    meromorphicOrderAt_sub_one_ne_top hf z
  set n₁ : ℤ := (meromorphicOrderAt (deriv f) z).untop₀
  set n₂ : ℤ := (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀
  have hn₁ : meromorphicOrderAt (deriv f) z = (n₁ : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hd_ne).symm
  have hn₂ : meromorphicOrderAt (fun w ↦ f w - 1) z = (n₂ : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top h1_ne).symm
  obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (hf.meromorphic.deriv z) hn₁
  obtain ⟨g₂, hg₂_an, hg₂_ne, hg₂_eq⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart
      ((hf.meromorphic.sub (Meromorphic.const 1)) z) hn₂
  refine ⟨fun w ↦ logDeriv g₁ w - 2 * logDeriv g₂ w, ?_, ?_⟩
  · exact (AnalyticAt.logDeriv hg₁_an hg₁_ne).sub
      (analyticAt_const.mul (AnalyticAt.logDeriv hg₂_an hg₂_ne))
  · filter_upwards [hg₁_eq, hg₂_eq] with w hw₁ hw₂
    have hw₂' : logDeriv (fun u ↦ f u - 1) w = (n₂ : ℂ) * (w - z)⁻¹ + logDeriv g₂ w := hw₂
    rw [hw₁, hw₂']
    simp only [auxResidue, n₁, n₂, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring

private lemma auxiliaryH_eventuallyEq_principalPart {F G : ℂ → ℂ}
    (hF : NonConstantMeromorphic F) (hG : NonConstantMeromorphic G) (z : ℂ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z ∧
      auxiliaryH F G =ᶠ[𝓝[≠] z] fun w ↦
        ((auxResidue F z - auxResidue G z : ℤ) : ℂ) * (w - z)⁻¹ + r w := by
  obtain ⟨rF, hrF_an, hrF_eq⟩ := logDeriv_block_eventuallyEq_principalPart hF z
  obtain ⟨rG, hrG_an, hrG_eq⟩ := logDeriv_block_eventuallyEq_principalPart hG z
  refine ⟨fun w ↦ rF w - rG w, hrF_an.sub hrG_an, ?_⟩
  filter_upwards [hrF_eq, hrG_eq] with w hwF hwG
  rw [auxiliaryH_eq_logDeriv, hwF, hwG]
  simp only [Int.cast_sub]
  ring

private lemma poleMultiplicity_auxiliaryH_le_one {F G : ℂ → ℂ}
    (hF : NonConstantMeromorphic F) (hG : NonConstantMeromorphic G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    poleMultiplicity (auxiliaryH F G) z ≤ 1 := by
  have hH_mero : Meromorphic (auxiliaryH F G) :=
    meromorphic_auxiliaryH hF.meromorphic hG.meromorphic
  have hH_ord_ne : meromorphicOrderAt (auxiliaryH F G) z ≠ ⊤ := fun htop ↦
    hH ((hH_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  obtain ⟨r, hr_an, hr_eq⟩ := auxiliaryH_eventuallyEq_principalPart hF hG z
  set c : ℂ := ((auxResidue F z - auxResidue G z : ℤ) : ℂ)
  have hinv_m : MeromorphicAt (fun w : ℂ ↦ (w - z)⁻¹) z :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt).inv
  have hterm_m : MeromorphicAt (fun w ↦ c * (w - z)⁻¹) z :=
    analyticAt_const.meromorphicAt.mul hinv_m
  have hinv_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - z)⁻¹) z = ((-1 : ℤ) : WithTop ℤ) := by
    have hinv_eq : (fun w : ℂ ↦ (w - z)⁻¹) = (· - z) ^ (-1 : ℤ) := by
      ext w; exact (zpow_neg_one (w - z)).symm
    rw [hinv_eq]
    exact meromorphicOrderAt_zpow_id_sub_const
  have hterm_ord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ c * (w - z)⁻¹) z := by
    change ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ c) * fun w ↦ (w - z)⁻¹) z
    rw [meromorphicOrderAt_mul analyticAt_const.meromorphicAt hinv_m, hinv_ord]
    by_cases hc : c = 0
    · simp [meromorphicOrderAt_const, hc]
    · simp [meromorphicOrderAt_const, hc]
  have hle : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (auxiliaryH F G) z := by
    rw [meromorphicOrderAt_congr hr_eq]
    exact (le_min hterm_ord (le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0)
      hr_an.meromorphicOrderAt_nonneg)).trans
      (meromorphicOrderAt_add hterm_m hr_an.meromorphicAt)
  lift meromorphicOrderAt (auxiliaryH F G) z to ℤ using hH_ord_ne with k hk
  have hk_ge : (-1 : ℤ) ≤ k := WithTop.coe_le_coe.mp hle
  rw [poleMultiplicity_def, divisor_apply hH_mero.meromorphicOn (mem_univ z), ← hk,
    WithTop.untop₀_coe]
  omega

private lemma poleMultiplicity_auxiliaryH_eq_zero_of_auxResidue_eq {F G : ℂ → ℂ}
    (hF : NonConstantMeromorphic F) (hG : NonConstantMeromorphic G) {z : ℂ}
    (hres : auxResidue F z = auxResidue G z) :
    poleMultiplicity (auxiliaryH F G) z = 0 := by
  obtain ⟨r, hr_an, hr_eq⟩ := auxiliaryH_eventuallyEq_principalPart hF hG z
  have hr_eq' : auxiliaryH F G =ᶠ[𝓝[≠] z] r := by
    filter_upwards [hr_eq] with w hw
    simpa [hres] using hw
  have hnn : 0 ≤ meromorphicOrderAt (auxiliaryH F G) z := by
    rw [meromorphicOrderAt_congr hr_eq']
    exact hr_an.meromorphicOrderAt_nonneg
  have hH_mero : Meromorphic (auxiliaryH F G) :=
    meromorphic_auxiliaryH hF.meromorphic hG.meromorphic
  have hdiv_nn : 0 ≤ divisor (auxiliaryH F G) univ z := by
    rw [divisor_apply hH_mero.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr hnn
  rw [poleMultiplicity_def]
  omega

/-! ### Local Valuation Analysis of `auxResidue` -/

private lemma auxResidue_of_pole {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) {z : ℂ}
    (hpole : 0 < valMult f ⊤ z) :
    auxResidue f z = (valMult f ⊤ z : ℤ) - 1 := by
  set k : ℤ := (meromorphicOrderAt f z).untop₀
  have hord : meromorphicOrderAt f z = (k : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top (hf.meromorphicOrderAt_ne_top z)).symm
  have hdiv : divisor f univ z = k := by
    rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)]
  have hmult : (valMult f ⊤ z : ℤ) = -k := by
    rw [valMult_top, poleMultiplicity_def, hdiv]
    have hpos : 0 < (-k).toNat := by simpa [valMult_top, poleMultiplicity_def, hdiv] using hpole
    omega
  have hk_neg : k < 0 := by omega
  have h1_ord : meromorphicOrderAt (fun w ↦ f w - 1) z = (k : WithTop ℤ) := by
    have hadd : (fun w ↦ f w - 1) = f + fun _ ↦ (-1 : ℂ) := by ext w; simp [sub_eq_add_neg]
    have hc_ord : meromorphicOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z = 0 := by
      rw [meromorphicOrderAt_const, ite_eq_right_iff.mpr (by norm_num)]
    have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z := by
      rw [hord, hc_ord]
      exact_mod_cast hk_neg
    rw [hadd, meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt hlt, hord]
  have hd_ord : meromorphicOrderAt (deriv f) z = ((k - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hk_neg.ne) hord
  rw [auxResidue, hd_ord, h1_ord, WithTop.untop₀_coe, WithTop.untop₀_coe, hmult]
  omega

private lemma meromorphicOrderAt_nonneg_of_pole_zero {f : ℂ → ℂ} (hf : NonConstantMeromorphic f)
    {z : ℂ} (h0 : valMult f ⊤ z = 0) :
    0 ≤ meromorphicOrderAt f z := by
  have hdiv : divisor f univ z = (meromorphicOrderAt f z).untop₀ :=
    divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)
  have hmult0 : (-(divisor f univ z)).toNat = 0 := by
    simpa [valMult_top, poleMultiplicity_def] using h0
  have huntop : 0 ≤ (meromorphicOrderAt f z).untop₀ := by omega
  rw [← WithTop.coe_untop₀_of_ne_top (hf.meromorphicOrderAt_ne_top z)]
  exact_mod_cast huntop

private lemma auxResidue_of_one_point {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) {z : ℂ}
    (hone : 0 < valMult f (1 : ℂ) z) :
    auxResidue f z = -((valMult f (1 : ℂ) z : ℤ) + 1) := by
  have hm1 : Meromorphic (fun w ↦ f w - 1) := hf.meromorphic.sub (Meromorphic.const 1)
  have h1_ne : meromorphicOrderAt (fun w ↦ f w - 1) z ≠ ⊤ :=
    meromorphicOrderAt_sub_one_ne_top hf z
  set n : ℤ := (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀
  have h1_ord : meromorphicOrderAt (fun w ↦ f w - 1) z = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top h1_ne).symm
  have hdiv1 : divisor (fun w ↦ f w - 1) univ z = n :=
    divisor_apply hm1.meromorphicOn (mem_univ z)
  have hmult : (valMult f (1 : ℂ) z : ℤ) = n := by
    have hpos : 0 < n.toNat := by rwa [valMult_coe, zeroMultiplicity_def, hdiv1] at hone
    rw [valMult_coe, zeroMultiplicity_def, hdiv1]
    omega
  have hn_pos : 0 < n := by omega
  have hd_eq : deriv (fun w ↦ f w - 1) = deriv f := by
    ext w
    exact deriv_sub_const 1
  have hd_ord : meromorphicOrderAt (deriv f) z = ((n - 1 : ℤ) : WithTop ℤ) := by
    rw [← hd_eq]
    exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hn_pos.ne') h1_ord
  rw [auxResidue, hd_ord, h1_ord, WithTop.untop₀_coe, WithTop.untop₀_coe, hmult]
  omega

private lemma auxResidue_eq_zero_of_regular {f : ℂ → ℂ} (hf : NonConstantMeromorphic f) {z : ℂ}
    (hpole0 : valMult f ⊤ z = 0) (hone0 : valMult f (1 : ℂ) z = 0)
    (hzero_lt : valMult f 0 z < 2)
    (hcrit : ¬ (0 < valMult (deriv f) 0 z ∧ valMult f 0 z = 0 ∧ valMult f (1 : ℂ) z = 0)) :
    auxResidue f z = 0 := by
  have hf_nn : 0 ≤ meromorphicOrderAt f z := meromorphicOrderAt_nonneg_of_pole_zero hf hpole0
  have hm1 : Meromorphic (fun w ↦ f w - 1) := hf.meromorphic.sub (Meromorphic.const 1)
  have h1_nn : 0 ≤ meromorphicOrderAt (fun w ↦ f w - 1) z := by
    have hadd : (fun w ↦ f w - 1) = f + fun _ ↦ (-1 : ℂ) := by ext w; simp [sub_eq_add_neg]
    have hc_nn : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z :=
      analyticAt_const.meromorphicOrderAt_nonneg
    rw [hadd]
    exact (le_min hf_nn hc_nn).trans (meromorphicOrderAt_add (hf.meromorphic z)
      analyticAt_const.meromorphicAt)
  have h1_untop_nn : 0 ≤ (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀ :=
    WithTop.untop₀_nonneg.mpr h1_nn
  have h1_untop_eq : (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀ = 0 := by
    have hdiv1 : divisor (fun w ↦ f w - 1) univ z =
        (meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀ :=
      divisor_apply hm1.meromorphicOn (mem_univ z)
    have htoNat : ((meromorphicOrderAt (fun w ↦ f w - 1) z).untop₀).toNat = 0 := by
      rwa [valMult_coe, zeroMultiplicity_def, hdiv1] at hone0
    omega
  have hd_nn : 0 ≤ meromorphicOrderAt (deriv f) z :=
    meromorphicOrderAt_deriv_nonneg (hf.meromorphic z) hf_nn
  have hd_untop_nn : 0 ≤ (meromorphicOrderAt (deriv f) z).untop₀ :=
    WithTop.untop₀_nonneg.mpr hd_nn
  have hdiv_f : divisor f univ z = (meromorphicOrderAt f z).untop₀ :=
    divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)
  have hf_untop_nn : 0 ≤ (meromorphicOrderAt f z).untop₀ := WithTop.untop₀_nonneg.mpr hf_nn
  have hf_lt2 : (meromorphicOrderAt f z).untop₀ < 2 := by
    have : ((meromorphicOrderAt f z).untop₀).toNat < 2 := by
      rwa [valMult_zero, zeroMultiplicity_def, hdiv_f] at hzero_lt
    omega
  have hd_untop_eq : (meromorphicOrderAt (deriv f) z).untop₀ = 0 := by
    rcases (by omega : (meromorphicOrderAt f z).untop₀ = 0 ∨
        (meromorphicOrderAt f z).untop₀ = 1) with hf0 | hf1
    · have hzero0 : valMult f 0 z = 0 := by
        simp [valMult_zero, zeroMultiplicity_def, hdiv_f, hf0]
      have hcrit0 : valMult (deriv f) 0 z = 0 := by
        by_contra hpos
        exact hcrit ⟨Nat.pos_of_ne_zero hpos, hzero0, hone0⟩
      have hdiv_d : divisor (deriv f) univ z = (meromorphicOrderAt (deriv f) z).untop₀ :=
        divisor_apply hf.meromorphic.deriv.meromorphicOn (mem_univ z)
      have htoNat : ((meromorphicOrderAt (deriv f) z).untop₀).toNat = 0 := by
        rwa [valMult_zero, zeroMultiplicity_def, hdiv_d] at hcrit0
      omega
    · have hford : meromorphicOrderAt f z = (1 : WithTop ℤ) := by
        rw [← WithTop.coe_untop₀_of_ne_top (hf.meromorphicOrderAt_ne_top z), hf1]
        rfl
      have hd_ord : meromorphicOrderAt (deriv f) z = ((1 - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (by norm_num) hford
      rw [hd_ord, WithTop.untop₀_coe]
      norm_num
  rw [auxResidue, hd_untop_eq, h1_untop_eq]
  norm_num

/-! ### Pointwise Divisor Comparison and `Lemma 2.1a` -/

private lemma one_le_truncate_filterDivisor_of {D : Function.locallyFinsupp ℂ ℤ}
    {P : ℂ → Prop} {z : ℂ} (hp : P z) (hD : 1 ≤ D z) :
    (1 : ℤ) ≤ (filterDivisor D P).truncate₁ z := by
  classical
  simp only [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
  split_ifs
  exact le_min hD le_rfl

private lemma add_one_le_enat_of_lt {m : ℕ∞} {p : ℕ} (hlt : m < (p : ℕ∞)) :
    m + 1 ≤ (p : ℕ∞) := by
  cases m with
  | top => exact False.elim (not_lt_of_ge le_top hlt)
  | coe k =>
    have hk : k < p := by exact_mod_cast hlt
    exact_mod_cast Nat.succ_le_of_lt hk

private lemma poleMultiplicity_auxiliaryH_le_sum_divisors {F G : ℂ → ℂ}
    (hF : NonConstantMeromorphic F) (hG : NonConstantMeromorphic G) (m : ℕ∞)
    (hshare1 : ShareTruncatedIM m (1 : ℂ) F G) (hshareInf : ShareValueIM ⊤ F G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0)) :
    (divisor (auxiliaryH F G) univ)⁻ ≤
      (filterDivisor (valDivisor F 0) (fun z ↦ 2 ≤ valMult F 0 z)).truncate₁ +
      (filterDivisor (valDivisor G 0) (fun z ↦ 2 ≤ valMult G 0 z)).truncate₁ +
      (filterDivisor (valDivisor F ⊤ + valDivisor G ⊤)
        (fun z ↦ 0 < valMult F ⊤ z ∧ 0 < valMult G ⊤ z ∧
          valMult F ⊤ z ≠ valMult G ⊤ z)).truncate₁ +
      (filterDivisor (valDivisor F (1 : ℂ))
        (fun z ↦ m + 1 ≤ (valMult F (1 : ℂ) z : ℕ∞) ∧ valMult G (1 : ℂ) z = 0)).truncate₁ +
      (filterDivisor (valDivisor G (1 : ℂ))
        (fun z ↦ m + 1 ≤ (valMult G (1 : ℂ) z : ℕ∞) ∧ valMult F (1 : ℂ) z = 0)).truncate₁ +
      (filterDivisor (valDivisor F (1 : ℂ))
        (fun z ↦ 0 < valMult G (1 : ℂ) z ∧ valMult G (1 : ℂ) z < valMult F (1 : ℂ) z)).truncate₁ +
      (filterDivisor (valDivisor G (1 : ℂ))
        (fun z ↦ 0 < valMult F (1 : ℂ) z ∧ valMult F (1 : ℂ) z < valMult G (1 : ℂ) z)).truncate₁ +
      (filterDivisor (valDivisor (deriv F) 0)
        (fun z ↦ valMult F 0 z = 0 ∧ valMult F (1 : ℂ) z = 0)).truncate₁ +
      (filterDivisor (valDivisor (deriv G) 0)
        (fun z ↦ valMult G 0 z = 0 ∧ valMult G (1 : ℂ) z = 0)).truncate₁ := by
  intro z
  change (divisor (auxiliaryH F G) univ)⁻ z ≤ _
  set D1 := (filterDivisor (valDivisor F 0) (fun w ↦ 2 ≤ valMult F 0 w)).truncate₁
  set D2 := (filterDivisor (valDivisor G 0) (fun w ↦ 2 ≤ valMult G 0 w)).truncate₁
  set D3 := (filterDivisor (valDivisor F ⊤ + valDivisor G ⊤)
    (fun w ↦ 0 < valMult F ⊤ w ∧ 0 < valMult G ⊤ w ∧ valMult F ⊤ w ≠ valMult G ⊤ w)).truncate₁
  set D4 := (filterDivisor (valDivisor F (1 : ℂ))
    (fun w ↦ m + 1 ≤ (valMult F (1 : ℂ) w : ℕ∞) ∧ valMult G (1 : ℂ) w = 0)).truncate₁
  set D5 := (filterDivisor (valDivisor G (1 : ℂ))
    (fun w ↦ m + 1 ≤ (valMult G (1 : ℂ) w : ℕ∞) ∧ valMult F (1 : ℂ) w = 0)).truncate₁
  set D6 := (filterDivisor (valDivisor F (1 : ℂ))
    (fun w ↦ 0 < valMult G (1 : ℂ) w ∧ valMult G (1 : ℂ) w < valMult F (1 : ℂ) w)).truncate₁
  set D7 := (filterDivisor (valDivisor G (1 : ℂ))
    (fun w ↦ 0 < valMult F (1 : ℂ) w ∧ valMult F (1 : ℂ) w < valMult G (1 : ℂ) w)).truncate₁
  set D8 := (filterDivisor (valDivisor (deriv F) 0)
    (fun w ↦ valMult F 0 w = 0 ∧ valMult F (1 : ℂ) w = 0)).truncate₁
  set D9 := (filterDivisor (valDivisor (deriv G) 0)
    (fun w ↦ valMult G 0 w = 0 ∧ valMult G (1 : ℂ) w = 0)).truncate₁
  have hD1 : 0 ≤ D1 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg F 0) _) z
  have hD2 : 0 ≤ D2 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg G 0) _) z
  have hD3 : 0 ≤ D3 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (add_nonneg (valDivisor_nonneg F ⊤) (valDivisor_nonneg G ⊤)) _) z
  have hD4 : 0 ≤ D4 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg F (1 : ℂ)) _) z
  have hD5 : 0 ≤ D5 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg G (1 : ℂ)) _) z
  have hD6 : 0 ≤ D6 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg F (1 : ℂ)) _) z
  have hD7 : 0 ≤ D7 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg G (1 : ℂ)) _) z
  have hD8 : 0 ≤ D8 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg (deriv F) 0) _) z
  have hD9 : 0 ≤ D9 z := Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one
    (filterDivisor_nonneg (valDivisor_nonneg (deriv G) 0) _) z
  have hH_neg :
      (divisor (auxiliaryH F G) univ)⁻ z = (poleMultiplicity (auxiliaryH F G) z : ℤ) := by
    rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    omega
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
  change (divisor (auxiliaryH F G) univ)⁻ z ≤
    D1 z + D2 z + D3 z + D4 z + D5 z + D6 z + D7 z + D8 z + D9 z
  rw [hH_neg]
  have hle1 : poleMultiplicity (auxiliaryH F G) z ≤ 1 :=
    poleMultiplicity_auxiliaryH_le_one hF hG hH z
  by_cases hpoleH : poleMultiplicity (auxiliaryH F G) z = 0
  · rw [hpoleH, Int.ofNat_zero]
    linarith
  have hres_ne : auxResidue F z ≠ auxResidue G z := fun heq ↦
    hpoleH (poleMultiplicity_auxiliaryH_eq_zero_of_auxResidue_eq hF hG heq)
  have hH_le_one_int : (poleMultiplicity (auxiliaryH F G) z : ℤ) ≤ 1 := by exact_mod_cast hle1
  have hinf_iff : 0 < valMult F ⊤ z ↔ 0 < valMult G ⊤ z :=
    (shareValueIM_iff ⊤ F G).mp hshareInf z
  by_cases hFp : 0 < valMult F ⊤ z
  · have hGp : 0 < valMult G ⊤ z := hinf_iff.mp hFp
    have hF_res : auxResidue F z = (valMult F ⊤ z : ℤ) - 1 := auxResidue_of_pole hF hFp
    have hG_res : auxResidue G z = (valMult G ⊤ z : ℤ) - 1 := auxResidue_of_pole hG hGp
    have hne : valMult F ⊤ z ≠ valMult G ⊤ z := fun heq ↦
      hres_ne (by rw [hF_res, hG_res, heq])
    have hD3_one : 1 ≤ D3 z := by
      refine one_le_truncate_filterDivisor_of ⟨hFp, hGp, hne⟩ ?_
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, ← int_cast_valMult]
      omega
    linarith
  have hFp0 : valMult F ⊤ z = 0 := Nat.eq_zero_of_not_pos hFp
  have hGp0 : valMult G ⊤ z = 0 := Nat.eq_zero_of_not_pos fun hGp ↦ hFp (hinf_iff.mpr hGp)
  by_cases hF2 : 2 ≤ valMult F 0 z
  · have hD1_one : 1 ≤ D1 z := by
      refine one_le_truncate_filterDivisor_of hF2 ?_
      rw [← int_cast_valMult]
      omega
    linarith
  by_cases hG2 : 2 ≤ valMult G 0 z
  · have hD2_one : 1 ≤ D2 z := by
      refine one_le_truncate_filterDivisor_of hG2 ?_
      rw [← int_cast_valMult]
      omega
    linarith
  by_cases hFc : 0 < valMult (deriv F) 0 z ∧ valMult F 0 z = 0 ∧ valMult F (1 : ℂ) z = 0
  · have hD8_one : 1 ≤ D8 z := by
      refine one_le_truncate_filterDivisor_of hFc.2 ?_
      rw [← int_cast_valMult]
      exact_mod_cast hFc.1
    linarith
  by_cases hGc : 0 < valMult (deriv G) 0 z ∧ valMult G 0 z = 0 ∧ valMult G (1 : ℂ) z = 0
  · have hD9_one : 1 ≤ D9 z := by
      refine one_le_truncate_filterDivisor_of hGc.2 ?_
      rw [← int_cast_valMult]
      exact_mod_cast hGc.1
    linarith
  have hF_lt2 : valMult F 0 z < 2 := Nat.lt_of_not_le hF2
  have hG_lt2 : valMult G 0 z < 2 := Nat.lt_of_not_le hG2
  have hsh1 := (shareTruncatedIM_iff m (1 : ℂ) F G).mp hshare1 z
  by_cases hF1 : 0 < valMult F (1 : ℂ) z
  · by_cases hG1 : 0 < valMult G (1 : ℂ) z
    · have hF_res : auxResidue F z = -((valMult F (1 : ℂ) z : ℤ) + 1) :=
        auxResidue_of_one_point hF hF1
      have hG_res : auxResidue G z = -((valMult G (1 : ℂ) z : ℤ) + 1) :=
        auxResidue_of_one_point hG hG1
      have hne : valMult F (1 : ℂ) z ≠ valMult G (1 : ℂ) z := fun heq ↦
        hres_ne (by rw [hF_res, hG_res, heq])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hD7_one : 1 ≤ D7 z := by
          refine one_le_truncate_filterDivisor_of ⟨hF1, hlt⟩ ?_
          rw [← int_cast_valMult]
          exact_mod_cast hG1
        linarith
      · have hD6_one : 1 ≤ D6 z := by
          refine one_le_truncate_filterDivisor_of ⟨hG1, hgt⟩ ?_
          rw [← int_cast_valMult]
          exact_mod_cast hF1
        linarith
    · have hG10 : valMult G (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos hG1
      have hm_lt : m < (valMult F (1 : ℂ) z : ℕ∞) := by
        by_contra! hle
        have hmemG := hsh1.mp ⟨hF1, hle⟩
        omega
      have hm_add : m + 1 ≤ (valMult F (1 : ℂ) z : ℕ∞) := add_one_le_enat_of_lt hm_lt
      have hD4_one : 1 ≤ D4 z := by
        refine one_le_truncate_filterDivisor_of ⟨hm_add, hG10⟩ ?_
        rw [← int_cast_valMult]
        exact_mod_cast hF1
      linarith
  · have hF10 : valMult F (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos hF1
    have hF_res0 : auxResidue F z = 0 :=
      auxResidue_eq_zero_of_regular hF hFp0 hF10 hF_lt2 hFc
    have hG1 : 0 < valMult G (1 : ℂ) z := by
      by_contra hG1'
      have hG10 : valMult G (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos hG1'
      have hG_res0 : auxResidue G z = 0 :=
        auxResidue_eq_zero_of_regular hG hGp0 hG10 hG_lt2 hGc
      exact hres_ne (hF_res0.trans hG_res0.symm)
    have hm_lt : m < (valMult G (1 : ℂ) z : ℕ∞) := by
      by_contra! hle
      have hmemF := hsh1.mpr ⟨hG1, hle⟩
      omega
    have hm_add : m + 1 ≤ (valMult G (1 : ℂ) z : ℕ∞) := add_one_le_enat_of_lt hm_lt
    have hD5_one : 1 ≤ D5 z := by
      refine one_le_truncate_filterDivisor_of ⟨hm_add, hF10⟩ ?_
      rw [← int_cast_valMult]
      exact_mod_cast hG1
    linarith

/-- **Lemma 2.1a** (`main.tex:181`) for `1 ≤ r` and truncation weight `m : ℕ∞`. -/
theorem lemma2_1a_ge_one {F G : ℂ → ℂ} (hF : NonConstantMeromorphic F)
    (hG : NonConstantMeromorphic G) (m : ℕ∞)
    (hshare1 : ShareTruncatedIM m (1 : ℂ) F G)
    (hshareInf : ShareValueIM ⊤ F G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0))
    {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.logCounting (auxiliaryH F G) ⊤ r ≤
      reducedCountingGe F 0 2 r +
      reducedCountingGe G 0 2 r +
      countingDiffMult F G ⊤ r +
      countingGeMissingENat F G (1 : ℂ) m r +
      countingGeMissingENat G F (1 : ℂ) m r +
      countingLargeDiff F G (1 : ℂ) r +
      countingLargeDiff G F (1 : ℂ) r +
      reducedCountingCriticalZero F r +
      reducedCountingCriticalZero G r := by
  have hle := Function.locallyFinsuppWithin.logCounting_le
    (poleMultiplicity_auxiliaryH_le_sum_divisors hF hG m hshare1 hshareInf hH) hr
  rw [← ValueDistribution.logCounting_top] at hle
  simpa only [map_add, Pi.add_apply, reducedCountingGe_def, countingDiffMult_def,
    countingGeMissingENat_def, countingLargeDiff_def, reducedCountingCriticalZero_def] using hle

/-- **Lemma 2.1a** (`main.tex:181`) eventually as `r → ∞` for truncation weight `m : ℕ∞`. -/
theorem lemma2_1a {F G : ℂ → ℂ} (hF : NonConstantMeromorphic F)
    (hG : NonConstantMeromorphic G) (m : ℕ∞)
    (hshare1 : ShareTruncatedIM m (1 : ℂ) F G)
    (hshareInf : ShareValueIM ⊤ F G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0)) :
    ∀ᶠ r : ℝ in atTop,
      ValueDistribution.logCounting (auxiliaryH F G) ⊤ r ≤
        reducedCountingGe F 0 2 r +
        reducedCountingGe G 0 2 r +
        countingDiffMult F G ⊤ r +
        countingGeMissingENat F G (1 : ℂ) m r +
        countingGeMissingENat G F (1 : ℂ) m r +
        countingLargeDiff F G (1 : ℂ) r +
        countingLargeDiff G F (1 : ℂ) r +
        reducedCountingCriticalZero F r +
        reducedCountingCriticalZero G r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact lemma2_1a_ge_one hF hG m hshare1 hshareInf hH hr

/-- **Lemma 2.1a** (`main.tex:181`) for `1 ≤ r` and finite truncation weight `m : ℕ`. -/
theorem lemma2_1a_nat_ge_one {F G : ℂ → ℂ} (hF : NonConstantMeromorphic F)
    (hG : NonConstantMeromorphic G) (m : ℕ)
    (hshare1 : ShareTruncatedIM m (1 : ℂ) F G)
    (hshareInf : ShareValueIM ⊤ F G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0))
    {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.logCounting (auxiliaryH F G) ⊤ r ≤
      reducedCountingGe F 0 2 r +
      reducedCountingGe G 0 2 r +
      countingDiffMult F G ⊤ r +
      countingGeMissing F G (1 : ℂ) m r +
      countingGeMissing G F (1 : ℂ) m r +
      countingLargeDiff F G (1 : ℂ) r +
      countingLargeDiff G F (1 : ℂ) r +
      reducedCountingCriticalZero F r +
      reducedCountingCriticalZero G r := by
  simpa only [countingGeMissingENat_coe] using
    lemma2_1a_ge_one hF hG m hshare1 hshareInf hH hr

/-- **Lemma 2.1a** (`main.tex:181`) eventually as `r → ∞` for finite truncation weight `m : ℕ`. -/
theorem lemma2_1a_nat {F G : ℂ → ℂ} (hF : NonConstantMeromorphic F)
    (hG : NonConstantMeromorphic G) (m : ℕ)
    (hshare1 : ShareTruncatedIM m (1 : ℂ) F G)
    (hshareInf : ShareValueIM ⊤ F G)
    (hH : ¬ (auxiliaryH F G =ᶠ[codiscrete ℂ] 0)) :
    ∀ᶠ r : ℝ in atTop,
      ValueDistribution.logCounting (auxiliaryH F G) ⊤ r ≤
        reducedCountingGe F 0 2 r +
        reducedCountingGe G 0 2 r +
        countingDiffMult F G ⊤ r +
        countingGeMissing F G (1 : ℂ) m r +
        countingGeMissing G F (1 : ℂ) m r +
        countingLargeDiff F G (1 : ℂ) r +
        countingLargeDiff G F (1 : ℂ) r +
        reducedCountingCriticalZero F r +
        reducedCountingCriticalZero G r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact lemma2_1a_nat_ge_one hF hG m hshare1 hshareInf hH hr

end Papers.arxiv_1608_02543
