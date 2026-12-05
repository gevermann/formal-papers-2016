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

public import Papers.arxiv_1603_06085.BoundedCompactToeplitz

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Schatten Class Measure Toeplitz Operators on $L_h^2(\omega)$ (`arXiv:1603.06085v1`)

Formalizes **Theorem 3.4 (`\label{Schatten p class}`, `main.tex:931–936`)** of Zipeng Wang and
Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`),
under standard Lean axioms:

* `memSchatten_toeplitzMeasure_iff`: for every `ω ∈ 𝒜_2`, every sufficiently fine `ε`-lattice `a`,
  every `1 ≤ p < ∞`, and every finite Borel measure `ν`, `T_ν` defines a bounded operator on
  `L_h^2(ω)` in `MemSchatten p` if and only if
  `∑_n (ν(D(a_n, ε)) / |D(a_n, ε)|_ω)^p < ∞`.
* `exists_atomic_lattice_memSchatten_toeplitzMeasure_iff`: joint existential formulation pairing the
  Theorem 2.4 unweighted-kernel atomic decomposition and Theorem 3.4's Schatten-`p` characterization
  on the same `(ε, a)` lattice.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate lp

/-! ### 1. Sub-Probability `ℝ≥0∞` Power Inequality and Countable Spectral Schatten Decomposition -/

private lemma lintegral_rpow_subprob_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hf : AEMeasurable f μ)
    (hw1 : ∫⁻ x, w x ∂μ ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, w x * f x ∂μ) ^ p ≤ ∫⁻ x, w x * f x ^ p ∂μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp1
    set q : ℝ := p / (p - 1)
    have hconj : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp [q]
      rw [inv_div, ← one_div p, ← add_div, show 1 + (p - 1) = p by ring, div_self hp0.ne']
    have hq0 : 0 < q := hconj.symm.pos
    have hae_top : ∀ᵐ x ∂μ, w x ≠ ⊤ :=
      ae_lt_top' hw (hw1.trans_lt ENNReal.one_lt_top).ne |>.mono fun _ h ↦ h.ne
    have hsplit : (fun x ↦ w x * f x) =ᵐ[μ]
        (fun x ↦ w x ^ p⁻¹ * f x) * (fun x ↦ w x ^ q⁻¹) := by
      filter_upwards [hae_top] with x hxt
      simp only [Pi.mul_apply]
      by_cases hx0 : w x = 0
      · simp [hx0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0),
          ENNReal.zero_rpow_of_pos (inv_pos.mpr hq0)]
      · rw [mul_right_comm (w x ^ p⁻¹) (f x) (w x ^ q⁻¹), ← ENNReal.rpow_add _ _ hx0 hxt,
          hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hhold := (lintegral_congr_ae hsplit).trans_le
      (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj ((hw.pow_const p⁻¹).mul hf) (hw.pow_const q⁻¹))
    have hterm1 : ∫⁻ x, (w x ^ p⁻¹ * f x) ^ p ∂μ = ∫⁻ x, w x * f x ^ p ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
        ENNReal.rpow_one]
    have hterm2 : (∫⁻ x, (w x ^ q⁻¹) ^ q ∂μ) ^ (1 / q) ≤ 1 := by
      have h1 : ∫⁻ x, (w x ^ q⁻¹) ^ q ∂μ = ∫⁻ x, w x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
      rw [h1]
      exact (ENNReal.rpow_le_rpow hw1 (one_div_nonneg.mpr hq0.le)).trans_eq (ENNReal.one_rpow _)
    have hle : ∫⁻ x, w x * f x ∂μ ≤ (∫⁻ x, w x * f x ^ p ∂μ) ^ (1 / p) := by
      rw [hterm1] at hhold
      exact hhold.trans ((mul_le_mul' le_rfl hterm2).trans_eq (mul_one _))
    exact (ENNReal.rpow_le_rpow hle hp0.le).trans_eq (by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])

private lemma exists_countable_eigen_schatten {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} (hS : S.IsPositive)
    (hSc : IsCompactOperator S) :
    ∃ (v : ℕ → E) (g : ℕ → ℝ),
      (∀ m : ℕ, 0 ≤ g m) ∧
      (∀ m : ℕ, ‖v m‖ ≤ 1) ∧
      (∀ m : ℕ, RCLike.re ⟪v m, S (v m)⟫_ℂ = g m) ∧
      (∀ u : E, Summable (fun m : ℕ ↦ ‖⟪v m, u⟫_ℂ‖ ^ 2) ∧
        ∑' m : ℕ, ‖⟪v m, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
      (∀ u : E, ENNReal.ofReal (RCLike.re ⟪u, S u⟫_ℂ) =
        ∑' m : ℕ, ENNReal.ofReal (‖⟪v m, u⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m)) ∧
      (∀ {p : ℝ}, 0 < p →
        ∑' k : ℕ, (S.singularValue k : ℝ≥0∞) ^ p = ∑' m : ℕ, ENNReal.ofReal (g m ^ p)) := by
  classical
  obtain ⟨s, b, nu, hb_coe, heig⟩ :=
    hS.isSelfAdjoint.isStarNormal.exists_hilbertBasis_forall_hasEigenvector hSc
  have hSb : ∀ x : s, S (b x) = nu x • b x := fun x ↦ by
    have h := (heig x).apply_eq_smul
    rwa [show (x : E) = b x by rw [hb_coe]] at h
  have hinner_nu : ∀ x : s, ⟪b x, S (b x)⟫_ℂ = nu x := fun x ↦ by
    rw [hSb x, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]; simp
  set lam : s → ℝ := fun x ↦ RCLike.re ⟪b x, S (b x)⟫_ℂ
  have hlam_nn : ∀ x : s, 0 ≤ lam x := fun x ↦ hS.re_inner_nonneg_right (b x)
  have hnu_eq : ∀ x : s, nu x = (lam x : ℂ) := fun x ↦ by
    have hsa : star ⟪b x, S (b x)⟫_ℂ = ⟪b x, S (b x)⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm]
      exact hS.isSelfAdjoint.isSymmetric (b x) (b x)
    have him : (⟪b x, S (b x)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hsa
    rw [← hinner_nu x]
    exact Complex.ext rfl him
  have hnorm_Sb : ∀ x : s, ‖S (b x)‖ = lam x := fun x ↦ by
    rw [hSb x, hnu_eq x, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn x),
      b.orthonormal.1 x, mul_one]
  have hpair : Pairwise fun x y : s ↦ ⟪S (b x), S (b y)⟫_ℂ = 0 := fun x y hxy ↦ by
    change ⟪S (b x), S (b y)⟫_ℂ = 0
    rw [hSb x, hSb y, inner_smul_left, inner_smul_right, b.orthonormal.2 hxy, mul_zero, mul_zero]
  have hsv : ∀ k : ℕ, (S.singularValue k : ℝ) = TauCeti.decreasingRearrangement lam k := fun k ↦ by
    simpa only [hnorm_Sb] using b.singularValue_eq_decreasingRearrangement hpair k
  have hnull : Filter.Tendsto lam cofinite (nhds 0) := by
    simpa only [hnorm_Sb] using b.orthonormal.tendsto_norm_apply_cofinite hSc
  set J : Set s := {x : s | 0 < lam x}
  have hJ_cnt : J.Countable := by
    have hc := hnull.countable_compl_preimage_ker
    rw [ker_nhds] at hc
    exact hc.mono fun x (hx : 0 < lam x) ↦ by simpa using hx.ne'
  have : Countable J := hJ_cnt.to_subtype
  obtain ⟨φ, hφ⟩ := exists_injective_nat J
  set v : ℕ → E := Function.extend φ (fun j : J ↦ b j) 0
  set g : ℕ → ℝ := Function.extend φ (fun j : J ↦ lam j) 0
  have hv_apply : ∀ j : J, v (φ j) = b j := fun j ↦ hφ.extend_apply _ _ j
  have hv_out : ∀ m ∉ Set.range φ, v m = 0 := fun m hm ↦ Function.extend_apply' _ _ _ hm
  have hg_apply : ∀ j : J, g (φ j) = lam j := fun j ↦ hφ.extend_apply _ _ j
  have hg_out : ∀ m ∉ Set.range φ, g m = 0 := fun m hm ↦ Function.extend_apply' _ _ _ hm
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
    by_cases hm : m ∈ Set.range φ
    · rcases hm with ⟨j, rfl⟩; rw [hg_apply j]; exact hlam_nn j
    · rw [hg_out m hm]
  have hv_norm : ∀ m : ℕ, ‖v m‖ ≤ 1 := fun m ↦ by
    by_cases hm : m ∈ Set.range φ
    · rcases hm with ⟨j, rfl⟩; rw [hv_apply j, b.orthonormal.1 j]
    · rw [hv_out m hm, norm_zero]; exact zero_le_one
  have hv_rayleigh : ∀ m : ℕ, RCLike.re ⟪v m, S (v m)⟫_ℂ = g m := fun m ↦ by
    by_cases hm : m ∈ Set.range φ
    · rcases hm with ⟨j, rfl⟩; rw [hv_apply j, hg_apply j]
    · rw [hv_out m hm, hg_out m hm, map_zero, inner_zero_left, map_zero]
  have hbessel : ∀ u : E, Summable (fun m : ℕ ↦ ‖⟪v m, u⟫_ℂ‖ ^ 2) ∧
      ∑' m : ℕ, ‖⟪v m, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    have hsum_s : Summable (fun x : s ↦ ‖⟪b x, u⟫_ℂ‖ ^ 2) := b.summable_norm_sq_inner u
    have hsum_J : Summable (fun j : J ↦ ‖⟪b j, u⟫_ℂ‖ ^ 2) :=
      hsum_s.comp_injective Subtype.val_injective
    have hsupp_m : Function.support (fun m : ℕ ↦ ‖⟪v m, u⟫_ℂ‖ ^ 2) ⊆ Set.range φ := fun m hm ↦ by
      by_contra hout; exact hm (by simp [hv_out m hout])
    have hsum_m : Summable (fun m : ℕ ↦ ‖⟪v m, u⟫_ℂ‖ ^ 2) := by
      refine (Function.Injective.summable_iff hφ ?_).mp (hsum_J.congr fun j ↦ ?_)
      · intro m hm; simp [hv_out m hm]
      · dsimp only [Function.comp_apply]; rw [hv_apply j]
    refine ⟨hsum_m, ?_⟩
    rw [← Function.Injective.tsum_eq hφ hsupp_m]
    have hcongr : ∑' j : J, ‖⟪v (φ j), u⟫_ℂ‖ ^ 2 = ∑' j : J, ‖⟪b j, u⟫_ℂ‖ ^ 2 :=
      tsum_congr fun j ↦ by rw [hv_apply j]
    rw [hcongr]
    exact (Summable.tsum_subtype_le (f := fun x : s ↦ ‖⟪b x, u⟫_ℂ‖ ^ 2) J
      (fun _ ↦ sq_nonneg _) hsum_s).trans_eq (b.tsum_norm_sq_inner u)
  have hquad : ∀ u : E, ENNReal.ofReal (RCLike.re ⟪u, S u⟫_ℂ) =
      ∑' m : ℕ, ENNReal.ofReal (‖⟪v m, u⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m) := fun u ↦ by
    have hrepr : HasSum (fun x : s ↦ ⟪b x, u⟫_ℂ • b x) u := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr u
    have hSu : HasSum (fun x : s ↦ S (⟪b x, u⟫_ℂ • b x)) (S u) := S.hasSum hrepr
    have hinner_s : HasSum (fun x : s ↦ ⟪u, S (⟪b x, u⟫_ℂ • b x)⟫_ℂ) ⟪u, S u⟫_ℂ :=
      (innerSL ℂ u).hasSum hSu
    have hre_s : HasSum (fun x : s ↦ Complex.reCLM ⟪u, S (⟪b x, u⟫_ℂ • b x)⟫_ℂ)
        (RCLike.re ⟪u, S u⟫_ℂ) :=
      Complex.reCLM.hasSum hinner_s
    have hterm_s : (fun x : s ↦ Complex.reCLM ⟪u, S (⟪b x, u⟫_ℂ • b x)⟫_ℂ) =
        fun x : s ↦ ‖⟪b x, u⟫_ℂ‖ ^ 2 * lam x := by
      ext x
      rw [map_smul, inner_smul_right, hSb x, hnu_eq x, inner_smul_right, ← inner_conj_symm (b x) u,
        ← mul_assoc, mul_right_comm _ (lam x : ℂ), Complex.conj_mul', Complex.norm_conj,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    rw [hterm_s] at hre_s
    rw [← hre_s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (hlam_nn x)) hre_s.summable]
    have hsupp_s : Function.support
        (fun x : s ↦ ENNReal.ofReal (‖⟪b x, u⟫_ℂ‖ ^ 2 * lam x)) ⊆ J := fun x hx ↦ by
      by_contra hnot
      have h0 : lam x = 0 := le_antisymm (not_lt.mp hnot) (hlam_nn x)
      exact hx (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset hsupp_s]
    have hsupp_g : Function.support
        (fun m : ℕ ↦ ENNReal.ofReal (‖⟪v m, u⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m)) ⊆ Set.range φ :=
      fun m hm ↦ by
        by_contra hout
        exact hm (by simp [hg_out m hout])
    rw [← Function.Injective.tsum_eq hφ hsupp_g]
    refine tsum_congr fun j ↦ ?_
    rw [hv_apply j, hg_apply j, ENNReal.ofReal_mul (sq_nonneg _)]
  refine ⟨v, g, hg_nn, hv_norm, hv_rayleigh, hbessel, hquad, fun {p} hp ↦ ?_⟩
  have hg_bdd : BddAbove (Set.range g) := by
    obtain ⟨M, hM⟩ := hnull.bddAbove_range_of_cofinite
    refine ⟨max 0 M, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ∈ Set.range φ
    · rcases hm with ⟨j, rfl⟩
      rw [hg_apply j]
      exact (hM (Set.mem_range_self (j : s))).trans (le_max_right _ _)
    · rw [hg_out m hm]; exact le_max_left _ _
  have hdr_eq : ∀ k : ℕ, TauCeti.decreasingRearrangement lam k =
      TauCeti.decreasingRearrangement g k := fun k ↦ by
    rw [← TauCeti.decreasingRearrangement_comp_subtypeVal (S := J) (fun _ hx ↦ hx) k]
    have hbdd_J : BddAbove (Set.range fun j : J ↦ lam j) := by
      obtain ⟨M_l, hM_l⟩ := hnull.bddAbove_range_of_cofinite
      refine ⟨M_l, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hM_l (Set.mem_range_self (j : s))
    have hkey : ∀ a : ℝ, 0 ≤ a →
        (a < TauCeti.decreasingRearrangement (fun j : J ↦ lam j) k ↔
          a < TauCeti.decreasingRearrangement g k) := fun a ha ↦ by
      rw [TauCeti.lt_decreasingRearrangement_iff hbdd_J ha,
        TauCeti.lt_decreasingRearrangement_iff hg_bdd ha]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, hua⟩
        refine ⟨u.image φ, by rw [Finset.card_image_of_injective _ hφ, hu], fun m hm ↦ ?_⟩
        rcases Finset.mem_image.mp hm with ⟨j, hju, rfl⟩
        rw [hg_apply j]; exact hua j hju
      · rintro ⟨w_fin, hw_card, hwa⟩
        have hw_in : ∀ m ∈ w_fin, m ∈ Set.range φ := fun m hm ↦ by
          by_contra hout
          linarith [hwa m hm, hg_out m hout]
        let f_inv : ∀ m ∈ w_fin, J := fun m hm ↦ (hw_in m hm).choose
        have hf_spec : ∀ m (hm : m ∈ w_fin), φ (f_inv m hm) = m := fun m hm ↦
          (hw_in m hm).choose_spec
        let u : Finset J := w_fin.attach.image (fun x ↦ f_inv x.1 x.2)
        have hu_card : u.card = k + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_attach, hw_card]
          intro x _ y _ hxy
          have hcon : φ (f_inv x.1 x.2) = φ (f_inv y.1 y.2) := congrArg φ hxy
          rw [hf_spec x.1 x.2, hf_spec y.1 y.2] at hcon
          exact Subtype.ext hcon
        refine ⟨u, hu_card, fun j hj ↦ ?_⟩
        rcases Finset.mem_image.mp hj with ⟨⟨m, hmv⟩, _, rfl⟩
        have h := hwa m hmv
        rwa [← hf_spec m hmv, hg_apply] at h
    have h0 := TauCeti.decreasingRearrangement_nonneg (r := fun j : J ↦ lam j) k
    have h1 := TauCeti.decreasingRearrangement_nonneg (r := g) k
    rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun j : J ↦ lam j) k)
      (TauCeti.decreasingRearrangement g k) with h | h | h
    · exact absurd ((hkey _ h0).mpr h) (lt_irrefl _)
    · exact h
    · exact absurd ((hkey _ h1).mp h) (lt_irrefl _)
  have hg_null : Filter.Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfinJ : {j : J | ε / 2 < lam j}.Finite := by
      have hf : {x : s | ε / 2 < lam x}.Finite := by
        simpa only [Filter.eventually_cofinite, not_le] using
          hnull.eventually_le_const (half_pos hε)
      exact hf.preimage Subtype.val_injective.injOn
    set B : Finset ℕ := hfinJ.toFinset.image φ
    refine ⟨B.sup id + 1, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn m)]
    have hm_not : m ∉ B := fun hmB ↦ by
      have hle : m ≤ B.sup id := Finset.le_sup (f := id) hmB
      omega
    by_cases hmr : m ∈ Set.range φ
    · rcases hmr with ⟨j, rfl⟩
      rw [hg_apply j]
      have hj_not : ¬ (ε / 2 < lam j) := fun hlt ↦
        hm_not (Finset.mem_image_of_mem φ (hfinJ.mem_toFinset.mpr hlt))
      linarith
    · rw [hg_out m hmr]; exact hε
  have hlayer (c : ℕ → ℝ) (hc_nn : ∀ n, 0 ≤ c n) :
      ∑' n : ℕ, ENNReal.ofReal (c n ^ p) =
        ∫⁻ t in Set.Ioi (0 : ℝ), Measure.count {n : ℕ | t < c n ^ p} := by
    rw [← lintegral_count]
    exact lintegral_eq_lintegral_meas_lt Measure.count
      (Eventually.of_forall fun n ↦ Real.rpow_nonneg (hc_nn n) p)
      Measurable.of_discrete.aemeasurable
  have hlhs_conv : ∑' k : ℕ, (S.singularValue k : ℝ≥0∞) ^ p =
      ∑' k : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement g k ^ p) := by
    refine tsum_congr fun k ↦ ?_
    have hcoe : (S.singularValue k : ℝ≥0∞) = ENNReal.ofReal (S.singularValue k : ℝ) :=
      ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (S.singularValue k)) hp.le,
      hsv k, hdr_eq k]
  rw [hlhs_conv,
    hlayer (TauCeti.decreasingRearrangement g) (TauCeti.decreasingRearrangement_nonneg (r := g)),
    hlayer g hg_nn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  set a : ℝ := t ^ p⁻¹
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 p⁻¹
  have hiff (u : ℝ) (hu : 0 ≤ u) : t < u ^ p ↔ a < u := by
    dsimp [a]
    exact ⟨fun h ↦ by
        have h1 := Real.rpow_lt_rpow ht0.le h (inv_pos.mpr hp)
        rwa [← Real.rpow_mul hu, mul_inv_cancel₀ hp.ne', Real.rpow_one] at h1,
      fun h ↦ by
        have h1 := Real.rpow_lt_rpow ha0.le h hp
        rwa [← Real.rpow_mul ht0.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at h1⟩
  have hset1 : {k : ℕ | t < TauCeti.decreasingRearrangement g k ^ p} =
      {k : ℕ | a < TauCeti.decreasingRearrangement g k} :=
    Set.ext fun k ↦ hiff _ (TauCeti.decreasingRearrangement_nonneg (r := g) k)
  have hset2 : {m : ℕ | t < g m ^ p} = {m : ℕ | a < g m} :=
    Set.ext fun m ↦ hiff _ (hg_nn m)
  have hfin_g : {m : ℕ | a < g m}.Finite := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_null a ha0
    refine (Set.finite_lt_nat N).subset fun m (hm : a < g m) ↦ ?_
    by_contra hge
    have hd := hN m (not_lt.mp hge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn m)] at hd
    linarith
  change Measure.count {k : ℕ | t < TauCeti.decreasingRearrangement g k ^ p} =
    Measure.count {m : ℕ | t < g m ^ p}
  rw [hset1, hset2, TauCeti.setOf_lt_decreasingRearrangement ha0.le hfin_g,
    show Set.Iio hfin_g.toFinset.card = ↑(Finset.range hfin_g.toFinset.card) by ext k; simp,
    Measure.count_apply_finset, Measure.count_apply_finite _ hfin_g, Finset.card_range]

/-- Diagonal `ℓ^p` summability (`1 ≤ p`) on `ℓ^2(ℕ, ℂ)` for positive Schatten-`p` operators. -/
private lemma summable_re_inner_single_rpow_of_memSchatten
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hS : S.IsPositive) {p : ℝ} (hp : 1 ≤ p) (hSp : S.MemSchatten p) :
    Summable fun n : ℕ ↦ (RCLike.re ⟪lp.single 2 n (1 : ℂ), S (lp.single 2 n (1 : ℂ))⟫_ℂ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨v, g, hg_nn, hv_norm, _, hbessel, hquad, hsv⟩ :=
    exists_countable_eigen_schatten hS hSp.isCompactOperator
  set e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by simp [e]
  have hterm_le : ∀ n : ℕ, ENNReal.ofReal ((RCLike.re ⟪e n, S (e n)⟫_ℂ) ^ p) ≤
      ∑' m : ℕ, ENNReal.ofReal (‖⟪v m, e n⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m ^ p) := fun n ↦ by
    have hre_nn : 0 ≤ RCLike.re ⟪e n, S (e n)⟫_ℂ := hS.re_inner_nonneg_right (e n)
    rw [← ENNReal.ofReal_rpow_of_nonneg hre_nn hp0.le, hquad (e n), ← lintegral_count]
    have hw1 : ∫⁻ m : ℕ, ENNReal.ofReal (‖⟪v m, e n⟫_ℂ‖ ^ 2) ∂Measure.count ≤ 1 := by
      rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hbessel (e n)).1, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((hbessel (e n)).2.trans_eq (by rw [he_norm n, one_pow]))
    refine (lintegral_rpow_subprob_le Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hw1 hp).trans_eq ?_
    rw [lintegral_count]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn m) hp0.le]
  have hcol_le : ∀ m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖⟪v m, e n⟫_ℂ‖ ^ 2) ≤ 1 := fun m ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hs : Summable fun n : ℕ ↦ ‖v m n‖ ^ 2 := by
      simpa [h2, Real.rpow_two] using (lp.memℓp (v m)).summable (by rw [h2]; positivity)
    have hts : ∑' n : ℕ, ‖v m n‖ ^ 2 = ‖v m‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (v m)
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    have hinn : ∀ n : ℕ, ‖⟪v m, e n⟫_ℂ‖ ^ 2 = ‖v m n‖ ^ 2 := fun n ↦ by
      dsimp [e]; rw [lp.inner_single_right]; simp
    simp_rw [hinn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hts, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hv_norm m) 2).trans_eq
      (one_pow 2))
  have htsum_lt : ∑' n : ℕ, ENNReal.ofReal ((RCLike.re ⟪e n, S (e n)⟫_ℂ) ^ p) < ⊤ := by
    calc ∑' n : ℕ, ENNReal.ofReal ((RCLike.re ⟪e n, S (e n)⟫_ℂ) ^ p)
        ≤ ∑' n : ℕ, ∑' m : ℕ,
            ENNReal.ofReal (‖⟪v m, e n⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m ^ p) :=
          tsum_le_tsum hterm_le
      _ = ∑' m : ℕ, ∑' n : ℕ,
            ENNReal.ofReal (‖⟪v m, e n⟫_ℂ‖ ^ 2) * ENNReal.ofReal (g m ^ p) :=
          tsum_comm
      _ ≤ ∑' m : ℕ, 1 * ENNReal.ofReal (g m ^ p) := by
          refine tsum_le_tsum fun m ↦ ?_
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul' (hcol_le m) le_rfl
      _ = ∑' k : ℕ, (S.singularValue k : ℝ≥0∞) ^ p := by simp_rw [one_mul]; exact (hsv hp0).symm
      _ < ⊤ := lt_top_iff_ne_top.mpr hSp.tsum_ne_top
  exact ENNReal.summable_toReal htsum_lt.ne |>.congr fun n ↦ by
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hS.re_inner_nonneg_right (e n)) p)]

/-! ### 2. Bounded Lattice Multiplicity and Vanishing Carleson Consequence -/

private lemma pseudoDisk_fivefold_doubling (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    (Complex.diskWeightMeasure ω).real (pseudoDisk z (8 * ε)) ≤
      ((625 / 16 : ℝ) * diskA2Const ω) ^ 5 *
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (ε / 4)) := by
  set K : ℝ := (625 / 16 : ℝ) * diskA2Const ω
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (diskA2Const_pos ω).le
  have h1 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := ε / 4)
    (by linarith [hε.1]) (by linarith [hε.2])).le
  have h2 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := ε / 2)
    (by linarith [hε.1]) (by linarith [hε.2])).le
  have h3 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := ε)
    hε.1 (by linarith [hε.2])).le
  have h4 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := 2 * ε)
    (by linarith [hε.1]) (by linarith [hε.2])).le
  have h5 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hz (r := 4 * ε)
    (by linarith [hε.1]) (by linarith [hε.2])).le
  rw [show 2 * (ε / 4) = ε / 2 by ring] at h1
  rw [show 2 * (ε / 2) = ε by ring] at h2
  rw [show 2 * (2 * ε) = 4 * ε by ring] at h4
  rw [show 2 * (4 * ε) = 8 * ε by ring] at h5
  calc (Complex.diskWeightMeasure ω).real (pseudoDisk z (8 * ε))
      ≤ K * (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) := h5
    _ ≤ K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk z (2 * ε))) :=
        mul_le_mul_of_nonneg_left h4 hK_nn
    _ ≤ K * (K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK_nn) hK_nn
    _ ≤ K * (K * (K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk z (ε / 2))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK_nn) hK_nn) hK_nn
    _ ≤ K * (K * (K * (K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk z (ε / 4)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK_nn) hK_nn) hK_nn) hK_nn
    _ = K ^ 5 * (Complex.diskWeightMeasure ω).real (pseudoDisk z (ε / 4)) := by ring

private lemma lattice_nearby_finite_and_card_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a) :
    ∃ M : ℕ, 0 < M ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∃ F : Finset ℕ, F.card ≤ M ∧
        {k : ℕ | a k ∈ pseudoDisk z (3 * ε)} = (F : Set ℕ) := by
  classical
  set K : ℝ := (625 / 16 : ℝ) * diskA2Const ω
  have hK_pos : 0 < K := mul_pos (by norm_num) (diskA2Const_pos ω)
  set M : ℕ := Nat.floor (K ^ 5) + 1
  refine ⟨M, Nat.succ_pos _, fun z hz ↦ ?_⟩
  have han : ∀ k, a k ∈ Metric.ball (0 : ℂ) 1 := ((isPseudoLattice_iff ε a).mp ha).1
  have hdisj := ha.pairwise_disjoint_quarter hε.1 (hε.2.trans (by norm_num))
  have hcard_le : ∀ s : Finset ℕ,
      (∀ k ∈ s, a k ∈ pseudoDisk z (3 * ε)) → s.card ≤ M := fun s hs ↦ by
    have hsub_union : (⋃ k ∈ s, pseudoDisk (a k) (ε / 4)) ⊆ pseudoDisk z (4 * ε) := by
      intro w hw
      rcases mem_iUnion₂.mp hw with ⟨k, hks, hwk⟩
      have hkz := hs k hks
      rw [mem_pseudoDisk_iff] at hkz hwk ⊢
      refine ⟨hwk.1, ?_⟩
      have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hwk.1)
        (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (han k))
      linarith [hwk.2, hkz.2, hε.1]
    have hsum_enn : ∑ k ∈ s, Complex.diskWeightMeasure ω (pseudoDisk (a k) (ε / 4)) ≤
        Complex.diskWeightMeasure ω (pseudoDisk z (4 * ε)) := by
      rw [← measure_biUnion_finset (hdisj.set_pairwise _)
        (fun k _ ↦ measurableSet_pseudoDisk (han k) (ε / 4))]
      exact measure_mono hsub_union
    have hsum_real : ∑ k ∈ s, (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) (ε / 4)) ≤
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) := by
      have htr := ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω z (4 * ε)).ne hsum_enn
      rwa [ENNReal.toReal_sum (fun k _ ↦ (diskWeightMeasure_pseudoDisk_lt_top ω (a k) _).ne),
        ← Measure.real_def] at htr
    have hterm_ge : ∀ k ∈ s,
        (K ^ 5)⁻¹ * (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) ≤
          (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) (ε / 4)) := fun k hks ↦ by
      have hkz := hs k hks
      have hsub_8 : pseudoDisk z (4 * ε) ⊆ pseudoDisk (a k) (8 * ε) := fun w hw ↦ by
        rw [mem_pseudoDisk_iff] at hw hkz ⊢
        refine ⟨hw.1, ?_⟩
        have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hw.1)
          (mem_ball_zero_iff.mp (han k)) (mem_ball_zero_iff.mp hz)
        rw [TauCeti.pseudoHyperbolicExpr_comm z (a k)] at htri
        linarith [hw.2, hkz.2, hε.1]
      have hm8 : (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) ≤
          (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) (8 * ε)) :=
        ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω (a k) (8 * ε)).ne
          (measure_mono hsub_8)
      have h5 := pseudoDisk_fivefold_doubling ω (han k) hε
      rw [inv_mul_le_iff₀ (pow_pos hK_pos 5)]
      exact hm8.trans h5
    have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) :=
      ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz (by linarith [hε.1])).ne'
        (diskWeightMeasure_pseudoDisk_lt_top ω z (4 * ε)).ne
    have hmul : (s.card : ℝ) * ((K ^ 5)⁻¹ *
          (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε))) ≤
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum hterm_ge).trans hsum_real
    have hcard_r : (s.card : ℝ) ≤ K ^ 5 := by
      rw [← mul_assoc] at hmul
      have h1 := le_of_mul_le_mul_right (hmul.trans_eq (one_mul _).symm) hw_pos
      rwa [← le_div_iff₀ (inv_pos.mpr (pow_pos hK_pos 5)), div_inv_eq_mul, one_mul] at h1
    exact (Nat.le_floor_iff (by positivity)).mpr hcard_r |>.trans (Nat.le_succ _)
  have hfin : {k : ℕ | a k ∈ pseudoDisk z (3 * ε)}.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have := hcard_le s (fun k hk ↦ hs_sub hk)
    omega
  exact ⟨hfin.toFinset, hcard_le hfin.toFinset (fun k hk ↦ hfin.mem_toFinset.mp hk),
    hfin.coe_toFinset.symm⟩

private lemma isVanishingCarlesonMeasure_of_summable_lattice (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) {a : ℕ → ℂ} (ha : IsPseudoLattice ε a)
    {p : ℝ} (hp : 1 ≤ p) (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hsum : Summable fun n : ℕ ↦
      (ν.real (pseudoDisk (a n) ε) /
        (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ p) :
    IsVanishingCarlesonMeasure ω ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have han : ∀ k, a k ∈ Metric.ball (0 : ℂ) 1 := ((isPseudoLattice_iff ε a).mp ha).1
  have hcov : Metric.ball (0 : ℂ) 1 = ⋃ k : ℕ, pseudoDisk (a k) ε :=
    Subset.antisymm ((isPseudoLattice_iff ε a).mp ha).2.1
      (iUnion_subset fun k ↦ pseudoDisk_subset_unitDisc (a k) ε)
  obtain ⟨M, hM_pos, hM_fin⟩ := lattice_nearby_finite_and_card_le ω hε ha
  set K : ℝ := (625 / 16 : ℝ) * diskA2Const ω
  have hK_pos : 0 < K := mul_pos (by norm_num) (diskA2Const_pos ω)
  set q_seq : ℕ → ℝ := fun k ↦
    ν.real (pseudoDisk (a k) ε) / (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε)
  have hq_nn : ∀ k, 0 ≤ q_seq k := fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
  have hq_zero : Filter.Tendsto q_seq atTop (nhds 0) := by
    have hrpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hp0.le)).tendsto 0).comp
      hsum.tendsto_atTop_zero
    rw [Real.zero_rpow (inv_pos.mpr hp0).ne'] at hrpow
    refine hrpow.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (hq_nn k), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  rw [isVanishingCarlesonMeasure_iff]
  refine ⟨ε, ⟨hε.1, hε.2.trans (by norm_num)⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro η₀ hη₀
  set η : ℝ := η₀ / (2 * (K ^ 2 * (M : ℝ)))
  have hη : 0 < η := div_pos hη₀ (by positivity)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hq_zero η hη
  -- All `a k` with `k < K₀` lie in some compact `closedBall 0 s₀` (`s₀ < 1`)
  set s₀ : ℝ := (Finset.range K₀).fold max (1 / 2) (fun k ↦ ‖a k‖)
  have hs₀_pos : 0 < s₀ := by
    have hle : (1 / 2 : ℝ) ≤ (Finset.range K₀).fold max (1 / 2) (fun k ↦ ‖a k‖) := by
      clear * -
      induction K₀ with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.fold_insert (by simp)]
        exact ih.trans (le_max_right _ _)
    exact lt_of_lt_of_le (by norm_num) hle
  have hs₀_lt : s₀ < 1 := by
    dsimp [s₀]
    have hlt : ∀ m : ℕ, (Finset.range m).fold max (1 / 2) (fun k ↦ ‖a k‖) < 1 := by
      intro m; induction m with
      | zero => norm_num
      | succ j ih =>
        rw [Finset.range_add_one, Finset.fold_insert (by simp)]
        exact max_lt (mem_ball_zero_iff.mp (han j)) ih
    exact hlt K₀
  have hak_le : ∀ k < K₀, ‖a k‖ ≤ s₀ := fun k hk ↦ by
    dsimp [s₀]
    have hle : ∀ m : ℕ, k ∈ Finset.range m →
        ‖a k‖ ≤ (Finset.range m).fold max (1 / 2) (fun i ↦ ‖a i‖) := by
      intro m hm; induction m with
      | zero => simp at hm
      | succ j ih =>
        rw [Finset.range_add_one] at hm ⊢
        rw [Finset.fold_insert (by simp)]
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact le_max_left _ _
        · exact (ih hm').trans (le_max_right _ _)
    exact hle K₀ (Finset.mem_range.mpr hk)
  set δ₀ : ℝ := (1 - (3 * ε) ^ 2) * (1 - s₀) ^ 2
  have hδ₀_pos : 0 < δ₀ :=
    mul_pos (by nlinarith [hε.1, hε.2]) (sq_pos_of_pos (sub_pos.mpr hs₀_lt))
  have hδ₀_le1 : δ₀ ≤ 1 := by
    dsimp [δ₀]; nlinarith [sq_nonneg (3 * ε), show (1 - s₀) ^ 2 ≤ 1 by nlinarith [hs₀_pos, hs₀_lt]]
  set r₁ : ℝ := Real.sqrt (1 - δ₀ / 2)
  have hr₁_lt : r₁ < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ zero_le_one (not_lt.mp hge) 2
    dsimp [r₁] at h1
    rw [Real.sq_sqrt (by linarith), one_pow] at h1
    linarith
  refine Filter.mem_comap.mpr ⟨Set.Ioo r₁ 1, Ioo_mem_nhdsLT hr₁_lt, fun z hz ↦ ?_⟩
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
  obtain ⟨F, hF_card, hF_eq⟩ := hM_fin z hzb
  have hF_ge : ∀ k ∈ F, K₀ ≤ k := fun k hkF ↦ by
    by_contra hlt; push Not at hlt
    have hkz : a k ∈ pseudoDisk z (3 * ε) := by
      have h1 : k ∈ ({k : ℕ | a k ∈ pseudoDisk z (3 * ε)} : Set ℕ) :=
        hF_eq.symm ▸ Finset.mem_coe.mpr hkF
      exact h1
    have hzk : z ∈ pseudoDisk (a k) (3 * ε) :=
      (mem_pseudoDisk_comm (han k) hzb (3 * ε)).mp hkz
    -- `1 - ‖z‖^2 ≥ (1 - (3ε)^2)(1 - s₀)^2 = δ₀`, contradicting `r₁ < ‖z‖`
    rcases (mem_pseudoDisk_iff (a k) z (3 * ε)).mp hzk with ⟨_, hph⟩
    have hzn : ‖z‖ < 1 := hz.2
    have hph_sq : ‖z - a k‖ ^ 2 ≤ (3 * ε) ^ 2 * ‖1 - star (a k) * z‖ ^ 2 := by
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
        div_lt_iff₀ (norm_pos_iff.mpr
          (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            hzn.le (mem_ball_zero_iff.mp (han k))))] at hph
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hph.le 2
      rwa [mul_pow, ← Complex.star_def] at h1
    have hre_eq : (a k * (starRingEnd ℂ) z).re = (z * (starRingEnd ℂ) (a k)).re := by
      rw [← Complex.conj_re (a k * _), map_mul, Complex.conj_conj, mul_comm]
    have hid : ‖1 - star (a k) * z‖ ^ 2 - ‖z - a k‖ ^ 2 = (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
        map_mul, Complex.normSq_conj, Complex.star_def, one_mul, Complex.conj_conj, hre_eq]
      ring
    have hden_lo : 1 - s₀ ≤ ‖1 - star (a k) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star (a k) * z)
      rw [norm_one, norm_mul, norm_star] at htri
      linarith [mul_le_of_le_one_right (norm_nonneg (a k)) hzn.le, hak_le k hlt]
    have hden_sq : (1 - s₀) ^ 2 ≤ ‖1 - star (a k) * z‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hs₀_lt.le) hden_lo 2
    have h1ak_le : 1 - ‖a k‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a k‖]
    have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hzn]
    have hprod : (1 - (3 * ε) ^ 2) * ‖1 - star (a k) * z‖ ^ 2 ≤ 1 * (1 - ‖z‖ ^ 2) := by
      nlinarith [hid, hph_sq, mul_le_mul_of_nonneg_right h1ak_le h1z_nn]
    have hge : δ₀ ≤ 1 - ‖z‖ ^ 2 := by
      dsimp [δ₀]
      have h3ε : 0 ≤ 1 - (3 * ε) ^ 2 := by nlinarith [hε.1, hε.2]
      nlinarith [mul_le_mul_of_nonneg_left hden_sq h3ε]
    have hz_sq : ‖z‖ ^ 2 ≤ 1 - δ₀ / 2 := by linarith
    exact not_le.mpr hz.1 (Real.le_sqrt_of_sq_le hz_sq)
  -- Cover `pseudoDisk z ε` by `⋃ k ∈ F, pseudoDisk (a k) ε`
  have hcov_z : pseudoDisk z ε ⊆ ⋃ k ∈ F, pseudoDisk (a k) ε := fun w hw ↦ by
    have hw_b : w ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z w ε).mp hw).1
    rw [hcov] at hw_b
    rcases mem_iUnion.mp hw_b with ⟨k, hwk⟩
    have hkz : a k ∈ pseudoDisk z (3 * ε) := by
      rw [mem_pseudoDisk_iff] at hw hwk ⊢
      refine ⟨han k, ?_⟩
      have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp (han k))
        (mem_ball_zero_iff.mp hzb) (mem_ball_zero_iff.mp hw.1)
      rw [TauCeti.pseudoHyperbolicExpr_comm (a k) w] at htri
      linarith [hw.2, hwk.2, hε.1]
    have hkF : k ∈ F := by rwa [← Finset.mem_coe, ← hF_eq]
    exact mem_iUnion₂.mpr ⟨k, hkF, hwk⟩
  have hnu_le : ν.real (pseudoDisk z ε) ≤ ∑ k ∈ F, ν.real (pseudoDisk (a k) ε) := by
    have henn : ν (pseudoDisk z ε) ≤ ∑ k ∈ F, ν (pseudoDisk (a k) ε) :=
      (measure_mono hcov_z).trans (measure_biUnion_finset_le F _)
    have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ (measure_lt_top ν _).ne) henn
    rwa [ENNReal.toReal_sum (fun k _ ↦ (measure_lt_top ν _).ne), ← Measure.real_def] at htr
  -- Compare `|D(a k, ε)|_ω ≤ K^2 |D(z, ε)|_ω` for every `k ∈ F`
  have hw_cmp : ∀ k ∈ F, (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε) ≤
      K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) := fun k hkF ↦ by
    have hkz : a k ∈ pseudoDisk z (3 * ε) := by
      have h1 : k ∈ ({k : ℕ | a k ∈ pseudoDisk z (3 * ε)} : Set ℕ) :=
        hF_eq.symm ▸ Finset.mem_coe.mpr hkF
      exact h1
    have hsub4 : pseudoDisk (a k) ε ⊆ pseudoDisk z (4 * ε) := fun w hw ↦ by
      rw [mem_pseudoDisk_iff] at hw hkz ⊢
      refine ⟨hw.1, ?_⟩
      have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hw.1)
        (mem_ball_zero_iff.mp hzb) (mem_ball_zero_iff.mp (han k))
      linarith [hw.2, hkz.2]
    have hm4 : (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε) ≤
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (4 * ε)) :=
      ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω z (4 * ε)).ne
        (measure_mono hsub4)
    have hd1 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hzb (r := ε) hε.1
      (by linarith [hε.2])).le
    have hd2 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hzb (r := 2 * ε)
      (by linarith [hε.1]) (by linarith [hε.2])).le
    rw [show 2 * (2 * ε) = 4 * ε by ring] at hd2
    calc (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε)
        ≤ K * (Complex.diskWeightMeasure ω).real (pseudoDisk z (2 * ε)) := hm4.trans hd2
      _ ≤ K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε)) :=
          mul_le_mul_of_nonneg_left hd1 hK_pos.le
      _ = K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) := by ring
  have hwz_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) :=
    ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hzb hε.1).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω z ε).ne
  change dist (ν.real (pseudoDisk z ε) /
    (Complex.diskWeightMeasure ω).real (pseudoDisk z ε)) 0 < η₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
  have hquot_le : ν.real (pseudoDisk z ε) / (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) ≤
      K ^ 2 * (M : ℝ) * η := by
    rw [div_le_iff₀ hwz_pos]
    have hterm : ∀ k ∈ F, ν.real (pseudoDisk (a k) ε) ≤
        η * (K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε)) := fun k hkF ↦ by
      have hd := hK₀ k (hF_ge k hkF)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn k)] at hd
      have hwak_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε) :=
        ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω (han k) hε.1).ne'
          (diskWeightMeasure_pseudoDisk_lt_top ω (a k) ε).ne
      have h1 : ν.real (pseudoDisk (a k) ε) ≤
          η * (Complex.diskWeightMeasure ω).real (pseudoDisk (a k) ε) :=
        (div_le_iff₀ hwak_pos).mp hd.le
      exact h1.trans (mul_le_mul_of_nonneg_left (hw_cmp k hkF) hη.le)
    calc ν.real (pseudoDisk z ε) ≤ ∑ k ∈ F, ν.real (pseudoDisk (a k) ε) := hnu_le
      _ ≤ ∑ _k ∈ F, η * (K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε)) :=
          Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * (η * (K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (η * (K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (by positivity)
      _ = K ^ 2 * (M : ℝ) * η * (Complex.diskWeightMeasure ω).real (pseudoDisk z ε) := by ring
  have hprod_eq : K ^ 2 * (M : ℝ) * η = η₀ / 2 := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    dsimp [η]; field_simp [hK_pos.ne', hM_ne]
  linarith [half_lt_self hη₀]

/-! ### 3. Theorem 3.4 (`\label{Schatten p class}`): Schatten Class Equivalence -/

/-- Universal fine-lattice formulation of **Theorem 3.4 (`\label{Schatten p class}`,
`main.tex:931–936`)**: for every `ω ∈ 𝒜_2`, there exists `ε₀ ∈ (0, 1 / 16)` such that for every
`ε ∈ (0, ε₀]`, every `ε`-lattice `a`, every `1 ≤ p < ∞`, and every finite Borel measure `ν`,
`T_ν` defines a bounded Schatten-`p` operator on `L_h^2(ω)` iff
`∑_n (ν(D(a_n, ε)) / |D(a_n, ε)|_ω)^p < ∞`. -/
theorem memSchatten_toeplitzMeasure_iff (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 16),
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ {a : ℕ → ℂ}, IsPseudoLattice ε a →
      ∀ {p : ℝ}, 1 ≤ p → ∀ (ν : Measure ℂ) [IsFiniteMeasure ν],
        (HasBoundedToeplitzMeasure ω ν ∧ (toeplitzMeasure ω ν).MemSchatten p) ↔
          Summable fun n : ℕ ↦
            (ν.real (pseudoDisk (a n) ε) /
              (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ p := by
  obtain ⟨ε₀, hε₀, hframe⟩ :=
    exists_eps_forall_pseudoLattice_isHilbertFrame_unweightedKernelAtom ω
  refine ⟨ε₀, hε₀, fun {ε} hε {a} ha {p} hp ν _ ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hε_16 : ε ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨hε.1, hε.2.trans_lt hε₀.2⟩
  have hε_oo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε_16.2.trans (by norm_num)⟩
  have hε_q : ε ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hε.1, hε_16.2.le.trans (by norm_num)⟩
  have han : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := ((isPseudoLattice_iff ε a).mp ha).1
  refine ⟨?_, ?_⟩
  · -- Direction `(1) => (2)` via the unweighted-kernel synthesis operator of Theorem 2.4
    rintro ⟨hbdd, hSp⟩
    have hcarl := (hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor ω ν).mp hbdd
    obtain ⟨A, B, _, _, hf_all⟩ := hframe hε
    have hf := hf_all ha
    set Ψ := hf.isBesselFamily.synthesisCLM
    set S := Ψ.adjoint.comp ((toeplitzMeasure ω ν).comp Ψ)
    have hS_pos : S.IsPositive := by
      have hT_pos := isPositive_toeplitzMeasure ω ν
      rw [ContinuousLinearMap.isPositive_def] at hT_pos ⊢
      refine ⟨fun c d ↦ ?_, fun c ↦ ?_⟩
      · change ⟪S c, d⟫_ℂ = ⟪c, S d⟫_ℂ
        dsimp [S]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
        exact hT_pos.1 (Ψ c) (Ψ d)
      · change 0 ≤ RCLike.re ⟪S c, c⟫_ℂ
        dsimp [S]
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact hT_pos.2 (Ψ c)
    have hS_sp : S.MemSchatten p := hSp.comp_comp Ψ.adjoint Ψ
    have hdiag_sum := summable_re_inner_single_rpow_of_memSchatten hS_pos hp hS_sp
    -- Lower-bound `RCLike.re ⟪e_n, S e_n⟫_ℂ = ∫_𝔻 ‖h_n‖^2 dν ≥ (1/16) ν(D(a_n, ε)) / |D(a_n, ε)|_ω`
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) p)
      (fun n ↦ ?_) (hdiag_sum.mul_left ((16 : ℝ) ^ p))
    set e_n : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
    have hΨ_en : Ψ e_n = unweightedKernelAtom ω ε a n := by
      dsimp [Ψ, e_n]; rw [hf.isBesselFamily.synthesisCLM_single, one_smul]
    have hre_eq : RCLike.re ⟪e_n, S e_n⟫_ℂ =
        ∫ z in Metric.ball (0 : ℂ) 1, ‖unweightedKernelAtom ω ε a n z‖ ^ 2 ∂ν := by
      dsimp only [S]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, hΨ_en]
      exact re_inner_toeplitzMeasure_self ω hcarl _
    have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
      ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω (han n) hε.1).ne'
        (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne
    have hpt_lo : ∀ z ∈ pseudoDisk (a n) ε,
        (16 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ ≤
          ‖unweightedKernelAtom ω ε a n z‖ ^ 2 := fun z hz ↦ by
      have hz_b : z ∈ Metric.ball (0 : ℂ) 1 := pseudoDisk_subset_unitDisc (a n) ε hz
      have han_n : ‖a n‖ < 1 := mem_ball_zero_iff.mp (han n)
      have h1an : 0 < 1 - ‖a n‖ := sub_pos.mpr han_n
      have h1an2 : 1 - ‖a n‖ ≤ 1 - ‖a n‖ ^ 2 := by nlinarith [norm_nonneg (a n)]
      have hker_lo := (unweightedKernel_norm_bounds hε_q (han n) hz).1
      have hprod : (1 / 4 : ℝ) ≤ (1 - ‖a n‖ ^ 2) ^ 2 * ‖Complex.harmonicBergmanKernel (a n) z‖ := by
        have hsq : (1 - ‖a n‖) ^ 2 ≤ (1 - ‖a n‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ h1an.le h1an2 2
        calc (1 / 4 : ℝ) = (1 - ‖a n‖) ^ 2 * ((1 / 4 : ℝ) / (1 - ‖a n‖) ^ 2) := by
              field_simp [h1an.ne']
          _ ≤ (1 - ‖a n‖ ^ 2) ^ 2 * ‖Complex.harmonicBergmanKernel (a n) z‖ :=
              mul_le_mul hsq hker_lo (by positivity) (by positivity)
      rw [unweightedKernelAtom_def, Complex.DiskMeasureHarmonicBergmanSpace.real_smul_apply,
        unweightedKernelElem_apply_of_mem ω (han n) hz_b, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_right_comm _ _ ‖_‖, mul_pow,
        ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hw_pos.le,
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (16 : ℝ)⁻¹ = (1 / 4 : ℝ) ^ 2) ▸
          pow_le_pow_left₀ (by positivity) hprod 2) (inv_nonneg.mpr hw_pos.le)
    obtain ⟨_, _, hC_ν⟩ := (isCarlesonMeasureFor_two_iff_norm_sq ω ν).mp hcarl
    have hint_hn := (hC_ν (unweightedKernelAtom ω ε a n)).1
    have hpd_int : (16 * (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ *
          ν.real (pseudoDisk (a n) ε) ≤
        RCLike.re ⟪e_n, S e_n⟫_ℂ := by
      rw [hre_eq]
      have hm1 := setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top ν _).ne))
        (hint_hn.mono_set (pseudoDisk_subset_unitDisc (a n) ε))
        (measurableSet_pseudoDisk (han n) ε) hpt_lo
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hm1
      exact hm1.trans (setIntegral_mono_set hint_hn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (pseudoDisk_subset_unitDisc (a n) ε)))
    have hquot : ν.real (pseudoDisk (a n) ε) /
          (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) ≤
        16 * RCLike.re ⟪e_n, S e_n⟫_ℂ := by
      have hm := mul_le_mul_of_nonneg_left hpd_int (by norm_num : (0 : ℝ) ≤ 16)
      exact hm.trans_eq' (by
        rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul,
          inv_mul_eq_div])
    calc (ν.real (pseudoDisk (a n) ε) /
            (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ p
        ≤ (16 * RCLike.re ⟪e_n, S e_n⟫_ℂ) ^ p :=
          Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg) hquot hp0.le
      _ = (16 : ℝ) ^ p * (RCLike.re ⟪e_n, S e_n⟫_ℂ) ^ p :=
          Real.mul_rpow (by norm_num) (hS_pos.re_inner_nonneg_right e_n)
  · -- Direction `(2) => (1)` via vanishing Carleson compactness + discrete subharmonic Jensen
    intro hsum
    have hvan := isVanishingCarlesonMeasure_of_summable_lattice ω hε_16 ha hp ν hsum
    obtain ⟨hbdd, hcomp⟩ := ((compact_toeplitzMeasure_tfae ω ν).out 2 1).mp hvan
    have hcarl := (hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor ω ν).mp hbdd
    refine ⟨hbdd, ?_⟩
    set T := toeplitzMeasure ω ν
    obtain ⟨v, g, hg_nn, hv_norm, hv_rayleigh, hbessel, _, hsv⟩ :=
      exists_countable_eigen_schatten (isPositive_toeplitzMeasure ω ν) hcomp
    obtain ⟨M, hM_pos, hM_fin⟩ := lattice_nearby_finite_and_card_le ω hε_16 ha
    obtain ⟨C_35, hC_35, hK_bd⟩ := reproducingKernel_diag_mul_pseudoDisk_bounds ω hε_q
    set K : ℝ := (625 / 16 : ℝ) * diskA2Const ω
    have hK_pos : 0 < K := mul_pos (by norm_num) (diskA2Const_pos ω)
    set C_sub : ℝ := ((1 - ε) ^ 4)⁻¹ * diskA2Const ω
    have hC_sub_pos : 0 < C_sub :=
      mul_pos (inv_pos.mpr (pow_pos (sub_pos.mpr hε_oo.2) 4)) (diskA2Const_pos ω)
    set q_seq : ℕ → ℝ := fun n ↦
      ν.real (pseudoDisk (a n) ε) / (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)
    have hq_nn : ∀ n, 0 ≤ q_seq n := fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    -- Measurable lattice step function `Ψ_step` and `p`-th power `Ψ_p`
    set Ψ_step : ℂ → ℝ≥0∞ := fun ξ ↦
      ∑' n : ℕ, (pseudoDisk (a n) (2 * ε)).indicator (fun _ ↦ ENNReal.ofReal (q_seq n)) ξ
    set Ψ_p : ℂ → ℝ≥0∞ := fun ξ ↦
      ∑' n : ℕ, (pseudoDisk (a n) (2 * ε)).indicator (fun _ ↦ ENNReal.ofReal (q_seq n ^ p)) ξ
    have hΨ_meas : Measurable Ψ_step :=
      Measurable.tsum fun n ↦
        measurable_const.indicator (measurableSet_pseudoDisk (han n) (2 * ε))
    have hΨp_meas : Measurable Ψ_p :=
      Measurable.tsum fun n ↦
        measurable_const.indicator (measurableSet_pseudoDisk (han n) (2 * ε))
    -- Pointwise finite-multiplicity bound `Ψ_step ξ ^ p ≤ M ^ p * Ψ_p ξ` on `𝔻`
    have hΨ_rpow_le : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
        Ψ_step ξ ^ p ≤ ENNReal.ofReal ((M : ℝ) ^ p) * Ψ_p ξ := fun ξ hξ ↦ by
      classical
      obtain ⟨F, hF_card, hF_eq⟩ := hM_fin ξ hξ
      have hmem_F : ∀ n : ℕ, ξ ∈ pseudoDisk (a n) (2 * ε) → n ∈ F := fun n hn ↦ by
        have han_ξ : a n ∈ pseudoDisk ξ (2 * ε) :=
          (mem_pseudoDisk_comm hξ (han n) (2 * ε)).mp hn
        have han_3 : a n ∈ pseudoDisk ξ (3 * ε) :=
          pseudoDisk_mono ξ (by linarith [hε.1] : 2 * ε ≤ 3 * ε) han_ξ
        rwa [← Finset.mem_coe, ← hF_eq]
      have hΨ_eq : Ψ_step ξ =
          ∑ n ∈ F, (pseudoDisk (a n) (2 * ε)).indicator
            (fun _ ↦ ENNReal.ofReal (q_seq n)) ξ :=
        tsum_eq_sum fun n hnF ↦ indicator_of_notMem (fun h ↦ hnF (hmem_F n h)) _
      set c_fn : ℕ → ℝ := fun n ↦
        if ξ ∈ pseudoDisk (a n) (2 * ε) then q_seq n else 0
      have hc_nn : ∀ n, 0 ≤ c_fn n := fun n ↦ by
        dsimp [c_fn]; split_ifs; exacts [hq_nn n, le_rfl]
      have hΨ_real : Ψ_step ξ = ENNReal.ofReal (∑ n ∈ F, c_fn n) := by
        rw [hΨ_eq, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc_nn n]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [c_fn]; split_ifs with hn
        · rw [indicator_of_mem hn]
        · rw [indicator_of_notMem hn, ENNReal.ofReal_zero]
      set c_max : ℝ := F.fold max 0 c_fn
      have hc_le_max : ∀ n ∈ F, c_fn n ≤ c_max := fun n hnF ↦ by
        dsimp [c_max]
        clear hF_card hF_eq hmem_F hΨ_eq hΨ_real
        induction F using Finset.cons_induction with
        | empty => simp at hnF
        | cons b s hbs ih =>
          rw [Finset.fold_cons]
          rcases Finset.mem_cons.mp hnF with rfl | hns
          · exact le_max_left _ _
          · exact (ih hns).trans (le_max_right _ _)
      have hmax_nn : 0 ≤ c_max := by
        dsimp [c_max]
        clear * -
        induction F using Finset.cons_induction with
        | empty => simp
        | cons b s hbs ih => rw [Finset.fold_cons]; exact ih.trans (le_max_right _ _)
      -- `c_max ^ p ≤ ∑ n ∈ F, c_fn n ^ p` because `c_max` is `0` or attained at some `n ∈ F`
      have hmax_p_le : c_max ^ p ≤ ∑ n ∈ F, c_fn n ^ p := by
        have hcases : c_max = 0 ∨ ∃ n ∈ F, c_max = c_fn n := by
          dsimp [c_max]
          clear * -
          induction F using Finset.cons_induction with
          | empty => exact Or.inl rfl
          | cons b s hbs ih =>
            rw [Finset.fold_cons]
            rcases le_total (c_fn b) (s.fold max 0 c_fn) with hle | hge
            · rw [max_eq_right hle]
              rcases ih with h0 | ⟨n, hns, hfn⟩
              · exact Or.inl h0
              · exact Or.inr ⟨n, Finset.mem_cons_of_mem hns, hfn⟩
            · rw [max_eq_left hge]
              exact Or.inr ⟨b, Finset.mem_cons_self b s, rfl⟩
        rcases hcases with h0 | ⟨n₀, hn₀, hfn₀⟩
        · rw [h0, Real.zero_rpow hp0.ne']
          exact Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hc_nn n) p
        · rw [hfn₀]
          exact Finset.single_le_sum (fun n _ ↦ Real.rpow_nonneg (hc_nn n) p) hn₀
      have hsum_le_max : ∑ n ∈ F, c_fn n ≤ (M : ℝ) * c_max := by
        calc ∑ n ∈ F, c_fn n ≤ ∑ _n ∈ F, c_max := Finset.sum_le_sum hc_le_max
          _ = (F.card : ℝ) * c_max := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * c_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) hmax_nn
      have hp_ineq : (∑ n ∈ F, c_fn n) ^ p ≤ (M : ℝ) ^ p * ∑ n ∈ F, c_fn n ^ p := by
        calc (∑ n ∈ F, c_fn n) ^ p
            ≤ ((M : ℝ) * c_max) ^ p :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ hc_nn n) hsum_le_max hp0.le
          _ = (M : ℝ) ^ p * c_max ^ p := Real.mul_rpow (Nat.cast_nonneg M) hmax_nn
          _ ≤ (M : ℝ) ^ p * ∑ n ∈ F, c_fn n ^ p :=
              mul_le_mul_of_nonneg_left hmax_p_le (Real.rpow_nonneg (Nat.cast_nonneg M) p)
      have hΨp_ge : ENNReal.ofReal (∑ n ∈ F, c_fn n ^ p) ≤ Ψ_p ξ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (hc_nn n) p]
        have hcongr : ∑ n ∈ F, ENNReal.ofReal (c_fn n ^ p) =
            ∑ n ∈ F, (pseudoDisk (a n) (2 * ε)).indicator
              (fun _ ↦ ENNReal.ofReal (q_seq n ^ p)) ξ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [c_fn]; split_ifs with hn
          · rw [indicator_of_mem hn]
          · rw [indicator_of_notMem hn, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
        rw [hcongr]
        exact sum_le_tsum F
      rw [hΨ_real, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun n _ ↦ hc_nn n) hp0.le]
      exact (ENNReal.ofReal_le_ofReal hp_ineq).trans
        (ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg M) p) ▸
          mul_le_mul' le_rfl hΨp_ge)
    -- Eigenvalue upper bound for each `m : ℕ`:
    -- `ENNReal.ofReal (g m ^ p) ≤ (C_sub * K)^p * ∫⁻ ξ, ‖v m ξ‖^2 * Ψ_step ξ ^ p dμ_ω`
    have hcov_ball : Metric.ball (0 : ℂ) 1 = ⋃ n : ℕ, pseudoDisk (a n) ε :=
      Subset.antisymm ((isPseudoLattice_iff ε a).mp ha).2.1
        (iUnion_subset fun n ↦ pseudoDisk_subset_unitDisc (a n) ε)
    obtain ⟨_, _, hC_ν⟩ := (isCarlesonMeasureFor_two_iff_norm_sq ω ν).mp hcarl
    have hg_bound : ∀ m : ℕ, ENNReal.ofReal (g m ^ p) ≤
        ENNReal.ofReal ((C_sub * K) ^ p) *
          ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ^ p ∂Complex.diskWeightMeasure ω :=
      fun m ↦ by
        have hgm_eq : ENNReal.ofReal (g m) =
            ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖v m ζ‖ ^ 2) ∂ν := by
          rw [← hv_rayleigh m, re_inner_toeplitzMeasure_self ω hcarl (v m),
            ofReal_integral_eq_lintegral_ofReal (hC_ν (v m)).1
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        have hgm_le_sum : ENNReal.ofReal (g m) ≤
            ∑' n : ℕ, ∫⁻ ζ in pseudoDisk (a n) ε, ENNReal.ofReal (‖v m ζ‖ ^ 2) ∂ν := by
          rw [hgm_eq, hcov_ball]
          exact lintegral_iUnion_le _ _
        have hterm_n : ∀ n : ℕ,
            ∫⁻ ζ in pseudoDisk (a n) ε, ENNReal.ofReal (‖v m ζ‖ ^ 2) ∂ν ≤
              ENNReal.ofReal (C_sub * K) * ENNReal.ofReal (q_seq n) *
                ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
                  ENNReal.ofReal (‖v m ξ‖ ^ 2) ∂Complex.diskWeightMeasure ω := fun n ↦ by
          set I_n : ℝ :=
            ∫ ξ in pseudoDisk (a n) (2 * ε), ‖v m ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω
          have hIn_nn : 0 ≤ I_n :=
            setIntegral_nonneg (measurableSet_pseudoDisk (han n) (2 * ε)) fun _ _ ↦ sq_nonneg _
          have hpt_ζ : ∀ ζ ∈ pseudoDisk (a n) ε,
              ‖v m ζ‖ ^ 2 ≤ C_sub * K *
                ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ * I_n :=
            fun ζ hζ ↦ by
              have hζ_b : ζ ∈ Metric.ball (0 : ℂ) 1 := pseudoDisk_subset_unitDisc (a n) ε hζ
              have hsub_ζ := (norm_sq_le_setIntegral_pseudoDisk_weight ω hε_oo hζ_b (v m)).2
              have hinc : pseudoDisk ζ ε ⊆ pseudoDisk (a n) (2 * ε) := fun ξ hξ ↦ by
                rw [mem_pseudoDisk_iff] at hζ hξ ⊢
                refine ⟨hξ.1, ?_⟩
                have htri := TauCeti.pseudoHyperbolicExpr_triangle
                  (mem_ball_zero_iff.mp hξ.1) (mem_ball_zero_iff.mp (han n))
                  (mem_ball_zero_iff.mp hζ_b)
                linarith [hξ.2, hζ.2]
              have hmono_I : ∫ ξ in pseudoDisk ζ ε, ‖v m ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
                  I_n :=
                setIntegral_mono_set (v m).integrable_norm_sq.integrableOn
                  (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hinc)
              have han_in_ζ : a n ∈ pseudoDisk ζ ε :=
                (mem_pseudoDisk_comm hζ_b (han n) ε).mp hζ
              have hwζ_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ζ ε) :=
                ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hζ_b hε.1).ne'
                  (diskWeightMeasure_pseudoDisk_lt_top ω ζ ε).ne
              have hwan_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
                ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω (han n) hε.1).ne'
                  (diskWeightMeasure_pseudoDisk_lt_top ω (a n) ε).ne
              have hcmp_an := (diskWeightMeasure_pseudoDisk_le_of_mem ω hε.1 hε_q.2
                (han n) hζ).le
              have hinv_le : ((Complex.diskWeightMeasure ω).real (pseudoDisk ζ ε))⁻¹ ≤
                  K * ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ := by
                rw [inv_le_iff_one_le_mul₀ hwζ_pos]
                calc (1 : ℝ) =
                      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ *
                        (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε) :=
                      (inv_mul_cancel₀ hwan_pos.ne').symm
                  _ ≤ ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ *
                        (K * (Complex.diskWeightMeasure ω).real (pseudoDisk ζ ε)) :=
                      mul_le_mul_of_nonneg_left hcmp_an (inv_nonneg.mpr hwan_pos.le)
                  _ = _ := by ring
              calc ‖v m ζ‖ ^ 2
                  ≤ (C_sub * ((Complex.diskWeightMeasure ω).real (pseudoDisk ζ ε))⁻¹) *
                      ∫ ξ in pseudoDisk ζ ε, ‖v m ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω := hsub_ζ
                _ ≤ (C_sub * (K *
                      ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹)) * I_n :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hC_sub_pos.le) hmono_I
                      (setIntegral_nonneg (measurableSet_pseudoDisk hζ_b ε) fun _ _ ↦ sq_nonneg _)
                      (by positivity)
                _ = _ := by ring
          set B_n : ℝ := C_sub * K *
            ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε))⁻¹ * I_n
          have hBn_nn : 0 ≤ B_n := by dsimp [B_n]; positivity
          have hl_le : ∫⁻ ζ in pseudoDisk (a n) ε, ENNReal.ofReal (‖v m ζ‖ ^ 2) ∂ν ≤
              ENNReal.ofReal B_n * ν (pseudoDisk (a n) ε) := by
            calc ∫⁻ ζ in pseudoDisk (a n) ε, ENNReal.ofReal (‖v m ζ‖ ^ 2) ∂ν
                ≤ ∫⁻ _ζ in pseudoDisk (a n) ε, ENNReal.ofReal B_n ∂ν :=
                  setLIntegral_mono' (measurableSet_pseudoDisk (han n) ε)
                    fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hpt_ζ ζ hζ)
              _ = ENNReal.ofReal B_n * ν (pseudoDisk (a n) ε) := setLIntegral_const _ _
          have hIn_enn : ENNReal.ofReal I_n =
              ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
                ENNReal.ofReal (‖v m ξ‖ ^ 2) ∂Complex.diskWeightMeasure ω :=
            ofReal_integral_eq_lintegral_ofReal (v m).integrable_norm_sq.integrableOn
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
          have hnu_enn : ν (pseudoDisk (a n) ε) = ENNReal.ofReal (ν.real (pseudoDisk (a n) ε)) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_lt_top ν _).ne]
          refine hl_le.trans_eq ?_
          rw [hnu_enn, ← hIn_enn, ← ENNReal.ofReal_mul hBn_nn,
            ← ENNReal.ofReal_mul (mul_pos hC_sub_pos hK_pos).le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [B_n, q_seq]; ring
        have hvm_meas : AEMeasurable (fun ξ ↦ ENNReal.ofReal (‖v m ξ‖ ^ 2))
            (Complex.diskWeightMeasure ω) :=
          ((Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn ω
            (v m).continuousOn).norm.pow 2).aemeasurable.ennreal_ofReal
        have hgm_int : ENNReal.ofReal (g m) ≤
            ENNReal.ofReal (C_sub * K) *
              ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ∂Complex.diskWeightMeasure ω := by
          calc ENNReal.ofReal (g m)
              ≤ ∑' n : ℕ, ENNReal.ofReal (C_sub * K) * ENNReal.ofReal (q_seq n) *
                  ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
                    ENNReal.ofReal (‖v m ξ‖ ^ 2) ∂Complex.diskWeightMeasure ω :=
                hgm_le_sum.trans (tsum_le_tsum hterm_n)
            _ = ENNReal.ofReal (C_sub * K) *
                  ∑' n : ℕ, ∫⁻ ξ, (pseudoDisk (a n) (2 * ε)).indicator
                    (fun ξ ↦ ENNReal.ofReal (‖v m ξ‖ ^ 2) * ENNReal.ofReal (q_seq n)) ξ
                      ∂Complex.diskWeightMeasure ω := by
                simp_rw [mul_assoc, ENNReal.tsum_mul_left]
                congr 1; refine tsum_congr fun n ↦ ?_
                rw [lintegral_indicator (measurableSet_pseudoDisk (han n) (2 * ε)),
                  ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact setLIntegral_congr_fun (measurableSet_pseudoDisk (han n) (2 * ε))
                  fun _ _ ↦ mul_comm _ _
            _ = ENNReal.ofReal (C_sub * K) *
                  ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ∂Complex.diskWeightMeasure ω := by
                congr 1
                have hm_ind : ∀ n : ℕ, AEMeasurable
                    (fun ξ ↦ (pseudoDisk (a n) (2 * ε)).indicator
                      (fun ξ ↦ ENNReal.ofReal (‖v m ξ‖ ^ 2) * ENNReal.ofReal (q_seq n)) ξ)
                    (Complex.diskWeightMeasure ω) := fun n ↦
                  ((hvm_meas.mul aemeasurable_const).indicator
                    (measurableSet_pseudoDisk (han n) (2 * ε)))
                rw [← lintegral_tsum hm_ind]
                refine lintegral_congr fun ξ ↦ ?_
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun n ↦ ?_
                by_cases hn : ξ ∈ pseudoDisk (a n) (2 * ε)
                · simp [hn]
                · simp [hn]
        have hw1 : ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) ∂Complex.diskWeightMeasure ω ≤ 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (v m).integrable_norm_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _),
            ← Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            ((pow_le_pow_left₀ (norm_nonneg _) (hv_norm m) 2).trans_eq (one_pow 2))
        rw [← ENNReal.ofReal_rpow_of_nonneg (hg_nn m) hp0.le]
        calc (ENNReal.ofReal (g m)) ^ p
            ≤ (ENNReal.ofReal (C_sub * K) *
                ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ∂Complex.diskWeightMeasure ω) ^ p :=
              ENNReal.rpow_le_rpow hgm_int hp0.le
          _ = ENNReal.ofReal ((C_sub * K) ^ p) *
                (∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ
                  ∂Complex.diskWeightMeasure ω) ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                ENNReal.ofReal_rpow_of_nonneg (mul_pos hC_sub_pos hK_pos).le hp0.le]
          _ ≤ ENNReal.ofReal ((C_sub * K) ^ p) *
                ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ^ p ∂Complex.diskWeightMeasure ω :=
              mul_le_mul' le_rfl (lintegral_rpow_subprob_le hvm_meas hΨ_meas.aemeasurable hw1 hp)
    -- Sum `hg_bound` over `m : ℕ` and swap `∑' m` with `∫⁻ ξ`
    have hvm_sum_meas : ∀ m : ℕ, AEMeasurable
        (fun ξ ↦ ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ^ p) (Complex.diskWeightMeasure ω) :=
      fun m ↦ (((Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn ω
        (v m).continuousOn).norm.pow 2).aemeasurable.ennreal_ofReal).mul
        (hΨ_meas.pow_const p).aemeasurable
    have hbessel_pt : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
        ∑' m : ℕ, ENNReal.ofReal (‖v m ξ‖ ^ 2) ≤
          ENNReal.ofReal (C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹) :=
      fun ξ hξ ↦ by
        set Kξ := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω ξ
        have hev : ∀ m : ℕ, ‖v m ξ‖ ^ 2 = ‖⟪v m, Kξ⟫_ℂ‖ ^ 2 := fun m ↦ by
          rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_right hξ (v m),
            norm_star]
        simp_rw [hev]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hbessel Kξ).1]
        have hwξ_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε) :=
          ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hξ hε.1).ne'
            (diskWeightMeasure_pseudoDisk_lt_top ω ξ ε).ne
        have hK_hi := (hK_bd ξ hξ).2.1
        have hdiv : ‖Kξ‖ ^ 2 ≤ C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹ :=
          ((le_div_iff₀ hwξ_pos).mpr hK_hi).trans_eq (div_eq_mul_inv _ _)
        exact ENNReal.ofReal_le_ofReal ((hbessel Kξ).2.trans hdiv)
    -- Bound each `n`-piece `∫⁻ ξ in D(a_n, 2ε), |D(ξ, ε)|_ω⁻¹ dμ_ω ≤ K^2`
    have hn_piece : ∀ n : ℕ,
        ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
          ENNReal.ofReal (C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹)
            ∂Complex.diskWeightMeasure ω ≤ ENNReal.ofReal (C_35 * K ^ 2) := fun n ↦ by
      have hwan2_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)) :=
        ENNReal.toReal_pos
          (diskWeightMeasure_pseudoDisk_pos ω (han n) (by linarith [hε.1])).ne'
          (diskWeightMeasure_pseudoDisk_lt_top ω (a n) (2 * ε)).ne
      have hpt_ξ : ∀ ξ ∈ pseudoDisk (a n) (2 * ε),
          ENNReal.ofReal (C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹) ≤
            ENNReal.ofReal (C_35 * K ^ 2 *
              ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)))⁻¹) := fun ξ hξ ↦ by
        have hξ_b : ξ ∈ Metric.ball (0 : ℂ) 1 :=
          pseudoDisk_subset_unitDisc (a n) (2 * ε) hξ
        have hsub4 : pseudoDisk (a n) (2 * ε) ⊆ pseudoDisk ξ (4 * ε) := fun w hw ↦ by
          rw [mem_pseudoDisk_iff] at hw hξ ⊢
          refine ⟨hw.1, ?_⟩
          have htri := TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp hw.1)
            (mem_ball_zero_iff.mp hξ_b) (mem_ball_zero_iff.mp (han n))
          rw [TauCeti.pseudoHyperbolicExpr_comm (a n) ξ] at htri
          linarith [hw.2, hξ.2]
        have hm4 : (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)) ≤
            (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (4 * ε)) :=
          ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω ξ (4 * ε)).ne
            (measure_mono hsub4)
        have hd1 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hξ_b (r := ε) hε.1
          (by linarith [hε_16.2])).le
        have hd2 := (diskWeightMeasure_pseudoDisk_two_mul_lt ω hξ_b (r := 2 * ε)
          (by linarith [hε.1]) (by linarith [hε_16.2])).le
        rw [show 2 * (2 * ε) = 4 * ε by ring] at hd2
        have hcmp : (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)) ≤
            K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε) := by
          calc (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε))
              ≤ K * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (2 * ε)) := hm4.trans hd2
            _ ≤ K * (K * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε)) :=
                mul_le_mul_of_nonneg_left hd1 hK_pos.le
            _ = K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε) := by ring
        have hwξ_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε) :=
          ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hξ_b hε.1).ne'
            (diskWeightMeasure_pseudoDisk_lt_top ω ξ ε).ne
        have hinv : ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹ ≤
            K ^ 2 * ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)))⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hwξ_pos]
          calc (1 : ℝ) =
                ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)))⁻¹ *
                  (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)) :=
                (inv_mul_cancel₀ hwan2_pos.ne').symm
            _ ≤ ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)))⁻¹ *
                  (K ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε)) :=
                mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hwan2_pos.le)
            _ = _ := by ring
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left hinv hC_35.le).trans_eq (by ring))
      calc ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
              ENNReal.ofReal (C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ ε))⁻¹)
                ∂Complex.diskWeightMeasure ω
          ≤ ∫⁻ _ξ in pseudoDisk (a n) (2 * ε),
              ENNReal.ofReal (C_35 * K ^ 2 *
                ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε)))⁻¹)
                  ∂Complex.diskWeightMeasure ω :=
            setLIntegral_mono' (measurableSet_pseudoDisk (han n) (2 * ε)) hpt_ξ
        _ = ENNReal.ofReal (C_35 * K ^ 2) := by
            rw [setLIntegral_const,
              show Complex.diskWeightMeasure ω (pseudoDisk (a n) (2 * ε)) =
                ENNReal.ofReal ((Complex.diskWeightMeasure ω).real (pseudoDisk (a n) (2 * ε))) by
                  rw [Measure.real_def, ENNReal.ofReal_toReal
                    (diskWeightMeasure_pseudoDisk_lt_top ω (a n) (2 * ε)).ne],
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; exact inv_mul_cancel_right₀ hwan2_pos.ne' (C_35 * K ^ 2)
    -- Assemble total Schatten sum bound
    set W_k : ℂ → ℝ≥0∞ := fun ξ ↦ ∑' m : ℕ, ENNReal.ofReal (‖v m ξ‖ ^ 2)
    have hWk_meas : AEMeasurable W_k (Complex.diskWeightMeasure ω) :=
      AEMeasurable.tsum fun m ↦
        ((Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn ω
          (v m).continuousOn).norm.pow 2).aemeasurable.ennreal_ofReal
    have hae_W_Ψ : ∀ᵐ ξ ∂Complex.diskWeightMeasure ω,
        W_k ξ * Ψ_step ξ ^ p ≤
          ENNReal.ofReal ((M : ℝ) ^ p) * (W_k ξ * Ψ_p ξ) := by
      filter_upwards [Complex.ae_mem_ball_diskWeightMeasure ω] with ξ hξ
      calc W_k ξ * Ψ_step ξ ^ p
          ≤ W_k ξ * (ENNReal.ofReal ((M : ℝ) ^ p) * Ψ_p ξ) :=
            mul_le_mul' le_rfl (hΨ_rpow_le ξ hξ)
        _ = _ := mul_left_comm _ _ _
    have hn_W_piece : ∀ n : ℕ,
        ∫⁻ ξ in pseudoDisk (a n) (2 * ε), W_k ξ ∂Complex.diskWeightMeasure ω ≤
          ENNReal.ofReal (C_35 * K ^ 2) := fun n ↦ by
      refine (setLIntegral_mono' (measurableSet_pseudoDisk (han n) (2 * ε)) fun ξ hξ ↦
        (hbessel_pt ξ (pseudoDisk_subset_unitDisc (a n) (2 * ε) hξ))).trans (hn_piece n)
    have hint_Wp : ∫⁻ ξ, W_k ξ * Ψ_p ξ ∂Complex.diskWeightMeasure ω ≤
        ENNReal.ofReal (C_35 * K ^ 2) * ∑' n : ℕ, ENNReal.ofReal (q_seq n ^ p) := by
      have hswap : ∫⁻ ξ, W_k ξ * Ψ_p ξ ∂Complex.diskWeightMeasure ω =
          ∑' n : ℕ, ∫⁻ ξ, (pseudoDisk (a n) (2 * ε)).indicator
            (fun ξ ↦ W_k ξ * ENNReal.ofReal (q_seq n ^ p)) ξ ∂Complex.diskWeightMeasure ω := by
        have hm_ind_W : ∀ n : ℕ, AEMeasurable
            (fun ξ ↦ (pseudoDisk (a n) (2 * ε)).indicator
              (fun ξ ↦ W_k ξ * ENNReal.ofReal (q_seq n ^ p)) ξ)
            (Complex.diskWeightMeasure ω) := fun n ↦
          ((hWk_meas.mul aemeasurable_const).indicator
            (measurableSet_pseudoDisk (han n) (2 * ε)))
        rw [← lintegral_tsum hm_ind_W]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : ξ ∈ pseudoDisk (a n) (2 * ε)
        · simp [hn]
        · simp [hn]
      rw [hswap, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      rw [lintegral_indicator (measurableSet_pseudoDisk (han n) (2 * ε))]
      have hcomm : ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
          W_k ξ * ENNReal.ofReal (q_seq n ^ p) ∂Complex.diskWeightMeasure ω =
          ∫⁻ ξ in pseudoDisk (a n) (2 * ε),
            ENNReal.ofReal (q_seq n ^ p) * W_k ξ ∂Complex.diskWeightMeasure ω :=
        setLIntegral_congr_fun (measurableSet_pseudoDisk (han n) (2 * ε)) fun _ _ ↦ mul_comm _ _
      rw [hcomm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
      exact mul_le_mul' (hn_W_piece n) le_rfl
    have htsum_sv_lt : ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p < ⊤ := by
      rw [hsv hp0]
      calc ∑' m : ℕ, ENNReal.ofReal (g m ^ p)
          ≤ ∑' m : ℕ, ENNReal.ofReal ((C_sub * K) ^ p) *
              ∫⁻ ξ, ENNReal.ofReal (‖v m ξ‖ ^ 2) * Ψ_step ξ ^ p ∂Complex.diskWeightMeasure ω :=
            tsum_le_tsum hg_bound
        _ = ENNReal.ofReal ((C_sub * K) ^ p) *
              ∫⁻ ξ, W_k ξ * Ψ_step ξ ^ p ∂Complex.diskWeightMeasure ω := by
            rw [ENNReal.tsum_mul_left, ← lintegral_tsum hvm_sum_meas]
            congr 1; refine lintegral_congr fun ξ ↦ ?_
            dsimp only [W_k]
            exact ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal ((C_sub * K) ^ p) *
              (ENNReal.ofReal ((M : ℝ) ^ p) *
                ∫⁻ ξ, W_k ξ * Ψ_p ξ ∂Complex.diskWeightMeasure ω) :=
            mul_le_mul' le_rfl ((lintegral_mono_ae hae_W_Ψ).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
        _ ≤ ENNReal.ofReal ((C_sub * K) ^ p) *
              (ENNReal.ofReal ((M : ℝ) ^ p) *
                (ENNReal.ofReal (C_35 * K ^ 2) * ∑' n : ℕ, ENNReal.ofReal (q_seq n ^ p))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hint_Wp)
        _ < ⊤ := by
            have hq_lt : ∑' n : ℕ, ENNReal.ofReal (q_seq n ^ p) < ⊤ := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hq_nn n) p) hsum]
              exact ENNReal.ofReal_lt_top
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_lt))
    exact ContinuousLinearMap.memSchatten_iff_tsum_ne_top.mpr ⟨hp0, htsum_sv_lt.ne⟩

/-- **Theorem 3.4 (`\label{Schatten p class}`, `main.tex:931–936`)**:
for every `ω ∈ 𝒜_2`, there exists an `ε`-lattice `(a, ε)` simultaneously furnishing Theorem 2.4's
unweighted-kernel atomic decomposition of `L_h^2(ω)` and characterizing bounded Schatten-`p`
membership (`1 ≤ p < ∞`) of `T_ν` by `∑_n (ν(D(a_n, ε)) / |D(a_n, ε)|_ω)^p < ∞` for every finite
Borel measure `ν`. -/
theorem exists_atomic_lattice_memSchatten_toeplitzMeasure_iff
    (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ a : ℕ → ℂ, IsPseudoLattice ε a ∧
      (∃ C B : ℝ, 0 < C ∧ 0 < B ∧
        (∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
            HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
              (∀ z ∈ Metric.ball (0 : ℂ) 1,
                HasSum (fun n : ℕ ↦ c n * unweightedKernelAtom ω ε a n z) (f z)) ∧
              ∑' n : ℕ, ‖c n‖ ^ 2 ≤ C * ‖f‖ ^ 2) ∧
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
            HasSum (fun n : ℕ ↦ c n • unweightedKernelAtom ω ε a n) f ∧
              ‖f‖ ^ 2 ≤ B * ‖c‖ ^ 2)) ∧
      (∀ {p : ℝ}, 1 ≤ p → ∀ (ν : Measure ℂ) [IsFiniteMeasure ν],
        (HasBoundedToeplitzMeasure ω ν ∧ (toeplitzMeasure ω ν).MemSchatten p) ↔
          Summable fun n : ℕ ↦
            (ν.real (pseudoDisk (a n) ε) /
              (Complex.diskWeightMeasure ω).real (pseudoDisk (a n) ε)) ^ p) := by
  obtain ⟨ε₁, hε₁, hatom⟩ := exists_eps_forall_pseudoLattice_atomic_unweightedKernel ω
  obtain ⟨ε₂, hε₂, hsch⟩ := memSchatten_toeplitzMeasure_iff ω
  set ε : ℝ := min ε₁ ε₂
  have hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16) :=
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩
  obtain ⟨a, ha⟩ := exists_isPseudoLattice hε.1 (hε.2.trans (by norm_num))
  obtain ⟨C, B, hC, hB, hall⟩ := hatom ⟨hε.1, min_le_left _ _⟩
  exact ⟨ε, hε, a, ha, ⟨C, B, hC, hB, hall ha⟩, fun {p} hp ν _ ↦
    hsch ⟨hε.1, min_le_right _ _⟩ ha hp ν⟩

end Papers.arxiv_1603_06085

