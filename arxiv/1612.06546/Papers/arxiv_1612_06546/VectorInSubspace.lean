module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
public import Papers.arxiv_1612_06546.VectorInSubspaceHelpers
import Papers.arxiv_1612_06546.HaarProjection
import Papers.arxiv_1612_06546.GaussianCosh
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Chi.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Classical `O(√N)` Upper Bound for Vector in Subspace (Appendix A)

This module formalizes Raz's `O(√N)` one-way public-coin classical protocol for the bounded-error
Vector in Subspace problem (`commcomp-v7.tex:643-710`):

- Using shared randomness for `K` i.i.d. complex Haar-random states `φ₁, …, φ_K ∈ S(ℂ^{2N})`,
  Alice sends the index `i* = argmax_j |⟨φ_j|ψe⟩|²` in `⌈log₂ K⌉` bits and Bob outputs
  `decide (1 / 2 < ⟨φ_{i*}|Me|φ_{i*}⟩)`.
- `raz_vector_in_subspace_upper_bound` proves that for all `N ≥ 1` and `δ > 0`, this protocol
  solves Vector in Subspace with failure probability `≤ δ` using
  `O(√(N * (log (1 / min δ 1) + 1)) + log (1 / min δ 1) + 1)` bits of communication.
- `raz_vector_in_subspace_sqrt` specializes to any fixed failure probability `δ > 0` (in
  particular `δ = 1 / 3`), obtaining an `O(√N)` classical communication protocol for all `N ≥ 1`
  and simultaneously providing an unconditional non-degenerate witness for
  `MeasurePublicCoin.SolvesVectorInSubspace`.
-/

open MeasureTheory ProbabilityTheory Cslib Cslib.Communication
open scoped ENNReal NNReal Matrix

public section

namespace Papers.arxiv_1612_06546

/-! ### Raz's one-way public-coin protocol for Vector in Subspace -/

/-- The Raz one-way public-coin protocol using `K ≥ 1` i.i.d. Haar-random states in `ℂ^{2N}`. -/
noncomputable def razProtocol (N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    MeasurePublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (ProjectiveMeasurement N) Bool where
  Ω := Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1
  mΩ := inferInstance
  μ := Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)
  isProb := by
    have : IsProbabilityMeasure (complexHaarSphere (2 * N)) :=
      isProbabilityMeasure_complexHaarSphere (by omega)
    infer_instance
  proto ω :=
    let k := Nat.clog 2 K
    sendBitsAndDecide k
      (fun ψ => natToBits k
        (argmaxIdx hK fun j =>
          ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _ (ω j).1 (embedState ψ).1‖ ^ 2).val)
      (fun b M =>
        let idx := bitsToNat b
        if h : idx < K then
          decide (1 / 2 < (embedMeas M).acceptProb (ω ⟨idx, h⟩).1)
        else false)
  cost := Nat.clog 2 K + 1
  depth_le ω := sendBitsAndDecide_depth_le _ _ _

private theorem razProtocol_run {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (M : ProjectiveMeasurement N) :
    ((razProtocol N K hN hK).proto ω).run ψ M =
      decide (1 / 2 < (embedMeas M).acceptProb
        (ω (argmaxIdx hK fun j =>
          ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _ (ω j).1 (embedState ψ).1‖ ^ 2)).1) := by
  dsimp only [razProtocol]
  rw [sendBitsAndDecide_run]
  set jstar := argmaxIdx hK fun j =>
    ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _ (ω j).1 (embedState ψ).1‖ ^ 2
  have hlt : jstar.val < 2 ^ Nat.clog 2 K :=
    lt_of_lt_of_le jstar.isLt (Nat.le_pow_clog (by omega) K)
  rw [bitsToNat_natToBits _ _ hlt]
  simp [jstar.isLt]

/-! ### Exact Fubini coupling for `argmax` and single-sided error bound -/

/-- Conditional single-draw error bound on the orthogonal Haar sphere `S(ℂ^{2N - 1})`. -/
private theorem raz_conditional_error_bound {N : ℕ} (hN : 1 ≤ N)
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (Me : ProjectiveMeasurement (2 * N)) (hMψ : Me.acceptProb ψe.1 ≤ 1 / 3)
    (J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ]
      ((Submodule.span ℂ {ψe.1})ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N)))))
    (Q : ProjectiveMeasurement (2 * N - 1)) (hQ_rank : Q.rank = N)
    (hQ_dom : ∀ η : EuclideanSpace ℂ (Fin (2 * N - 1)), Me.acceptProb (J η).1 ≤ Q.acceptProb η)
    {α : ℂ} {β ε₀ η_cond : ℝ} (hβ_pos : 0 < β) (hαβ_sq : ‖α‖ ^ 2 + β ^ 2 = 1)
    (hε₀_pos : 0 < ε₀) (hε_ge : ε₀ ≤ ‖α‖) (hη_nonneg : 0 ≤ η_cond)
    (hcond_rule : ∀ ε : ℝ, ε₀ ≤ ε → ε < 998 / 1000 →
      (12 : ℝ) / (N : ℝ) ≤ ε ^ 2 ∧
      Real.exp (-(N : ℝ) * ε ^ 2 / 576) + Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) ≤ η_cond) :
    (complexHaarSphere (2 * N - 1)).real
        {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
          (1 / 2 : ℝ) ≤ Me.acceptProb (α • ψe.1 + (β : ℂ) • (J η.1).1)} ≤ η_cond := by
  let Wℂ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) := (Submodule.span ℂ {ψe.1})ᗮ
  set ε : ℝ := ‖α‖
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε_ge
  have hε_lt1 : ε < 1 := by nlinarith only [hαβ_sq, sq_pos_of_pos hβ_pos, hε_pos]
  -- Case A: `998 / 1000 ≤ ε` ⇒ deterministic acceptance probability `< 1 / 2` ⇒ error = `0`.
  by_cases hε_big : (998 / 1000 : ℝ) ≤ ε
  · have hempty : {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
        (1 / 2 : ℝ) ≤ Me.acceptProb (α • ψe.1 + (β : ℂ) • (J η.1).1)} = ∅ := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Me.acceptProb_add_smul, show ‖α‖ = ε from rfl]
      have hβ_small : β < 1 / 15 := by nlinarith only [hε_big, hαβ_sq, hβ_pos]
      have hβ_sq : β ^ 2 < 1 / 250 := by nlinarith only [hε_big, hαβ_sq]
      have hnorm_p : ‖(J η.1).1‖ = 1 := by
        change ‖J η.1‖ = 1
        rw [J.norm_map, mem_sphere_zero_iff_norm.mp η.2]
      have hMp : Me.acceptProb (J η.1).1 ≤ 1 := by
        rw [Me.acceptProb_eq_norm_sq]
        have hle := Me.norm_apply_le (J η.1).1
        rw [hnorm_p] at hle
        nlinarith only [hle, norm_nonneg (Me.mat.toEuclideanLin (J η.1).1)]
      have hcross : (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re ≤ 1 := by
        calc
          (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re
              ≤ ‖star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ :=
                Complex.re_le_norm _
          _ = ε * ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ := by
                rw [norm_mul, norm_star]
          _ ≤ 1 * (‖Me.mat.toEuclideanLin ψe.1‖ * ‖(J η.1).1‖) := by
                gcongr
                exact norm_inner_le_norm _ _
          _ ≤ 1 * (‖ψe.1‖ * 1) := by
                rw [hnorm_p]; gcongr; exact Me.norm_apply_le _
          _ = 1 := by rw [mem_sphere_zero_iff_norm.mp ψe.2]; ring
      have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith only [hε_lt1, hε_pos]
      have hMψ_nonneg : 0 ≤ Me.acceptProb ψe.1 := by rw [Me.acceptProb_eq_norm_sq]; positivity
      have hMp_nonneg : 0 ≤ Me.acceptProb (J η.1).1 := by rw [Me.acceptProb_eq_norm_sq]; positivity
      nlinarith only [hMψ, hMψ_nonneg, hMp, hMp_nonneg, hcross, hβ_pos, hβ_small, hβ_sq,
        hε_sq_le, sq_nonneg ε]
    rw [hempty, measureReal_empty]
    exact hη_nonneg
  -- Case B: `ε₀ ≤ ε < 998 / 1000` ⇒ union bound of Term 1 + Term 2.
  push Not at hε_big
  obtain ⟨h12N, hcond_sum⟩ := hcond_rule ε hε_ge hε_big
  let E₁ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1) :=
    {η | ε ^ 2 / 576 ≤ ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ ^ 2}
  let E₂ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1) :=
    {η | 1 / 2 + ε ^ 2 / 12 ≤ Q.acceptProb η.1}
  have hsub :
      {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
          (1 / 2 : ℝ) ≤ Me.acceptProb (α • ψe.1 + (β : ℂ) • (J η.1).1)} ⊆ E₁ ∪ E₂ := by
    intro η hη
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [Set.mem_ofPred_eq, Me.acceptProb_add_smul] at hη
    have hcross_le :
        2 * β * (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re < ε ^ 2 / 12 := by
      have hnorm_in : ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ < ε / 24 := by
        have hsq : ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ ^ 2 < (ε / 24) ^ 2 := by
          linarith only [h1]
        nlinarith only [hsq, hε_pos,
          norm_nonneg (@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1)]
      have hre : (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re ≤
          ε * ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ := by
        calc
          (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re
              ≤ ‖star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ :=
                Complex.re_le_norm _
          _ = ε * ‖@inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1‖ := by
                rw [norm_mul, norm_star]
      have hβ_le1 : β ≤ 1 := by nlinarith only [hαβ_sq, sq_nonneg ε, hβ_pos]
      have hre2 :
          (star α * @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η.1).1).re < ε ^ 2 / 24 := by
        nlinarith only [hre, hnorm_in, hε_pos]
      nlinarith only [hre2, hβ_pos, hβ_le1, sq_nonneg ε]
    have hM_le : Me.acceptProb (J η.1).1 < 1 / 2 + ε ^ 2 / 12 :=
      lt_of_le_of_lt (hQ_dom η.1) h2
    have hβsq_eq : β ^ 2 = 1 - ε ^ 2 := by linarith only [hαβ_sq]
    rw [show ‖α‖ = ε from rfl, hβsq_eq] at hη
    have hpos4 : 0 < ε ^ 4 := pow_pos hε_pos 4
    have h1e : 0 < 1 - ε ^ 2 := by nlinarith only [hαβ_sq, sq_pos_of_pos hβ_pos]
    nlinarith only [hη, hMψ, hcross_le, hM_le, hpos4, h1e, sq_nonneg ε]
  -- Bound Term 1 using `haar_rankOne_tail`.
  have hE₁_le : (complexHaarSphere (2 * N - 1)).real E₁ ≤
      Real.exp (-(N : ℝ) * ε ^ 2 / 576) := by
    let w : EuclideanSpace ℂ (Fin (2 * N - 1)) :=
      J.symm (Wℂ.orthogonalProjectionOnto (Me.mat.toEuclideanLin ψe.1))
    have hinner_w (η : EuclideanSpace ℂ (Fin (2 * N - 1))) :
        @inner ℂ _ _ (Me.mat.toEuclideanLin ψe.1) (J η).1 = @inner ℂ _ _ w η := by
      set u := Me.mat.toEuclideanLin ψe.1
      have hdecomp : u = (Wℂ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin (2 * N))) +
          (u - Wℂ.starProjection u) := by
        change u = Wℂ.starProjection u + (u - Wℂ.starProjection u); abel
      rw [hdecomp, inner_add_left]
      have horth : @inner ℂ _ _ (u - Wℂ.starProjection u) (J η).1 = 0 :=
        Submodule.inner_left_of_mem_orthogonal (J η).2
          (Submodule.sub_starProjection_mem_orthogonal u)
      rw [horth, add_zero]
      have hsym := J.symm.inner_map_map (Wℂ.orthogonalProjectionOnto u) (J η)
      rw [J.symm_apply_apply] at hsym
      exact hsym.symm
    by_cases hw : w = 0
    · have hempty : E₁ = ∅ := by
        ext η
        simp only [E₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hinner_w, hw, inner_zero_left, norm_zero, zero_pow two_ne_zero]
        positivity
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hw_norm_le : ‖w‖ ≤ 1 := by
        calc
          ‖w‖ = ‖Wℂ.orthogonalProjectionOnto (Me.mat.toEuclideanLin ψe.1)‖ := J.symm.norm_map _
          _ ≤ ‖Me.mat.toEuclideanLin ψe.1‖ :=
                Wℂ.norm_orthogonalProjectionOnto_apply_le (Me.mat.toEuclideanLin ψe.1)
          _ ≤ ‖ψe.1‖ := Me.norm_apply_le _
          _ = 1 := mem_sphere_zero_iff_norm.mp ψe.2
      let wHat : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 :=
        ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
      have hsub1 : E₁ ⊆ {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
          ε ^ 2 / 576 ≤ ‖@inner ℂ _ _ η.1 wHat.1‖ ^ 2} := by
        intro η hη
        simp only [E₁, Set.mem_ofPred_eq, hinner_w] at hη ⊢
        have heq : ‖@inner ℂ _ _ η.1 wHat.1‖ ^ 2 = ‖w‖⁻¹ ^ 2 * ‖@inner ℂ _ _ w η.1‖ ^ 2 := by
          rw [norm_inner_symm, show wHat.1 = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl,
            inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), mul_pow]
        rw [heq]
        have hinv : 1 ≤ ‖w‖⁻¹ ^ 2 := by
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          have h1 : 1 ≤ ‖w‖⁻¹ := one_le_inv₀ hw_pos |>.mpr hw_norm_le
          nlinarith only [h1]
        nlinarith only [hη, hinv, sq_nonneg ‖@inner ℂ _ _ w η.1‖]
      have hN2 : 2 ≤ 2 * N - 1 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h12_lt_N : (12 : ℝ) < (N : ℝ) := by
          have h1 := (div_le_iff₀ hN_pos).mp h12N
          nlinarith only [h1, hε_big, hε_pos]
        have : 2 ≤ N := by
          by_contra hlt
          have hN1 : N = 1 := by omega
          subst hN1
          norm_num at h12_lt_N
        omega
      have htail := haar_rankOne_tail hN2 wHat (x := ε ^ 2 / 576) (by positivity)
        (by nlinarith only [hε_big, hε_pos])
      have : IsProbabilityMeasure (complexHaarSphere (2 * N - 1)) :=
        isProbabilityMeasure_complexHaarSphere (by omega)
      calc
        (complexHaarSphere (2 * N - 1)).real E₁
            ≤ (complexHaarSphere (2 * N - 1)).real
                {η | ε ^ 2 / 576 ≤ ‖@inner ℂ _ _ η.1 wHat.1‖ ^ 2} := measureReal_mono hsub1
        _ = (1 - ε ^ 2 / 576) ^ (2 * N - 1 - 1) := htail
        _ ≤ Real.exp (-(ε ^ 2 / 576)) ^ (2 * N - 1 - 1) :=
              pow_le_pow_left₀ (by nlinarith only [hε_big, hε_pos])
                (by linarith only [Real.add_one_le_exp (-(ε ^ 2 / 576))]) _
        _ = Real.exp (-((2 * N - 1 - 1 : ℕ) : ℝ) * (ε ^ 2 / 576)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(N : ℝ) * ε ^ 2 / 576) := by
              apply Real.exp_le_exp.mpr
              have hgeN : (N : ℝ) ≤ ((2 * N - 1 - 1 : ℕ) : ℝ) := by
                have : N ≤ 2 * N - 1 - 1 := by omega
                exact_mod_cast this
              nlinarith only [hgeN, sq_nonneg ε]
  -- Bound Term 2 using `lem_randomproj_three_tenths`.
  have hE₂_le : (complexHaarSphere (2 * N - 1)).real E₂ ≤
      Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) := by
    let δQ : ℝ := ε ^ 2 / 20
    have hδQ_nonneg : 0 ≤ δQ := by positivity
    have hδQ_le1 : δQ ≤ 1 := by dsimp only [δQ]; nlinarith only [hε_big, hε_pos]
    have hsub2 : E₂ ⊆ {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
        (1 + δQ) * (Q.rank : ℝ) / ((2 * N - 1 : ℕ) : ℝ) ≤ Q.acceptProb η.1} := by
      intro η hη
      simp only [E₂, Set.mem_ofPred_eq] at hη ⊢
      rw [hQ_rank]
      have h2N1_pos : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * N - 1)
      have h2N1_eq : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hthresh : (1 + δQ) * (N : ℝ) / ((2 * N - 1 : ℕ) : ℝ) ≤ 1 / 2 + ε ^ 2 / 12 := by
        rw [div_le_iff₀ h2N1_pos, h2N1_eq]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h12 : (12 : ℝ) ≤ (N : ℝ) * ε ^ 2 := by
          have := (div_le_iff₀ hN_pos).mp h12N
          linarith only [this]
        dsimp only [δQ]
        nlinarith only [h12, hε_big, hε_pos]
      exact hthresh.trans hη
    have : IsProbabilityMeasure (complexHaarSphere (2 * N - 1)) :=
      isProbabilityMeasure_complexHaarSphere (by omega)
    have hrp := lem_randomproj_three_tenths Q (by omega) (by omega) hδQ_nonneg
    simp only [hδQ_le1, ↓reduceIte] at hrp
    calc
      (complexHaarSphere (2 * N - 1)).real E₂
          ≤ (complexHaarSphere (2 * N - 1)).real
              {η | (1 + δQ) * (Q.rank : ℝ) / ((2 * N - 1 : ℕ) : ℝ) ≤ Q.acceptProb η.1} :=
            measureReal_mono hsub2
      _ ≤ Real.exp (-(Q.rank : ℝ) * δQ ^ 2 * (3 / 10)) := hrp
      _ = Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) := by
            rw [hQ_rank]; congr 1; dsimp only [δQ]; ring
  have : IsProbabilityMeasure (complexHaarSphere (2 * N - 1)) :=
    isProbabilityMeasure_complexHaarSphere (by omega)
  calc
    (complexHaarSphere (2 * N - 1)).real
        {η | (1 / 2 : ℝ) ≤ Me.acceptProb (α • ψe.1 + (β : ℂ) • (J η.1).1)}
        ≤ (complexHaarSphere (2 * N - 1)).real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ (complexHaarSphere (2 * N - 1)).real E₁ + (complexHaarSphere (2 * N - 1)).real E₂ :=
          measureReal_union_le E₁ E₂
    _ ≤ Real.exp (-(N : ℝ) * ε ^ 2 / 576) + Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) :=
          add_le_add hE₁_le hE₂_le
    _ ≤ η_cond := hcond_sum

/-- Exact `u₂`-invariance of `‖⟪Φ p₁ u₂, ψe⟫_ℂ‖²` under the polar splitting of `ℂ^{2N}`. -/
private theorem polar_overlapSq_eq {N : ℕ}
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (p₁ : complexLineSubspace ψe × ℝ)
    (u₂ : Metric.sphere (0 : (complexLineSubspace ψe)ᗮ) 1) :
    let E := EuclideanSpace ℝ (Fin (2 * N) × Fin 2)
    let e : Metric.sphere (0 : E) 1 :=
      ⟨complexToRealIso (2 * N) ψe.1, by
        rw [mem_sphere_zero_iff_norm, (complexToRealIso (2 * N)).norm_map]
        exact mem_sphere_zero_iff_norm.mp ψe.2⟩
    ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _
        ((complexSphereIso (2 * N)).symm
          (TauCeti.sphereDirection e ((p₁.1 : E) + p₁.2 • (u₂.1 : E)))).1 ψe.1‖ ^ 2 =
      if (p₁.1 : E) = 0 ∧ p₁.2 = 0 then 1
      else ‖(p₁.1 : E)‖ ^ 2 / (‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2) := by
  intro E e
  have hu₂_norm : ‖(u₂.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u₂.2
  have horth_r : @inner ℝ E _ (p₁.1 : E) (p₁.2 • (u₂.1 : E)) = 0 := by
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal p₁.1.2 u₂.1.2, mul_zero]
  have hnorm_sq : ‖(p₁.1 : E) + p₁.2 • (u₂.1 : E)‖ ^ 2 = ‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2 := by
    rw [norm_add_sq_real, horth_r, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu₂_norm,
      mul_one, sq_abs]
  by_cases hz : (p₁.1 : E) = 0 ∧ p₁.2 = 0
  · simp only [hz, and_self, ↓reduceIte, zero_smul, add_zero, TauCeti.sphereDirection_zero]
    have hsym : ((complexSphereIso (2 * N)).symm e).1 = ψe.1 := by
      rw [complexSphereIso_symm_val]
      exact (complexToRealIso (2 * N)).symm_apply_apply ψe.1
    rw [hsym, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp ψe.2]
    simp
  · simp only [hz, ↓reduceIte]
    have hsum_pos : 0 < ‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : ‖(p₁.1 : E)‖ ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg ‖(p₁.1 : E)‖, sq_nonneg p₁.2]
      have h2 : p₁.2 ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg ‖(p₁.1 : E)‖, sq_nonneg p₁.2]
      exact hz ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), sq_eq_zero_iff.mp h2⟩
    have hv_ne : (p₁.1 : E) + p₁.2 • (u₂.1 : E) ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
      linarith only [hnorm_sq, hsum_pos]
    set v : E := (p₁.1 : E) + p₁.2 • (u₂.1 : E)
    have hdir : (TauCeti.sphereDirection e v : E) = ‖v‖⁻¹ • v := by
      have h := TauCeti.norm_smul_sphereDirection e v
      have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
      calc
        (TauCeti.sphereDirection e v : E)
            = ‖v‖⁻¹ • (‖v‖ • (TauCeti.sphereDirection e v : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = ‖v‖⁻¹ • v := by rw [h]
    have hφ : ((complexSphereIso (2 * N)).symm (TauCeti.sphereDirection e v)).1 =
        (‖v‖⁻¹ : ℝ) • ((complexToRealIso (2 * N)).symm (p₁.1 : E) +
          p₁.2 • (complexToRealIso (2 * N)).symm (u₂.1 : E)) := by
      rw [complexSphereIso_symm_val, hdir, map_smul,
        show v = (p₁.1 : E) + p₁.2 • (u₂.1 : E) from rfl, map_add, map_smul]
    rw [hφ, ← norm_inner_symm, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      complexLineSubspace_orth_mem ψe u₂.1, mul_zero, add_zero, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), mul_pow, inv_pow, ← div_eq_inv_mul,
      hnorm_sq]
    congr 1
    have h1 := complexLineSubspace_mem ψe p₁.1
    have hn1 : ‖(complexToRealIso (2 * N)).symm (p₁.1 : E)‖ = ‖(p₁.1 : E)‖ :=
      (complexToRealIso (2 * N)).symm.norm_map _
    rw [h1, norm_smul, mem_sphere_zero_iff_norm.mp ψe.2, mul_one] at hn1
    rw [hn1]

/-- Core single-sided error bound for `K` i.i.d. complex Haar-random states in `ℂ^{2N}`:
for any unit `ψe ∈ ℂ^{2N}`, any rank-`N` projective measurement `Me` with `⟨ψe|Me|ψe⟩ ≤ 1 / 3`, and
any threshold `ε₀ ∈ (0, 1)`, the probability that the best-aligned state `φ_{i*}` satisfies
`⟨φ_{i*}|Me|φ_{i*}⟩ ≥ 1 / 2` is bounded by the miss probability `(1 - (1 - ε₀²)^{2N - 1})^K` plus
the uniform conditional error bound `η_cond` (which is `0` when `998 / 1000 ≤ ε₀`, and
`exp (-N ε₀² / 576) + exp (-N ε₀⁴ * (3 / 4000))` when `12 / N ≤ ε₀²`). -/
private theorem raz_single_sided_error_bound {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (ψe : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1)
    (Me : ProjectiveMeasurement (2 * N)) (hMrank : Me.rank = N) (hMψ : Me.acceptProb ψe.1 ≤ 1 / 3)
    {ε₀ η_cond : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1) (hη_nonneg : 0 ≤ η_cond)
    (hcond_rule : ∀ ε : ℝ, ε₀ ≤ ε → ε < 998 / 1000 →
      (12 : ℝ) / (N : ℝ) ≤ ε ^ 2 ∧
      Real.exp (-(N : ℝ) * ε ^ 2 / 576) + Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) ≤ η_cond) :
    (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)).real
        {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
          (1 / 2 : ℝ) ≤ Me.acceptProb
            (ω (argmaxIdx hK fun j =>
              ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _ (ω j).1 ψe.1‖ ^ 2)).1} ≤
      (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K + η_cond := by
  classical
  let E := EuclideanSpace ℝ (Fin (2 * N) × Fin 2)
  have hm2 : 2 ≤ 2 * N := by omega
  have : IsProbabilityMeasure (complexHaarSphere (2 * N)) :=
    isProbabilityMeasure_complexHaarSphere (by omega)
  let V₁ : Submodule ℝ E := complexLineSubspace ψe
  let V₂ : Submodule ℝ E := V₁ᗮ
  have hfinE : Module.finrank ℝ E = 2 * (2 * N) := by
    simp [E, Fintype.card_prod, mul_comm]
  have hfinV₁ : Module.finrank ℝ V₁ = 2 := finrank_complexLineSubspace ψe
  have hfinV₂ : Module.finrank ℝ V₂ = 2 * (2 * N) - 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal V₁
    rw [hfinE, hfinV₁] at h
    dsimp only [V₂]
    omega
  have hV₂_pos : 0 < Module.finrank ℝ V₂ := by omega
  have : Nontrivial V₂ := Module.nontrivial_of_finrank_pos hV₂_pos
  obtain ⟨v₂ne, hv₂ne⟩ := exists_ne (0 : V₂)
  let e₂ : Metric.sphere (0 : V₂) 1 :=
    ⟨‖v₂ne‖⁻¹ • v₂ne, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₂ne)]⟩
  let e : Metric.sphere (0 : E) 1 :=
    ⟨complexToRealIso (2 * N) ψe.1, by
      rw [mem_sphere_zero_iff_norm, (complexToRealIso (2 * N)).norm_map]
      exact mem_sphere_zero_iff_norm.mp ψe.2⟩
  -- Polar coupling measures `ν₁` on `V₁ × ℝ` and `ν₂` on `sphere (0 : V₂) 1`.
  let ν₁ : Measure (V₁ × ℝ) :=
    (stdGaussian V₁).prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1)
  let ν₂ : Measure (Metric.sphere (0 : V₂) 1) := TauCeti.Probability.uniformSphereMeasure V₂
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ V₂ : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have : IsProbabilityMeasure ν₁ := inferInstance
  have : IsProbabilityMeasure ν₂ := inferInstance
  let Φ : (V₁ × ℝ) → Metric.sphere (0 : V₂) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 :=
    fun p₁ u₂ => (complexSphereIso (2 * N)).symm (TauCeti.sphereDirection e ((p₁.1 : E) +
      p₁.2 • (u₂.1 : E)))
  have hΦ_meas : Measurable (fun p : (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 => Φ p.1 p.2) := by
    refine (complexSphereIso (2 * N)).symm.measurable.comp ?_
    refine (TauCeti.measurable_sphereDirection e).comp ?_
    exact (continuous_subtype_val.comp continuous_fst.fst).measurable.add
      ((continuous_snd.comp continuous_fst).measurable.smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).measurable)
  have hmap_Φ : (ν₁.prod ν₂).map (fun p => Φ p.1 p.2) = complexHaarSphere (2 * N) :=
    stdGaussian_polar_splitting V₁ hV₂_pos e e₂
  let overlapSq : V₁ × ℝ → ℝ := fun p₁ =>
    if (p₁.1 : E) = 0 ∧ p₁.2 = 0 then 1
    else ‖(p₁.1 : E)‖ ^ 2 / (‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2)
  have hoverlap_eq (p₁ : V₁ × ℝ) (u₂ : Metric.sphere (0 : V₂) 1) :
      ‖@inner ℂ (EuclideanSpace ℂ (Fin (2 * N))) _ (Φ p₁ u₂).1 ψe.1‖ ^ 2 = overlapSq p₁ :=
    polar_overlapSq_eq ψe p₁ u₂
  -- Lift `Φ` to `Fin K` via `map_pi_prod_coupling`.
  let μ₁ : Measure (Fin K → V₁ × ℝ) := Measure.pi fun _ : Fin K => ν₁
  let μ₂ : Measure (Fin K → Metric.sphere (0 : V₂) 1) := Measure.pi fun _ : Fin K => ν₂
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure μ₂ := inferInstance
  let ΦK : (Fin K → V₁ × ℝ) × (Fin K → Metric.sphere (0 : V₂) 1) →
      (Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1) :=
    fun p j => Φ (p.1 j) (p.2 j)
  have hΦK_meas : Measurable ΦK :=
    measurable_pi_iff.mpr fun j =>
      show Measurable
          ((fun p : (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 => Φ p.1 p.2) ∘
            fun x : (Fin K → V₁ × ℝ) × (Fin K → Metric.sphere (0 : V₂) 1) => (x.1 j, x.2 j)) from
        hΦ_meas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
  have hmap_ΦK : (μ₁.prod μ₂).map ΦK = Measure.pi fun _ : Fin K => complexHaarSphere (2 * N) :=
    map_pi_prod_coupling ν₁ ν₂ (complexHaarSphere (2 * N)) Φ hΦ_meas hmap_Φ
  -- Rewrite the error event via `hmap_ΦK` and `Measure.prod_apply`.
  let Bad : Set (Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1) :=
    {ω | (1 / 2 : ℝ) ≤ Me.acceptProb
      (ω (argmaxIdx hK fun j => ‖@inner ℂ _ _ (ω j).1 ψe.1‖ ^ 2)).1}
  have hacc_meas : Measurable fun φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 =>
      Me.acceptProb φ.1 := Me.measurable_acceptProb
  have hBad_meas : MeasurableSet Bad := argmax_bad_measurableSet hK ψe Me
  -- Compute the single-draw conditional bound on `Good₁ := {ω₁ | ε₀² ≤ max overlapSq ∧ ∀ j, 0 <
  -- r₂}`.
  let Good₁ : Set (Fin K → V₁ × ℝ) :=
    {ω₁ | (∃ j : Fin K, ε₀ ^ 2 ≤ overlapSq (ω₁ j)) ∧ ∀ j : Fin K, 0 < (ω₁ j).2}
  have hoverlap_meas : Measurable overlapSq := by
    have hset : MeasurableSet {p₁ : V₁ × ℝ | (p₁.1 : E) = 0 ∧ p₁.2 = 0} :=
      (measurableSet_eq_fun (continuous_subtype_val.comp continuous_fst).measurable
        measurable_const).inter (measurableSet_eq_fun measurable_snd measurable_const)
    have hnorm1 : Measurable fun p₁ : V₁ × ℝ => ‖(p₁.1 : E)‖ ^ 2 :=
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).measurable.pow_const 2
    exact Measurable.ite hset measurable_const
      (hnorm1.div (hnorm1.add (measurable_snd.pow_const 2)))
  have hGood₁_meas : MeasurableSet Good₁ := by
    have h1 : MeasurableSet {ω₁ : Fin K → V₁ × ℝ | ∃ j : Fin K, ε₀ ^ 2 ≤ overlapSq (ω₁ j)} := by
      have : {ω₁ : Fin K → V₁ × ℝ | ∃ j : Fin K, ε₀ ^ 2 ≤ overlapSq (ω₁ j)} =
          ⋃ j : Fin K, {ω₁ | ε₀ ^ 2 ≤ overlapSq (ω₁ j)} := by ext ω₁; simp
      rw [this]
      exact MeasurableSet.iUnion fun j =>
        measurableSet_le measurable_const (hoverlap_meas.comp (measurable_pi_apply j))
    have h2 : MeasurableSet {ω₁ : Fin K → V₁ × ℝ | ∀ j : Fin K, 0 < (ω₁ j).2} := by
      have : {ω₁ : Fin K → V₁ × ℝ | ∀ j : Fin K, 0 < (ω₁ j).2} =
          ⋂ j : Fin K, {ω₁ | 0 < (ω₁ j).2} := by ext ω₁; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply j))
    exact h1.inter h2
  -- Bound `μ₁ Good₁ᶜ ≤ (1 - (1 - ε₀²)^{2N - 1})^K`.
  have hMiss_le : μ₁ Good₁ᶜ ≤ ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) := by
    let Miss : Set (Fin K → V₁ × ℝ) := {ω₁ | ∀ j : Fin K, overlapSq (ω₁ j) < ε₀ ^ 2}
    let ZeroR : Set (Fin K → V₁ × ℝ) := ⋃ j : Fin K, {ω₁ | ¬ (0 < (ω₁ j).2)}
    have hsub : Good₁ᶜ ⊆ Miss ∪ ZeroR := by
      intro ω₁ hω₁
      simp only [Good₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_exists, not_le,
        not_forall] at hω₁
      rcases hω₁ with h1 | ⟨j, hj⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
    have hZeroR : μ₁ ZeroR = 0 := by
      refine MeasureTheory.measure_iUnion_null fun j => ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin K => ν₁) j
      have hpre : {ω₁ : Fin K → V₁ × ℝ | ¬ (0 < (ω₁ j).2)} =
          Function.eval j ⁻¹' {p₁ : V₁ × ℝ | 0 < p₁.2}ᶜ := rfl
      rw [hpre]
      dsimp only [μ₁]
      rw [hmp.measure_preimage
        (measurableSet_lt measurable_const measurable_snd).compl.nullMeasurableSet]
      have hae : ∀ᵐ p₁ : V₁ × ℝ ∂ν₁, 0 < p₁.2 :=
        Measure.quasiMeasurePreserving_snd.ae
          (TauCeti.Probability.ae_pos_chiMeasure (by exact_mod_cast hV₂_pos))
      exact ae_iff.mp hae
    have hMiss_eq : μ₁ Miss = ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) := by
      have hset : Miss = Set.univ.pi fun _ : Fin K => {p₁ : V₁ × ℝ | overlapSq p₁ < ε₀ ^ 2} := by
        ext ω₁; simp [Miss]
      rw [hset, Measure.pi_pi]
      have hone : ν₁ {p₁ : V₁ × ℝ | overlapSq p₁ < ε₀ ^ 2} =
          ENNReal.ofReal (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) := by
        have hge : ν₁ {p₁ : V₁ × ℝ | ε₀ ^ 2 ≤ overlapSq p₁} =
            ENNReal.ofReal ((1 - ε₀ ^ 2) ^ (2 * N - 1)) := by
          have h1 : (ν₁.prod ν₂) ((fun p => Φ p.1 p.2) ⁻¹'
                {φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
                  ε₀ ^ 2 ≤ ‖@inner ℂ _ _ φ.1 ψe.1‖ ^ 2}) =
              ν₁ {p₁ : V₁ × ℝ | ε₀ ^ 2 ≤ overlapSq p₁} := by
            have hpre : (fun p : (V₁ × ℝ) × Metric.sphere (0 : V₂) 1 => Φ p.1 p.2) ⁻¹'
                  {φ | ε₀ ^ 2 ≤ ‖@inner ℂ _ _ φ.1 ψe.1‖ ^ 2} =
                {p₁ : V₁ × ℝ | ε₀ ^ 2 ≤ overlapSq p₁} ×ˢ Set.univ := by
              ext ⟨p₁, u₂⟩
              simp [hoverlap_eq p₁ u₂]
            rw [hpre, Measure.prod_prod, measure_univ, mul_one]
          have h2 : (complexHaarSphere (2 * N)).real
                {φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
                  ε₀ ^ 2 ≤ ‖@inner ℂ _ _ φ.1 ψe.1‖ ^ 2} =
              (1 - ε₀ ^ 2) ^ (2 * N - 1) :=
            haar_rankOne_tail hm2 ψe (sq_nonneg ε₀) (by nlinarith only [hε₀_pos, hε₀_lt])
          have hmeas_ev : MeasurableSet {φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ε₀ ^ 2 ≤ ‖@inner ℂ _ _ φ.1 ψe.1‖ ^ 2} :=
            measurableSet_le measurable_const
              (((Continuous.inner continuous_subtype_val continuous_const).norm).pow 2).measurable
          rw [← h1, ← Measure.map_apply hΦ_meas hmeas_ev, hmap_Φ,
            ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact congrArg ENNReal.ofReal h2
        have hcompl : {p₁ : V₁ × ℝ | overlapSq p₁ < ε₀ ^ 2} =
            {p₁ : V₁ × ℝ | ε₀ ^ 2 ≤ overlapSq p₁}ᶜ := by ext p₁; simp
        rw [hcompl, prob_compl_eq_one_sub (measurableSet_le measurable_const hoverlap_meas), hge,
          ← ENNReal.ofReal_one,
          ENNReal.ofReal_sub _ (pow_nonneg (by nlinarith only [hε₀_pos, hε₀_lt]) _)]
      simp only [hone, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow]
      have h1 : (1 - ε₀ ^ 2) ^ (2 * N - 1) ≤ 1 :=
        pow_le_one₀ (by nlinarith only [hε₀_pos, hε₀_lt]) (by nlinarith only [sq_nonneg ε₀])
      linarith only [h1]
    calc
      μ₁ Good₁ᶜ ≤ μ₁ (Miss ∪ ZeroR) := measure_mono hsub
      _ ≤ μ₁ Miss + μ₁ ZeroR := measure_union_le _ _
      _ = ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) := by
        rw [hMiss_eq, hZeroR, add_zero]
  -- Transfer `uniformSphereMeasure V₂` to `complexHaarSphere (2 * N - 1)`.
  let Wℂ : Submodule ℂ (EuclideanSpace ℂ (Fin (2 * N))) := (Submodule.span ℂ {ψe.1})ᗮ
  have hfinWℂ : Module.finrank ℂ Wℂ = 2 * N - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {ψe.1})
    have hne : ψe.1 ≠ 0 := by
      intro h0; have h1 := mem_sphere_zero_iff_norm.mp ψe.2; simp [h0] at h1
    have hsp : Module.finrank ℂ (Submodule.span ℂ {ψe.1}) = 1 := finrank_span_singleton hne
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (2 * N))) = 2 * N := by simp
    rw [hsp, hdim] at h
    change 1 + Module.finrank ℂ Wℂ = 2 * N at h
    omega
  let J : EuclideanSpace ℂ (Fin (2 * N - 1)) ≃ₗᵢ[ℂ] Wℂ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hfinWℂ.symm)).trans
      (stdOrthonormalBasis ℂ Wℂ).repr.symm
  let R₂ : EuclideanSpace ℝ (Fin (2 * N - 1) × Fin 2) ≃ₗᵢ[ℝ] V₂ := orthSpaceRealIso ψe J
  let fR : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 → Metric.sphere (0 : V₂) 1 :=
    fun η => ⟨R₂ (complexSphereIso (2 * N - 1) η).1, by simp⟩
  have hfR_meas : Measurable fR :=
    ((R₂.continuous.measurable.comp measurable_subtype_coe).comp
      (complexSphereIso (2 * N - 1)).measurable).subtype_mk
  have hR₂_law : (complexHaarSphere (2 * N - 1)).map fR = ν₂ := orthSpaceRealIso_law ψe J
  obtain ⟨Q, hQ_rank, hQ_dom⟩ := exists_dominating_proj_on_orth hN Me hMrank ψe J
  -- Bound the conditional error `μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ≤ ENNReal.ofReal η_cond` for
  -- every `ω₁ ∈ Good₁`.
  have hslice_le (ω₁ : Fin K → V₁ × ℝ) (hω₁ : ω₁ ∈ Good₁) :
      μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ≤ ENNReal.ofReal η_cond := by
    obtain ⟨⟨j₀, hj₀⟩, hr_pos⟩ := hω₁
    let jstar : Fin K := argmaxIdx hK fun j => overlapSq (ω₁ j)
    have hjstar_eq (ω₂ : Fin K → Metric.sphere (0 : V₂) 1) :
        argmaxIdx hK (fun j => ‖@inner ℂ _ _ (Φ (ω₁ j) (ω₂ j)).1 ψe.1‖ ^ 2) = jstar := by
      congr 1; funext j; exact hoverlap_eq (ω₁ j) (ω₂ j)
    have hpre_eq : Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad) =
        Function.eval jstar ⁻¹'
          {u₂ : Metric.sphere (0 : V₂) 1 | (1 / 2 : ℝ) ≤ Me.acceptProb (Φ (ω₁ jstar) u₂).1} := by
      ext ω₂
      simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, ΦK, Function.eval, hjstar_eq ω₂]
    have hmeas_u₂ : MeasurableSet
        {u₂ : Metric.sphere (0 : V₂) 1 | (1 / 2 : ℝ) ≤ Me.acceptProb (Φ (ω₁ jstar) u₂).1} :=
      measurableSet_le measurable_const
        (hacc_meas.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id)))
    rw [hpre_eq,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K => ν₂) jstar).measure_preimage
        hmeas_u₂.nullMeasurableSet]
    -- Expand `Φ (ω₁ jstar) u₂ = α • ψe + β • ψ_⊥` with `|α| = ε ≥ ε₀`, `β = √(1 - ε²) > 0`.
    set p₁ : V₁ × ℝ := ω₁ jstar
    have hr2_pos : 0 < p₁.2 := hr_pos jstar
    set denom : ℝ := Real.sqrt (‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2)
    have hdenom_pos : 0 < denom :=
      Real.sqrt_pos.mpr (by nlinarith only [hr2_pos, sq_nonneg ‖(p₁.1 : E)‖])
    have hdenom_sq : denom ^ 2 = ‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    set α : ℂ := ((denom⁻¹ : ℝ) : ℂ) * @inner ℂ _ _ ψe.1
      ((complexToRealIso (2 * N)).symm (p₁.1 : E))
    set β : ℝ := p₁.2 / denom
    have hα_norm_sq : ‖α‖ ^ 2 = overlapSq p₁ := by
      have hn1 : ‖(complexToRealIso (2 * N)).symm (p₁.1 : E)‖ = ‖(p₁.1 : E)‖ :=
        (complexToRealIso (2 * N)).symm.norm_map _
      rw [complexLineSubspace_mem ψe p₁.1, norm_smul, mem_sphere_zero_iff_norm.mp ψe.2,
        mul_one] at hn1
      have hnot0 : ¬ ((p₁.1 : E) = 0 ∧ p₁.2 = 0) := fun h => by linarith only [hr2_pos, h.2]
      simp only [α, overlapSq, hnot0, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdenom_pos.le), ← div_eq_inv_mul, hn1,
        div_pow, hdenom_sq]
    have hε_ge : ε₀ ≤ ‖α‖ := by
      have hsq : ε₀ ^ 2 ≤ ‖α‖ ^ 2 := by
        rw [hα_norm_sq]
        exact hj₀.trans (argmaxIdx_ge hK (fun j => overlapSq (ω₁ j)) j₀)
      nlinarith only [hsq, hε₀_pos, norm_nonneg α]
    have hβ_pos : 0 < β := div_pos hr2_pos hdenom_pos
    have hαβ_sq : ‖α‖ ^ 2 + β ^ 2 = 1 := by
      have hnot0 : ¬ ((p₁.1 : E) = 0 ∧ p₁.2 = 0) := fun h => by linarith only [hr2_pos, h.2]
      rw [hα_norm_sq]
      simp only [overlapSq, hnot0, ↓reduceIte, β, div_pow, hdenom_sq]
      have hpos : ‖(p₁.1 : E)‖ ^ 2 + p₁.2 ^ 2 ≠ 0 := by
        nlinarith only [hr2_pos, sq_nonneg ‖(p₁.1 : E)‖]
      field_simp [hpos]
    have hΦ_decomp (u₂ : Metric.sphere (0 : V₂) 1) :
        (Φ p₁ u₂).1 = α • ψe.1 + (β : ℂ) • ((complexToRealIso (2 * N)).symm (u₂.1 : E)) := by
      set v : E := (p₁.1 : E) + p₁.2 • (u₂.1 : E)
      have hu₂_norm : ‖(u₂.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u₂.2
      have horth_r : @inner ℝ E _ (p₁.1 : E) (p₁.2 • (u₂.1 : E)) = 0 := by
        rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal p₁.1.2 u₂.1.2, mul_zero]
      have hv_norm : ‖v‖ = denom := by
        have hsq : ‖v‖ ^ 2 = denom ^ 2 := by
          rw [hdenom_sq, norm_add_sq_real, horth_r, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
            hu₂_norm, mul_one, sq_abs]
        nlinarith only [hsq, norm_nonneg v, hdenom_pos]
      have hdir : (TauCeti.sphereDirection e v : E) = denom⁻¹ • v := by
        have h := TauCeti.norm_smul_sphereDirection e v
        rw [hv_norm] at h
        calc
          (TauCeti.sphereDirection e v : E)
              = denom⁻¹ • (denom • (TauCeti.sphereDirection e v : E)) := by
                rw [smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
          _ = denom⁻¹ • v := by rw [h]
      rw [complexSphereIso_symm_val, hdir, map_smul,
        show v = (p₁.1 : E) + p₁.2 • (u₂.1 : E) from rfl, map_add, map_smul,
        smul_add, smul_smul, complexLineSubspace_mem ψe p₁.1]
      congr 1
      · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]; rfl
      · rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; dsimp only [β]; rw [div_eq_inv_mul]; rfl
    -- Transfer `ν₂` to `complexHaarSphere (2 * N - 1)` via `hR₂_law` and apply
    -- `raz_conditional_error_bound`.
    have htransfer :
        ν₂.real {u₂ : Metric.sphere (0 : V₂) 1 | (1 / 2 : ℝ) ≤ Me.acceptProb (Φ p₁ u₂).1} =
          (complexHaarSphere (2 * N - 1)).real
            {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N - 1))) 1 |
              (1 / 2 : ℝ) ≤ Me.acceptProb (α • ψe.1 + (β : ℂ) • (J η.1).1)} := by
      simp only [Measure.real, ← hR₂_law, Measure.map_apply hfR_meas hmeas_u₂]
      congr 2
      ext η
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hΦ_decomp]
      rw [orthSpaceRealIso_symm_apply ψe J η]
    have h_real_le :
        ν₂.real {u₂ : Metric.sphere (0 : V₂) 1 | (1 / 2 : ℝ) ≤ Me.acceptProb (Φ p₁ u₂).1} ≤
          η_cond := by
      rw [htransfer]
      exact raz_conditional_error_bound hN ψe Me hMψ J Q hQ_rank hQ_dom hβ_pos hαβ_sq
        hε₀_pos hε_ge hη_nonneg hcond_rule
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν₂ _)]
    exact ENNReal.ofReal_le_ofReal h_real_le
  -- Combine `hMiss_le` and `hslice_le` via `Measure.prod_apply` and `lintegral_add_compl`.
  have h1e_nonneg : 0 ≤ 1 - (1 - ε₀ ^ 2) ^ (2 * N - 1) := by
    have h1 : (1 - ε₀ ^ 2) ^ (2 * N - 1) ≤ 1 :=
      pow_le_one₀ (by nlinarith only [hε₀_pos, hε₀_lt]) (by nlinarith only [sq_nonneg ε₀])
    linarith only [h1]
  have hBad_enn :
      (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)) Bad ≤
        ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K + η_cond) := by
    rw [← hmap_ΦK, Measure.map_apply hΦK_meas hBad_meas,
      Measure.prod_apply (hΦK_meas hBad_meas), ← lintegral_add_compl _ hGood₁_meas]
    have hgood_part :
        ∫⁻ ω₁ in Good₁, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁ ≤ ENNReal.ofReal η_cond := by
      calc
        ∫⁻ ω₁ in Good₁, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁
            ≤ ∫⁻ _ in Good₁, ENNReal.ofReal η_cond ∂μ₁ :=
              setLIntegral_mono' hGood₁_meas fun ω₁ hω₁ => hslice_le ω₁ hω₁
        _ = ENNReal.ofReal η_cond * μ₁ Good₁ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal η_cond * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal η_cond := mul_one _
    have hbad_part :
        ∫⁻ ω₁ in Good₁ᶜ, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁ ≤
          ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) := by
      calc
        ∫⁻ ω₁ in Good₁ᶜ, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁
            ≤ ∫⁻ _ in Good₁ᶜ, (1 : ℝ≥0∞) ∂μ₁ :=
              setLIntegral_mono' hGood₁_meas.compl fun _ _ => prob_le_one
        _ = μ₁ Good₁ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) := hMiss_le
    calc
      (∫⁻ ω₁ in Good₁, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁) +
          ∫⁻ ω₁ in Good₁ᶜ, μ₂ (Prod.mk ω₁ ⁻¹' (ΦK ⁻¹' Bad)) ∂μ₁
          ≤ ENNReal.ofReal η_cond + ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K) :=
            add_le_add hgood_part hbad_part
      _ = ENNReal.ofReal ((1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K + η_cond) := by
            rw [add_comm, ← ENNReal.ofReal_add (pow_nonneg h1e_nonneg K) hη_nonneg]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_enn
  rw [ENNReal.toReal_ofReal (add_nonneg (pow_nonneg h1e_nonneg K) hη_nonneg)] at hreal
  exact hreal

/-! ### Main theorems: Appendix A `O(√N)` upper bound for Vector in Subspace -/

/-- Helper: `Nat.clog 2 K ≤ 2 + (Real.log K) / Real.log 2` for `K ≥ 1`. -/
private theorem nat_clog_two_le {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) ≤ 2 + 2 * Real.log (K : ℝ) := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp
  · set c := Nat.clog 2 K
    have hc1 : 1 ≤ c := Nat.clog_pos (by omega) hK2
    have hlt : 2 ^ (c - 1) < K := by
      have h := Nat.lt_clog_iff_pow_lt (b := 2) (by omega) (x := K) (y := c - 1)
      exact h.mp (by omega)
    have hpow_le : (2 : ℝ) ^ (c - 1) ≤ (K : ℝ) := by exact_mod_cast hlt.le
    have hlog := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hc_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hc_cast] at hlog
    have hc1' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    nlinarith only [hlog, hlog2, hc1']

/-- Helper: `(1 - p) ^ K ≤ exp (-K * p)` for `0 ≤ p ≤ 1`. -/
private theorem one_sub_pow_le_exp {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-(K : ℝ) * p) := by
  calc
    (1 - p) ^ K ≤ (Real.exp (-p)) ^ K :=
      pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [Real.add_one_le_exp (-p)]) K
    _ = Real.exp (-(K : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Appendix A: Raz's classical `O(√N)` upper bound for Vector in Subspace (general `δ > 0`)**
(`commcomp-v7.tex:643-710`): there exists a universal constant `C > 0` such that for all `N ≥ 1`
and all `δ > 0`, there is a one-way public-coin classical protocol solving Vector in Subspace on
`ℂ^N` with failure probability `≤ δ` communicating at most
`C * (√(N * (log (1 / min δ 1) + 1)) + log (1 / min δ 1) + 1)` bits. -/
theorem raz_vector_in_subspace_upper_bound :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {δ : ℝ}, 0 < δ →
      ∃ P : MeasurePublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
          (ProjectiveMeasurement N) Bool,
        P.SolvesVectorInSubspace δ ∧
        (P.cost : ℝ) ≤
          C * (Real.sqrt ((N : ℝ) * (Real.log (1 / min δ 1) + 1)) +
            Real.log (1 / min δ 1) + 1) := by
  refine ⟨10 ^ 7, by norm_num, fun {N} hN {δ} hδ => ?_⟩
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ one_pos
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_leδ : δ' ≤ δ := min_le_left _ _
  let L : ℝ := Real.log (3 / δ') + 1
  have hL_ge1 : 1 ≤ L := by
    have hlog : 0 ≤ Real.log (3 / δ') :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ'_pos]; linarith only [hδ'_le1])
    dsimp only [L]; linarith only [hlog]
  have hL_le : L ≤ Real.log (1 / δ') + 3 := by
    dsimp only [L]
    have hsplit : Real.log (3 / δ') = Real.log 3 + Real.log (1 / δ') := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hlog3 : Real.log 3 < 2 := by
      have h : (3 : ℝ) < Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, h2]
      calc
        Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h
        _ = 2 := Real.log_exp 2
    linarith only [hsplit, hlog3]
  have hexpL : Real.exp (-L) ≤ δ' / 3 := by
    have h1 : Real.exp (-L) ≤ Real.exp (-Real.log (3 / δ')) :=
      Real.exp_le_exp.mpr (by dsimp only [L]; linarith only [])
    have h2 : Real.exp (-Real.log (3 / δ')) = δ' / 3 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith only [h1, h2]
  -- Split into `N ≤ 64000 * L` (deterministic conditional error `0`) vs `64000 * L < N` (`ε₀ <
  -- 1/2`).
  by_cases hN_small : (N : ℝ) ≤ 64000 * L
  · let ε₀ : ℝ := 998 / 1000
    let K : ℕ := Nat.ceil (L * Real.exp (12 * (N : ℝ))) + 1
    have hK1 : 1 ≤ K := by omega
    refine ⟨razProtocol N K hN hK1, ?_, ?_⟩
    · intro ψ M
      have hprob_tail : (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K ≤ δ' / 3 := by
        have hbase : Real.exp (-12 * (N : ℝ)) ≤ (1 - ε₀ ^ 2) ^ (2 * N - 1) := by
          have h1 : Real.exp (-6) ≤ 1 - ε₀ ^ 2 := by
            have h3 : (1 / 300 : ℝ) ≤ 1 - ε₀ ^ 2 := by dsimp only [ε₀]; norm_num
            have hexp6 : Real.exp (-6) ≤ (1 / 300 : ℝ) := by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
              have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h6 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
              have hp : (300 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
              have hmono : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h27 6
              linarith only [h6, hp, hmono]
            exact hexp6.trans h3
          calc
            Real.exp (-12 * (N : ℝ))
                ≤ Real.exp (-6 * ((2 * N - 1 : ℕ) : ℝ)) := by
                  apply Real.exp_le_exp.mpr
                  have hsub : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
                    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
                      Nat.cast_one]; linarith only []
                  linarith only [hsub]
            _ = (Real.exp (-6)) ^ (2 * N - 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 - ε₀ ^ 2) ^ (2 * N - 1) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
        have hK_ge : L * Real.exp (12 * (N : ℝ)) ≤ (K : ℝ) := by
          dsimp only [K]
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [Nat.le_ceil (L * Real.exp (12 * (N : ℝ)))]
        calc
          (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K
              ≤ Real.exp (-(K : ℝ) * (1 - ε₀ ^ 2) ^ (2 * N - 1)) :=
                one_sub_pow_le_exp (pow_nonneg (by dsimp only [ε₀]; norm_num) _)
                  (pow_le_one₀ (by dsimp only [ε₀]; norm_num) (by dsimp only [ε₀]; norm_num)) K
          _ ≤ Real.exp (-L) := by
                apply Real.exp_le_exp.mpr
                have hprod : L ≤ (K : ℝ) * Real.exp (-12 * (N : ℝ)) := by
                  have hmul := mul_le_mul_of_nonneg_right hK_ge (Real.exp_pos (-12 * (N : ℝ))).le
                  rw [mul_assoc, ← Real.exp_add] at hmul
                  simpa using hmul
                have hprod2 : (K : ℝ) * Real.exp (-12 * (N : ℝ)) ≤
                    (K : ℝ) * (1 - ε₀ ^ 2) ^ (2 * N - 1) := by gcongr
                linarith only [hprod, hprod2]
          _ ≤ δ' / 3 := hexpL
      constructor
      · intro hge
        have hcompl_le : (embedMeas M).compl.acceptProb (embedState ψ).1 ≤ 1 / 3 := by
          rw [(embedMeas M).compl_acceptProb (mem_sphere_zero_iff_norm.mp (embedState ψ).2),
            embedMeas_acceptProb]
          linarith only [hge]
        have hcompl_rank : (embedMeas M).compl.rank = N := by
          rw [ProjectiveMeasurement.compl_rank, embedMeas_rank]; omega
        have hbd := raz_single_sided_error_bound hN hK1 (embedState ψ) (embedMeas M).compl
          hcompl_rank hcompl_le (ε₀ := ε₀) (η_cond := 0) (by dsimp only [ε₀]; norm_num)
          (by dsimp only [ε₀]; norm_num) le_rfl
          (fun ε h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _))
        have hset : {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = false} =
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              (1 / 2 : ℝ) ≤ (embedMeas M).compl.acceptProb
                (ω (argmaxIdx hK1 fun j =>
                  ‖@inner ℂ _ _ (ω j).1 (embedState ψ).1‖ ^ 2)).1} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          rw [razProtocol_run hN hK1 ω ψ M, decide_eq_false_iff_not, not_lt,
            (embedMeas M).compl_acceptProb (mem_sphere_zero_iff_norm.mp (ω _).2)]
          constructor <;> intro h <;> linarith only [h]
        change (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)).real
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = false} ≤ δ
        rw [hset]
        exact hbd.trans (by
          rw [add_zero]
          exact hprob_tail.trans (by linarith only [hδ'_leδ, hδ'_pos]))
      · intro hle
        have hacc_le : (embedMeas M).acceptProb (embedState ψ).1 ≤ 1 / 3 := by
          rwa [embedMeas_acceptProb]
        have hbd := raz_single_sided_error_bound hN hK1 (embedState ψ) (embedMeas M)
          (embedMeas_rank M) hacc_le (ε₀ := ε₀) (η_cond := 0) (by dsimp only [ε₀]; norm_num)
          (by dsimp only [ε₀]; norm_num) le_rfl
          (fun ε h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _))
        have : IsProbabilityMeasure (complexHaarSphere (2 * N)) :=
          isProbabilityMeasure_complexHaarSphere (by omega)
        have hsub : {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = true} ⊆
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              (1 / 2 : ℝ) ≤ (embedMeas M).acceptProb
                (ω (argmaxIdx hK1 fun j =>
                  ‖@inner ℂ _ _ (ω j).1 (embedState ψ).1‖ ^ 2)).1} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [razProtocol_run hN hK1 ω ψ M, decide_eq_true_eq] at hω
          exact hω.le
        change (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)).real
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = true} ≤ δ
        exact (measureReal_mono hsub).trans (hbd.trans (by
          rw [add_zero]
          exact hprob_tail.trans (by linarith only [hδ'_leδ, hδ'_pos])))
    · -- Cost bound for `N ≤ 64000 * L`: `clog 2 K + 1 ≤ 10^7 * (√(N * ...) + log (1/δ') + 1)`.
      dsimp only [razProtocol]
      have hclog := nat_clog_two_le hK1
      have hK_le : (K : ℝ) ≤ 2 * L * Real.exp (12 * (N : ℝ)) + 2 := by
        have hceil : (Nat.ceil (L * Real.exp (12 * (N : ℝ))) : ℝ) <
            L * Real.exp (12 * (N : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hcast : (K : ℝ) = (Nat.ceil (L * Real.exp (12 * (N : ℝ))) : ℝ) + 1 := by
          dsimp only [K]; push_cast; rfl
        have hpos : 0 ≤ L * Real.exp (12 * (N : ℝ)) := by positivity
        linarith only [hceil, hcast, hpos]
      have hlogK : Real.log (K : ℝ) ≤ Real.log (4 * L) + 12 * (N : ℝ) := by
        have hle2 : (K : ℝ) ≤ 4 * L * Real.exp (12 * (N : ℝ)) := by
          have hexp1 : 1 ≤ Real.exp (12 * (N : ℝ)) := Real.one_le_exp (by positivity)
          nlinarith only [hK_le, hL_ge1, hexp1]
        calc
          Real.log (K : ℝ) ≤ Real.log (4 * L * Real.exp (12 * (N : ℝ))) :=
            Real.log_le_log (by exact_mod_cast hK1) hle2
          _ = Real.log (4 * L) + 12 * (N : ℝ) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hlog4L : Real.log (4 * L) ≤ 4 * L := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * L)
        linarith only [h]
      push_cast
      have hsqrt_nonneg : 0 ≤ Real.sqrt ((N : ℝ) * (Real.log (1 / δ') + 1)) := Real.sqrt_nonneg _
      have hlog_nonneg : 0 ≤ Real.log (1 / δ') :=
        Real.log_nonneg (by rw [le_div_iff₀ hδ'_pos]; linarith only [hδ'_le1])
      dsimp only [δ'] at hL_le hsqrt_nonneg hlog_nonneg
      linarith only [hclog, hlogK, hlog4L, hN_small, hL_le, hsqrt_nonneg, hlog_nonneg]
  · -- Large `N` case (`64000 * L < N`): set `ε₀ = (4000 * L / (3 * N)) ^ (1 / 4) < 1 / 2`.
    push Not at hN_small
    let ε₀ : ℝ := (4000 * L / (3 * (N : ℝ))) ^ (1 / 4 : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
    have hε₀_pow4 : ε₀ ^ 4 = 4000 * L / (3 * (N : ℝ)) := by
      dsimp only [ε₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hε₀_sq_eq : ε₀ ^ 2 = Real.sqrt (4000 * L / (3 * (N : ℝ))) := by
      have hsq : (ε₀ ^ 2) ^ 2 = 4000 * L / (3 * (N : ℝ)) := by
        rw [← pow_mul]; exact hε₀_pow4
      rw [← hsq, Real.sqrt_sq (sq_nonneg ε₀)]
    have hε₀_lt_half : ε₀ < 1 / 2 := by
      have h4 : ε₀ ^ 4 < (1 / 2 : ℝ) ^ 4 := by
        rw [hε₀_pow4, div_lt_iff₀ (by positivity)]
        nlinarith only [hN_small, hL_ge1]
      by_contra hge
      push Not at hge
      have hle4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith only [h4, hle4]
    have hε₀_lt1 : ε₀ < 1 := by linarith only [hε₀_lt_half]
    have hcond_rule : ∀ ε : ℝ, ε₀ ≤ ε → ε < 998 / 1000 →
        (12 : ℝ) / (N : ℝ) ≤ ε ^ 2 ∧
        Real.exp (-(N : ℝ) * ε ^ 2 / 576) + Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) ≤
          2 * (δ' / 3) := by
      intro ε hε_ge hε_lt
      have hε_sq_ge : ε₀ ^ 2 ≤ ε ^ 2 := by nlinarith only [hε₀_pos, hε_ge]
      have hε_pow4_ge : ε₀ ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ hε₀_pos.le hε_ge 4
      constructor
      · have h1 : ((12 : ℝ) / (N : ℝ)) ^ 2 ≤ 4000 * L / (3 * (N : ℝ)) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hN_small, hL_ge1]
        have h2 : (12 : ℝ) / (N : ℝ) ≤ ε₀ ^ 2 := by
          rw [hε₀_sq_eq, Real.le_sqrt (by positivity) (by positivity)]
          exact h1
        exact h2.trans hε_sq_ge
      · have hNε4 : L ≤ (N : ℝ) * ε ^ 4 * (3 / 4000) := by
          have h1 : (N : ℝ) * ε₀ ^ 4 * (3 / 4000) = L := by
            rw [hε₀_pow4]; field_simp [hN_pos.ne']
          nlinarith only [h1, hε_pow4_ge, hN_pos]
        have hNε2 : L ≤ (N : ℝ) * ε ^ 2 / 576 := by
          have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε_ge
          have hε_sq_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_lt]
          have hsq4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith only [hε_sq_le1, sq_nonneg ε]
          nlinarith only [hNε4, hsq4, hN_pos]
        have ht1 : Real.exp (-(N : ℝ) * ε ^ 2 / 576) ≤ δ' / 3 :=
          (Real.exp_le_exp.mpr (by linarith only [hNε2])).trans hexpL
        have ht2 : Real.exp (-(N : ℝ) * ε ^ 4 * (3 / 4000)) ≤ δ' / 3 :=
          (Real.exp_le_exp.mpr (by linarith only [hNε4])).trans hexpL
        linarith only [ht1, ht2]
    let K : ℕ := Nat.ceil (L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2)) + 1
    have hK1 : 1 ≤ K := by omega
    refine ⟨razProtocol N K hN hK1, ?_, ?_⟩
    · intro ψ M
      have hprob_tail : (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K ≤ δ' / 3 := by
        have hε₀_sq_le_half : ε₀ ^ 2 ≤ 1 / 2 := by nlinarith only [hε₀_pos, hε₀_lt_half]
        have hlog_lb : -2 * ε₀ ^ 2 ≤ Real.log (1 - ε₀ ^ 2) := by
          have h := neg_sub_two_sq_le_log_one_sub (sq_nonneg ε₀) hε₀_sq_le_half
          nlinarith only [h, hε₀_sq_le_half, sq_nonneg ε₀]
        have h1e_pos : 0 < 1 - ε₀ ^ 2 := by linarith only [hε₀_sq_le_half]
        have hbase : Real.exp (-4 * (N : ℝ) * ε₀ ^ 2) ≤ (1 - ε₀ ^ 2) ^ (2 * N - 1) := by
          have h1 : Real.exp (-2 * ε₀ ^ 2) ≤ 1 - ε₀ ^ 2 := by
            rw [← Real.exp_log h1e_pos]
            exact Real.exp_le_exp.mpr hlog_lb
          calc
            Real.exp (-4 * (N : ℝ) * ε₀ ^ 2)
                ≤ Real.exp (-2 * ((2 * N - 1 : ℕ) : ℝ) * ε₀ ^ 2) := by
                  apply Real.exp_le_exp.mpr
                  have hsub : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
                    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
                      Nat.cast_one]; linarith only []
                  nlinarith only [hsub, sq_nonneg ε₀]
            _ = (Real.exp (-2 * ε₀ ^ 2)) ^ (2 * N - 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 - ε₀ ^ 2) ^ (2 * N - 1) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
        have hK_ge : L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2) ≤ (K : ℝ) := by
          dsimp only [K]
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [Nat.le_ceil (L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2))]
        calc
          (1 - (1 - ε₀ ^ 2) ^ (2 * N - 1)) ^ K
              ≤ Real.exp (-(K : ℝ) * (1 - ε₀ ^ 2) ^ (2 * N - 1)) :=
                one_sub_pow_le_exp (pow_nonneg h1e_pos.le _)
                  (pow_le_one₀ h1e_pos.le (by linarith only [sq_nonneg ε₀])) K
          _ ≤ Real.exp (-L) := by
                apply Real.exp_le_exp.mpr
                have hprod : L ≤ (K : ℝ) * Real.exp (-4 * (N : ℝ) * ε₀ ^ 2) := by
                  have hmul := mul_le_mul_of_nonneg_right hK_ge
                    (Real.exp_pos (-4 * (N : ℝ) * ε₀ ^ 2)).le
                  rw [mul_assoc, ← Real.exp_add] at hmul
                  have hzero : 4 * (N : ℝ) * ε₀ ^ 2 + -4 * (N : ℝ) * ε₀ ^ 2 = 0 := by ring
                  rw [hzero, Real.exp_zero, mul_one] at hmul
                  exact hmul
                have hprod2 : (K : ℝ) * Real.exp (-4 * (N : ℝ) * ε₀ ^ 2) ≤
                    (K : ℝ) * (1 - ε₀ ^ 2) ^ (2 * N - 1) := by gcongr
                linarith only [hprod, hprod2]
          _ ≤ δ' / 3 := hexpL
      constructor
      · intro hge
        have hcompl_le : (embedMeas M).compl.acceptProb (embedState ψ).1 ≤ 1 / 3 := by
          rw [(embedMeas M).compl_acceptProb (mem_sphere_zero_iff_norm.mp (embedState ψ).2),
            embedMeas_acceptProb]
          linarith only [hge]
        have hcompl_rank : (embedMeas M).compl.rank = N := by
          rw [ProjectiveMeasurement.compl_rank, embedMeas_rank]; omega
        have hbd := raz_single_sided_error_bound hN hK1 (embedState ψ) (embedMeas M).compl
          hcompl_rank hcompl_le hε₀_pos hε₀_lt1 (by positivity) hcond_rule
        have hset : {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = false} =
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              (1 / 2 : ℝ) ≤ (embedMeas M).compl.acceptProb
                (ω (argmaxIdx hK1 fun j =>
                  ‖@inner ℂ _ _ (ω j).1 (embedState ψ).1‖ ^ 2)).1} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          rw [razProtocol_run hN hK1 ω ψ M, decide_eq_false_iff_not, not_lt,
            (embedMeas M).compl_acceptProb (mem_sphere_zero_iff_norm.mp (ω _).2)]
          constructor <;> intro h <;> linarith only [h]
        change (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)).real
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = false} ≤ δ
        rw [hset]
        exact hbd.trans ((add_le_add hprob_tail le_rfl).trans (by linarith only [hδ'_leδ]))
      · intro hle
        have hacc_le : (embedMeas M).acceptProb (embedState ψ).1 ≤ 1 / 3 := by
          rwa [embedMeas_acceptProb]
        have hbd := raz_single_sided_error_bound hN hK1 (embedState ψ) (embedMeas M)
          (embedMeas_rank M) hacc_le hε₀_pos hε₀_lt1 (by positivity) hcond_rule
        have : IsProbabilityMeasure (complexHaarSphere (2 * N)) :=
          isProbabilityMeasure_complexHaarSphere (by omega)
        have hsub : {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = true} ⊆
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              (1 / 2 : ℝ) ≤ (embedMeas M).acceptProb
                (ω (argmaxIdx hK1 fun j =>
                  ‖@inner ℂ _ _ (ω j).1 (embedState ψ).1‖ ^ 2)).1} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [razProtocol_run hN hK1 ω ψ M, decide_eq_true_eq] at hω
          exact hω.le
        change (Measure.pi fun _ : Fin K => complexHaarSphere (2 * N)).real
            {ω : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin (2 * N))) 1 |
              ((razProtocol N K hN hK1).proto ω).run ψ M = true} ≤ δ
        exact (measureReal_mono hsub).trans
          (hbd.trans ((add_le_add hprob_tail le_rfl).trans (by linarith only [hδ'_leδ])))
    · -- Cost bound for large `N`: `4 * N * ε₀² = 4 * √(4000/3) * √(N * L) ≤ 150 * √(N * L)`.
      dsimp only [razProtocol]
      have hclog := nat_clog_two_le hK1
      have hlogK : Real.log (K : ℝ) ≤ Real.log (4 * L) + 4 * (N : ℝ) * ε₀ ^ 2 := by
        have hceil : (Nat.ceil (L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2)) : ℝ) <
            L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hcast : (K : ℝ) = (Nat.ceil (L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2)) : ℝ) + 1 := by
          dsimp only [K]; push_cast; rfl
        have hexp1 : 1 ≤ Real.exp (4 * (N : ℝ) * ε₀ ^ 2) := Real.one_le_exp (by positivity)
        have hle2 : (K : ℝ) ≤ 4 * L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2) := by
          nlinarith only [hceil, hcast, hL_ge1, hexp1]
        calc
          Real.log (K : ℝ) ≤ Real.log (4 * L * Real.exp (4 * (N : ℝ) * ε₀ ^ 2)) :=
            Real.log_le_log (by exact_mod_cast hK1) hle2
          _ = Real.log (4 * L) + 4 * (N : ℝ) * ε₀ ^ 2 := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hlog4L : Real.log (4 * L) ≤ 4 * L := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * L)
        linarith only [h]
      have h4Nε : 4 * (N : ℝ) * ε₀ ^ 2 ≤ 150 * Real.sqrt ((N : ℝ) * L) := by
        have hsq : (4 * (N : ℝ) * ε₀ ^ 2) ^ 2 ≤ (150 * Real.sqrt ((N : ℝ) * L)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, hε₀_pow4]
          have hcalc : (4 : ℝ) ^ 2 * (N : ℝ) ^ 2 * (4000 * L / (3 * (N : ℝ))) =
              (64000 / 3 : ℝ) * ((N : ℝ) * L) := by
            field_simp [hN_pos.ne']; ring
          rw [hcalc]
          have hNL : 0 < (N : ℝ) * L := mul_pos hN_pos (by linarith only [hL_ge1])
          nlinarith only [hNL]
        have hnonneg : 0 ≤ 4 * (N : ℝ) * ε₀ ^ 2 := by positivity
        nlinarith only [hsq, hnonneg, Real.sqrt_nonneg ((N : ℝ) * L)]
      have hsqrt_le : Real.sqrt ((N : ℝ) * L) ≤
          2 * Real.sqrt ((N : ℝ) * (Real.log (1 / δ') + 1)) := by
        have hlog_nonneg : 0 ≤ Real.log (1 / δ') :=
          Real.log_nonneg (by rw [le_div_iff₀ hδ'_pos]; linarith only [hδ'_le1])
        have hL4 : L ≤ 4 * (Real.log (1 / δ') + 1) := by linarith only [hL_le, hlog_nonneg]
        calc
          Real.sqrt ((N : ℝ) * L) ≤ Real.sqrt ((N : ℝ) * (4 * (Real.log (1 / δ') + 1))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL4 hN_pos.le)
          _ = Real.sqrt (4 * ((N : ℝ) * (Real.log (1 / δ') + 1))) := by congr 1; ring
          _ = 2 * Real.sqrt ((N : ℝ) * (Real.log (1 / δ') + 1)) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      push_cast
      dsimp only [δ'] at hL_le hsqrt_le hδ'_pos
      have hlog_nonneg' : 0 ≤ Real.log (1 / min δ 1) :=
        Real.log_nonneg (by rw [le_div_iff₀ hδ'_pos]; linarith only [hδ'_le1])
      linarith only [hclog, hlogK, hlog4L, h4Nε, hsqrt_le, hL_le, hlog_nonneg',
        Real.sqrt_nonneg ((N : ℝ) * (Real.log (1 / min δ 1) + 1))]

/-- **Appendix A: `O(√N)` fixed-error upper bound for Vector in Subspace**
(`commcomp-v7.tex:643-710`): for any fixed failure probability `δ > 0` (in particular `δ = 1 / 3`),
there exists `C > 0` such that for all `N ≥ 1`, there is a public-coin classical protocol solving
Vector in Subspace on `ℂ^N` with error `≤ δ` communicating at most `C * √N` bits.
(Also serves as an unconditional non-degenerate witness for
`MeasurePublicCoin.SolvesVectorInSubspace`.) -/
theorem raz_vector_in_subspace_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∃ P : MeasurePublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
          (ProjectiveMeasurement N) Bool,
        P.SolvesVectorInSubspace δ ∧ (P.cost : ℝ) ≤ C * Real.sqrt (N : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := raz_vector_in_subspace_upper_bound
  let L₀ : ℝ := Real.log (1 / min δ 1) + 1
  have hL₀_ge1 : 1 ≤ L₀ := by
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have : 0 ≤ Real.log (1 / min δ 1) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ']; linarith [min_le_right δ 1])
    dsimp only [L₀]; linarith
  refine ⟨C * (Real.sqrt L₀ + L₀), by positivity, fun {N} hN => ?_⟩
  obtain ⟨P, hsol, hcost⟩ := hmain hN hδ
  refine ⟨P, hsol, hcost.trans ?_⟩
  have hN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg N)]
    exact_mod_cast hN
  rw [Real.sqrt_mul (Nat.cast_nonneg N)]
  have hle : Real.sqrt (N : ℝ) * Real.sqrt L₀ + L₀ ≤ (Real.sqrt L₀ + L₀) * Real.sqrt (N : ℝ) := by
    nlinarith [Real.sqrt_nonneg L₀]
  calc
    C * (Real.sqrt (N : ℝ) * Real.sqrt (Real.log (1 / min δ 1) + 1) +
        Real.log (1 / min δ 1) + 1)
        = C * (Real.sqrt (N : ℝ) * Real.sqrt L₀ + L₀) := by dsimp only [L₀]; ring
    _ ≤ C * ((Real.sqrt L₀ + L₀) * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hle hC.le
    _ = C * (Real.sqrt L₀ + L₀) * Real.sqrt (N : ℝ) := by ring

end Papers.arxiv_1612_06546
