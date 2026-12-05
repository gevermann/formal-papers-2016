module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Isaac L. Chuang,
   "Hamiltonian Simulation by Qubitization", arXiv:1610.06546, https://arxiv.org/abs/1610.06546,
   DOI: https://doi.org/10.22331/q-2019-07-12-163. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06546.QSPCircuit
public import Papers.arxiv_1610_06546.PolynomialFactorization
public import Papers.arxiv_1610_06546.ObservableTransform

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Quantum Signal Processing (Section 4.2, Theorem 5)

Formalizes Theorem 5 (`thm:QSP`, `main.tex:539-550`) and its specialization to qubitized phased
iterates (`Eq:W_Ideal`, `main.tex:527, 558-560`) in Guang Hao Low and Isaac L. Chuang,
*"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`).

## Main definitions

* `unitaryFunc`: diagonal spectral function `∑_j f(j) |b_j⟩⟨b_j|` in an orthonormal basis `b`.

## Main results

* `qsp_phase_synthesis`: given real Fourier approximations `(A, C)` of degree `M` to `e^{i h(θ)}`
  within `ε / 8` (for `h 0 = 0`), constructs `M` phase pairs whose `⟨+| · |+⟩` amplitude
  approximates `e^{i h(θ)}` uniformly within `ε`.
* `quantum_signal_processing` (`thm:QSP`, `main.tex:539-550`): Theorem 5 proving operator-norm
  error `≤ ε`, success probability `≥ 1 - 2ε`, and post-selected `Cslib.Quantum.traceDistance ≤ ε`.
* `qsp_on_qubitized_iterate`: specialization to `e^{iΦ} W_φ` on `span{|G_λ⟩}` yielding full-state
  error `≤ ε ‖ψ‖`, projected signal-operator error `≤ ε`, success probability `≥ 1 - 2ε`, and
  post-selected trace distance `≤ ε`.
-/

public section

open scoped ComplexOrder Kronecker Matrix ComplexConjugate Polynomial
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section QSPPhaseSynthesis

private theorem T_comp_neg (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp (-Polynomial.X) =
      ((-1 : ℝ) ^ n) • Polynomial.Chebyshev.T ℝ (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, Polynomial.Chebyshev.T_add_two, ← hk1, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.X_comp, ih (k + 1) (by omega), ih k (by omega)]
      have h2 : (2 : ℝ[X]).comp (-Polynomial.X) = 2 := by simp
      rw [h2, mul_neg, neg_mul, mul_smul_comm, ← neg_smul, smul_sub]
      congr 1
      · congr 1; rw [pow_succ, pow_succ]; ring
      · congr 1; rw [pow_succ, pow_succ]; ring

private theorem U_comp_neg (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp (-Polynomial.X) =
      ((-1 : ℝ) ^ n) • Polynomial.Chebyshev.U ℝ (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.U_one]
      have h2 : (2 : ℝ[X]).comp (-Polynomial.X) = 2 := by simp
      rw [Polynomial.mul_comp, h2, Polynomial.X_comp]
      simp
    | k + 2 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, Polynomial.Chebyshev.U_add_two, ← hk1, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.X_comp, ih (k + 1) (by omega), ih k (by omega)]
      have h2 : (2 : ℝ[X]).comp (-Polynomial.X) = 2 := by simp
      rw [h2, mul_neg, neg_mul, mul_smul_comm, ← neg_smul, smul_sub]
      congr 1
      · congr 1; rw [pow_succ, pow_succ]; ring
      · congr 1; rw [pow_succ, pow_succ]; ring

private def natDiff (j k : ℕ) : ℕ := (j - k) + (k - j)

private theorem cos_mul_cos_diff (j k : ℕ) (θ : ℝ) :
    Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      (Real.cos (((j + k : ℕ) : ℝ) * θ) + Real.cos ((natDiff j k : ℝ) * θ)) / 2 := by
  have h1 := Real.cos_add ((j : ℝ) * θ) ((k : ℝ) * θ)
  have h2 := Real.cos_sub ((j : ℝ) * θ) ((k : ℝ) * θ)
  have hdist : Real.cos ((j : ℝ) * θ - (k : ℝ) * θ) = Real.cos ((natDiff j k : ℝ) * θ) := by
    by_cases hjk : k ≤ j
    · have hd : natDiff j k = j - k := by unfold natDiff; omega
      rw [hd, Nat.cast_sub hjk]; ring_nf
    · push Not at hjk
      have hd : natDiff j k = k - j := by unfold natDiff; omega
      rw [hd, Nat.cast_sub hjk.le,
        show (j : ℝ) * θ - (k : ℝ) * θ = -(((k : ℝ) - (j : ℝ)) * θ) by ring, Real.cos_neg]
  rw [show (j : ℝ) * θ + (k : ℝ) * θ = ((j + k : ℕ) : ℝ) * θ by push_cast; ring] at h1
  rw [hdist] at h2
  linarith

private theorem sin_mul_sin_diff (j k : ℕ) (θ : ℝ) :
    Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ) =
      (Real.cos ((natDiff j k : ℝ) * θ) - Real.cos (((j + k : ℕ) : ℝ) * θ)) / 2 := by
  have h1 := Real.cos_add ((j : ℝ) * θ) ((k : ℝ) * θ)
  have h2 := Real.cos_sub ((j : ℝ) * θ) ((k : ℝ) * θ)
  have hdist : Real.cos ((j : ℝ) * θ - (k : ℝ) * θ) = Real.cos ((natDiff j k : ℝ) * θ) := by
    by_cases hjk : k ≤ j
    · have hd : natDiff j k = j - k := by unfold natDiff; omega
      rw [hd, Nat.cast_sub hjk]; ring_nf
    · push Not at hjk
      have hd : natDiff j k = k - j := by unfold natDiff; omega
      rw [hd, Nat.cast_sub hjk.le,
        show (j : ℝ) * θ - (k : ℝ) * θ = -(((k : ℝ) - (j : ℝ)) * θ) by ring, Real.cos_neg]
  rw [show (j : ℝ) * θ + (k : ℝ) * θ = ((j + k : ℕ) : ℝ) * θ by push_cast; ring] at h1
  rw [hdist] at h2
  linarith

private def unflattenPairs : List ℝ → List (ℝ × ℝ)
  | φ₁ :: φ₂ :: rest => (φ₁, φ₂) :: unflattenPairs rest
  | _ => []

private theorem flattenPairs_unflattenPairs {l : List ℝ} {M : ℕ} (hl : l.length = 2 * M) :
    (unflattenPairs l).length = M ∧ flattenPairs (unflattenPairs l) = l := by
  induction M generalizing l with
  | zero =>
    cases l with
    | nil => simp [unflattenPairs]
    | cons _ _ => simp at hl
  | succ k ih =>
    match l with
    | [] => simp at hl
    | [_] => simp at hl; omega
    | φ₁ :: φ₂ :: rest =>
      simp only [List.length_cons] at hl
      have hrest : rest.length = 2 * k := by omega
      obtain ⟨hlen, hflat⟩ := ih hrest
      simp [unflattenPairs, hlen, hflat]

private theorem inner_ketPlus_su2MatTheta (P Q : ℂ[X]) (θ : ℝ) :
    inner ℂ ketPlus (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2MatTheta P Q θ) ketPlus) =
      (((P.eval (Real.cos (θ / 2) : ℂ)).re : ℝ) : ℂ) -
        Complex.I * (Real.sin (θ / 2) : ℂ) *
          (((Q.eval (Real.cos (θ / 2) : ℂ)).re : ℝ) : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hPconj : (P.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) =
      (starRingEnd ℂ) (P.eval (Real.cos (θ / 2) : ℂ)) := by
    rw [← Polynomial.eval₂_eq_eval_map]
    have h := Polynomial.hom_eval₂ P (RingHom.id ℂ) (starRingEnd ℂ) (Real.cos (θ / 2) : ℂ)
    rw [RingHom.comp_id, Complex.conj_ofReal] at h
    exact h.symm
  have hQconj : (Q.map (starRingEnd ℂ)).eval (Real.cos (θ / 2) : ℂ) =
      (starRingEnd ℂ) (Q.eval (Real.cos (θ / 2) : ℂ)) := by
    rw [← Polynomial.eval₂_eq_eval_map]
    have h := Polynomial.hom_eval₂ Q (RingHom.id ℂ) (starRingEnd ℂ) (Real.cos (θ / 2) : ℂ)
    rw [RingHom.comp_id, Complex.conj_ofReal] at h
    exact h.symm
  have hPre : P.eval (Real.cos (θ / 2) : ℂ) + (starRingEnd ℂ) (P.eval (Real.cos (θ / 2) : ℂ)) =
      2 * (((P.eval (Real.cos (θ / 2) : ℂ)).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]; push_cast; rfl
  have hQre : Q.eval (Real.cos (θ / 2) : ℂ) + (starRingEnd ℂ) (Q.eval (Real.cos (θ / 2) : ℂ)) =
      2 * (((Q.eval (Real.cos (θ / 2) : ℂ)).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]; push_cast; rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, ketPlus_apply, su2MatTheta_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, and_self, and_false, false_and, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    hPconj, hQconj]
  linear_combination (P.eval (Real.cos (θ / 2) : ℂ) +
      (starRingEnd ℂ) (P.eval (Real.cos (θ / 2) : ℂ)) -
      Complex.I * (Real.sin (θ / 2) : ℂ) *
        (Q.eval (Real.cos (θ / 2) : ℂ) + (starRingEnd ℂ) (Q.eval (Real.cos (θ / 2) : ℂ)))) * hs2 +
    (2⁻¹ : ℂ) * hPre - (2⁻¹ : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ) * hQre

private theorem qsp_poly_unitary_identity
    (AP BP CP DP : ℝ[X]) (AT BT C0 D0 : ℝ → ℝ)
    (hAP_eval : ∀ θ : ℝ, AP.eval (Real.cos (θ / 2)) = AT θ)
    (hBP_eval : ∀ θ : ℝ, BP.eval (Real.cos (θ / 2)) = BT θ)
    (hCP_eval : ∀ θ : ℝ, CP.eval (Real.cos (θ / 2)) * Real.sin (θ / 2) = -C0 θ)
    (hDP_eval : ∀ θ : ℝ, DP.eval (Real.cos (θ / 2)) * Real.sin (θ / 2) = -D0 θ)
    (hunit_T : ∀ θ : ℝ, AT θ ^ 2 + BT θ ^ 2 + C0 θ ^ 2 + D0 θ ^ 2 = 1) :
    let P : ℂ[X] := AP.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * BP.map (algebraMap ℝ ℂ)
    let Q : ℂ[X] := CP.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * DP.map (algebraMap ℝ ℂ)
    P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 := by
  intro P Q
  have hzero : P * P.map (starRingEnd ℂ) +
      (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) - 1 = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hinf : (Set.image (fun x : ℝ => (x : ℂ)) (Set.Icc (-1 : ℝ) 1)).Infinite :=
      (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
        (fun _ _ _ _ h => Complex.ofReal_injective h)
    refine hinf.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    change Polynomial.IsRoot _ (x : ℂ)
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    set θ := 2 * Real.arccos x
    have hx_cos : x = Real.cos (θ / 2) := by
      dsimp only [θ]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (Real.cos_arccos hx.1 hx.2).symm
    have hmap_eval : ∀ (T : ℝ[X]),
        (T.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((T.eval x : ℝ) : ℂ) := fun T => by
      simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) x (p := T)
    have hconj_real : ∀ (T : ℝ[X]),
        (T.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = T.map (algebraMap ℝ ℂ) := fun T => by
      rw [Polynomial.map_map]; congr 1; ext r; simp
    have hPconj : P.map (starRingEnd ℂ) =
        AP.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * BP.map (algebraMap ℝ ℂ) := by
      dsimp only [P]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hconj_real, hconj_real]
      simp [sub_eq_add_neg]
    have hQconj : Q.map (starRingEnd ℂ) =
        CP.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * DP.map (algebraMap ℝ ℂ) := by
      dsimp only [Q]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hconj_real, hconj_real]
      simp [sub_eq_add_neg]
    rw [hPconj, hQconj]
    dsimp only [P, Q]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hmap_eval]
    rw [hx_cos]
    have hreal : (AP.eval (Real.cos (θ / 2))) ^ 2 + (BP.eval (Real.cos (θ / 2))) ^ 2 +
        (1 - Real.cos (θ / 2) ^ 2) *
          ((CP.eval (Real.cos (θ / 2))) ^ 2 + (DP.eval (Real.cos (θ / 2))) ^ 2) = 1 := by
      have hsin2 : 1 - Real.cos (θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [hAP_eval, hBP_eval, hsin2]
      have hCsq : Real.sin (θ / 2) ^ 2 * (CP.eval (Real.cos (θ / 2))) ^ 2 = C0 θ ^ 2 := by
        have := congr_arg (· ^ 2) (hCP_eval θ); linarith
      have hDsq : Real.sin (θ / 2) ^ 2 * (DP.eval (Real.cos (θ / 2))) ^ 2 = D0 θ ^ 2 := by
        have := congr_arg (· ^ 2) (hDP_eval θ); linarith
      linarith [hunit_T θ]
    have hrealC : ((AP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2 +
        ((BP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2 +
        (1 - (Real.cos (θ / 2) : ℂ) ^ 2) *
          (((CP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2 +
            ((DP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2) = 1 := by
      exact_mod_cast hreal
    linear_combination hrealC -
      ((BP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2 * Complex.I_sq -
      (1 - (Real.cos (θ / 2) : ℂ) ^ 2) *
        ((DP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  exact sub_eq_zero.mp hzero

private theorem qsp_phase_synthesis_error_bound
    {δ : ℝ} (hδ_pos : 0 < δ) {h A0 B0 C0 D0 AT : ℝ → ℝ}
    (hh0 : h 0 = 0) (hC0_zero : C0 0 = 0)
    (hAC0_err : ∀ θ : ℝ,
      ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ ≤
        2 * δ / (1 + δ))
    (hAC0_le1 : ∀ θ : ℝ, A0 θ ^ 2 + C0 θ ^ 2 ≤ 1)
    (hAC0_ge : ∀ θ : ℝ, ((1 - δ) / (1 + δ)) ^ 2 ≤ A0 θ ^ 2 + C0 θ ^ 2)
    (hunit_trig : ∀ θ : ℝ, A0 θ ^ 2 + B0 θ ^ 2 + C0 θ ^ 2 + D0 θ ^ 2 = 1)
    (hAT_eq : ∀ θ : ℝ, AT θ = A0 0 * A0 θ + B0 0 * B0 θ) (θ : ℝ) :
    ‖(AT θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ ≤ 8 * δ := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hB0_sq : ∀ t : ℝ, B0 t ^ 2 ≤ 4 * δ / (1 + δ) ^ 2 := fun t => by
    have h1 := hunit_trig t
    have h2 := hAC0_ge t
    have h3 : 1 - ((1 - δ) / (1 + δ)) ^ 2 = 4 * δ / (1 + δ) ^ 2 := by
      field_simp [h1δ_pos.ne']; ring
    nlinarith [sq_nonneg (D0 t)]
  have hα0_diff : |A0 0 - 1| ≤ 2 * δ / (1 + δ) := by
    have h0 := hAC0_err 0
    rw [hC0_zero, hh0] at h0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero] at h0
    have h1 : ‖(A0 0 : ℂ) - 1‖ = |A0 0 - 1| := by
      rw [show (A0 0 : ℂ) - 1 = ((A0 0 - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
    rwa [← h1]
  have hA0_abs : |A0 θ| ≤ 1 := by
    have h1 := hAC0_le1 θ
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (C0 θ)]
  have hAT_diff : |AT θ - A0 θ| ≤ 2 * δ / (1 + δ) + 4 * δ / (1 + δ) ^ 2 := by
    rw [hAT_eq]
    have hre : A0 0 * A0 θ + B0 0 * B0 θ - A0 θ = (A0 0 - 1) * A0 θ + B0 0 * B0 θ := by ring
    rw [hre]
    calc |(A0 0 - 1) * A0 θ + B0 0 * B0 θ|
        ≤ |(A0 0 - 1) * A0 θ| + |B0 0 * B0 θ| := abs_add_le _ _
      _ = |A0 0 - 1| * |A0 θ| + |B0 0 * B0 θ| := by rw [abs_mul]
      _ ≤ (2 * δ / (1 + δ)) * 1 + (B0 0 ^ 2 + B0 θ ^ 2) / 2 := by
          gcongr
          have hsq := sq_nonneg (|B0 0| - |B0 θ|)
          rw [abs_mul]
          nlinarith [sq_abs (B0 0), sq_abs (B0 θ)]
      _ ≤ 2 * δ / (1 + δ) + 4 * δ / (1 + δ) ^ 2 := by
          linarith [hB0_sq 0, hB0_sq θ]
  have htri : ‖(AT θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ ≤
      |AT θ - A0 θ| + ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ := by
    have hsplit : (AT θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ) =
        ((AT θ - A0 θ : ℝ) : ℂ) +
          ((A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)) := by
      push_cast; ring
    rw [hsplit]
    calc _ ≤ ‖((AT θ - A0 θ : ℝ) : ℂ)‖ +
            ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ :=
          norm_add_le _ _
      _ = |AT θ - A0 θ| + _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h4a : 4 * δ / (1 + δ) ≤ 4 * δ := by
    rw [div_le_iff₀ h1δ_pos]; nlinarith
  have h4b : 4 * δ / (1 + δ) ^ 2 ≤ 4 * δ := by
    rw [div_le_iff₀ (sq_pos_of_pos h1δ_pos)]
    nlinarith [sq_nonneg δ, hδ_pos]
  calc ‖(AT θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖
      ≤ (2 * δ / (1 + δ) + 4 * δ / (1 + δ) ^ 2) + 2 * δ / (1 + δ) := by
        linarith only [htri, hAT_diff, hAC0_err θ]
    _ = 4 * δ / (1 + δ) + 4 * δ / (1 + δ) ^ 2 := by ring
    _ ≤ 8 * δ := by linarith only [h4a, h4b]

/-- **QSP phase synthesis** (`arXiv:1610.06546`, Sec. 4.2, Theorem 5 scalar/SU(2) core):
given any `M ≥ 1`, `ε > 0`, a real function `h` with `h 0 = 0`, and real Fourier coefficients
(a, c) of order `M` approximating `e^{i h(θ)}` uniformly within `ε / 8`, there exist `M` phase
pairs `pairs` (total length `2 * M`) such that `⟨+| su2SeqTheta (flattenPairs pairs) θ |+⟩`
approximates `e^{i h(θ)}` uniformly within `ε`. -/
theorem qsp_phase_synthesis {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (a c : Fin (M + 1) → ℝ)
    (happrox : ∀ θ : ℝ,
      ‖((∑ k : Fin (M + 1), a k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : Fin (M + 1), c k * Real.sin (k.val * θ) : ℝ) : ℂ) -
        Complex.exp (Complex.I * h θ)‖ ≤ ε / 8) :
    ∃ pairs : List (ℝ × ℝ), pairs.length = M ∧
      ∀ θ : ℝ,
        ‖inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) ketPlus) -
          Complex.exp (Complex.I * h θ)‖ ≤ ε := by
  by_cases hε2 : 2 ≤ ε
  · refine ⟨List.replicate M (0, Real.pi), List.length_replicate, fun θ => ?_⟩
    have hseq1 : su2SeqTheta (flattenPairs (List.replicate M (0, Real.pi))) θ = 1 := by
      clear a c happrox hε hε2 hM
      induction M with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, flattenPairs_cons, su2SeqTheta_cons, su2SeqTheta_cons, ih,
          Matrix.one_mul]
        have hmul : su2RotTheta Real.pi θ * su2RotTheta 0 θ = 1 := by
          rw [show Real.pi = 0 + Real.pi by ring, su2RotTheta_eq, su2RotTheta_eq,
            pauliPhi_add_pi, smul_neg, sub_neg_eq_add]
          rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
          simp only [Matrix.one_mul, Matrix.mul_one, pauliPhi_mul_self, smul_smul]
          have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, mul_one]
            linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
          · simp only [hij, ↓reduceIte, mul_zero]; ring
        exact hmul
    rw [hseq1, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_ketPlus]
    simp only [map_one, one_pow]
    calc ‖(1 : ℂ) - Complex.exp (Complex.I * (h θ : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (h θ : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, Complex.norm_exp_I_mul_ofReal]
      _ ≤ ε := by linarith
  · push Not at hε2
    set δ : ℝ := ε / 8
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_lt : δ < 1 / 4 := by dsimp only [δ]; linarith
    have h1δ_pos : 0 < 1 + δ := by linarith
    let a₀ : Fin (M + 1) → ℝ := fun k => a k / (1 + δ)
    let c₀ : Fin (M + 1) → ℝ := fun k => c k / (1 + δ)
    let A0 : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), a₀ k * Real.cos (k.val * θ)
    let C0 : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), c₀ k * Real.sin (k.val * θ)
    have hA0_eq : ∀ θ, A0 θ = (∑ k : Fin (M + 1), a k * Real.cos (k.val * θ)) / (1 + δ) :=
      fun θ => by simp only [A0, a₀, div_mul_eq_mul_div, ← Finset.sum_div]
    have hC0_eq : ∀ θ, C0 θ = (∑ k : Fin (M + 1), c k * Real.sin (k.val * θ)) / (1 + δ) :=
      fun θ => by simp only [C0, c₀, div_mul_eq_mul_div, ← Finset.sum_div]
    have hAC0_err : ∀ θ : ℝ,
        ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ)‖ ≤
          2 * δ / (1 + δ) := fun θ => by
      set Aθ := ∑ k : Fin (M + 1), a k * Real.cos (k.val * θ)
      set Cθ := ∑ k : Fin (M + 1), c k * Real.sin (k.val * θ)
      have hsplit : (A0 θ : ℂ) + Complex.I * (C0 θ : ℂ) - Complex.exp (Complex.I * h θ) =
          (((Aθ : ℂ) + Complex.I * (Cθ : ℂ) - Complex.exp (Complex.I * h θ)) -
            (δ : ℂ) * Complex.exp (Complex.I * h θ)) / ((1 + δ : ℝ) : ℂ) := by
        have hA0' : A0 θ = Aθ / (1 + δ) := hA0_eq θ
        have hC0' : C0 θ = Cθ / (1 + δ) := hC0_eq θ
        rw [hA0', hC0', Complex.ofReal_div, Complex.ofReal_div]
        have hne : ((1 + δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1δ_pos.ne'
        have h1d : ((1 + δ : ℝ) : ℂ) = 1 + (δ : ℂ) := by push_cast; rfl
        rw [h1d] at hne ⊢
        field_simp [hne]; ring
      rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg h1δ_pos.le]
      refine div_le_div_of_nonneg_right ?_ h1δ_pos.le
      calc ‖((Aθ : ℂ) + Complex.I * (Cθ : ℂ) - Complex.exp (Complex.I * h θ)) -
              (δ : ℂ) * Complex.exp (Complex.I * h θ)‖
          ≤ ‖(Aθ : ℂ) + Complex.I * (Cθ : ℂ) - Complex.exp (Complex.I * h θ)‖ +
              ‖(δ : ℂ) * Complex.exp (Complex.I * h θ)‖ := norm_sub_le _ _
        _ ≤ δ + δ := by
            gcongr
            · exact happrox θ
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
                Complex.norm_exp_I_mul_ofReal, mul_one]
        _ = 2 * δ := by ring
    have hAC0_le1 : ∀ θ : ℝ, A0 θ ^ 2 + C0 θ ^ 2 ≤ 1 := fun θ => by
      set Aθ := ∑ k : Fin (M + 1), a k * Real.cos (k.val * θ)
      set Cθ := ∑ k : Fin (M + 1), c k * Real.sin (k.val * θ)
      have hnorm_le : ‖(Aθ : ℂ) + Complex.I * (Cθ : ℂ)‖ ≤ 1 + δ := by
        have htri := norm_sub_le ((Aθ : ℂ) + Complex.I * (Cθ : ℂ) - Complex.exp (Complex.I * h θ))
          (-Complex.exp (Complex.I * h θ))
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_exp_I_mul_ofReal] at htri
        linarith [happrox θ]
      have hnorm0 : ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ)‖ ≤ 1 := by
        rw [hA0_eq, hC0_eq, Complex.ofReal_div, Complex.ofReal_div, mul_div_assoc', ← add_div,
          norm_div, Complex.norm_real, Real.norm_of_nonneg h1δ_pos.le, div_le_one h1δ_pos]
        exact hnorm_le
      have hsq : ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ)‖ ^ 2 = A0 θ ^ 2 + C0 θ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
          zero_mul, add_zero, one_mul]
        ring
      rw [← hsq]
      nlinarith [norm_nonneg ((A0 θ : ℂ) + Complex.I * (C0 θ : ℂ))]
    have hAC0_ge : ∀ θ : ℝ, ((1 - δ) / (1 + δ)) ^ 2 ≤ A0 θ ^ 2 + C0 θ ^ 2 := fun θ => by
      have htri := norm_sub_le ((A0 θ : ℂ) + Complex.I * (C0 θ : ℂ))
        (((A0 θ : ℂ) + Complex.I * (C0 θ : ℂ)) - Complex.exp (Complex.I * h θ))
      rw [sub_sub_cancel, Complex.norm_exp_I_mul_ofReal] at htri
      have hge1 : (1 - δ) / (1 + δ) ≤ ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ)‖ := by
        have h1 : 1 - 2 * δ / (1 + δ) = (1 - δ) / (1 + δ) := by
          field_simp [h1δ_pos.ne']; ring
        linarith [hAC0_err θ]
      have hsq : ‖(A0 θ : ℂ) + Complex.I * (C0 θ : ℂ)‖ ^ 2 = A0 θ ^ 2 + C0 θ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
          zero_mul, add_zero, one_mul]
        ring
      rw [← hsq]
      have hpos_lhs : 0 ≤ (1 - δ) / (1 + δ) := div_nonneg (by linarith) h1δ_pos.le
      nlinarith
    -- Express `1 - A0(θ)² - C0(θ)²` as a cosine sum of degree `2 * M`
    let cTot : Fin (2 * M + 1) → ℝ := fun r =>
      (if r.val = 0 then (1 : ℝ) else 0) -
        ∑ j : Fin (M + 1), ∑ k : Fin (M + 1),
          ((if j.val + k.val = r.val then (a₀ j * a₀ k - c₀ j * c₀ k) / 2 else 0) +
            (if natDiff j.val k.val = r.val then (a₀ j * a₀ k + c₀ j * c₀ k) / 2 else 0))
    have hcTot_eq : ∀ θ : ℝ,
        ∑ r : Fin (2 * M + 1), cTot r * Real.cos (r.val * θ) =
          1 - A0 θ ^ 2 - C0 θ ^ 2 := fun θ => by
      have hsum_ite : ∀ (m : ℕ) (hm : m < 2 * M + 1) (x : ℝ),
          ∑ r : Fin (2 * M + 1), (if m = r.val then x else 0) * Real.cos (r.val * θ) =
            x * Real.cos ((m : ℝ) * θ) := fun m hm x => by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro r _ hr
          have hne : m ≠ r.val := fun heq => hr (Fin.ext heq.symm)
          simp [hne]
        · intro h; exfalso; exact h (Finset.mem_univ _)
      have h0 : ∑ r : Fin (2 * M + 1),
          (if r.val = 0 then (1 : ℝ) else 0) * Real.cos (r.val * θ) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro r _ hr
          have hne : r.val ≠ 0 := fun heq => hr (Fin.ext heq)
          simp [hne]
        · intro h; exfalso; exact h (Finset.mem_univ _)
      have hquad : ∑ r : Fin (2 * M + 1),
          (∑ j : Fin (M + 1), ∑ k : Fin (M + 1),
            ((if j.val + k.val = r.val then (a₀ j * a₀ k - c₀ j * c₀ k) / 2 else 0) +
              (if natDiff j.val k.val = r.val then (a₀ j * a₀ k + c₀ j * c₀ k) / 2 else 0))) *
            Real.cos (r.val * θ) = A0 θ ^ 2 + C0 θ ^ 2 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hswap : ∀ j : Fin (M + 1),
            ∑ r : Fin (2 * M + 1), ∑ k : Fin (M + 1),
              ((if j.val + k.val = r.val then (a₀ j * a₀ k - c₀ j * c₀ k) / 2 else 0) +
                (if natDiff j.val k.val = r.val then (a₀ j * a₀ k + c₀ j * c₀ k) / 2 else 0)) *
                Real.cos (r.val * θ) =
            ∑ k : Fin (M + 1),
              (a₀ j * Real.cos (j.val * θ) * (a₀ k * Real.cos (k.val * θ)) +
                c₀ j * Real.sin (j.val * θ) * (c₀ k * Real.sin (k.val * θ))) := fun j => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib,
            hsum_ite (j.val + k.val) (by omega),
            hsum_ite (natDiff j.val k.val) (by unfold natDiff; omega)]
          have hc := cos_mul_cos_diff j.val k.val θ
          have hs := sin_mul_sin_diff j.val k.val θ
          linear_combination -a₀ j * a₀ k * hc - c₀ j * c₀ k * hs
        simp_rw [hswap, Finset.sum_add_distrib]
        dsimp only [A0, C0]
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp_rw [cTot, sub_mul]
      rw [Finset.sum_sub_distrib, h0, hquad]
      ring
    -- Apply real Fejér–Riesz to `cTot`
    obtain ⟨b0, d0, _, hFR⟩ := fejer_riesz_even_trig M cTot (fun θ => by
      rw [hcTot_eq θ]; linarith [hAC0_le1 θ])
    let B0 : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), b0 k * Real.cos (k.val * θ)
    let D0 : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), d0 k * Real.sin (k.val * θ)
    have hunit_trig : ∀ θ : ℝ, A0 θ ^ 2 + B0 θ ^ 2 + C0 θ ^ 2 + D0 θ ^ 2 = 1 := fun θ => by
      have h1 := hFR θ
      rw [hcTot_eq θ] at h1
      dsimp only [B0, D0]
      linarith
    have hC0_zero : C0 0 = 0 := by simp [C0]
    have hD0_zero : D0 0 = 0 := by simp [D0]
    have hAB0_zero : A0 0 ^ 2 + B0 0 ^ 2 = 1 := by
      have := hunit_trig 0
      rw [hC0_zero, hD0_zero] at this
      linarith
    -- Rotate `(A0, B0)` to `(AT, BT)` so `AT(0) = 1, BT(0) = 0`
    let α0 : ℝ := A0 0
    let β0 : ℝ := B0 0
    let aTilde : Fin (M + 1) → ℝ := fun k => α0 * a₀ k + β0 * b0 k
    let bTilde : Fin (M + 1) → ℝ := fun k => -β0 * a₀ k + α0 * b0 k
    let AT : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), aTilde k * Real.cos (k.val * θ)
    let BT : ℝ → ℝ := fun θ => ∑ k : Fin (M + 1), bTilde k * Real.cos (k.val * θ)
    have hAT_eq : ∀ θ, AT θ = α0 * A0 θ + β0 * B0 θ := fun θ => by
      dsimp only [AT, A0, B0, aTilde]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hBT_eq : ∀ θ, BT θ = -β0 * A0 θ + α0 * B0 θ := fun θ => by
      dsimp only [BT, A0, B0, bTilde]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hAT0 : AT 0 = 1 := by rw [hAT_eq]; dsimp only [α0, β0]; nlinarith [hAB0_zero]
    have hBT0 : BT 0 = 0 := by rw [hBT_eq]; dsimp only [α0, β0]; ring
    have hunit_T : ∀ θ : ℝ, AT θ ^ 2 + BT θ ^ 2 + C0 θ ^ 2 + D0 θ ^ 2 = 1 := fun θ => by
      rw [hAT_eq, hBT_eq]
      have hrot : (α0 * A0 θ + β0 * B0 θ) ^ 2 + (-β0 * A0 θ + α0 * B0 θ) ^ 2 =
          (α0 ^ 2 + β0 ^ 2) * (A0 θ ^ 2 + B0 θ ^ 2) := by ring
      rw [hrot, hAB0_zero, one_mul]
      exact hunit_trig θ
    -- Lift `(AT, BT, -C0, -D0)` to Chebyshev polynomials in `x = cos(θ/2)`
    let AP : ℝ[X] := ∑ k : Fin (M + 1),
      Polynomial.C (aTilde k) * Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)
    let BP : ℝ[X] := ∑ k : Fin (M + 1),
      Polynomial.C (bTilde k) * Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)
    let CP : ℝ[X] := ∑ k : Fin (M + 1),
      if k.val = 0 then 0
      else Polynomial.C (-c₀ k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)
    let DP : ℝ[X] := ∑ k : Fin (M + 1),
      if k.val = 0 then 0
      else Polynomial.C (-d0 k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)
    have hAP_eval : ∀ θ : ℝ, AP.eval (Real.cos (θ / 2)) = AT θ := fun θ => by
      dsimp only [AP, AT]
      have hsum : (∑ k : Fin (M + 1), Polynomial.C (aTilde k) *
            Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).eval (Real.cos (θ / 2)) =
          ∑ k : Fin (M + 1), (Polynomial.C (aTilde k) *
            Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).eval (Real.cos (θ / 2)) :=
        map_sum (Polynomial.evalRingHom (Real.cos (θ / 2))) _ _
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
      congr 2; push_cast; ring
    have hBP_eval : ∀ θ : ℝ, BP.eval (Real.cos (θ / 2)) = BT θ := fun θ => by
      dsimp only [BP, BT]
      have hsum : (∑ k : Fin (M + 1), Polynomial.C (bTilde k) *
            Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).eval (Real.cos (θ / 2)) =
          ∑ k : Fin (M + 1), (Polynomial.C (bTilde k) *
            Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).eval (Real.cos (θ / 2)) :=
        map_sum (Polynomial.evalRingHom (Real.cos (θ / 2))) _ _
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
      congr 2; push_cast; ring
    have hCP_eval : ∀ θ : ℝ, CP.eval (Real.cos (θ / 2)) * Real.sin (θ / 2) = -C0 θ := fun θ => by
      dsimp only [CP, C0]
      have hsum : (∑ k : Fin (M + 1),
            if k.val = 0 then (0 : ℝ[X])
            else Polynomial.C (-c₀ k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).eval
            (Real.cos (θ / 2)) =
          ∑ k : Fin (M + 1),
            (if k.val = 0 then (0 : ℝ[X])
            else Polynomial.C (-c₀ k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).eval
            (Real.cos (θ / 2)) :=
        map_sum (Polynomial.evalRingHom (Real.cos (θ / 2))) _ _
      rw [hsum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
        rw [Polynomial.Chebyshev.U_real_cos]
        have hk1 : (((2 * k.val - 1 : ℕ) : ℤ) + 1 : ℝ) * (θ / 2) = (k.val : ℝ) * θ := by
          have h1 : (2 * k.val - 1 : ℕ) + 1 = 2 * k.val := by omega
          have h2 : (((2 * k.val - 1 : ℕ) : ℤ) + 1 : ℝ) = ((2 * k.val : ℕ) : ℝ) := by
            exact_mod_cast congr_arg (Nat.cast (R := ℤ)) h1
          rw [h2]; push_cast; ring
        rw [hk1]; ring
    have hDP_eval : ∀ θ : ℝ, DP.eval (Real.cos (θ / 2)) * Real.sin (θ / 2) = -D0 θ := fun θ => by
      dsimp only [DP, D0]
      have hsum : (∑ k : Fin (M + 1),
            if k.val = 0 then (0 : ℝ[X])
            else Polynomial.C (-d0 k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).eval
            (Real.cos (θ / 2)) =
          ∑ k : Fin (M + 1),
            (if k.val = 0 then (0 : ℝ[X])
            else Polynomial.C (-d0 k) * Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).eval
            (Real.cos (θ / 2)) :=
        map_sum (Polynomial.evalRingHom (Real.cos (θ / 2))) _ _
      rw [hsum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
        rw [Polynomial.Chebyshev.U_real_cos]
        have hk1 : (((2 * k.val - 1 : ℕ) : ℤ) + 1 : ℝ) * (θ / 2) = (k.val : ℝ) * θ := by
          have h1 : (2 * k.val - 1 : ℕ) + 1 = 2 * k.val := by omega
          have h2 : (((2 * k.val - 1 : ℕ) : ℤ) + 1 : ℝ) = ((2 * k.val : ℕ) : ℝ) := by
            exact_mod_cast congr_arg (Nat.cast (R := ℤ)) h1
          rw [h2]; push_cast; ring
        rw [hk1]; ring
    have hdeg_even : ∀ (f : Fin (M + 1) → ℝ),
        (∑ k : Fin (M + 1), Polynomial.C (f k) *
          Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).natDegree ≤ 2 * M := fun f => by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.Chebyshev.natDegree_T,
        Int.natAbs_natCast]
      omega
    have hdeg_odd : ∀ (f : Fin (M + 1) → ℝ),
        (∑ k : Fin (M + 1), if k.val = 0 then (0 : ℝ[X])
          else Polynomial.C (f k) *
            Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).natDegree ≤ 2 * M - 1 := fun f => by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add, Polynomial.Chebyshev.natDegree_U_natCast]
        omega
    have hpar_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ[X]) (c : ℝ),
        (∀ i ∈ s, (F i).comp (-Polynomial.X) = c • F i) →
        (∑ i ∈ s, F i).comp (-Polynomial.X) = c • ∑ i ∈ s, F i := by
      intro ι _ s F c hF
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.zero_comp]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Polynomial.add_comp,
          hF i (Finset.mem_insert_self i s), ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),
          smul_add]
    have hpar_even : ∀ (f : Fin (M + 1) → ℝ),
        (∑ k : Fin (M + 1), Polynomial.C (f k) *
          Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)).comp (-Polynomial.X) =
          ((-1 : ℝ) ^ (2 * M)) • (∑ k : Fin (M + 1), Polynomial.C (f k) *
            Polynomial.Chebyshev.T ℝ ((2 * k.val : ℕ) : ℤ)) := fun f => by
      refine hpar_sum _ _ _ fun k _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, T_comp_neg, mul_smul_comm]
      have h1 : (-1 : ℝ) ^ (2 * k.val) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
      rw [h1, h2]
    have hpar_odd : ∀ (f : Fin (M + 1) → ℝ),
        (∑ k : Fin (M + 1), if k.val = 0 then (0 : ℝ[X])
          else Polynomial.C (f k) *
            Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)).comp (-Polynomial.X) =
          ((-1 : ℝ) ^ (2 * M - 1)) • (∑ k : Fin (M + 1), if k.val = 0 then (0 : ℝ[X])
            else Polynomial.C (f k) *
              Polynomial.Chebyshev.U ℝ ((2 * k.val - 1 : ℕ) : ℤ)) := fun f => by
      refine hpar_sum _ _ _ fun k _ => ?_
      by_cases hk : k.val = 0
      · simp [hk, Polynomial.zero_comp]
      · simp only [hk, ↓reduceIte]
        rw [Polynomial.mul_comp, Polynomial.C_comp, U_comp_neg, mul_smul_comm]
        have h1 : (-1 : ℝ) ^ (2 * k.val - 1) = -1 := by
          have : 2 * k.val - 1 = 2 * (k.val - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * M - 1) = -1 := by
          have : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        rw [h1, h2]
    let P : ℂ[X] := AP.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * BP.map (algebraMap ℝ ℂ)
    let Q : ℂ[X] := CP.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * DP.map (algebraMap ℝ ℂ)
    have hPdeg : P.natDegree ≤ 2 * M := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans (hdeg_even aTilde)
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans (hdeg_even bTilde)
    have hQdeg : 2 * M ≠ 0 → Q.natDegree ≤ 2 * M - 1 := fun _ => by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans (hdeg_odd _)
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans (hdeg_odd _)
    have hmap_par : ∀ (T : ℝ[X]) (n : ℕ), T.comp (-Polynomial.X) = ((-1 : ℝ) ^ n) • T →
        (T.map (algebraMap ℝ ℂ)).comp (-Polynomial.X) =
          ((-1 : ℂ) ^ n) • T.map (algebraMap ℝ ℂ) := fun T n hT => by
      have h1 := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hT
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_smul] at h1
      simpa [show ((algebraMap ℝ ℂ) ((-1 : ℝ) ^ n)) = (-1 : ℂ) ^ n by push_cast; rfl] using h1
    have hPpar : P.comp (-Polynomial.X) = ((-1 : ℂ) ^ (2 * M)) • P := by
      dsimp only [P]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        hmap_par AP (2 * M) (hpar_even aTilde), hmap_par BP (2 * M) (hpar_even bTilde),
        smul_add, mul_smul_comm]
    have hQpar : 2 * M ≠ 0 → Q.comp (-Polynomial.X) = ((-1 : ℂ) ^ (2 * M - 1)) • Q := fun _ => by
      dsimp only [Q]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        hmap_par CP (2 * M - 1) (hpar_odd _), hmap_par DP (2 * M - 1) (hpar_odd _),
        smul_add, mul_smul_comm]
    have hP1 : P.eval 1 = 1 := by
      have hAP1 : AP.eval 1 = 1 := by
        simpa [Real.cos_zero] using (hAP_eval 0).trans hAT0
      have hBP1 : BP.eval 1 = 0 := by
        simpa [Real.cos_zero] using (hBP_eval 0).trans hBT0
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        show (1 : ℂ) = algebraMap ℝ ℂ 1 from rfl,
        Polynomial.eval_map_apply, Polynomial.eval_map_apply, hAP1, hBP1]
      simp
    have hunit : P * P.map (starRingEnd ℂ) +
        (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 :=
      qsp_poly_unitary_identity AP BP CP DP AT BT C0 D0 hAP_eval hBP_eval hCP_eval hDP_eval hunit_T
    obtain ⟨phis, hphis_len, _, hphis_T⟩ := exists_su2_phases_of_unitary_polys (2 * M) P Q
      hPdeg (by omega) hQdeg hPpar hQpar hP1 hunit
    obtain ⟨hlen_p, hflat_p⟩ := flattenPairs_unflattenPairs hphis_len
    refine ⟨unflattenPairs phis, hlen_p, fun θ => ?_⟩
    rw [hflat_p, hphis_T θ, inner_ketPlus_su2MatTheta]
    have hPre_val : (P.eval (Real.cos (θ / 2) : ℂ)).re = AT θ := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        show (Real.cos (θ / 2) : ℂ) = algebraMap ℝ ℂ (Real.cos (θ / 2)) from rfl,
        Polynomial.eval_map_apply, Polynomial.eval_map_apply, hAP_eval, hBP_eval]
      simp
    have hQre_val : (Q.eval (Real.cos (θ / 2) : ℂ)).re = CP.eval (Real.cos (θ / 2)) := by
      dsimp only [Q]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        show (Real.cos (θ / 2) : ℂ) = algebraMap ℝ ℂ (Real.cos (θ / 2)) from rfl,
        Polynomial.eval_map_apply, Polynomial.eval_map_apply]
      simp
    rw [hPre_val, hQre_val]
    have hamp : ((AT θ : ℝ) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) *
        ((CP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) = (AT θ : ℂ) + Complex.I * (C0 θ : ℂ) := by
      have h1 : (Real.sin (θ / 2) : ℂ) * ((CP.eval (Real.cos (θ / 2)) : ℝ) : ℂ) = -(C0 θ : ℂ) := by
        have := hCP_eval θ
        rw [mul_comm] at this
        exact_mod_cast this
      rw [mul_assoc, h1]; ring
    rw [hamp]
    have h8 := qsp_phase_synthesis_error_bound hδ_pos hh0 hC0_zero hAC0_err hAC0_le1 hAC0_ge
      hunit_trig hAT_eq θ
    have h8ε : 8 * δ = ε := by dsimp only [δ]; ring
    rwa [h8ε] at h8

end QSPPhaseSynthesis

section Theorem5QSP

private theorem orthonormal_norm_sq_sum_smul {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {b : ι → E} (hb : Orthonormal ℂ b)
    (c : ι → ℂ) :
    ‖∑ i : ι, c i • b i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have hinner : inner ℂ (∑ i : ι, c i • b i) (∑ i : ι, c i • b i) =
      ((∑ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb.1 i]
      simp only [map_one, one_pow, mul_one, mul_comm ((starRingEnd ℂ) (c i)), Complex.mul_conj']
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hb.2 (Ne.symm hji), mul_zero, mul_zero]
    · intro h; exfalso; exact h (Finset.mem_univ i)
  exact Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hinner)

private theorem prodState_sum_right {α σ ι : Type*} (G : EuclideanSpace ℂ α) (s : Finset ι)
    (v : ι → EuclideanSpace ℂ σ) :
    prodState G (∑ j ∈ s, v j) = ∑ j ∈ s, prodState G (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨a, i⟩
    simp [prodState_apply]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    ext ⟨a, i⟩
    simp [prodState_apply, mul_add]

/-- Diagonal operator `∑_j f(j) |b_j⟩⟨b_j|` in an orthonormal basis `b` of `EuclideanSpace ℂ τ`. -/
noncomputable def unitaryFunc {τ : Type*} [Fintype τ]
    (b : OrthonormalBasis τ ℂ (EuclideanSpace ℂ τ)) (f : τ → ℂ) : Matrix τ τ ℂ :=
  ∑ j : τ, f j • pureState (b j)

/-- Action of `unitaryFunc b f` on a basis vector `b j`. -/
theorem unitaryFunc_apply_basis {τ : Type*} [Fintype τ] [DecidableEq τ]
    (b : OrthonormalBasis τ ℂ (EuclideanSpace ℂ τ)) (f : τ → ℂ) (j : τ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryFunc b f) (b j) = f j • b j := by
  unfold unitaryFunc
  rw [map_sum, sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, smul_apply]
    congr 1
    ext k
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have h1 : ∑ l : τ, pureState (b j) k l * (b j).ofLp l =
        (b j).ofLp k * inner ℂ (b j) (b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pureState_apply, Pi.star_apply]; ring
    rw [h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  · intro i _ hij
    rw [map_smul, smul_apply]
    have h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (pureState (b i)) (b j) = 0 := by
      ext k
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      have h1 : ∑ l : τ, pureState (b i) k l * (b j).ofLp l =
          (b i).ofLp k * inner ℂ (b i) (b j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pureState_apply, Pi.star_apply]; ring
      rw [h1, b.orthonormal.2 hij, mul_zero]; rfl
    rw [h0, smul_zero]
  · intro h; exfalso; exact h (Finset.mem_univ j)

/-- `unitaryFunc b f` is unitary whenever `‖f j‖ = 1` for all `j`. -/
theorem unitaryFunc_mem_unitaryGroup {τ : Type*} [Fintype τ] [DecidableEq τ]
    (b : OrthonormalBasis τ ℂ (EuclideanSpace ℂ τ)) {f : τ → ℂ} (hf : ∀ j, ‖f j‖ = 1) :
    unitaryFunc b f ∈ Matrix.unitaryGroup τ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
  intro v
  have hv_sum : v = ∑ j : τ, inner ℂ (b j) v • b j := (b.sum_repr' v).symm
  have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryFunc b f) v =
      ∑ j : τ, (inner ℂ (b j) v * f j) • b j := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, unitaryFunc_apply_basis, smul_smul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryFunc b f) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hact, orthonormal_norm_sq_sum_smul b.orthonormal]
    conv_rhs => rw [hv_sum, orthonormal_norm_sq_sum_smul b.orthonormal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, hf j, mul_one]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryFunc b f) v), norm_nonneg v]

/-- **Theorem 5 (Quantum Signal Processing)** (`arXiv:1610.06546`, Sec. 4.2, `thm:QSP`,
`main.tex:539-550`): given any odd real function `h`, even `N > 0`, real Fourier coefficients
`(a, c)` of order `N / 2` approximating `e^{i h(θ)}` uniformly within `ε / 8` (`ε > 0`), there
exists a QSP phase-pair sequence `pairs` of total query count `2 * pairs.length = N` (independent
of `W`, `Φ`, and Hilbert-space dimension) such that:
1. For every `θ : ℝ`, `|⟨+| su2SeqTheta (flattenPairs pairs) θ |+⟩ - e^{i h(θ)}| ≤ ε`.
2. For every unitary `W` with orthonormal eigenbasis `(b, θ)` of `e^{iΦ} W` and ideal target
   `W_ideal = unitaryFunc b (fun j => e^{i h(θ j)})`:
   - operator-norm approximation `‖qspProject (qspSeq W Φ pairs) - W_ideal‖ ≤ ε`,
   - success probability `‖qspProject (qspSeq W Φ pairs) ψ‖² ≥ 1 - 2ε` for all unit `ψ`,
   - post-selected pure-state trace distance `≤ ε` whenever `ε < 1`. -/
theorem quantum_signal_processing {N : ℕ} (hN_pos : 0 < N) (hN_even : Even N)
    {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → ℝ} (hh_odd : Function.Odd h)
    (a c : Fin (N / 2 + 1) → ℝ)
    (happrox : ∀ θ : ℝ,
      ‖((∑ k : Fin (N / 2 + 1), a k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : Fin (N / 2 + 1), c k * Real.sin (k.val * θ) : ℝ) : ℂ) -
        Complex.exp (Complex.I * h θ)‖ ≤ ε / 8) :
    ∃ pairs : List (ℝ × ℝ), 2 * pairs.length = N ∧
      (∀ θ : ℝ,
        ‖inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) ketPlus) -
          Complex.exp (Complex.I * h θ)‖ ≤ ε) ∧
      (∀ {τ : Type*} [Fintype τ] [DecidableEq τ]
        {W : Matrix τ τ ℂ} (_hW : W ∈ Matrix.unitaryGroup τ ℂ) (Φ : ℝ)
        (b : OrthonormalBasis τ ℂ (EuclideanSpace ℂ τ)) (θ : τ → ℝ)
        (_heig : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * Φ) • W) (b j) =
          Complex.exp (Complex.I * θ j) • b j),
        let W_ideal := unitaryFunc b (fun j => Complex.exp (Complex.I * h (θ j)))
        let V_proj := qspProject (qspSeq W Φ pairs)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal)‖ ≤ ε ∧
        (∀ ψ : EuclideanSpace ℂ τ, ‖ψ‖ = 1 →
          1 - 2 * ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ‖ ^ 2) ∧
        (∀ ψ : EuclideanSpace ℂ τ, ‖ψ‖ = 1 → ε < 1 →
          let ψ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ
          ψ_out ≠ 0 ∧
          traceDistance (pureState (((‖ψ_out‖⁻¹ : ℝ) : ℂ) • ψ_out))
            (pureState (Matrix.toEuclideanCLM (𝕜 := ℂ) W_ideal ψ)) ≤ ε)) := by
  have hM_pos : 0 < N / 2 := by rcases hN_even with ⟨m, rfl⟩; omega
  have h2M : 2 * (N / 2) = N := by rcases hN_even with ⟨m, rfl⟩; omega
  have hh0 : h 0 = 0 := by
    have := hh_odd 0
    simp only [neg_zero] at this
    linarith
  obtain ⟨pairs, hlen, hscalar⟩ := qsp_phase_synthesis hM_pos hε hh0 a c happrox
  refine ⟨pairs, by rw [hlen, h2M], hscalar, ?_⟩
  intro τ _ _ W hW Φ b θ heig
  dsimp only
  set W_ideal := unitaryFunc b (fun j => Complex.exp (Complex.I * h (θ j)))
  set V_proj := qspProject (qspSeq W Φ pairs)
  have hdiff_vec : ∀ ψ : EuclideanSpace ℂ τ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal) ψ‖ ≤ ε * ‖ψ‖ := fun ψ => by
    have hψ_sum : ψ = ∑ j : τ, inner ℂ (b j) ψ • b j := (b.sum_repr' ψ).symm
    have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal) ψ =
        ∑ j : τ, (inner ℂ (b j) ψ *
          (inner ℂ ketPlus
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (θ j)) ketPlus) -
            Complex.exp (Complex.I * h (θ j)))) • b j := by
      conv_lhs => rw [hψ_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_sub, sub_apply,
        qspProject_qspSeq_of_eigenvector hW Φ (θ j) pairs (b j) (heig j),
        unitaryFunc_apply_basis, ← sub_smul, smul_smul]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal) ψ‖ ^ 2 ≤
        (ε * ‖ψ‖) ^ 2 := by
      rw [hact, orthonormal_norm_sq_sum_smul b.orthonormal, mul_pow]
      conv_rhs => rw [hψ_sum, orthonormal_norm_sq_sum_smul b.orthonormal, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, mul_pow, mul_comm (ε ^ 2)]
      gcongr
      exact hscalar (θ j)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal) ψ),
      mul_nonneg hε.le (norm_nonneg ψ)]
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V_proj - W_ideal)‖ ≤ ε :=
    ContinuousLinearMap.opNorm_le_bound _ hε.le hdiff_vec
  have hW_ideal_unit : W_ideal ∈ Matrix.unitaryGroup τ ℂ :=
    unitaryFunc_mem_unitaryGroup b (fun j => Complex.norm_exp_I_mul_ofReal _)
  refine ⟨hop, ?_, ?_⟩
  · intro ψ hψ
    have hideal_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W_ideal ψ‖ = 1 := by
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W_ideal).mp hW_ideal_unit ψ, hψ]
    have hdiff_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) W_ideal ψ‖ ≤ ε := by
      have h1 := hdiff_vec ψ
      rw [hψ, mul_one, map_sub, sub_apply] at h1
      exact h1
    have htri := norm_sub_le (Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ - Matrix.toEuclideanCLM (𝕜 := ℂ) W_ideal ψ)
    rw [sub_sub_cancel, hideal_norm] at htri
    have hlow : 1 - ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ‖ := by linarith
    by_cases hε1 : ε ≤ 1
    · nlinarith [sq_nonneg ε]
    · nlinarith [sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ‖]
  · intro ψ hψ hε1
    set ψ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj ψ
    set ψ_ideal := Matrix.toEuclideanCLM (𝕜 := ℂ) W_ideal ψ
    have hideal_norm : ‖ψ_ideal‖ = 1 := by
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W_ideal).mp hW_ideal_unit ψ, hψ]
    have hdiff_le : ‖ψ_out - ψ_ideal‖ ≤ ε := by
      have h1 := hdiff_vec ψ
      rw [hψ, mul_one, map_sub, sub_apply] at h1
      exact h1
    have htri := norm_sub_le ψ_out (ψ_out - ψ_ideal)
    rw [sub_sub_cancel, hideal_norm] at htri
    have hv_ne : ψ_out ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ⟨hv_ne, (traceDistance_pureState_normalize_le_norm_sub hideal_norm hv_ne).trans hdiff_le⟩

/-- **QSP on a qubitized phased iterate** (`arXiv:1610.06546`, Sec. 4.2 & Sec. 5, `Eq:W_Ideal`,
`main.tex:527, 558-560`): when `h(Φ - arccos λ) = h(Φ + arccos λ)` for every eigenvalue `λ` of `H`
(for example `Φ = -π/2` and `h(θ) = t sin θ`), any QSP sequence `pairs` whose scalar response
approximates `e^{i h(θ)}` within `ε` implements `e^{i h(Φ - arccos(H))}` on `|G⟩ ⊗ |ψ⟩`:
1. Full state error `‖qspProject (qspSeq W_φ Φ pairs) (|G⟩ ⊗ |ψ⟩) - |G⟩ ⊗ f(H)|ψ⟩‖ ≤ ε ‖ψ‖`.
2. Projected signal-operator norm error
   `‖signalOp G (qspProject (qspSeq W_φ Φ pairs)) - f(H)‖ ≤ ε`.
3. Success probability `≥ 1 - 2ε` and post-selected pure-state trace distance `≤ ε` (`ε < 1`). -/
theorem qsp_on_qubitized_iterate
    {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ)
    {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (hH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1)
    (hSU : signalOp G (S * U) = H) (hSU2 : signalOp G (S * U * (S * U)) = 1)
    (Φ φ : ℝ) {h : ℝ → ℝ}
    (hsym : ∀ j : σ, h (Φ - Real.arccos (hH.eigenvalues j)) =
      h (Φ + Real.arccos (hH.eigenvalues j)))
    {ε : ℝ} (hε : 0 ≤ ε) (pairs : List (ℝ × ℝ))
    (hscalar : ∀ θ : ℝ,
      ‖inner ℂ ketPlus
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) θ) ketPlus) -
        Complex.exp (Complex.I * h θ)‖ ≤ ε) :
    let Wφ := phasedIterate G (walkIterate G S U) φ
    let V_proj := qspProject (qspSeq Wφ Φ pairs)
    let F_ideal := hermitianFunc hH (fun lam => Complex.exp (Complex.I * h (Φ - Real.arccos lam)))
    (∀ ψ : EuclideanSpace ℂ σ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)‖ ≤ ε * ‖ψ‖) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G V_proj - F_ideal)‖ ≤ ε ∧
    (∀ ψ : EuclideanSpace ℂ σ, ‖ψ‖ = 1 →
      1 - 2 * ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ)‖ ^ 2) ∧
    (∀ ψ : EuclideanSpace ℂ σ, ‖ψ‖ = 1 → ε < 1 →
      let ψ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ)
      ψ_out ≠ 0 ∧
      traceDistance (pureState (((‖ψ_out‖⁻¹ : ℝ) : ℂ) • ψ_out))
        (pureState (prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ))) ≤ ε) := by
  dsimp only
  set Wφ := phasedIterate G (walkIterate G S U) φ
  set V_proj := qspProject (qspSeq Wφ Φ pairs)
  set F_ideal := hermitianFunc hH (fun lam => Complex.exp (Complex.I * h (Φ - Real.arccos lam)))
  have hWφ_unit : Wφ ∈ Matrix.unitaryGroup (α × σ) ℂ :=
    phasedIterate_mem_unitaryGroup hG (walkIterate_mem_unitaryGroup hG hS hU) φ
  let d : σ → EuclideanSpace ℂ (α × σ) := fun j =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (eigenSubspaceVec G hH j) -
      Complex.exp (Complex.I * h (Φ - Real.arccos (hH.eigenvalues j))) •
        eigenSubspaceVec G hH j
  have hd_norm : ∀ j : σ, ‖d j‖ ≤ ε := fun j => by
    have hdiag := phasedIterate_diagonalization hG hS hU hH hH_norm hSU hSU2 Φ φ j
    dsimp only at hdiag
    set θ := Real.arccos (hH.eigenvalues j)
    by_cases hlt : |hH.eigenvalues j| < 1
    · obtain ⟨hp_n, hm_n, hpm_orth, hp_eig, hm_eig⟩ := hdiag.1 hlt
      have hV_plus := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ - θ) pairs
        (eigenSubspacePlus G S U hH φ j) (by simpa [Complex.ofReal_sub] using hp_eig)
      have hV_minus := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ + θ) pairs
        (eigenSubspaceMinus G S U hH φ j) (by simpa [Complex.ofReal_add] using hm_eig)
      set fp := inner ℂ ketPlus
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ - θ)) ketPlus)
      set fm := inner ℂ ketPlus
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ + θ)) ketPlus)
      set e := Complex.exp (Complex.I * h (Φ - θ))
      have hd_eq : d j =
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (fp - e)) • eigenSubspacePlus G S U hH φ j +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (fm - e)) • eigenSubspaceMinus G S U hH φ j := by
        dsimp only [d]
        conv_lhs => rw [eigenSubspaceVec_eq_add_plus_minus G S U hH φ j]
        rw [map_smul, map_add, hV_plus, hV_minus]
        ext p
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hsq : ‖d j‖ ^ 2 ≤ ε ^ 2 := by
        rw [hd_eq, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hpm_orth,
          mul_zero, mul_zero, RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero,
          norm_smul, norm_smul, hp_n, hm_n, mul_one, mul_one, norm_mul, norm_mul,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          mul_pow, mul_pow, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have hp_err : ‖fp - e‖ ≤ ε := hscalar (Φ - θ)
        have hm_err : ‖fm - e‖ ≤ ε := by
          have := hscalar (Φ + θ)
          rwa [← hsym j] at this
        have h1 : ‖fp - e‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (fp - e)]) hp_err
        have h2 : ‖fm - e‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (fm - e)]) hm_err
        linarith
      nlinarith [norm_nonneg (d j)]
    · obtain ⟨hvec_eig, _⟩ := hdiag.2 hlt
      have hV_vec := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ - θ) pairs
        (eigenSubspaceVec G hH j) (by simpa [Complex.ofReal_sub] using hvec_eig)
      have hd_eq : d j = (inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ - θ)) ketPlus) -
          Complex.exp (Complex.I * h (Φ - θ))) • eigenSubspaceVec G hH j := by
        dsimp only [d]; rw [hV_vec, ← sub_smul]
      rw [hd_eq, norm_smul, eigenSubspaceVec_eq, norm_prodState, hG,
        hH.eigenvectorBasis.orthonormal.1 j, mul_one, mul_one]
      exact hscalar (Φ - θ)
  have hd_orth : ∀ j k : σ, j ≠ k → inner ℂ (d j) (d k) = 0 := fun j k hjk => by
    have hrel := eigenSubspace_inner_relations hG hS hU hH hSU j k
    have hrel' := eigenSubspace_inner_relations hG hS hU hH hSU k j
    have hgg : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspaceVec G hH k) = 0 := by
      simpa [hjk] using hrel.1
    have hgp : inner ℂ (eigenSubspaceVec G hH j) (eigenSubspacePerp G S U hH k) = 0 := hrel.2.1
    have hpg : inner ℂ (eigenSubspacePerp G S U hH j) (eigenSubspaceVec G hH k) = 0 := by
      rw [← inner_conj_symm, hrel'.2.1, map_zero]
    have hd_decomp : ∀ m : σ, ∃ c₁ c₂ : ℂ,
        (|hH.eigenvalues m| < 1 ∨ c₂ = 0) ∧
        d m = c₁ • eigenSubspaceVec G hH m + c₂ • eigenSubspacePerp G S U hH m := fun m => by
      have hdiag := phasedIterate_diagonalization hG hS hU hH hH_norm hSU hSU2 Φ φ m
      dsimp only at hdiag
      set θ := Real.arccos (hH.eigenvalues m)
      by_cases hlt : |hH.eigenvalues m| < 1
      · obtain ⟨_, _, _, hp_eig, hm_eig⟩ := hdiag.1 hlt
        have hVp := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ - θ) pairs
          (eigenSubspacePlus G S U hH φ m) (by simpa [Complex.ofReal_sub] using hp_eig)
        have hVm := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ + θ) pairs
          (eigenSubspaceMinus G S U hH φ m) (by simpa [Complex.ofReal_add] using hm_eig)
        set fp := inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ - θ)) ketPlus)
        set fm := inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ + θ)) ketPlus)
        set e := Complex.exp (Complex.I * h (Φ - θ))
        refine ⟨(fp + fm) / 2 - e, ((fp - fm) / 2) * Complex.exp (Complex.I * φ), Or.inl hlt, ?_⟩
        dsimp only [d]
        conv_lhs => rw [eigenSubspaceVec_eq_add_plus_minus G S U hH φ m]
        rw [map_smul, map_add, hVp, hVm, eigenSubspacePlus_eq, eigenSubspaceMinus_eq]
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        ext p
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((fp + fm - 2 * e) * (eigenSubspaceVec G hH m).ofLp p +
          (fp - fm) * Complex.exp (Complex.I * (φ : ℂ)) *
            (eigenSubspacePerp G S U hH m).ofLp p) * hs2
      · obtain ⟨hvec_eig, _⟩ := hdiag.2 hlt
        have hV_vec := qspProject_qspSeq_of_eigenvector hWφ_unit Φ (Φ - θ) pairs
          (eigenSubspaceVec G hH m) (by simpa [Complex.ofReal_sub] using hvec_eig)
        refine ⟨inner ℂ ketPlus
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (su2SeqTheta (flattenPairs pairs) (Φ - θ)) ketPlus) -
          Complex.exp (Complex.I * h (Φ - θ)), 0, Or.inr rfl, ?_⟩
        dsimp only [d]; rw [hV_vec, zero_smul, add_zero, ← sub_smul]
    obtain ⟨c₁, c₂, hc₂, hdj⟩ := hd_decomp j
    obtain ⟨e₁, e₂, he₂, hdk⟩ := hd_decomp k
    rw [hdj, hdk, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hgg, hgp, hpg]
    simp only [mul_zero, zero_add, add_zero]
    rcases hc₂ with hjlt | rfl
    · rcases he₂ with hklt | rfl
      · rw [hrel.2.2 hjlt hklt]
        simp [hjk]
      · simp
    · simp
  have hfull_err : ∀ ψ : EuclideanSpace ℂ σ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)‖ ≤ ε * ‖ψ‖ := fun ψ => by
    have hψ_sum : ψ = ∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • hH.eigenvectorBasis j :=
      (hH.eigenvectorBasis.sum_repr' ψ).symm
    have hprod_smul : ∀ (c : ℂ) (v : EuclideanSpace ℂ σ),
        prodState G (c • v) = c • prodState G v := fun c v => by
      ext ⟨a, i⟩; simp [prodState_apply]; ring
    have hprod_sum : prodState G ψ =
        ∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • eigenSubspaceVec G hH j := by
      conv_lhs => rw [hψ_sum]
      rw [prodState_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod_smul, eigenSubspaceVec_eq]
    have hideal_sum : prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ) =
        ∑ j : σ, (inner ℂ (hH.eigenvectorBasis j) ψ *
          Complex.exp (Complex.I * h (Φ - Real.arccos (hH.eigenvalues j)))) •
            eigenSubspaceVec G hH j := by
      conv_lhs => rw [hψ_sum, map_sum]
      rw [prodState_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hermitianFunc_mulVec_eigenvectorBasis, smul_smul, hprod_smul,
        eigenSubspaceVec_eq]
    have hdiff_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ) =
        ∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j := by
      rw [hprod_sum, map_sum, hideal_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [d]
      rw [map_smul, smul_sub, smul_smul]
    have hsq : ‖∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j‖ ^ 2 ≤ (ε * ‖ψ‖) ^ 2 := by
      have hpyth : ‖∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j‖ ^ 2 =
          ∑ j : σ, ‖inner ℂ (hH.eigenvectorBasis j) ψ‖ ^ 2 * ‖d j‖ ^ 2 := by
        have hC : inner ℂ (∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j)
            (∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j) =
            ((∑ j : σ, ‖inner ℂ (hH.eigenvectorBasis j) ψ‖ ^ 2 * ‖d j‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_sum, Finset.sum_eq_single j]
          · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
              ← mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj']
            simp [Complex.coe_algebraMap]
          · intro k _ hkj
            rw [inner_smul_left, inner_smul_right, hd_orth j k (Ne.symm hkj), mul_zero, mul_zero]
          · intro h; exfalso; exact h (Finset.mem_univ j)
        exact Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hC)
      rw [hpyth, mul_pow]
      conv_rhs => rw [hψ_sum, orthonormal_norm_sq_sum_smul hH.eigenvectorBasis.orthonormal,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm (ε ^ 2)]
      gcongr
      exact hd_norm j
    rw [hdiff_eq]
    nlinarith [norm_nonneg (∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • d j),
      mul_nonneg hε (norm_nonneg ψ)]
  have hsig_op : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G V_proj - F_ideal)‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun ψ => ?_
    have hnorm_prod : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G V_proj - F_ideal) ψ‖ =
        ‖prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G V_proj - F_ideal) ψ)‖ := by
      rw [norm_prodState, hG, one_mul]
    rw [hnorm_prod]
    have hproj_eq : prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G V_proj - F_ideal) ψ) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
            prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)) := by
      rw [map_sub, sub_apply, map_sub,
        signalProj_mulVec_apply_prodState, signalProj_mulVec_prodState hG]
      ext ⟨a, i⟩
      simp [prodState_apply, mul_sub]
    rw [hproj_eq]
    have hproj_norm : ∀ v : EuclideanSpace ℂ (α × σ),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v‖ ≤ ‖v‖ := fun v => by
      have hP_herm : (signalProj σ G).IsHermitian := isHermitian_signalProj σ G
      have hP_idem : signalProj σ G * signalProj σ G = signalProj σ G := signalProj_mul_self hG
      have horth : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v)
          (v - Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v) = 0 := by
        have h1 : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v) =
            inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v) v := by
          rw [← ContinuousLinearMap.adjoint_inner_left, toEuclideanCLM_adjoint, hP_herm.eq,
            ← mul_apply_eq_comp, ← map_mul, hP_idem]
        rw [inner_sub_right, h1, sub_self]
      have hsq : ‖v‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v‖ ^ 2 +
          ‖v - Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v‖ ^ 2 := by
        have hv : v = Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v +
            (v - Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v) := by abel
        conv_lhs => rw [hv]
        rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.re_to_complex, Complex.zero_re, mul_zero,
          add_zero]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v),
        norm_nonneg v, sq_nonneg ‖v - Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v‖]
    exact (hproj_norm _).trans (hfull_err ψ)
  have hF_ideal_unit : F_ideal ∈ Matrix.unitaryGroup σ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
    intro ψ
    have hψ_sum : ψ = ∑ j : σ, inner ℂ (hH.eigenvectorBasis j) ψ • hH.eigenvectorBasis j :=
      (hH.eigenvectorBasis.sum_repr' ψ).symm
    have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ =
        ∑ j : σ, (inner ℂ (hH.eigenvectorBasis j) ψ *
          Complex.exp (Complex.I * h (Φ - Real.arccos (hH.eigenvalues j)))) •
            hH.eigenvectorBasis j := by
      conv_lhs => rw [hψ_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hermitianFunc_mulVec_eigenvectorBasis, smul_smul]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [hact, orthonormal_norm_sq_sum_smul hH.eigenvectorBasis.orthonormal]
      conv_rhs => rw [hψ_sum, orthonormal_norm_sq_sum_smul hH.eigenvectorBasis.orthonormal]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ), norm_nonneg ψ]
  refine ⟨hfull_err, hsig_op, ?_, ?_⟩
  · intro ψ hψ
    have hideal_norm : ‖prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)‖ = 1 := by
      rw [norm_prodState, hG, one_mul,
        (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM F_ideal).mp hF_ideal_unit ψ, hψ]
    have hdiff_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)‖ ≤ ε := by
      simpa [hψ] using hfull_err ψ
    have htri := norm_sub_le (Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ) -
        prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ))
    rw [sub_sub_cancel, hideal_norm] at htri
    have hlow : 1 - ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ)‖ := by linarith
    by_cases hε1 : ε ≤ 1
    · nlinarith [sq_nonneg ε]
    · nlinarith [sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ)‖]
  · intro ψ hψ hε1
    set ψ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) V_proj (prodState G ψ)
    set ψ_ideal := prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) F_ideal ψ)
    have hideal_norm : ‖ψ_ideal‖ = 1 := by
      rw [norm_prodState, hG, one_mul,
        (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM F_ideal).mp hF_ideal_unit ψ, hψ]
    have hdiff_le : ‖ψ_out - ψ_ideal‖ ≤ ε := by
      simpa [hψ] using hfull_err ψ
    have htri := norm_sub_le ψ_out (ψ_out - ψ_ideal)
    rw [sub_sub_cancel, hideal_norm] at htri
    have hv_ne : ψ_out ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ⟨hv_ne, (traceDistance_pureState_normalize_le_norm_sub hideal_norm hv_ne).trans hdiff_le⟩

end Theorem5QSP

end Papers.arxiv_1610_06546
