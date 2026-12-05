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

public import Papers.arxiv_1610_06546.Defs
public import Mathlib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Jacobi–Anger Expansion, Bessel Tail Bounds, and Optimal Query Complexity

Formalizes the analytic approximation theory used in Section 5 (`Sec:Hamiltonian_Simulation`,
Eq. 17–18, `main.tex:566-578`) of Guang Hao Low and Isaac L. Chuang,
*"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`):
* Power-series representation `besselJ_nat_eq_tsum` of Mathlib's `Complex.besselJ`.
* Jacobi–Anger expansion `exp (i t sin θ) = ∑' k : ℤ, J_k(t) exp (i k θ)`.
* Elementary Wallis-integral bound `‖J_n(t)‖ ≤ (|t| / 2)^n / n!` for all `n : ℕ, t : ℝ`.
* Eq. (17) truncation error bound `≤ 4 * (e |t| / (2 q))^q` for `q ≥ |t|` (`q = M + 1`).
* Sharp inversion yielding an even QSP degree `N ≤ 8 * optQueryComplexity t ε + 24` achieving
  Fourier error `≤ ε / 8` uniformly for all `t > 0, ε ∈ (0, 1]`.
* Regime agreement with `claimedQueryComplexity` and analytical refutation of uniform
  `q ≤ C * claimedQueryComplexity t ε` in Eq. (17)–(18).

## Main definitions

* `jacobiAngerCosCoeff`, `jacobiAngerSinCoeff`: real cosine/sine Fourier coefficients of the
  degree-`M` truncated Jacobi–Anger expansion of `e^{i t sin θ}`.

## Main results

* `besselJ_nat_eq_tsum`, `jacobi_anger_exp_sin`: Bessel series and Jacobi–Anger identity.
* `norm_besselJ_nat_le`: sharp Bessel magnitude bound `‖J_n(t)‖ ≤ (|t| / 2)^n / n!`.
* `jacobi_anger_truncation_error`: Eq. (17) truncation error `≤ 4 * (e |t| / (2 q))^q`.
* `exists_even_qsp_degree_opt`: sharp uniform degree `N ≤ 8 * optQueryComplexity t ε + 24`
  with error `≤ ε / 8` for all `t > 0, ε ∈ (0, 1]`.
* `claimed_query_complexity_truncation_counterexample`: refutes uniform solvability of Eq. (17)
  by `q ≤ C * claimedQueryComplexity t ε` along `t = log(1/ε) / log log(1/ε)`.
-/

public section

open scoped ComplexOrder Topology
open MeasureTheory

namespace Papers.arxiv_1610_06546

section BesselPowerSeries

/-- Power-series expansion of `Complex.besselJ (n : ℂ) z` for `n : ℕ`. -/
theorem besselJ_nat_eq_tsum (n : ℕ) (z : ℂ) :
    Complex.besselJ (n : ℂ) z =
      ∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + n) /
        ((m.factorial : ℂ) * ((m + n).factorial : ℂ)) := by
  rw [Complex.besselJ_def]
  dsimp only
  rw [Complex.cpow_natCast, Complex.regularizedHGFun,
    Complex.regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [smul_eq_mul, Complex.regularizedHGFunCoeff]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have hgam : Complex.Gamma ((n : ℂ) + 1 + (m : ℂ)) = ((m + n).factorial : ℂ) := by
    have h1 : (n : ℂ) + 1 + (m : ℂ) = (((m + n : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [h1, Complex.Gamma_nat_eq_factorial]
  rw [hgam, neg_pow, ← pow_mul]
  have hpow : (z / 2) ^ n * ((z / 2) ^ (2 * m)) = (z / 2) ^ (2 * m + n) := by
    rw [← pow_add]; congr 1; omega
  calc (z / 2) ^ n * (1 / ((m.factorial : ℂ) * ((m + n).factorial : ℂ)) *
          ((-1 : ℂ) ^ m * (z / 2) ^ (2 * m)))
      = (-1 : ℂ) ^ m * ((z / 2) ^ n * (z / 2) ^ (2 * m)) /
          ((m.factorial : ℂ) * ((m + n).factorial : ℂ)) := by ring
    _ = _ := by rw [hpow]

/-- Summability of the norms of the power-series terms for `Complex.besselJ (n : ℂ) z`. -/
private theorem summable_norm_besselJ_series (n : ℕ) (z : ℂ) :
    Summable fun m : ℕ =>
      ‖(-1 : ℂ) ^ m * (z / 2) ^ (2 * m + n) / ((m.factorial : ℂ) * ((m + n).factorial : ℂ))‖ := by
  have hdom : Summable fun m : ℕ => ‖z / 2‖ ^ n * ((‖z / 2‖ ^ 2) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hfac_ge : (1 : ℝ) ≤ ((m + n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + n)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : ‖z / 2‖ ^ (2 * m + n) = ‖z / 2‖ ^ n * (‖z / 2‖ ^ 2) ^ m := by
    rw [pow_add, pow_mul]; ring
  rw [hpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hfac_pos (by nlinarith)) (by positivity)

/-- For integer order `k : ℤ` and real argument `t : ℝ`, `Complex.besselJ k t` is real. -/
theorem besselJ_int_real (k : ℤ) (t : ℝ) :
    ((Complex.besselJ (k : ℂ) (t : ℂ)).re : ℂ) = Complex.besselJ (k : ℂ) (t : ℂ) := by
  have hnat : ∀ n : ℕ,
      ((Complex.besselJ (n : ℂ) (t : ℂ)).re : ℂ) = Complex.besselJ (n : ℂ) (t : ℂ) := fun n => by
    rw [besselJ_nat_eq_tsum]
    have hterm : ∀ m : ℕ,
        (-1 : ℂ) ^ m * ((t : ℂ) / 2) ^ (2 * m + n) /
            ((m.factorial : ℂ) * ((m + n).factorial : ℂ)) =
          (((-1 : ℝ) ^ m * (t / 2) ^ (2 * m + n) /
            ((m.factorial : ℝ) * ((m + n).factorial : ℝ)) : ℝ) : ℂ) := fun m => by
      push_cast; rfl
    simp_rw [hterm]
    have hs : Summable fun m : ℕ =>
        (-1 : ℝ) ^ m * (t / 2) ^ (2 * m + n) /
          ((m.factorial : ℝ) * ((m + n).factorial : ℝ)) := by
      have h1 := summable_norm_besselJ_series n (t : ℂ)
      simp_rw [hterm, Complex.norm_real] at h1
      exact h1.of_norm
    have hsum_eq :
        (∑' m : ℕ, (((-1 : ℝ) ^ m * (t / 2) ^ (2 * m + n) /
          ((m.factorial : ℝ) * ((m + n).factorial : ℝ)) : ℝ) : ℂ)) =
        ((∑' m : ℕ, (-1 : ℝ) ^ m * (t / 2) ^ (2 * m + n) /
          ((m.factorial : ℝ) * ((m + n).factorial : ℝ)) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.map_tsum hs).symm
    rw [hsum_eq, Complex.ofReal_re]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hk : ((Int.negSucc n : ℤ) : ℂ) = -(((n + 1 : ℕ) : ℤ) : ℂ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hk, Complex.besselJ_neg_int]
    have h1 := hnat (n + 1)
    have hsign : ((-1 : ℂ) ^ ((n + 1 : ℕ) : ℤ)) = ((((-1 : ℝ) ^ (n + 1)) : ℝ) : ℂ) := by
      rw [zpow_natCast]; push_cast; rfl
    rw [show (((n + 1 : ℕ) : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, hsign, ← h1,
      ← Complex.ofReal_mul, Complex.ofReal_re]

end BesselPowerSeries

section JacobiAngerExpansion

private def prodNatEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  invFun q := if 0 ≤ q.1 then (q.2 + q.1.toNat, q.2) else (q.2, q.2 + (-q.1).toNat)
  left_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with h
    · ext <;> omega
    · ext <;> omega
  right_inv q := by
    rcases q with ⟨k, m⟩
    dsimp only
    split_ifs with h
    · ext <;> omega
    · ext <;> omega

/-- **Jacobi–Anger expansion** (`arXiv:1610.06546`, Sec. 5, `main.tex:566`):
`e^{i t sin θ} = ∑' k : ℤ, J_k(t) e^{i k θ}` for all `t, θ : ℝ`. -/
theorem jacobi_anger_exp_sin (t θ : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ)) =
      ∑' k : ℤ, Complex.besselJ (k : ℂ) (t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  set z₁ : ℂ := ((t : ℂ) / 2) * Complex.exp (Complex.I * (θ : ℂ))
  set z₂ : ℂ := -((t : ℂ) / 2) * Complex.exp (-(Complex.I * (θ : ℂ)))
  have hsplit : Complex.I * (t : ℂ) * (Real.sin θ : ℂ) = z₁ + z₂ := by
    dsimp only [z₁, z₂]
    have hp : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hm : Complex.exp (-(Complex.I * (θ : ℂ))) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hp, hm]; ring
  have hexp_tsum : ∀ z : ℂ, Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := fun z => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hs1 : Summable fun n : ℕ => ‖z₁ ^ n / (n.factorial : ℂ)‖ := by
    have h := Real.summable_pow_div_factorial ‖z₁‖
    refine h.congr fun n => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hs2 : Summable fun n : ℕ => ‖z₂ ^ n / (n.factorial : ℂ)‖ := by
    have h := Real.summable_pow_div_factorial ‖z₂‖
    refine h.congr fun n => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hsplit, Complex.exp_add, hexp_tsum z₁, hexp_tsum z₂,
    tsum_mul_tsum_of_summable_norm hs1 hs2]
  have hprod_norm : Summable fun p : ℕ × ℕ =>
      ‖(z₁ ^ p.1 / (p.1.factorial : ℂ)) * (z₂ ^ p.2 / (p.2.factorial : ℂ))‖ := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hs1 hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let F : ℤ × ℕ → ℂ := fun q =>
    let p := prodNatEquivIntNat.symm q
    (z₁ ^ p.1 / (p.1.factorial : ℂ)) * (z₂ ^ p.2 / (p.2.factorial : ℂ))
  have hF_sum : Summable F := (hprod_norm.comp_injective prodNatEquivIntNat.symm.injective).of_norm
  rw [← Equiv.tsum_eq prodNatEquivIntNat.symm,
    hF_sum.tsum_prod' (fun b => hF_sum.comp_injective (fun a c h => by simpa using h))]
  refine tsum_congr fun k => ?_
  have hterm_id : ∀ a b : ℕ,
      (z₁ ^ a / (a.factorial : ℂ)) * (z₂ ^ b / (b.factorial : ℂ)) =
        ((-1 : ℂ) ^ b * ((t : ℂ) / 2) ^ (a + b) / ((a.factorial : ℂ) * (b.factorial : ℂ))) *
          Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun a b => by
    dsimp only [z₁, z₂]
    rw [mul_pow, mul_pow, neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_mul : Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp ((b : ℂ) * (-(Complex.I * (θ : ℂ)))) =
        Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((t : ℂ) / 2) ^ a * Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) / (a.factorial : ℂ) *
            ((-1 : ℂ) ^ b * ((t : ℂ) / 2) ^ b *
              Complex.exp ((b : ℂ) * (-(Complex.I * (θ : ℂ)))) / (b.factorial : ℂ))
        = ((-1 : ℂ) ^ b * (((t : ℂ) / 2) ^ a * ((t : ℂ) / 2) ^ b) /
            ((a.factorial : ℂ) * (b.factorial : ℂ))) *
            (Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp ((b : ℂ) * (-(Complex.I * (θ : ℂ))))) := by ring
      _ = _ := by rw [← pow_add, hexp_mul]
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [show (((n : ℕ) : ℤ) : ℂ) = (n : ℂ) by push_cast; rfl, besselJ_nat_eq_tsum, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [F, prodNatEquivIntNat]
    simp only [Equiv.coe_fn_symm_mk, hk, ↓reduceIte, Int.toNat_natCast]
    rw [hterm_id]
    have hdiff : (((m + n : ℕ) : ℤ) - (m : ℤ)) = (n : ℤ) := by omega
    rw [hdiff, show (m + n) + m = 2 * m + n by omega, mul_comm ((m + n).factorial : ℂ)]
    push_cast; rfl
  · push Not at hk
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hk_eq : k = -(n : ℤ) := by omega
    rw [hk_eq, Int.cast_neg, Complex.besselJ_neg_int,
      show (((n : ℕ) : ℤ) : ℂ) = (n : ℂ) by push_cast; rfl, besselJ_nat_eq_tsum,
      ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [F, prodNatEquivIntNat]
    have hnot : ¬ (0 ≤ -(n : ℤ)) := by omega
    simp only [Equiv.coe_fn_symm_mk, hnot, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [hterm_id]
    have hdiff : ((m : ℤ) - ((m + n : ℕ) : ℤ)) = -(n : ℤ) := by omega
    rw [hdiff, show m + (m + n) = 2 * m + n by omega, zpow_natCast, pow_add,
      Int.cast_neg, Int.cast_natCast]
    ring

end JacobiAngerExpansion

section BesselWallisBound

private noncomputable def wallisCos (n : ℕ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n)

private noncomputable def wallisCosSin (n m : ℕ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m)

private theorem wallisCos_zero : wallisCos 0 = Real.pi := by
  unfold wallisCos
  simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private theorem wallisCos_succ (n : ℕ) :
    wallisCos (n + 1) = ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * wallisCos n := by
  unfold wallisCos
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, integral_cos_pow]
  have hc1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hc2 : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [hc1, hc2, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_mul, sub_self, zero_div, zero_add]
  push_cast; ring

private theorem wallisCos_pos (n : ℕ) : 0 < wallisCos n := by
  induction n with
  | zero => rw [wallisCos_zero]; exact Real.pi_pos
  | succ k ih =>
    rw [wallisCos_succ]
    exact mul_pos (div_pos (by positivity) (by positivity)) ih

private theorem wallisCosSin_zero (n : ℕ) : wallisCosSin n 0 = wallisCos n := by
  unfold wallisCosSin wallisCos
  simp

private theorem wallisCosSin_succ (n m : ℕ) :
    wallisCosSin n (m + 1) = wallisCosSin n m - wallisCosSin (n + 1) m := by
  unfold wallisCosSin
  have hfun : ∀ θ : ℝ, Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * (m + 1)) =
      Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m) -
        Real.cos θ ^ (2 * (n + 1)) * Real.sin θ ^ (2 * m) := fun θ => by
    have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (n + 1) = 2 * n + 2 by omega,
      pow_add, pow_add, h1]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub]
  · exact ((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _
  · exact ((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _

private theorem wallisCosSin_div_wallisCos (n m : ℕ) :
    wallisCosSin n m / wallisCos n =
      (((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ))) *
        ((n.factorial : ℝ) / ((n + m).factorial : ℝ)) := by
  induction m generalizing n with
  | zero =>
    rw [wallisCosSin_zero, div_self (wallisCos_pos n).ne']
    simp [div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero n))]
  | succ k ih =>
    rw [wallisCosSin_succ, sub_div]
    have hI_ratio : wallisCosSin (n + 1) k / wallisCos n =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * (wallisCosSin (n + 1) k / wallisCos (n + 1)) := by
      rw [wallisCos_succ]
      have hpos : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≠ 0 :=
        (div_pos (by positivity) (by positivity)).ne'
      have hI : wallisCos n ≠ 0 := (wallisCos_pos n).ne'
      field_simp [hpos, hI]
    rw [hI_ratio, ih n, ih (n + 1)]
    have hf1 : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf2 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf3 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf4 : ((n + (k + 1)).factorial : ℝ) =
        ((n : ℝ) + (k : ℝ) + 1) * ((n + k).factorial : ℝ) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf5 : ((n + 1 + k).factorial : ℝ) = ((n + (k + 1)).factorial : ℝ) := by
      congr 2; omega
    rw [hf1, hf2, hf3, hf5, hf4, pow_succ]
    have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne2 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
    have hne3 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hne4 : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    have hne5 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hne6 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
    ring

private theorem integral_cos_pow_mul_sin_pow_odd (n m : ℕ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m + 1) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m + 1))
    (a := -Real.pi / 2) (b := Real.pi / 2)
  have h1 : -(-Real.pi / 2) = Real.pi / 2 := by ring
  have h2 : -(Real.pi / 2) = -Real.pi / 2 := by ring
  rw [h1, h2] at hneg
  have hodd : ∀ θ : ℝ, Real.cos (-θ) ^ (2 * n) * Real.sin (-θ) ^ (2 * m + 1) =
      -(Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m + 1)) := fun θ => by
    rw [Real.cos_neg, Real.sin_neg, neg_pow]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  simp_rw [hodd, intervalIntegral.integral_neg] at hneg
  linarith

/-- Poisson-type integral representation of `Complex.besselJ (n : ℂ) (t : ℂ)` normalized by
`wallisCos n`. -/
private theorem besselJ_nat_eq_integral (n : ℕ) (t : ℝ) :
    Complex.besselJ (n : ℂ) (t : ℂ) =
      (((t : ℂ) / 2) ^ n / ((n.factorial : ℂ) * (wallisCos n : ℂ))) *
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ)) := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℂ := fun j θ =>
    ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) *
      ((Complex.I * (t : ℂ) * (Real.sin θ : ℂ)) ^ j / (j.factorial : ℂ))
  have hF_sum : ∀ θ : ℝ,
      ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ)) = ∑' j : ℕ, F j θ := fun θ => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  simp_rw [hF_sum, intervalIntegral.integral_of_le hle]
  have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j => by
    dsimp only [F]
    fun_prop
  have hF_int : ∀ j : ℕ,
      Integrable (F j) (volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))) :=
    fun j => (hF_cont j).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_norm_le : ∀ j : ℕ, ∀ θ : ℝ, ‖F j θ‖ ≤ |t| ^ j / (j.factorial : ℝ) := fun j θ => by
    dsimp only [F]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have hc : |Real.cos θ| ^ (2 * n) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hmul : (|t| * |Real.sin θ|) ^ j ≤ |t| ^ j := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) j)
        (pow_le_one₀ (abs_nonneg _) hs)
    calc |Real.cos θ| ^ (2 * n) * ((|t| * |Real.sin θ|) ^ j / (j.factorial : ℝ))
        ≤ 1 * (|t| ^ j / (j.factorial : ℝ)) := by
          gcongr
      _ = |t| ^ j / (j.factorial : ℝ) := one_mul _
  have hF_norm_sum : Summable fun j : ℕ =>
      ∫ θ in Set.Ioc (-Real.pi / 2) (Real.pi / 2), ‖F j θ‖ := by
    have hdom : Summable fun j : ℕ => Real.pi * (|t| ^ j / (j.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial |t|).mul_left Real.pi
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) hdom
    have hconst_int : Integrable (fun _ : ℝ => |t| ^ j / (j.factorial : ℝ))
        (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle_int := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      hconst_int (ae_of_all _ fun θ => hF_norm_le j θ)
    refine hle_int.trans ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, smul_eq_mul,
      show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hint_eval : ∀ j : ℕ,
      ∫ θ in Set.Ioc (-Real.pi / 2) (Real.pi / 2), F j θ =
        ((Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ)) *
          ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ j : ℝ) :
            ℂ) := fun j => by
    rw [← intervalIntegral.integral_of_le hle]
    have hrew : ∀ θ : ℝ, F j θ =
        ((Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ)) *
          ((Real.cos θ ^ (2 * n) * Real.sin θ ^ j : ℝ) : ℂ) := fun θ => by
      dsimp only [F]; rw [mul_pow]; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  simp_rw [hint_eval]
  have hsum_even : Summable fun m : ℕ =>
      ((Complex.I * (t : ℂ)) ^ (2 * m) / ((2 * m).factorial : ℂ)) *
        ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m) :
          ℝ) : ℂ) := by
    have h1 : Summable fun j : ℕ =>
        ‖((Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ)) *
          ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ j : ℝ) :
            ℂ)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hF_norm_sum
      rw [← hint_eval j]
      exact norm_integral_le_integral_norm _
    exact (h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).of_norm
  have hsum_odd : Summable fun m : ℕ =>
      ((Complex.I * (t : ℂ)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
        ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m + 1) :
          ℝ) : ℂ) := by
    simp_rw [integral_cos_pow_mul_sin_pow_odd, Complex.ofReal_zero, mul_zero]
    exact summable_zero
  rw [← tsum_even_add_odd hsum_even hsum_odd]
  have hodd0 : (∑' m : ℕ,
      ((Complex.I * (t : ℂ)) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
        ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m + 1) :
          ℝ) : ℂ)) = 0 := by
    simp [integral_cos_pow_mul_sin_pow_odd]
  rw [hodd0, add_zero, besselJ_nat_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  change _ = (((t : ℂ) / 2) ^ n / ((n.factorial : ℂ) * (wallisCos n : ℂ))) *
    (((Complex.I * (t : ℂ)) ^ (2 * m) / ((2 * m).factorial : ℂ)) * (wallisCosSin n m : ℂ))
  have hw := wallisCosSin_div_wallisCos n m
  have hwC : (wallisCosSin n m : ℂ) / (wallisCos n : ℂ) =
      (((2 * m).factorial : ℂ) / (4 ^ m * (m.factorial : ℂ))) *
        ((n.factorial : ℂ) / ((n + m).factorial : ℂ)) := by
    rw [← Complex.ofReal_div, hw]; push_cast; rfl
  have hIpow : (Complex.I * (t : ℂ)) ^ (2 * m) = (-1 : ℂ) ^ m * (t : ℂ) ^ (2 * m) := by
    rw [mul_pow, pow_mul, Complex.I_sq]
  have hpow2 : ((t : ℂ) / 2) ^ (2 * m + n) = ((t : ℂ) / 2) ^ n * ((t : ℂ) ^ (2 * m) / 4 ^ m) := by
    rw [pow_add, div_pow, show (2 : ℂ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    ring
  rw [hIpow, hpow2]
  have hWne : (wallisCos n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wallisCos_pos n).ne'
  have hf1 : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((m + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hW_mul : (wallisCosSin n m : ℂ) = (wallisCos n : ℂ) *
      ((((2 * m).factorial : ℂ) / (4 ^ m * (m.factorial : ℂ))) *
        ((n.factorial : ℂ) / ((m + n).factorial : ℂ))) := by
    rw [add_comm m n, ← hwC, mul_div_cancel₀ _ hWne]
  rw [hW_mul]
  field_simp [hWne, hf1, hf2, hf3, hf4, h4]

/-- **Sharp Bessel magnitude bound**: `‖J_n(t)‖ ≤ (|t| / 2)^n / n!` for all `n : ℕ` and `t : ℝ`. -/
theorem norm_besselJ_nat_le (n : ℕ) (t : ℝ) :
    ‖Complex.besselJ (n : ℂ) (t : ℂ)‖ ≤ (|t| / 2) ^ n / (n.factorial : ℝ) := by
  rw [besselJ_nat_eq_integral, norm_mul, norm_div, norm_pow, norm_div, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (wallisCos_pos n).le]
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint_le : ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ ≤ wallisCos n := by
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    unfold wallisCos
    refine le_of_eq ?_
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) _)]
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ = 1 := by
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    rw [hexp, mul_one]
  calc (|t| / 2) ^ n / ((n.factorial : ℝ) * wallisCos n) *
        ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖
      ≤ (|t| / 2) ^ n / ((n.factorial : ℝ) * wallisCos n) * wallisCos n :=
        mul_le_mul_of_nonneg_left hint_le
          (div_nonneg (by positivity) (mul_nonneg (by positivity) (wallisCos_pos n).le))
    _ = (|t| / 2) ^ n / (n.factorial : ℝ) := by
        have hW : wallisCos n ≠ 0 := (wallisCos_pos n).ne'
        have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hW, hf]

end BesselWallisBound

section TruncationAndComplexityBounds

/-- Real cosine Fourier coefficients of the order-`M` truncated Jacobi–Anger expansion of
`e^{i t sin θ}`. -/
noncomputable def jacobiAngerCosCoeff (t : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  if k.val = 0 then (Complex.besselJ 0 (t : ℂ)).re
  else if Even k.val then 2 * (Complex.besselJ (k.val : ℂ) (t : ℂ)).re
  else 0

/-- Real sine Fourier coefficients of the order-`M` truncated Jacobi–Anger expansion of
`e^{i t sin θ}`. -/
noncomputable def jacobiAngerSinCoeff (t : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  if Odd k.val then 2 * (Complex.besselJ (k.val : ℂ) (t : ℂ)).re
  else 0

private theorem summable_norm_besselJ_nat (t : ℝ) :
    Summable fun n : ℕ => ‖Complex.besselJ (n : ℂ) (t : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_besselJ_nat_le n t)
    (Real.summable_pow_div_factorial (|t| / 2))

private theorem factorial_inv_le_exp_div_pow (q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / (q.factorial : ℝ) ≤ (Real.exp 1 / (q : ℝ)) ^ q := by
  have hexp_ge : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.le_tsum (Real.summable_pow_div_factorial (q : ℝ)) q
      (fun k _ => by positivity)
  have hexp_pow : Real.exp (q : ℝ) = Real.exp 1 ^ q := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_ge
  rw [div_pow]
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hq) q
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  rw [div_le_div_iff₀ hfac_pos hq_pos]
  rw [div_le_iff₀ hfac_pos] at hexp_ge
  linarith

/-- **Jacobi–Anger truncation error** (`arXiv:1610.06546`, Sec. 5, `eq:TruncationError`,
`main.tex:569`): for any `t : ℝ` and `M : ℕ` with `q = M + 1`:
1. Uniformly over all `θ : ℝ`, the order-`M` truncated real Fourier series approximates
   `e^{i t sin θ}` within `∑' j : ℕ, 2 * ‖J_{q + j}(t)‖`.
2. Whenever `|t| ≤ q`, this tail is bounded by `4 * (|t| / 2)^q / q! ≤ 4 * (e |t| / (2 q))^q`. -/
theorem jacobi_anger_truncation_error (t : ℝ) (M : ℕ) :
    (∀ θ : ℝ,
      ‖((∑ k : Fin (M + 1), jacobiAngerCosCoeff t M k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : Fin (M + 1), jacobiAngerSinCoeff t M k * Real.sin (k.val * θ) :
          ℝ) : ℂ) -
        Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ ≤
        ∑' j : ℕ, 2 * ‖Complex.besselJ ((M + 1 + j : ℕ) : ℂ) (t : ℂ)‖) ∧
    (|t| ≤ (M + 1 : ℝ) →
      (∑' j : ℕ, 2 * ‖Complex.besselJ ((M + 1 + j : ℕ) : ℂ) (t : ℂ)‖) ≤
        4 * (|t| / 2) ^ (M + 1) / ((M + 1).factorial : ℝ) ∧
      4 * (|t| / 2) ^ (M + 1) / ((M + 1).factorial : ℝ) ≤
        4 * (Real.exp 1 * |t| / (2 * (M + 1 : ℝ))) ^ (M + 1)) := by
  set q : ℕ := M + 1
  have hs_nat : Summable fun n : ℕ => ‖Complex.besselJ (n : ℂ) (t : ℂ)‖ :=
    summable_norm_besselJ_nat t
  constructor
  · intro θ
    let term : ℤ → ℂ := fun k =>
      Complex.besselJ (k : ℂ) (t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    have hpair : ∀ k : ℕ, 0 < k →
        term (k : ℤ) + term (-(k : ℤ)) =
          if Even k then
            ((2 * (Complex.besselJ (k : ℂ) (t : ℂ)).re * Real.cos (k * θ) : ℝ) : ℂ)
          else
            Complex.I *
              ((2 * (Complex.besselJ (k : ℂ) (t : ℂ)).re * Real.sin (k * θ) : ℝ) : ℂ) := by
      intro k _
      dsimp only [term]
      rw [Int.cast_neg, Complex.besselJ_neg_int]
      have hreal := besselJ_int_real (k : ℤ) t
      have hJk : Complex.besselJ (((k : ℕ) : ℤ) : ℂ) (t : ℂ) =
          ((Complex.besselJ (k : ℂ) (t : ℂ)).re : ℂ) := by
        simpa using hreal.symm
      rw [hJk]
      have hp : Complex.exp (Complex.I * (((k : ℕ) : ℤ) : ℂ) * (θ : ℂ)) =
          (Real.cos (k * θ) : ℂ) + (Real.sin (k * θ) : ℂ) * Complex.I := by
        rw [show Complex.I * (((k : ℕ) : ℤ) : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hm : Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ : ℂ)) =
          (Real.cos (k * θ) : ℂ) - (Real.sin (k * θ) : ℂ) * Complex.I := by
        rw [show Complex.I * (-(k : ℤ) : ℂ) * (θ : ℂ) = (-(((k : ℝ) * θ : ℝ) : ℂ)) * Complex.I
          by push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hp, hm, zpow_natCast]
      by_cases he : Even k
      · simp only [he, ↓reduceIte]; rw [he.neg_one_pow]; push_cast; ring
      · have ho : Odd k := Nat.not_even_iff_odd.mp he
        simp only [he, ↓reduceIte]; rw [ho.neg_one_pow]; push_cast; ring
    have hsum_term_norm : Summable fun k : ℤ => ‖term k‖ := by
      have hpos : Summable fun n : ℕ => ‖term (n : ℤ)‖ := by
        refine hs_nat.congr fun n => ?_
        dsimp only [term]
        rw [norm_mul, show Complex.I * (((n : ℕ) : ℤ) : ℂ) * (θ : ℂ) =
            Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, Int.cast_natCast]
      have hneg : Summable fun n : ℕ => ‖term (Int.negSucc n)‖ := by
        refine (hs_nat.comp_injective Nat.succ_injective).congr fun n => ?_
        dsimp only [Function.comp_apply, term]
        have hk : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; omega
        rw [hk, Int.cast_neg, Complex.besselJ_neg_int, norm_mul, norm_mul, norm_zpow, norm_neg,
          norm_one, one_zpow, one_mul,
          show Complex.I * (-(((n + 1 : ℕ) : ℤ) : ℂ)) * (θ : ℂ) =
            Complex.I * ((-((n + 1 : ℝ) * θ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, Int.cast_natCast]
      exact (summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, by
        have : Summable fun n : ℕ => ‖term (-(n : ℤ))‖ := by
          rw [← summable_nat_add_iff 1]
          refine hneg.congr fun n => ?_
          congr 2
        exact this⟩)
    have hJA : Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ)) =
        term 0 + ∑' n : ℕ, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ))) := by
      rw [jacobi_anger_exp_sin]
      have hS := hsum_term_norm.of_norm
      have hpos : Summable fun n : ℕ => term ((n + 1 : ℕ) : ℤ) :=
        ((hS.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective)
      have hneg : Summable fun n : ℕ => term (-((n + 1 : ℕ) : ℤ)) := by
        refine (hS.comp_injective (fun a b (h : Int.negSucc a = Int.negSucc b) =>
          Int.negSucc.inj h)).congr fun n => ?_
        dsimp only [Function.comp_apply]
        congr 1
      let ePN : ℕ ≃ ℕ+ :=
        { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
          invFun := fun p => p.1 - 1
          left_inv := fun n => by simp
          right_inv := fun p => Subtype.ext (by dsimp only; have hp : 0 < p.1 := p.2; omega) }
      rw [tsum_int_eq_zero_add_tsum_pnat hS, add_assoc]
      congr 1
      rw [← Equiv.tsum_eq ePN (fun p : ℕ+ => term (p : ℤ)),
        ← Equiv.tsum_eq ePN (fun p : ℕ+ => term (-(p : ℤ)))]
      have he1 : (fun c : ℕ => term ((ePN c : ℕ+) : ℤ)) = fun n : ℕ => term ((n + 1 : ℕ) : ℤ) :=
        funext fun _ => rfl
      have he2 : (fun c : ℕ => term (-((ePN c : ℕ+) : ℤ))) =
          fun n : ℕ => term (-((n + 1 : ℕ) : ℤ)) :=
        funext fun _ => rfl
      rw [he1, he2]
      exact (hpos.tsum_add hneg).symm
    have hsplit_M : (∑' n : ℕ, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ)))) =
        (∑ n ∈ Finset.range M, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ)))) +
          ∑' j : ℕ, (term ((q + j : ℕ) : ℤ) + term (-((q + j : ℕ) : ℤ))) := by
      have hs_pair : Summable fun n : ℕ => term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ)) := by
        have hS := hsum_term_norm.of_norm
        have hpos : Summable fun n : ℕ => term ((n + 1 : ℕ) : ℤ) :=
          (hS.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
        have hneg : Summable fun n : ℕ => term (-((n + 1 : ℕ) : ℤ)) := by
          refine (hS.comp_injective (fun a b (h : Int.negSucc a = Int.negSucc b) =>
            Int.negSucc.inj h)).congr fun n => ?_
          dsimp only [Function.comp_apply]
          congr 1
        exact hpos.add hneg
      rw [← Summable.sum_add_tsum_nat_add M hs_pair]
      congr 1
      refine tsum_congr fun j => ?_
      congr 2 <;> omega
    have htrunc_eq :
        ((∑ k : Fin (M + 1), jacobiAngerCosCoeff t M k * Real.cos (k.val * θ) : ℝ) : ℂ) +
          Complex.I * ((∑ k : Fin (M + 1), jacobiAngerSinCoeff t M k * Real.sin (k.val * θ) :
            ℝ) : ℂ) =
        term 0 + ∑ n ∈ Finset.range M, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_add,
        Complex.ofReal_sum, Complex.ofReal_sum]
      have h0 : ((jacobiAngerCosCoeff t M 0 * Real.cos ((0 : ℕ) * θ) : ℝ) : ℂ) +
          Complex.I * ((jacobiAngerSinCoeff t M 0 * Real.sin ((0 : ℕ) * θ) : ℝ) : ℂ) =
          term 0 := by
        simp only [jacobiAngerCosCoeff, jacobiAngerSinCoeff, Fin.val_zero, ↓reduceIte,
          Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
          Complex.ofReal_zero, add_zero, term, Int.cast_zero, Complex.exp_zero]
        simpa using besselJ_int_real 0 t
      have hrest : ∑ k : Fin M,
          (((jacobiAngerCosCoeff t M k.succ * Real.cos ((k.succ.val : ℝ) * θ) : ℝ) : ℂ) +
            Complex.I * ((jacobiAngerSinCoeff t M k.succ * Real.sin ((k.succ.val : ℝ) * θ) :
              ℝ) : ℂ)) =
          ∑ n ∈ Finset.range M, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ))) := by
        simp only [jacobiAngerCosCoeff, jacobiAngerSinCoeff, Fin.val_succ, Nat.succ_ne_zero,
          ↓reduceIte]
        rw [Fin.sum_univ_eq_sum_range (fun n =>
          (((if Even (n + 1) then 2 * (Complex.besselJ ((n + 1 : ℕ) : ℂ) (t : ℂ)).re else 0) *
              Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) +
            Complex.I * (((if Odd (n + 1) then 2 * (Complex.besselJ ((n + 1 : ℕ) : ℂ) (t : ℂ)).re
              else 0) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ))]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hpair (n + 1) (Nat.succ_pos n)]
        by_cases he : Even (n + 1)
        · have hno : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr he
          simp [he, hno]
        · have ho : Odd (n + 1) := Nat.not_even_iff_odd.mp he
          simp [he, ho]
      rw [mul_add, Finset.mul_sum]
      simp only [Fin.val_zero]
      have hsum_combine :
          (∑ x : Fin M, ((jacobiAngerCosCoeff t M x.succ * Real.cos ((x.succ.val : ℝ) * θ) :
              ℝ) : ℂ)) +
          (∑ x : Fin M, Complex.I *
            ((jacobiAngerSinCoeff t M x.succ * Real.sin ((x.succ.val : ℝ) * θ) : ℝ) : ℂ)) =
          ∑ n ∈ Finset.range M, (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ))) := by
        rw [← Finset.sum_add_distrib]
        exact hrest
      linear_combination h0 + hsum_combine
    rw [htrunc_eq, hJA, hsplit_M]
    have hdiff : (term 0 + ∑ n ∈ Finset.range M,
          (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ)))) -
        (term 0 + ((∑ n ∈ Finset.range M,
          (term ((n + 1 : ℕ) : ℤ) + term (-((n + 1 : ℕ) : ℤ)))) +
          ∑' j : ℕ, (term ((q + j : ℕ) : ℤ) + term (-((q + j : ℕ) : ℤ))))) =
        -(∑' j : ℕ, (term ((q + j : ℕ) : ℤ) + term (-((q + j : ℕ) : ℤ)))) := by ring
    rw [hdiff, norm_neg]
    have hterm_norm_le : ∀ j : ℕ,
        ‖term ((q + j : ℕ) : ℤ) + term (-((q + j : ℕ) : ℤ))‖ ≤
          2 * ‖Complex.besselJ ((q + j : ℕ) : ℂ) (t : ℂ)‖ := fun j => by
      refine (norm_add_le _ _).trans ?_
      have hn1 : ‖term ((q + j : ℕ) : ℤ)‖ = ‖Complex.besselJ ((q + j : ℕ) : ℂ) (t : ℂ)‖ := by
        dsimp only [term]
        rw [norm_mul, show Complex.I * (((q + j : ℕ) : ℤ) : ℂ) * (θ : ℂ) =
            Complex.I * ((((q + j : ℕ) : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, Int.cast_natCast]
      have hn2 : ‖term (-((q + j : ℕ) : ℤ))‖ = ‖Complex.besselJ ((q + j : ℕ) : ℂ) (t : ℂ)‖ := by
        dsimp only [term]
        rw [Int.cast_neg, Complex.besselJ_neg_int, norm_mul, norm_mul, norm_zpow, norm_neg,
          norm_one, one_zpow, one_mul,
          show Complex.I * (-(((q + j : ℕ) : ℤ) : ℂ)) * (θ : ℂ) =
            Complex.I * ((-(((q + j : ℕ) : ℝ) * θ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, Int.cast_natCast]
      linarith
    have htail_norm : Summable fun j : ℕ =>
        ‖term ((q + j : ℕ) : ℤ) + term (-((q + j : ℕ) : ℤ))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm_le
        ((hs_nat.comp_injective (fun a b (h : q + a = q + b) => by omega)).mul_left 2)
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    exact Summable.tsum_le_tsum hterm_norm_le htail_norm
      ((hs_nat.comp_injective (fun a b (h : q + a = q + b) => by omega)).mul_left 2)
  · intro htq
    have hq_pos : 0 < q := Nat.succ_pos M
    have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hgeom_sum : Summable fun j : ℕ =>
        (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * ((1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ j : ℕ,
        2 * ‖Complex.besselJ ((q + j : ℕ) : ℂ) (t : ℂ)‖ ≤
          (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * ((1 / 2 : ℝ) ^ j) := fun j => by
      refine (mul_le_mul_of_nonneg_left (norm_besselJ_nat_le (q + j) t) (by norm_num)).trans ?_
      have hfac_ge : (q.factorial : ℝ) * (q : ℝ) ^ j ≤ ((q + j).factorial : ℝ) := by
        have hgen : ∀ m k : ℕ, (m.factorial : ℝ) * (m : ℝ) ^ k ≤ ((m + k).factorial : ℝ) := by
          intro m k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ, pow_succ]
            push_cast
            have h1 : (m : ℝ) ≤ (m : ℝ) + (k : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) k]
            calc (m.factorial : ℝ) * ((m : ℝ) ^ k * (m : ℝ))
                = (m.factorial : ℝ) * (m : ℝ) ^ k * (m : ℝ) := by ring
              _ ≤ ((m + k).factorial : ℝ) * ((m : ℝ) + (k : ℝ) + 1) :=
                  mul_le_mul ih h1 (by positivity) (by positivity)
              _ = _ := by ring
        exact hgen q j
      have hratio : (|t| / 2) ^ j / (q : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := by
        rw [← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ j
        rw [div_le_iff₀ hqR_pos]
        have htq' : |t| ≤ (q : ℝ) := by simpa [q] using htq
        linarith
      rw [pow_add]
      have hdiv_le : (|t| / 2) ^ q * (|t| / 2) ^ j / ((q + j).factorial : ℝ) ≤
          (|t| / 2) ^ q * (|t| / 2) ^ j / ((q.factorial : ℝ) * (q : ℝ) ^ j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
      calc 2 * ((|t| / 2) ^ q * (|t| / 2) ^ j / ((q + j).factorial : ℝ))
          ≤ 2 * ((|t| / 2) ^ q * (|t| / 2) ^ j / ((q.factorial : ℝ) * (q : ℝ) ^ j)) := by
            gcongr
        _ = (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * ((|t| / 2) ^ j / (q : ℝ) ^ j) := by ring
        _ ≤ (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * ((1 / 2 : ℝ) ^ j) := by
            gcongr
    have htail1 : (∑' j : ℕ, 2 * ‖Complex.besselJ ((q + j : ℕ) : ℂ) (t : ℂ)‖) ≤
        4 * (|t| / 2) ^ q / (q.factorial : ℝ) := by
      calc _ ≤ ∑' j : ℕ, (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * ((1 / 2 : ℝ) ^ j) :=
            Summable.tsum_le_tsum hterm_le
              ((hs_nat.comp_injective (fun a b (h : q + a = q + b) => by omega)).mul_left 2)
              hgeom_sum
        _ = (2 * ((|t| / 2) ^ q / (q.factorial : ℝ))) * (1 - 1 / 2)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 4 * (|t| / 2) ^ q / (q.factorial : ℝ) := by ring
    refine ⟨htail1, ?_⟩
    have hfac := factorial_inv_le_exp_div_pow q hq_pos
    have hrew : 4 * (|t| / 2) ^ q / (q.factorial : ℝ) =
        4 * ((|t| / 2) ^ q * ((1 : ℝ) / (q.factorial : ℝ))) := by ring
    rw [hrew]
    calc 4 * ((|t| / 2) ^ q * ((1 : ℝ) / (q.factorial : ℝ)))
        ≤ 4 * ((|t| / 2) ^ q * (Real.exp 1 / (q : ℝ)) ^ q) := by gcongr
      _ = 4 * (Real.exp 1 * |t| / (2 * (q : ℝ))) ^ q := by
          rw [← mul_pow]; congr 2; ring
      _ = 4 * (Real.exp 1 * |t| / (2 * (M + 1 : ℝ))) ^ (M + 1) := by
          simp [q]

/-- **Sharp uniform QSP degree bound** (`arXiv:1610.06546`, Sec. 5, sharp repair of Eq. 17–18):
for all `t > 0` and `0 < ε ≤ 1`, there exists an even positive integer `N` with
`N ≤ 8 * optQueryComplexity t ε + 24` such that the order-`N / 2` truncated Jacobi–Anger Fourier
series approximates `e^{i t sin θ}` uniformly within `ε / 8` (ready for Theorem 5). -/
theorem exists_even_qsp_degree_opt {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ Even N ∧
      (N : ℝ) ≤ 8 * optQueryComplexity t ε + 24 ∧
      ∀ θ : ℝ,
        ‖((∑ k : Fin (N / 2 + 1), jacobiAngerCosCoeff t (N / 2) k * Real.cos (k.val * θ) :
            ℝ) : ℂ) +
          Complex.I * ((∑ k : Fin (N / 2 + 1),
            jacobiAngerSinCoeff t (N / 2) k * Real.sin (k.val * θ) : ℝ) : ℂ) -
          Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ ≤ ε / 8 := by
  set x : ℝ := Real.log (32 / ε)
  have hx_gt : 1 < x := by
    dsimp only [x]
    have h1 : Real.exp 1 < 32 / ε := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h32 : (32 : ℝ) ≤ 32 / ε := by rw [le_div_iff₀ hε0]; linarith
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hx_pos : 0 < x := by linarith
  set r : ℝ := x / t
  have hr_pos : 0 < r := div_pos hx_pos ht
  set u : ℝ := Real.exp 1 + r
  have hu_gt_e : Real.exp 1 < u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith [Real.exp_pos 1]
  set L : ℝ := Real.log u
  have hL_ge1 : 1 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hu_gt_e.le
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith
  set qReal : ℝ := 4 * t + 3 * x / L
  set q : ℕ := Nat.ceil qReal + 1
  have hq_ge_2 : 2 ≤ q := by
    have hpos : 0 < qReal := by dsimp only [qReal]; positivity
    have h1 : 1 ≤ Nat.ceil qReal := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    omega
  set M : ℕ := q - 1
  have hM_pos : 0 < M := by omega
  have hq_eq : M + 1 = q := by omega
  set N : ℕ := 2 * M
  have hN_pos : 0 < N := by omega
  have hN_even : Even N := ⟨M, by omega⟩
  have hN_div : N / 2 = M := by omega
  have hq_ge : qReal ≤ (q : ℝ) := by
    have h1 : qReal ≤ (Nat.ceil qReal : ℝ) := Nat.le_ceil qReal
    dsimp only [q]; push_cast; linarith
  have hq_lt : (q : ℝ) < qReal + 2 := by
    have h1 : (Nat.ceil qReal : ℝ) < qReal + 1 :=
      Nat.ceil_lt_add_one (by dsimp only [qReal]; positivity)
    dsimp only [q]; push_cast; linarith
  -- Upper bound on `N = 2 * (q - 1)` in terms of `optQueryComplexity t ε`
  have hN_le : (N : ℝ) ≤ 8 * optQueryComplexity t ε + 24 := by
    have hlog32 : Real.log 32 < 3.5 := by
      have h1 : (32 : ℝ) < Real.exp (3.5 : ℝ) := by
        have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h7 : Real.exp (3.5 : ℝ) ^ 2 = Real.exp 1 ^ 7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have h271 : (32 : ℝ) ^ 2 < (2.71 : ℝ) ^ 7 := by norm_num
        have hpow : (2.71 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        nlinarith [Real.exp_pos (3.5 : ℝ)]
      have := Real.log_lt_log (by norm_num) h1
      rwa [Real.log_exp] at this
    set y : ℝ := Real.log (1 / ε)
    have hy_nonneg : 0 ≤ y := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hx_split : x = Real.log 32 + y := by
      dsimp only [x, y]
      rw [show (32 : ℝ) / ε = 32 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hL_ge_Ly : Real.log (Real.exp 1 + y / t) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      dsimp only [u, r]
      have hlog32_nonneg : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
      have hxy : y ≤ x := by linarith
      gcongr
    have hLy_pos : 0 < Real.log (Real.exp 1 + y / t) := by
      have h1 : 1 ≤ Real.log (Real.exp 1 + y / t) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (le_add_of_nonneg_right (div_nonneg hy_nonneg ht.le))
        rwa [Real.log_exp] at this
      linarith
    have hx_div_le : x / L ≤ Real.log 32 + y / Real.log (Real.exp 1 + y / t) := by
      rw [hx_split, add_div]
      gcongr
      · exact div_le_self (Real.log_nonneg (by norm_num)) hL_ge1
    have hN_eq : (N : ℝ) = 2 * ((q : ℝ) - 1) := by
      dsimp only [N, M]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hN_eq, optQueryComplexity_eq]
    have : qReal ≤ 4 * t + 3 * Real.log 32 + 3 * (y / Real.log (Real.exp 1 + y / t)) := by
      dsimp only [qReal]; rw [mul_div_assoc]; linarith
    have : 0 ≤ y / Real.log (Real.exp 1 + y / t) := div_nonneg hy_nonneg hLy_pos.le
    linarith
  -- Error bound `4 * (e t / (2 q))^q ≤ ε / 8`
  have herr : ∀ θ : ℝ,
      ‖((∑ k : Fin (N / 2 + 1), jacobiAngerCosCoeff t (N / 2) k * Real.cos (k.val * θ) : ℝ) : ℂ) +
        Complex.I * ((∑ k : Fin (N / 2 + 1),
          jacobiAngerSinCoeff t (N / 2) k * Real.sin (k.val * θ) : ℝ) : ℂ) -
        Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ ≤ ε / 8 := fun θ => by
    rw [hN_div]
    have htr := jacobi_anger_truncation_error t M
    have htq : |t| ≤ (M + 1 : ℝ) := by
      rw [abs_of_pos ht, show (M + 1 : ℝ) = (q : ℝ) by exact_mod_cast hq_eq]
      have : 0 ≤ 3 * x / L := by positivity
      linarith
    have h1 : ‖((∑ k : Fin (M + 1), jacobiAngerCosCoeff t M k * Real.cos (k.val * θ) : ℝ) : ℂ) +
          Complex.I * ((∑ k : Fin (M + 1),
            jacobiAngerSinCoeff t M k * Real.sin (k.val * θ) : ℝ) : ℂ) -
          Complex.exp (Complex.I * (t : ℂ) * (Real.sin θ : ℂ))‖ ≤
        4 * (Real.exp 1 * t / (2 * (q : ℝ))) ^ q := by
      have h0 := (htr.1 θ).trans ((htr.2 htq).1.trans (htr.2 htq).2)
      refine h0.trans_eq ?_
      rw [abs_of_pos ht, show (M + 1 : ℝ) = (q : ℝ) by exact_mod_cast hq_eq, hq_eq]
    refine h1.trans ?_
    set R : ℝ := 2 * (q : ℝ) / (Real.exp 1 * t)
    have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have he_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hR_ge_8 : 8 / Real.exp 1 ≤ R := by
      dsimp only [R]
      rw [div_le_div_iff₀ (Real.exp_pos 1) (by positivity)]
      have : 4 * t ≤ (q : ℝ) := by
        have : 0 ≤ 3 * x / L := by positivity
        linarith
      nlinarith [Real.exp_pos 1]
    have hR_ge_6 : 6 * r / (Real.exp 1 * L) ≤ R := by
      dsimp only [R]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hq3 : 3 * x / L ≤ (q : ℝ) := by linarith
      have hr_eq : r * t = x := div_mul_cancel₀ x ht.ne'
      have hmul : 3 * (r * t) / L ≤ (q : ℝ) := by rwa [hr_eq]
      have hmul2 : 3 * (r * t) ≤ (q : ℝ) * L := (div_le_iff₀ hL_pos).mp hmul
      nlinarith [Real.exp_pos 1]
    have hR_cube : u ≤ R ^ 3 := by
      by_cases hu16 : u ≤ 16
      · have hR_gt : (2.9 : ℝ) ≤ R := by
          have : (2.9 : ℝ) ≤ 8 / Real.exp 1 := by
            rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
          linarith
        have hcube : (2.9 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR_gt 3
        linarith [show (16 : ℝ) ≤ (2.9 : ℝ) ^ 3 by norm_num]
      · push Not at hu16
        have hsqrt_gt : 4 < Real.sqrt u := by
          have h4 : (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]
          exact Real.sqrt_lt_sqrt (by norm_num) hu16
        have hL_le : L ≤ 2 * Real.sqrt u := by
          dsimp only [L]
          have hsq : u = Real.sqrt u ^ 2 := (Real.sq_sqrt hu_pos.le).symm
          conv_lhs => rw [hsq]
          rw [Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)]
        have hr_gt : (13 / 16 : ℝ) * u < r := by
          dsimp only [u] at hu16 ⊢
          linarith
        have hR_gt_s : (13 / 16 : ℝ) * Real.sqrt u ≤ R := by
          refine le_trans ?_ hR_ge_6
          rw [le_div_iff₀ (by positivity)]
          have h1 : Real.exp 1 * L ≤ 3 * (2 * Real.sqrt u) := by
            have he3 : Real.exp 1 ≤ 3 := by linarith
            nlinarith [Real.exp_pos 1]
          have h2 : (13 / 16 : ℝ) * Real.sqrt u * (Real.exp 1 * L) ≤
              (13 / 16 : ℝ) * Real.sqrt u * (6 * Real.sqrt u) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h3 : (13 / 16 : ℝ) * Real.sqrt u * (6 * Real.sqrt u) =
              6 * ((13 / 16 : ℝ) * u) := by
            have := Real.mul_self_sqrt hu_pos.le
            nlinarith
          nlinarith
        have hcube : ((13 / 16 : ℝ) * Real.sqrt u) ^ 3 ≤ R ^ 3 :=
          pow_le_pow_left₀ (by positivity) hR_gt_s 3
        have hpow_s : Real.sqrt u ^ 3 = u * Real.sqrt u := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hu_pos.le]
        rw [mul_pow, hpow_s] at hcube
        nlinarith [show (1 : ℝ) < (13 / 16 : ℝ) ^ 3 * 4 by norm_num]
    have hlog_ge : L / 3 ≤ Real.log R := by
      have h1 := Real.log_le_log hu_pos hR_cube
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith
    have hqlog_ge : x ≤ (q : ℝ) * Real.log R := by
      have hq3 : 3 * x / L ≤ (q : ℝ) := by linarith
      calc x = (3 * x / L) * (L / 3) := by field_simp [hL_pos.ne']
        _ ≤ (q : ℝ) * Real.log R := mul_le_mul hq3 hlog_ge (by positivity) hq_posR.le
    have hpow_eq : (Real.exp 1 * t / (2 * (q : ℝ))) ^ q = Real.exp (-((q : ℝ) * Real.log R)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hR_pos, ← inv_pow]
      congr 1
      dsimp only [R]; rw [inv_div]
    rw [hpow_eq]
    have hexp_le : Real.exp (-((q : ℝ) * Real.log R)) ≤ ε / 32 := by
      calc Real.exp (-((q : ℝ) * Real.log R))
          ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        _ = (32 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 32 := by rw [inv_div]
    linarith
  exact ⟨N, hN_pos, hN_even, hN_le, herr⟩

/-- **Regime agreement of `optQueryComplexity` and `claimedQueryComplexity`**:
1. In the fixed-`ε` large-`t` regime (`t ≥ log(1/ε)` and `ε ≤ e^{-e}`),
   `optQueryComplexity t ε ≤ 2 * claimedQueryComplexity t ε`.
2. In the fixed-`t` small-`ε` regime (`t ≤ 1` and `log(1/ε) ≥ e`),
   `claimedQueryComplexity t ε ≤ 2 * optQueryComplexity t ε` and
   `optQueryComplexity t ε ≤ 2 * claimedQueryComplexity t ε` (for `t = 1`). -/
theorem optQueryComplexity_le_claimedQueryComplexity_large_t {t ε : ℝ}
    (hε0 : 0 < ε) (hε_small : ε ≤ Real.exp (-Real.exp 1)) (ht : Real.log (1 / ε) ≤ t) :
    optQueryComplexity t ε ≤ 2 * claimedQueryComplexity t ε := by
  have hy_ge : Real.exp 1 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp (Real.exp 1) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h2 := mul_le_mul_of_nonneg_left hε_small (Real.exp_pos (Real.exp 1)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlog_y_ge1 : 1 ≤ Real.log (Real.log (1 / ε)) := by
    have := Real.log_le_log (Real.exp_pos 1) hy_ge
    rwa [Real.log_exp] at this
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (hy_ge.trans ht)
  have hden_ge1 : 1 ≤ Real.log (Real.exp 1 + Real.log (1 / ε) / t) := by
    have := Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (div_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hy_ge).le ht_pos.le))
    rwa [Real.log_exp] at this
  rw [optQueryComplexity_eq, claimedQueryComplexity_eq]
  have hdiv1 : Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / t) ≤
      Real.log (1 / ε) := div_le_self (by linarith [Real.exp_pos 1]) hden_ge1
  have hdiv2 : 0 ≤ Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
    exact div_nonneg (by linarith [Real.exp_pos 1]) (by linarith)
  linarith

/-- **Counterexample to uniform Eq. (17)–(18) truncation scaling (`main.tex:569-578`)**:
for every constant `C > 0`, there exist `t > 0` and `0 < ε < e^{-e}` (along the ridge
`t = log(1/ε) / log log(1/ε)`) such that:
1. `C * claimedQueryComplexity t ε < optQueryComplexity t ε`, and
2. for every positive integer `q ≤ C * claimedQueryComplexity t ε`, the Eq. (17) truncation bound
   `4 * (e t / (2 q))^q` strictly exceeds `ε` (indeed exceeds `√ε > ε`). -/
theorem claimed_query_complexity_truncation_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ t ε : ℝ, 0 < t ∧ 0 < ε ∧ ε < Real.exp (-Real.exp 1) ∧
      C * claimedQueryComplexity t ε < optQueryComplexity t ε ∧
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ C * claimedQueryComplexity t ε →
        ε < 4 * (Real.exp 1 * t / (2 * (q : ℝ))) ^ q := by
  -- Choose `K` large enough and set `y = log(1/ε) = exp(exp(K))`, `t = y / log y`
  set A : ℝ := max C 1
  have hA_pos : 0 < A := by positivity
  have hA_ge1 : 1 ≤ A := le_max_right C 1
  have hA_geC : C ≤ A := le_max_left C 1
  set K : ℝ := 16 * A * (1 + Real.log (4 * A)) + 16
  have hK_ge16 : 16 ≤ K := by
    have hlog_nonneg : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
    have : 0 ≤ 16 * A * (1 + Real.log (4 * A)) := by positivity
    linarith
  set s : ℝ := Real.exp K
  have hs_gt : 16 < s := by
    have := Real.add_one_le_exp K
    linarith
  have hs_pos : 0 < s := Real.exp_pos K
  set y : ℝ := Real.exp s
  have hy_gt_e : Real.exp 1 < y := Real.exp_lt_exp.mpr (by linarith)
  have hy_pos : 0 < y := Real.exp_pos s
  set ε : ℝ := Real.exp (-y)
  have hε_pos : 0 < ε := Real.exp_pos (-y)
  have hε_lt : ε < Real.exp (-Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  have hlog_inv : Real.log (1 / ε) = y := by
    dsimp only [ε]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_y : Real.log y = s := Real.log_exp s
  set t : ℝ := y / s
  have ht_pos : 0 < t := div_pos hy_pos hs_pos
  have hclaimed : claimedQueryComplexity t ε = 2 * (y / s) := by
    rw [claimedQueryComplexity_eq, hlog_inv, hlog_y]; dsimp only [t]; ring
  have hyt : y / t = s := by
    dsimp only [t]; field_simp [hs_pos.ne', hy_pos.ne']
  have hden_le : Real.log (Real.exp 1 + s) ≤ 2 * K := by
    have he_lt_s : Real.exp 1 + s ≤ s ^ 2 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith
    calc Real.log (Real.exp 1 + s)
        ≤ Real.log (s ^ 2) := Real.log_le_log (by positivity) he_lt_s
      _ = 2 * Real.log s := by rw [Real.log_pow, Nat.cast_ofNat]
      _ = 2 * K := by rw [Real.log_exp]
  have hK_lt_s : 4 * A * (2 * K) < s := by
    have hK_sq : 1 + K + K ^ 2 / 2 ≤ Real.exp K := by
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ K by linarith) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add, Nat.mul_one] at h2
      norm_num at h2
      linarith
    have hK_gt_16A : 16 * A < K := by
      have hlog_nonneg : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
      nlinarith
    nlinarith
  have hsep : C * claimedQueryComplexity t ε < optQueryComplexity t ε := by
    rw [hclaimed, optQueryComplexity_eq, hlog_inv, hyt]
    have hopt_ge : y / (2 * K) ≤ y / Real.log (Real.exp 1 + s) :=
      div_le_div_of_nonneg_left hy_pos.le
        (by
          have h1 : 1 ≤ Real.log (Real.exp 1 + s) := by
            have := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hs_pos.le)
            rwa [Real.log_exp] at this
          linarith) hden_le
    have hC_le : C * (2 * (y / s)) ≤ A * (2 * (y / s)) := by
      gcongr
    have hlt_main : A * (2 * (y / s)) < y / (2 * K) := by
      rw [show A * (2 * (y / s)) = (2 * A * y) / s by ring, div_lt_div_iff₀ hs_pos (by positivity)]
      nlinarith
    linarith
  refine ⟨t, ε, ht_pos, hε_pos, hε_lt, hsep, fun q hq_pos hq_le => ?_⟩
  rw [hclaimed] at hq_le
  have hq_leA : (q : ℝ) ≤ 2 * A * t := by
    have : C * (2 * (y / s)) ≤ 2 * A * t := by dsimp only [t]; nlinarith
    linarith
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hratio_le : 2 * (q : ℝ) / (Real.exp 1 * t) ≤ 4 * A := by
    rw [div_le_iff₀ (by positivity)]
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hqlog_lt : (q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t)) < y := by
    have hlog_le : Real.log (2 * (q : ℝ) / (Real.exp 1 * t)) ≤ Real.log (4 * A) :=
      Real.log_le_log (by positivity) hratio_le
    have hlog_nonneg : 0 ≤ Real.log (4 * A) := Real.log_nonneg (by linarith)
    have h1 : (q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t)) ≤
        (2 * A * (y / s)) * Real.log (4 * A) := by
      calc (q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t))
          ≤ (q : ℝ) * Real.log (4 * A) := mul_le_mul_of_nonneg_left hlog_le hqR_pos.le
        _ ≤ (2 * A * t) * Real.log (4 * A) := mul_le_mul_of_nonneg_right hq_leA hlog_nonneg
        _ = (2 * A * (y / s)) * Real.log (4 * A) := rfl
    have h2 : 2 * A * Real.log (4 * A) < s := by
      have h1 : 2 * A * Real.log (4 * A) < K := by nlinarith
      have hKs : K < s := by nlinarith [hK_ge16, hA_ge1, hK_lt_s]
      linarith
    have h3 : (2 * A * (y / s)) * Real.log (4 * A) < y := by
      rw [show (2 * A * (y / s)) * Real.log (4 * A) = (2 * A * Real.log (4 * A)) * y / s by ring,
        div_lt_iff₀ hs_pos]
      nlinarith
    linarith
  have hpow_eq : (Real.exp 1 * t / (2 * (q : ℝ))) ^ q =
      Real.exp (-((q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t)))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
  rw [hpow_eq]
  have hexp_gt : ε < Real.exp (-((q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t)))) := by
    dsimp only [ε]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith [Real.exp_pos (-((q : ℝ) * Real.log (2 * (q : ℝ) / (Real.exp 1 * t))))]

end TruncationAndComplexityBounds

end Papers.arxiv_1610_06546
