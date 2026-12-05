module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_1604_06067.BlockedCuckooHall
public import Papers.arxiv_1604_06067.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocked Cuckoo Hashing Failure Probability (KMW Proposition 4.1)

Unconditional first-principles proof (under standard Lean axioms, without external axioms or
megatheorems) of the blocked cuckoo hashing failure probability bound cited in Sections 2.3 and
4.2 of David Eppstein's *"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`,
`main.tex:90-97, 181-197`), originally due to Dietzfelbinger–Weidling (TCS 2007) and
Kirsch–Mitzenmacher–Wieder (SICOMP 2010, Proposition 4.1).

## Main results

* `Papers.arxiv_1604_06067.blockedCuckoo_failProb_le_pow_neg`: for any `0 < δ ≤ 1 / 2` and block
  size `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, there exists `m₀ ≥ 2` (depending only on `b, δ`) such
  that for all `m ≥ m₀` and `r ≤ (1 - δ) * b * m`, the failure probability of a blocked cuckoo
  hash table with `m` cells and `r` i.i.d. uniform distinct cell pairs is at most `m ^ (-b)`.
* `Papers.arxiv_1604_06067.blockedCuckoo_failProb_bigO`: the `O((b * m) ^ (-b))` form holding
  uniformly for all `m ≥ 2` and `r ≤ (1 - δ) * b * m`.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset

private def BadSubsetEvent {m r : ℕ} (b : ℕ) (T : Finset (Fin m)) :
    Set (Fin r → DistinctPair m) :=
  { loc | b * T.card + 1 ≤ (Finset.univ.filter fun i : Fin r =>
    (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card }

private theorem small_k_algebra {b k : ℕ} (hb : 1 ≤ b) {x : ℝ} (hx_pos : 0 < x) :
    (Real.exp 1 / x) ^ k * ((Real.exp 1 / x) ^ (b * k + 1) * x ^ (2 * (b * k + 1))) =
      Real.exp 1 * x * (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ k := by
  have hexp_b1 : Real.exp ((b : ℝ) + 1) = (Real.exp 1) ^ (b + 1) := by
    rw [show ((b : ℝ) + 1) = ((b + 1 : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  rw [hexp_b1, mul_pow, ← pow_mul, ← pow_mul, div_pow, div_pow]
  have h1 : (Real.exp 1) ^ k * (Real.exp 1) ^ (b * k + 1) =
      Real.exp 1 * (Real.exp 1) ^ ((b + 1) * k) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    ring
  have hpow2 : 2 * (b * k + 1) = k + (b * k + 1) + ((b - 1) * k + 1) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    nth_rw 1 [hb_eq]
    nth_rw 2 [hb_eq]
    ring
  have h2 : x ^ (2 * (b * k + 1)) = x ^ k * x ^ (b * k + 1) * (x * x ^ ((b - 1) * k)) := by
    rw [hpow2, pow_add, pow_add, show x ^ ((b - 1) * k + 1) = x * x ^ ((b - 1) * k) by
      rw [pow_succ']]
  rw [h2]
  have hxk : x ^ k ≠ 0 := (pow_pos hx_pos k).ne'
  have hxbk : x ^ (b * k + 1) ≠ 0 := (pow_pos hx_pos (b * k + 1)).ne'
  calc (Real.exp 1) ^ k / x ^ k *
        ((Real.exp 1) ^ (b * k + 1) / x ^ (b * k + 1) *
          (x ^ k * x ^ (b * k + 1) * (x * x ^ ((b - 1) * k))))
      = ((Real.exp 1) ^ k * (Real.exp 1) ^ (b * k + 1)) * (x * x ^ ((b - 1) * k)) := by
          field_simp [hxk, hxbk]
    _ = (Real.exp 1 * (Real.exp 1) ^ ((b + 1) * k)) * (x * x ^ ((b - 1) * k)) := by rw [h1]
    _ = Real.exp 1 * x * ((Real.exp 1) ^ ((b + 1) * k) * x ^ ((b - 1) * k)) := by ring

private theorem large_k_tilt_single {x pT : ℝ} {b k r : ℕ} (hx0 : 0 < x)
    (hp0 : 0 ≤ pT) (hple : pT ≤ x ^ 2) :
    let s := (1 + x) / x
    (1 / s) ^ (b * k) * (1 - pT + pT * s) ^ r ≤ (x / (1 + x)) ^ (b * k) * (1 + x) ^ r := by
  intro s
  have hs1 : 1 ≤ s := by dsimp only [s]; rw [one_le_div hx0]; linarith
  have hs_inv : 1 / s = x / (1 + x) := by dsimp only [s]; field_simp [hx0.ne']
  have h1p : 1 - pT + pT * s ≤ 1 + x := by
    have h1 : 1 - pT + pT * s = 1 + pT * (s - 1) := by ring
    have h2 : 1 + x ^ 2 * (s - 1) = 1 + x := by
      dsimp only [s]; field_simp [hx0.ne']; ring
    rw [h1, ← h2]
    have hs1' : 0 ≤ s - 1 := by linarith
    nlinarith
  have h1p_nonneg : 0 ≤ 1 - pT + pT * s := by nlinarith
  rw [hs_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1p_nonneg h1p r) (by positivity)

private theorem large_k_entropy_combine {δ x₀ : ℝ} {b m k r : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : cuckooBlockThreshold δ ≤ (b : ℝ))
    (hk0 : 0 < k) (hkm : k < m) (hr : (r : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ))
    (hx₀_pos : 0 < x₀) (hx_gt : x₀ < (k : ℝ) / m) (hx_le : (k : ℝ) / m ≤ 1 - δ) :
    let x := (k : ℝ) / m
    let c₁ := (1 / 200 : ℝ) * δ * Real.log (1 + x₀)
    (m.choose k : ℝ) * ((x / (1 + x)) ^ (b * k) * (1 + x) ^ r) ≤ Real.exp (-c₁ * (m : ℝ)) := by
  intro x c₁
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_trans hk0 hkm)
  have hx0 : 0 < x := div_pos (by exact_mod_cast hk0) hm0
  have hmk := nat_choose_le_exp_entropy hk0 hkm
  have h1x_pow : (1 + x) ^ r ≤ Real.exp ((1 - δ) * (b : ℝ) * (m : ℝ) * Real.log (1 + x)) := by
    have h1 : (1 + x) ^ r = Real.exp ((r : ℝ) * Real.log (1 + x)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by linarith)))
  have hfrac_pow : (x / (1 + x)) ^ (b * k) =
      Real.exp ((b : ℝ) * (m : ℝ) * x * (Real.log x - Real.log (1 + x))) := by
    rw [← Real.log_div hx0.ne' (by linarith : (1 + x) ≠ 0)]
    have hbm : (b : ℝ) * (m : ℝ) * x = ((b * k : ℕ) : ℝ) := by
      dsimp only [x]; push_cast; field_simp [hm0.ne']
    rw [hbm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hexp_kmw := kmw_exponent_bound hδ0 hδ1 hb hx0 hx_le
  have hexp_c₁ : -(1 / 200 : ℝ) * (1 - x) * Real.log (1 + x) ≤ -c₁ := by
    dsimp only [c₁]
    have h1 : δ ≤ 1 - x := by linarith
    have h2 : Real.log (1 + x₀) ≤ Real.log (1 + x) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : 0 < Real.log (1 + x₀) := Real.log_pos (by linarith)
    have hmul : δ * Real.log (1 + x₀) ≤ (1 - x) * Real.log (1 + x) :=
      mul_le_mul h1 h2 h3.le (by linarith)
    linarith
  calc (m.choose k : ℝ) * ((x / (1 + x)) ^ (b * k) * (1 + x) ^ r)
      ≤ Real.exp ((m : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x))) *
        (Real.exp ((b : ℝ) * (m : ℝ) * x * (Real.log x - Real.log (1 + x))) *
          Real.exp ((1 - δ) * (b : ℝ) * (m : ℝ) * Real.log (1 + x))) := by
        refine mul_le_mul hmk ?_ (by positivity) (by positivity)
        rw [hfrac_pow]
        exact mul_le_mul_of_nonneg_left h1x_pow (by positivity)
    _ = Real.exp ((m : ℝ) * ((b - 1 : ℝ) * x * Real.log x +
          (b : ℝ) * (1 - δ - x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-c₁ * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hcomb := hexp_kmw.trans hexp_c₁
        nlinarith

private theorem small_k_sum_bound {δ : ℝ} {b m r k : ℕ} (hδ0 : 0 < δ) (hb : 1 ≤ b) (h2 : 2 ≤ m)
    (hk2 : 2 ≤ k) (hr : (r : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ)) :
    have : Nonempty (DistinctPair m) := nonempty_distinctPair h2
    let μ := Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)
    (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (μ.toOuterMeasure (BadSubsetEvent b T)).toReal) ≤
      Real.exp 1 * ((k : ℝ) / m) * (Real.exp ((b : ℝ) + 1) * ((k : ℝ) / m) ^ (b - 1)) ^ k := by
  intro hDpos μ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set x : ℝ := (k : ℝ) / m
  have hx_pos : 0 < x := div_pos hk_pos hm_pos
  have hT_bound : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (μ.toOuterMeasure (BadSubsetEvent b T)).toReal ≤
        (Real.exp 1 / x) ^ (b * k + 1) * x ^ (2 * (b * k + 1)) := by
    intro T hT
    have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have h1 := uniform_pi_count_ge_le_choose_pow (α := DistinctPair m) r (b * k + 1)
      { p : DistinctPair m | p.fst ∈ T ∧ p.snd ∈ T }
    have h2p := distinctPair_subset_prob_le h2 T
    rw [hTc] at h2p
    have h3 := nat_choose_le_e_div_pow r (k := b * k + 1) (by omega)
    have hr_div : (r : ℝ) / ((b * k + 1 : ℕ) : ℝ) ≤ 1 / x := by
      have hbk_pos : (0 : ℝ) < ((b * k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hbk_pos hx_pos, one_mul]
      have hbk_le : (b : ℝ) * (k : ℝ) ≤ ((b * k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1d : (1 - δ) ≤ 1 := by linarith
      calc (r : ℝ) * x ≤ ((1 - δ) * (b : ℝ) * (m : ℝ)) * ((k : ℝ) / m) := by gcongr
        _ = (1 - δ) * ((b : ℝ) * (k : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ 1 * ((b : ℝ) * (k : ℝ)) := by gcongr
        _ = (b : ℝ) * (k : ℝ) := one_mul _
        _ ≤ ((b * k + 1 : ℕ) : ℝ) := hbk_le
    have hchoose : (r.choose (b * k + 1) : ℝ) ≤ (Real.exp 1 / x) ^ (b * k + 1) := by
      refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      calc Real.exp 1 * (r : ℝ) / ((b * k + 1 : ℕ) : ℝ)
          = Real.exp 1 * ((r : ℝ) / ((b * k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ Real.exp 1 * (1 / x) := by gcongr
        _ = Real.exp 1 / x := by ring
    have hpow :
        (((Cslib.Probability.PMF.uniformOfFintype (DistinctPair m)).toOuterMeasure
          { p | p.fst ∈ T ∧ p.snd ∈ T }).toReal) ^ (b * k + 1) ≤
        x ^ (2 * (b * k + 1)) := by
      calc _ ≤ (x ^ 2) ^ (b * k + 1) := pow_le_pow_left₀ ENNReal.toReal_nonneg h2p _
        _ = x ^ (2 * (b * k + 1)) := by rw [← pow_mul]
    have hBad : BadSubsetEvent b T =
        { loc | b * k + 1 ≤ (Finset.univ.filter fun i : Fin r =>
          (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card } := by
      dsimp only [BadSubsetEvent]; rw [hTc]
    rw [hBad]
    exact h1.trans (mul_le_mul hchoose hpow (by positivity) (by positivity))
  have hsum_le := Finset.sum_le_sum hT_bound
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  have hmk := nat_choose_le_e_div_pow m (k := k) (by omega)
  have hmk' : (m.choose k : ℝ) ≤ (Real.exp 1 / x) ^ k := by
    have : Real.exp 1 * (m : ℝ) / (k : ℝ) = Real.exp 1 / x := by
      dsimp only [x]; field_simp [hm_pos.ne', hk_pos.ne']
    rwa [this] at hmk
  calc _ ≤ (m.choose k : ℝ) * ((Real.exp 1 / x) ^ (b * k + 1) * x ^ (2 * (b * k + 1))) := hsum_le
    _ ≤ (Real.exp 1 / x) ^ k * ((Real.exp 1 / x) ^ (b * k + 1) * x ^ (2 * (b * k + 1))) :=
        mul_le_mul_of_nonneg_right hmk' (by positivity)
    _ = Real.exp 1 * x * (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ k :=
        small_k_algebra hb hx_pos

private theorem large_k_sum_bound {δ x₀ : ℝ} {b m r k : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : cuckooBlockThreshold δ ≤ (b : ℝ))
    (h2 : 2 ≤ m) (hk2 : 2 ≤ k) (hkm : k < m) (hkr : b * k + 1 ≤ r)
    (hr : (r : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ))
    (hx₀_pos : 0 < x₀) (hkx₀ : x₀ < (k : ℝ) / m) :
    have : Nonempty (DistinctPair m) := nonempty_distinctPair h2
    let μ := Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)
    let c₁ := (1 / 200 : ℝ) * δ * Real.log (1 + x₀)
    (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (μ.toOuterMeasure (BadSubsetEvent b T)).toReal) ≤ Real.exp (-c₁ * (m : ℝ)) := by
  intro hDpos μ c₁
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x : ℝ := (k : ℝ) / m
  have hx0 : 0 < x := div_pos (by exact_mod_cast (by omega : 0 < k)) hm_pos
  have hx_le : x ≤ 1 - δ := by
    have h1 : (b : ℝ) * (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : b * k ≤ r)
    have h2b : (b : ℝ) * (k : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ) := h1.trans hr
    have hb_pos : (0 : ℝ) < b := by positivity
    rw [div_le_iff₀ hm_pos]
    nlinarith
  have hs1 : 1 ≤ (1 + x) / x := by rw [one_le_div hx0]; linarith
  have hT_bound : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (μ.toOuterMeasure (BadSubsetEvent b T)).toReal ≤ (x / (1 + x)) ^ (b * k) * (1 + x) ^ r := by
    intro T hT
    have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hmono : BadSubsetEvent b T ⊆ { loc : Fin r → DistinctPair m |
        b * k ≤ (Finset.univ.filter fun i : Fin r =>
          (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card } := fun loc hloc =>
      Nat.le_of_succ_le (by simpa only [BadSubsetEvent, Set.mem_ofPred_eq, hTc] using hloc)
    have hle_event : (μ.toOuterMeasure (BadSubsetEvent b T)).toReal ≤
        (μ.toOuterMeasure { loc : Fin r → DistinctPair m |
          b * k ≤ (Finset.univ.filter fun i : Fin r =>
            (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card }).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hmono)
    have htilt := uniform_pi_count_ge_le_tilt (α := DistinctPair m) r (b * k)
      { p : DistinctPair m | p.fst ∈ T ∧ p.snd ∈ T } hs1
    have hp_le := distinctPair_subset_prob_le h2 T
    rw [hTc] at hp_le
    exact (hle_event.trans htilt).trans (large_k_tilt_single hx0 ENNReal.toReal_nonneg hp_le)
  have hsum_le := Finset.sum_le_sum hT_bound
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  exact hsum_le.trans
    (large_k_entropy_combine hδ0 hδ1 hb (by omega) hkm hr hx₀_pos hkx₀ hx_le)

private theorem base_le_half {b : ℕ} (hb4 : 4 ≤ b) {x : ℝ} (hx : 0 < x)
    (hxle : x ≤ 1 / (2 * Real.exp 3)) :
    Real.exp ((b : ℝ) + 1) * x ^ (b - 1) ≤ 1 / 2 := by
  have hexp_le : Real.exp ((b : ℝ) + 1) ≤ (Real.exp 3) ^ (b - 1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
    linarith
  have hpow_le : (Real.exp 3 * x) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (b - 1)
    have hmul : Real.exp 3 * (1 / (2 * Real.exp 3)) = 1 / 2 := by
      field_simp [(Real.exp_pos 3).ne']
    calc Real.exp 3 * x ≤ Real.exp 3 * (1 / (2 * Real.exp 3)) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = 1 / 2 := hmul
  have hhalf : (1 / 2 : ℝ) ^ (b - 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  calc Real.exp ((b : ℝ) + 1) * x ^ (b - 1)
      ≤ (Real.exp 3) ^ (b - 1) * x ^ (b - 1) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (Real.exp 3 * x) ^ (b - 1) := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ (b - 1) := hpow_le
    _ ≤ 1 / 2 := hhalf

private theorem piece1_bound {b m : ℕ} (hb4 : 4 ≤ b) (hm4 : 4 ≤ m)
    {ks₁ : Finset ℕ} {term : ℕ → ℝ}
    (hsub : ∀ k ∈ ks₁, k = 2)
    (hsmall2 : 2 ∈ ks₁ → term 2 ≤
      Real.exp 1 * ((2 : ℝ) / m) * (Real.exp ((b : ℝ) + 1) * ((2 : ℝ) / m) ^ (b - 1)) ^ 2)
    (hm_gt : 4 * (Real.exp (2 * (b : ℝ) + 3) * (2 : ℝ) ^ (2 * b - 1)) < (m : ℝ)) :
    ∑ k ∈ ks₁, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set C₂ : ℝ := Real.exp (2 * (b : ℝ) + 3) * (2 : ℝ) ^ (2 * b - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  have hcard1 : ks₁.card ≤ 1 := by
    have hsub' : ks₁ ⊆ {2} := fun k hk => Finset.mem_singleton.mpr (hsub k hk)
    exact (Finset.card_le_card hsub').trans (by simp)
  have hterm1 : ∀ k ∈ ks₁, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
    intro k hk
    have hk2 : k = 2 := hsub k hk
    subst hk2
    have hsmall := hsmall2 hk
    have halg :
        Real.exp 1 * ((2 : ℝ) / m) * (Real.exp ((b : ℝ) + 1) * ((2 : ℝ) / m) ^ (b - 1)) ^ 2 =
        C₂ / (m : ℝ) ^ (2 * b - 1) := by
      dsimp only [C₂]
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, div_pow]
      have h1 : Real.exp 1 * Real.exp ((2 : ℕ) * ((b : ℝ) + 1)) =
          Real.exp (2 * (b : ℝ) + 3) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2p : (2 : ℝ) * (2 : ℝ) ^ ((b - 1) * 2) = (2 : ℝ) ^ (2 * b - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3p : (m : ℝ) * (m : ℝ) ^ ((b - 1) * 2) = (m : ℝ) ^ (2 * b - 1) := by
        rw [← pow_succ']; congr 1; omega
      calc Real.exp 1 * ((2 : ℝ) / m) *
            (Real.exp ((2 : ℕ) * ((b : ℝ) + 1)) *
              ((2 : ℝ) ^ ((b - 1) * 2) / (m : ℝ) ^ ((b - 1) * 2)))
          = (Real.exp 1 * Real.exp ((2 : ℕ) * ((b : ℝ) + 1))) *
              ((2 : ℝ) * (2 : ℝ) ^ ((b - 1) * 2)) / ((m : ℝ) * (m : ℝ) ^ ((b - 1) * 2)) := by
            ring
        _ = Real.exp (2 * (b : ℝ) + 3) * (2 : ℝ) ^ (2 * b - 1) / (m : ℝ) ^ (2 * b - 1) := by
            rw [h1, h2p, h3p]
    calc term 2 ≤ C₂ / (m : ℝ) ^ (2 * b - 1) := hsmall.trans_eq halg
      _ ≤ C₂ / ((m : ℝ) * (m : ℝ) ^ b) := by
          have hpow : (m : ℝ) * (m : ℝ) ^ b ≤ (m : ℝ) ^ (2 * b - 1) := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
          exact div_le_div_of_nonneg_left hC₂_pos.le (by positivity) hpow
      _ = (C₂ / m) * ((m : ℝ) ^ b)⁻¹ := by ring
      _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hm_pos]
          linarith
  calc ∑ k ∈ ks₁, term k
      ≤ ∑ _k ∈ ks₁, ((1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹) := Finset.sum_le_sum hterm1
    _ = (ks₁.card : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * ((1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
    _ = (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := one_mul _

private theorem piece2_bound {b m : ℕ} (hb4 : 4 ≤ b) (hm4 : 4 ≤ m)
    {ks₂ : Finset ℕ} {term : ℕ → ℝ}
    (hmem : ∀ k ∈ ks₂, 3 ≤ k ∧ k * k ≤ m)
    (hsmall : ∀ k ∈ ks₂, term k ≤
      Real.exp 1 * ((k : ℝ) / m) * (Real.exp ((b : ℝ) + 1) * ((k : ℝ) / m) ^ (b - 1)) ^ k)
    (hm_x₀ : (1 / (1 / (2 * Real.exp 3))) ^ 2 < (m : ℝ))
    (hm_gt : (4 * Real.exp (3 * (b : ℝ) + 4)) ^ 2 < (m : ℝ)) :
    ∑ k ∈ ks₂, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x₀ : ℝ := 1 / (2 * Real.exp 3)
  have hx₀_pos : 0 < x₀ := by positivity
  set C₃ : ℝ := Real.exp (3 * (b : ℝ) + 4)
  have hC₃_pos : 0 < C₃ := by positivity
  have hcard2 : (ks₂.card : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hsub : ks₂ ⊆ Finset.Icc 1 (Nat.sqrt m) := fun k hk =>
      Finset.mem_Icc.mpr ⟨by have := (hmem k hk).1; omega, Nat.le_sqrt.mpr (hmem k hk).2⟩
    have hle : ks₂.card ≤ Nat.sqrt m := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    calc (ks₂.card : ℝ) ≤ (Nat.sqrt m : ℝ) := by exact_mod_cast hle
      _ ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hm_pos.le, sq]
          exact_mod_cast Nat.sqrt_le m
  have hterm2 : ∀ k ∈ ks₂, term k ≤ C₃ * ((m : ℝ) ^ (b + 1))⁻¹ := by
    intro k hk
    have hk3 : 3 ≤ k := (hmem k hk).1
    have hksq : k * k ≤ m := (hmem k hk).2
    set x : ℝ := (k : ℝ) / m
    have hx_pos : 0 < x := div_pos (by exact_mod_cast (by omega : 0 < k)) hm_pos
    have hx_sq : x ^ 2 ≤ (m : ℝ)⁻¹ := by
      dsimp only [x]
      rw [div_pow, ← one_div, div_le_div_iff₀ (by positivity) hm_pos, one_mul]
      have hksqR : (k : ℝ) ^ 2 ≤ (m : ℝ) := by rw [sq]; exact_mod_cast hksq
      nlinarith
    have hx_le_x₀ : x ≤ x₀ := by
      have hsq : x ^ 2 ≤ x₀ ^ 2 := by
        have : (m : ℝ)⁻¹ < x₀ ^ 2 := by
          rw [inv_lt_comm₀ hm_pos (by positivity), ← one_div, ← one_div_pow]
          exact hm_x₀
        exact hx_sq.trans this.le
      nlinarith [hx_pos, hx₀_pos]
    have hbase := base_le_half hb4 hx_pos hx_le_x₀
    have hpow_drop :
        (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ k ≤
          (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (hbase.trans (by norm_num)) hk3
    have h3 : Real.exp 1 * x * (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ 3 =
        C₃ * x ^ (3 * b - 2) := by
      dsimp only [C₃]
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      have he : Real.exp 1 * Real.exp ((3 : ℕ) * ((b : ℝ) + 1)) =
          Real.exp (3 * (b : ℝ) + 4) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hp : x * x ^ ((b - 1) * 3) = x ^ (3 * b - 2) := by
        rw [← pow_succ']; congr 1; omega
      calc Real.exp 1 * x * (Real.exp ((3 : ℕ) * ((b : ℝ) + 1)) * x ^ ((b - 1) * 3))
          = (Real.exp 1 * Real.exp ((3 : ℕ) * ((b : ℝ) + 1))) * (x * x ^ ((b - 1) * 3)) := by
            ring
        _ = Real.exp (3 * (b : ℝ) + 4) * x ^ (3 * b - 2) := by rw [he, hp]
    have hx_le1 : x ≤ 1 := by
      have h1 : x₀ ≤ 1 := by
        dsimp only [x₀]
        rw [div_le_one (by positivity)]
        linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)]
      exact hx_le_x₀.trans h1
    have hx_pow : x ^ (3 * b - 2) ≤ ((m : ℝ) ^ (b + 1))⁻¹ := by
      calc x ^ (3 * b - 2) ≤ x ^ (2 * (b + 1)) :=
            pow_le_pow_of_le_one hx_pos.le hx_le1 (by omega)
        _ = (x ^ 2) ^ (b + 1) := by rw [pow_mul]
        _ ≤ ((m : ℝ)⁻¹) ^ (b + 1) := pow_le_pow_left₀ (by positivity) hx_sq _
        _ = ((m : ℝ) ^ (b + 1))⁻¹ := inv_pow _ _
    calc term k ≤ Real.exp 1 * x * (Real.exp ((b : ℝ) + 1) * x ^ (b - 1)) ^ 3 :=
          (hsmall k hk).trans (mul_le_mul_of_nonneg_left hpow_drop (by positivity))
      _ = C₃ * x ^ (3 * b - 2) := h3
      _ ≤ C₃ * ((m : ℝ) ^ (b + 1))⁻¹ := mul_le_mul_of_nonneg_left hx_pow hC₃_pos.le
  calc ∑ k ∈ ks₂, term k
      ≤ ∑ _k ∈ ks₂, (C₃ * ((m : ℝ) ^ (b + 1))⁻¹) := Finset.sum_le_sum hterm2
    _ = (ks₂.card : ℝ) * (C₃ * ((m : ℝ) ^ (b + 1))⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (m : ℝ) * (C₃ * ((m : ℝ) ^ (b + 1))⁻¹) :=
        mul_le_mul_of_nonneg_right hcard2 (by positivity)
    _ = (C₃ / Real.sqrt (m : ℝ)) * ((m : ℝ) ^ b)⁻¹ := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt hm_pos.le
        have hinv : Real.sqrt (m : ℝ) * (m : ℝ)⁻¹ = (Real.sqrt (m : ℝ))⁻¹ := by
          calc Real.sqrt (m : ℝ) * (m : ℝ)⁻¹
              = Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))⁻¹ := by rw [hsq]
            _ = Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ := by
                rw [mul_inv, mul_assoc]
            _ = (Real.sqrt (m : ℝ))⁻¹ := by
                rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne', one_mul]
        rw [pow_succ', mul_inv, div_eq_mul_inv]
        calc Real.sqrt (m : ℝ) * (C₃ * ((m : ℝ)⁻¹ * ((m : ℝ) ^ b)⁻¹))
            = C₃ * (Real.sqrt (m : ℝ) * (m : ℝ)⁻¹) * ((m : ℝ) ^ b)⁻¹ := by ring
          _ = C₃ * (Real.sqrt (m : ℝ))⁻¹ * ((m : ℝ) ^ b)⁻¹ := by rw [hinv]
    _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
        have hsq : 4 * C₃ < Real.sqrt (m : ℝ) := by
          rw [Real.lt_sqrt (by positivity)]
          exact hm_gt
        linarith

private theorem piece3_bound {b m : ℕ} (hb4 : 4 ≤ b) (hm4 : 4 ≤ m)
    {ks₃ : Finset ℕ} {term : ℕ → ℝ}
    (hsub : ks₃ ⊆ Finset.range m)
    (hmem : ∀ k ∈ ks₃, 2 ≤ k ∧ m < k * k ∧ ((k : ℝ) / m) ≤ 1 / (2 * Real.exp 3))
    (hsmall : ∀ k ∈ ks₃, term k ≤
      Real.exp 1 * ((k : ℝ) / m) * (Real.exp ((b : ℝ) + 1) * ((k : ℝ) / m) ^ (b - 1)) ^ k)
    (hm_gt : (4 * (Real.exp 1 * ((2 * b + 3).factorial : ℝ) /
      (Real.log 2) ^ (2 * b + 3))) ^ 2 < (m : ℝ)) :
    ∑ k ∈ ks₃, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x₀ : ℝ := 1 / (2 * Real.exp 3)
  set K_mid : ℕ := 2 * b + 3
  set c_mid : ℝ := Real.log 2
  set C_mid : ℝ := Real.exp 1 * (K_mid.factorial : ℝ) / c_mid ^ K_mid
  have hc_mid_pos : 0 < c_mid := Real.log_pos (by norm_num)
  have hC_mid_pos : 0 < C_mid := by positivity
  have hcard3 : (ks₃.card : ℝ) ≤ (m : ℝ) :=
    by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hterm3 : ∀ k ∈ ks₃, term k ≤ Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ)) := by
    intro k hk
    obtain ⟨hk2, hksq, hkx₀⟩ := hmem k hk
    set x : ℝ := (k : ℝ) / m
    have hx_pos : 0 < x := div_pos (by exact_mod_cast (by omega : 0 < k)) hm_pos
    have hx_le1 : x ≤ 1 := by
      have h1 : x₀ ≤ 1 := by
        dsimp only [x₀]
        rw [div_le_one (by positivity)]
        linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)]
      exact hkx₀.trans h1
    have hbase := base_le_half hb4 hx_pos hkx₀
    have hk_gt_sqrt : Real.sqrt (m : ℝ) < (k : ℝ) := by
      rw [Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < k)), sq]
      exact_mod_cast hksq
    have h2k : (1 / 2 : ℝ) ^ k ≤ Real.exp (-c_mid * Real.sqrt (m : ℝ)) := by
      have h1 : (1 / 2 : ℝ) ^ k = Real.exp (-c_mid * (k : ℝ)) := by
        dsimp only [c_mid]
        rw [show -Real.log 2 * (k : ℝ) = (k : ℝ) * Real.log (1 / 2) by
          rw [one_div, Real.log_inv]; ring]
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h1]
      exact Real.exp_le_exp.mpr (by nlinarith [hc_mid_pos, hk_gt_sqrt])
    calc term k ≤ Real.exp 1 * x * (1 / 2 : ℝ) ^ k :=
          (hsmall k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k)
            (by positivity))
      _ ≤ Real.exp 1 * 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_le1 (by positivity)) h2k
            (by positivity) (by positivity)
      _ = Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ)) := by rw [mul_one]
  have hexp_mid : Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ)) ≤
      C_mid / (Real.sqrt (m : ℝ)) ^ K_mid := by
    have h := exp_neg_le_factorial_div_pow (mul_pos hc_mid_pos (Real.sqrt_pos.mpr hm_pos)) K_mid
    dsimp only [C_mid]
    rw [mul_pow, ← neg_mul] at h
    calc Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ))
        ≤ Real.exp 1 * ((K_mid.factorial : ℝ) /
            (c_mid ^ K_mid * (Real.sqrt (m : ℝ)) ^ K_mid)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Real.exp 1 * (K_mid.factorial : ℝ) / c_mid ^ K_mid /
            (Real.sqrt (m : ℝ)) ^ K_mid := by ring
  have hsqrt_pow : (Real.sqrt (m : ℝ)) ^ K_mid = (m : ℝ) ^ (b + 1) * Real.sqrt (m : ℝ) := by
    dsimp only [K_mid]
    rw [show 2 * b + 3 = 2 * (b + 1) + 1 by ring, pow_succ, pow_mul, Real.sq_sqrt hm_pos.le]
  calc ∑ k ∈ ks₃, term k
      ≤ ∑ _k ∈ ks₃, (Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ))) :=
        Finset.sum_le_sum hterm3
    _ = (ks₃.card : ℝ) * (Real.exp 1 * Real.exp (-c_mid * Real.sqrt (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (C_mid / (Real.sqrt (m : ℝ)) ^ K_mid) :=
        mul_le_mul hcard3 hexp_mid (by positivity) hm_pos.le
    _ = (C_mid / Real.sqrt (m : ℝ)) * ((m : ℝ) ^ b)⁻¹ := by
        rw [hsqrt_pow, pow_succ', div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv]
        calc (m : ℝ) * (C_mid * ((m : ℝ)⁻¹ * ((m : ℝ) ^ b)⁻¹ * (Real.sqrt (m : ℝ))⁻¹))
            = (m : ℝ) * (m : ℝ)⁻¹ * (C_mid * (Real.sqrt (m : ℝ))⁻¹ * ((m : ℝ) ^ b)⁻¹) := by ring
          _ = C_mid * (Real.sqrt (m : ℝ))⁻¹ * ((m : ℝ) ^ b)⁻¹ := by
              rw [mul_inv_cancel₀ hm_pos.ne', one_mul]
    _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
        have hsq : 4 * C_mid < Real.sqrt (m : ℝ) := by
          rw [Real.lt_sqrt (by positivity)]
          exact hm_gt
        linarith

private theorem piece4_bound {b m : ℕ} {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hm4 : 4 ≤ m)
    {ks₄ : Finset ℕ} {term : ℕ → ℝ}
    (hsub : ks₄ ⊆ Finset.range m)
    (hlarge : ∀ k ∈ ks₄, term k ≤ Real.exp (-c₁ * (m : ℝ)))
    (hm_gt : 4 * (((b + 2).factorial : ℝ) / c₁ ^ (b + 2)) < (m : ℝ)) :
    ∑ k ∈ ks₄, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set K_hi : ℕ := b + 2
  set C_hi : ℝ := (K_hi.factorial : ℝ) / c₁ ^ K_hi
  have hcard4 : (ks₄.card : ℝ) ≤ (m : ℝ) :=
    by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hexp_hi : Real.exp (-c₁ * (m : ℝ)) ≤ C_hi / (m : ℝ) ^ K_hi := by
    have h := exp_neg_le_factorial_div_pow (mul_pos hc₁_pos hm_pos) K_hi
    dsimp only [C_hi]
    rw [mul_pow, ← neg_mul] at h
    simpa only [div_div] using h
  calc ∑ k ∈ ks₄, term k
      ≤ ∑ _k ∈ ks₄, Real.exp (-c₁ * (m : ℝ)) := Finset.sum_le_sum hlarge
    _ = (ks₄.card : ℝ) * Real.exp (-c₁ * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (C_hi / (m : ℝ) ^ K_hi) := mul_le_mul hcard4 hexp_hi (by positivity) hm_pos.le
    _ = (C_hi / m) * ((m : ℝ) ^ b)⁻¹ := by
        dsimp only [K_hi]
        rw [show b + 2 = b + 1 + 1 by ring, pow_succ, pow_succ, div_eq_mul_inv, div_eq_mul_inv]
        calc (m : ℝ) * (C_hi * ((m : ℝ) ^ b * (m : ℝ) * (m : ℝ))⁻¹)
            = (m : ℝ) * (m : ℝ)⁻¹ * (C_hi * (m : ℝ)⁻¹ * ((m : ℝ) ^ b)⁻¹) := by
              rw [mul_inv, mul_inv]; ring
          _ = C_hi * (m : ℝ)⁻¹ * ((m : ℝ) ^ b)⁻¹ := by
              rw [mul_inv_cancel₀ hm_pos.ne', one_mul]
    _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hm_pos]
        linarith

/-- **Blocked Cuckoo Hashing Failure Probability (Kirsch–Mitzenmacher–Wieder Prop. 4.1,
`main.tex:96, 185`)**: for any `0 < δ ≤ 1 / 2` and block size `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`,
there exists `m₀ ≥ 2` (depending only on `b, δ`) such that for every table of `m ≥ m₀` cells and
every element count `r ≤ (1 - δ) * b * m`, the probability that `r` elements with i.i.d. uniform
distinct cell pairs fail to admit a valid placement is at most `m ^ (-b)`. -/
theorem blockedCuckoo_failProb_le_pow_neg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {b : ℕ} (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, (hm : m₀ ≤ m) → ∀ r : ℕ,
      (r : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ) →
      ∀ (h2 : 2 ≤ m),
      have : Nonempty (DistinctPair m) := nonempty_distinctPair h2
      ((Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)).toOuterMeasure
        { loc | ¬ HasValidDistinctPlacement b loc }).toReal ≤ ((m : ℝ) ^ b)⁻¹ := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  set x₀ : ℝ := 1 / (2 * Real.exp 3)
  have hx₀_pos : 0 < x₀ := by positivity
  set c₁ : ℝ := (1 / 200 : ℝ) * δ * Real.log (1 + x₀)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < Real.log (1 + x₀) := Real.log_pos (by linarith)
    positivity
  set C₂ : ℝ := Real.exp (2 * (b : ℝ) + 3) * (2 : ℝ) ^ (2 * b - 1)
  set C₃ : ℝ := Real.exp (3 * (b : ℝ) + 4)
  set C_mid : ℝ := Real.exp 1 * ((2 * b + 3).factorial : ℝ) / (Real.log 2) ^ (2 * b + 3)
  set C_hi : ℝ := ((b + 2).factorial : ℝ) / c₁ ^ (b + 2)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (max (4 * C₂) ((4 * C₃) ^ 2))
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (max ((4 * C_mid) ^ 2) (4 * C_hi))
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt ((1 / x₀) ^ 2)
  refine ⟨max 4 (max m₁ (max m₂ m₃)), by omega, ?_⟩
  intro m hm r hr h2 hDpos
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_m2 : m₂ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hm
  have hm_m3 : m₃ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hm
  have hm_gt_4C₂ : 4 * C₂ < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm₁ (by exact_mod_cast hm_m1))
  have hm_gt_4C₃sq : (4 * C₃) ^ 2 < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hm₁ (by exact_mod_cast hm_m1))
  have hm_gt_4Cmidsq : (4 * C_mid) ^ 2 < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm₂ (by exact_mod_cast hm_m2))
  have hm_gt_4Chi : 4 * C_hi < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hm₂ (by exact_mod_cast hm_m2))
  have hm_gt_x₀inv : (1 / x₀) ^ 2 < (m : ℝ) :=
    lt_of_lt_of_le hm₃ (by exact_mod_cast hm_m3)
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)
  let ks : Finset ℕ := (Finset.range m).filter fun k => 2 ≤ k ∧ b * k + 1 ≤ r
  let term : ℕ → ℝ := fun k =>
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (μ.toOuterMeasure (BadSubsetEvent b T)).toReal
  have hcover : { loc : Fin r → DistinctPair m | ¬ HasValidDistinctPlacement b loc } ⊆
      ⋃ k ∈ ks, ⋃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k, BadSubsetEvent b T := by
    intro loc hloc
    obtain ⟨T, hT2, hTr, hTbad⟩ :=
      (not_hasValidDistinctPlacement_iff_exists_violating b loc).mp hloc
    have hTm : T.card < m := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hr_lt : (r : ℝ) < (b : ℝ) * (m : ℝ) := by
        have hbm : (0 : ℝ) < (b : ℝ) * (m : ℝ) := by positivity
        nlinarith
      have hbk_lt : ((b * T.card : ℕ) : ℝ) < (b : ℝ) * (m : ℝ) := by
        have h1 : ((b * T.card + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hTr
        push_cast at h1 ⊢
        linarith
      push_cast at hbk_lt
      exact_mod_cast (lt_of_mul_lt_mul_left hbk_lt (by positivity))
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTm, hT2, hTr⟩) ?_
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩) hTbad
  have hunion_k :
      (μ.toOuterMeasure { loc | ¬ HasValidDistinctPlacement b loc }).toReal ≤
      ∑ k ∈ ks, term k := by
    have h1 : μ.toOuterMeasure { loc | ¬ HasValidDistinctPlacement b loc } ≤
        ∑ k ∈ ks, ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          μ.toOuterMeasure (BadSubsetEvent b T) := by
      refine (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hcover).trans ?_
      refine (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) ks _).trans ?_
      exact Finset.sum_le_sum fun k _ =>
        MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) _ _
    have htop : (∑ k ∈ ks, ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        μ.toOuterMeasure (BadSubsetEvent b T)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun k _ =>
        ENNReal.sum_ne_top.mpr fun T _ =>
          Cslib.Probability.PMF.toOuterMeasure_ne_top μ (BadSubsetEvent b T)
    calc (μ.toOuterMeasure _).toReal
        ≤ (∑ k ∈ ks, ∑ T ∈ _, μ.toOuterMeasure (BadSubsetEvent b T)).toReal :=
          ENNReal.toReal_mono htop h1
      _ = ∑ k ∈ ks, term k := by
          rw [ENNReal.toReal_sum (fun k _ => ENNReal.sum_ne_top.mpr fun T _ =>
            Cslib.Probability.PMF.toOuterMeasure_ne_top μ (BadSubsetEvent b T))]
          refine Finset.sum_congr rfl fun k _ =>
            ENNReal.toReal_sum fun T _ =>
              Cslib.Probability.PMF.toOuterMeasure_ne_top μ (BadSubsetEvent b T)
  let ks₁ : Finset ℕ := ks.filter fun k => k = 2
  let ks₂ : Finset ℕ := ks.filter fun k => 3 ≤ k ∧ k * k ≤ m
  let ks₃ : Finset ℕ := ks.filter fun k => m < k * k ∧ ((k : ℝ) / m) ≤ x₀
  let ks₄ : Finset ℕ := ks.filter fun k => x₀ < ((k : ℝ) / m)
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum_union : ∀ A B : Finset ℕ,
      ∑ k ∈ A ∪ B, term k ≤ (∑ k ∈ A, term k) + ∑ k ∈ B, term k := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
    have h2 : 0 ≤ ∑ k ∈ A ∩ B, term k := Finset.sum_nonneg fun k _ => hterm_nonneg k
    linarith
  have hsplit : ∑ k ∈ ks, term k ≤
      (∑ k ∈ ks₁, term k) + (∑ k ∈ ks₂, term k) + (∑ k ∈ ks₃, term k) + (∑ k ∈ ks₄, term k) := by
    have hsub : ks ⊆ ks₁ ∪ ks₂ ∪ ks₃ ∪ ks₄ := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2.1
      simp only [Finset.mem_union, ks₁, ks₂, ks₃, ks₄, Finset.mem_filter]
      by_cases h2k : k = 2
      · exact Or.inl (Or.inl (Or.inl ⟨hk, h2k⟩))
      · by_cases hsq : k * k ≤ m
        · exact Or.inl (Or.inl (Or.inr ⟨hk, by omega, hsq⟩))
        · by_cases hx : ((k : ℝ) / m) ≤ x₀
          · exact Or.inl (Or.inr ⟨hk, by omega, hx⟩)
          · exact Or.inr ⟨hk, not_le.mp hx⟩
    calc ∑ k ∈ ks, term k
        ≤ ∑ k ∈ ks₁ ∪ ks₂ ∪ ks₃ ∪ ks₄, term k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hterm_nonneg k
      _ ≤ (∑ k ∈ ks₁ ∪ ks₂ ∪ ks₃, term k) + (∑ k ∈ ks₄, term k) := hsum_union _ _
      _ ≤ ((∑ k ∈ ks₁ ∪ ks₂, term k) + (∑ k ∈ ks₃, term k)) + (∑ k ∈ ks₄, term k) := by
          gcongr; exact hsum_union _ _
      _ ≤ ((∑ k ∈ ks₁, term k) + (∑ k ∈ ks₂, term k) + (∑ k ∈ ks₃, term k)) +
            (∑ k ∈ ks₄, term k) := by
          gcongr; exact hsum_union _ _
  have hpiece1 : ∑ k ∈ ks₁, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ :=
    piece1_bound hb4 hm4 (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun _ => by
        simpa only [Nat.cast_ofNat] using small_k_sum_bound (k := 2) hδ0 (by omega) h2 le_rfl hr)
      hm_gt_4C₂
  have hpiece2 : ∑ k ∈ ks₂, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ :=
    piece2_bound hb4 hm4 (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k hk => small_k_sum_bound hδ0 (by omega) h2
        (by have := (Finset.mem_filter.mp hk).2.1; omega) hr)
      hm_gt_x₀inv hm_gt_4C₃sq
  have hpiece3 : ∑ k ∈ ks₃, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ :=
    piece3_bound hb4 hm4
      (fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      (fun k hk => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1,
        (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2⟩)
      (fun k hk => small_k_sum_bound hδ0 (by omega) h2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1 hr)
      hm_gt_4Cmidsq
  have hpiece4 : ∑ k ∈ ks₄, term k ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ :=
    piece4_bound hc₁_pos hm4
      (fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      (fun k hk =>
        let hk_ks := (Finset.mem_filter.mp hk).1
        large_k_sum_bound hδ0 hδ1 hb h2
          (Finset.mem_filter.mp hk_ks).2.1
          (Finset.mem_range.mp (Finset.mem_filter.mp hk_ks).1)
          (Finset.mem_filter.mp hk_ks).2.2
          hr hx₀_pos (Finset.mem_filter.mp hk).2)
      hm_gt_4Chi
  calc (μ.toOuterMeasure { loc | ¬ HasValidDistinctPlacement b loc }).toReal
      ≤ ∑ k ∈ ks, term k := hunion_k
    _ ≤ (∑ k ∈ ks₁, term k) + (∑ k ∈ ks₂, term k) + (∑ k ∈ ks₃, term k) + (∑ k ∈ ks₄, term k) :=
        hsplit
    _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ + (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ +
          (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ + (1 / 4 : ℝ) * ((m : ℝ) ^ b)⁻¹ := by
        linarith [hpiece1, hpiece2, hpiece3, hpiece4]
    _ = ((m : ℝ) ^ b)⁻¹ := by ring

/-- **Big-`O` form of Blocked Cuckoo Hashing Failure Probability (`main.tex:96, 185`)**:
for any `0 < δ ≤ 1 / 2` and `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, there exists a constant `C > 0`
(depending on `b, δ`) such that for all `m ≥ 2` and `r ≤ (1 - δ) * b * m`, the failure
probability is at most `C * ((b * m) ^ b)⁻¹`. -/
theorem blockedCuckoo_failProb_bigO {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {b : ℕ} (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (hm : 2 ≤ m) → ∀ r : ℕ,
      (r : ℝ) ≤ (1 - δ) * (b : ℝ) * (m : ℝ) →
      have : Nonempty (DistinctPair m) := nonempty_distinctPair hm
      ((Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)).toOuterMeasure
        { loc | ¬ HasValidDistinctPlacement b loc }).toReal ≤
        C * (((b : ℝ) * (m : ℝ)) ^ b)⁻¹ := by
  have hb4 : 4 ≤ b := block_size_ge_four hδ0 hδ1 hb
  obtain ⟨m₀, hm₀2, hm₀⟩ := blockedCuckoo_failProb_le_pow_neg hδ0 hδ1 hb
  refine ⟨((b : ℝ) * (m₀ : ℝ)) ^ b, by positivity, ?_⟩
  intro m hm r hr hDpos
  by_cases hbig : m₀ ≤ m
  · have h1 := hm₀ m hbig r hr hm
    have hbm : (((b : ℝ) * (m : ℝ)) ^ b)⁻¹ = ((b : ℝ) ^ b)⁻¹ * ((m : ℝ) ^ b)⁻¹ := by
      rw [mul_pow, mul_inv]
    rw [hbm]
    have hmul : ((m : ℝ) ^ b)⁻¹ ≤
        ((b : ℝ) * (m₀ : ℝ)) ^ b * (((b : ℝ) ^ b)⁻¹ * ((m : ℝ) ^ b)⁻¹) := by
      rw [mul_pow]
      have hcancel : (b : ℝ) ^ b * (m₀ : ℝ) ^ b * (((b : ℝ) ^ b)⁻¹ * ((m : ℝ) ^ b)⁻¹) =
          (m₀ : ℝ) ^ b * ((m : ℝ) ^ b)⁻¹ := by
        field_simp [(by positivity : (b : ℝ) ^ b ≠ 0)]
      rw [hcancel]
      have h1m₀ : (1 : ℝ) ≤ (m₀ : ℝ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m₀))
      nlinarith [(by positivity : 0 ≤ ((m : ℝ) ^ b)⁻¹)]
    exact h1.trans hmul
  · push Not at hbig
    have hle1 :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m)).toOuterMeasure
          { loc | ¬ HasValidDistinctPlacement b loc }).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (Cslib.Probability.PMF.toOuterMeasure_le_one
          (Cslib.Probability.PMF.uniformOfFintype (Fin r → DistinctPair m))
          { loc | ¬ HasValidDistinctPlacement b loc })
      rwa [ENNReal.toReal_one] at this
    have hge1 : 1 ≤ ((b : ℝ) * (m₀ : ℝ)) ^ b * (((b : ℝ) * (m : ℝ)) ^ b)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hbig.le) (by positivity)) b
    exact hle1.trans hge1

end Papers.arxiv_1604_06067
