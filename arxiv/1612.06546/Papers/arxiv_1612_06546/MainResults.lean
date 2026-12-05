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
public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Computability.Communication.Operations
import Papers.arxiv_1612_06546.QuantumProtocols
import Papers.arxiv_1612_06546.CommunicationLemmas
import Papers.arxiv_1612_06546.CubeAnticoncentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Main Lower Bounds and Corollaries (Sections 1 and 3)

This module proves the headline classical lower bounds of Montanaro's paper, together with
unconditional non-degenerate non-vacuity witnesses for every headline predicate:

- `dfs_comm_lower_bound` / `dfs_transcript_comm_lower_bound` (**Theorem `thm:main`**,
  `commcomp-v7.tex:120-124, 330-357`): there exist universal constants `ε, γ > 0` such that for all
  sufficiently large `n`, any two-way public-coin classical protocol solving Distributed Fourier
  Sampling on `n` qubits with `ℓ₁` inaccuracy `ε` communicates at least `γ * 2^n` bits.
- `dqs_comm_lower_bound` (**Distributed Quantum Sampling lower bound**, `commcomp-v7.tex:125-133`):
  the same `Ω(2^n)` classical communication lower bound holds for Distributed Quantum Sampling on
  `n` qubits.
- `rand_query_fourier_sampling_lower_bound` (**Corollary `cor:query`**, `commcomp-v7.tex:160-165`):
  any randomized classical query algorithm solving Fourier Sampling on `n` qubits with inaccuracy
  `ε` makes at least `γ * 2^n` queries (including a companion theorem for
  `Cslib.RandomizedDecisionTree`).
- `ddfs_comm_lower_bound` (**Corollary `cor:ddfs`**, `commcomp-v7.tex:203-209`): any two-way
  public-coin classical protocol solving Doubly Distributed Fourier Sampling on `n` qubits with
  inaccuracy `ε` communicates at least `γ * 2^n` bits (giving an `0` vs. `Ω(2^n)` entanglement
  separation via `ddfs_quantum_xor_dist`).
- Non-degenerate non-vacuity witnesses (`exists_solvesDFS_nondegenerate`,
  `exists_solvesDQS_nondegenerate`, `exists_solvesDDFS_nondegenerate`,
  `exists_solvesFourierSampling_nondegenerate`, `exists_solvesFourierSamplingDet_nondegenerate`)
  inhabiting every headline predicate on intended-domain parameters (`n ≥ 1`, arbitrary `ε > 0`).
-/

open Matrix Cslib Cslib.Communication

public section

namespace Papers.arxiv_1612_06546

/-! ### Theorem `thm:main`: `Ω(2^n)` classical communication lower bound for DFS and DQS -/

/-- Helper: `2 ^ k ≥ k ^ 2 / 2` for all `k : ℕ`, used to absorb `2^{-c'}` into `1 / (16 N)`. -/
private theorem sq_le_two_mul_two_pow (k : ℕ) : (k : ℝ) ^ 2 ≤ 2 * (2 ^ k : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hsq : ((k + 3 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) k]
      have hpow : (2 ^ (k + 3 + 1) : ℝ) = 2 * (2 ^ (k + 3) : ℝ) := by rw [pow_succ]; ring
      rw [hpow]
      linarith only [ih, hsq]

private theorem solvesDFS_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) {ε : ℝ}
    {μ : PublicCoin (BooleanFunction n₂) (BooleanFunction n₂) (BooleanFunction n₂ → BitString n₂)}
    (hsol : SolvesDFS n₂ ε μ) :
    SolvesDFS n₁ ε (h ▸ μ) := by
  subst h; exact hsol

private theorem depth_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {μ : PublicCoin (BooleanFunction n₂) (BooleanFunction n₂) (BooleanFunction n₂ → BitString n₂)} :
    (h ▸ μ : PublicCoin (BooleanFunction n₁) (BooleanFunction n₁)
      (BooleanFunction n₁ → BitString n₁)).depth = μ.depth := by
  subst h; rfl

/-- Numerical contradiction closing the `b = 10, s = 2` calculation in `dfs_comm_lower_bound`. -/
private theorem dfs_final_arith {β : ℝ} (hβ_ge : 98 / 100 ≤ β) (hβ_le : β ≤ 1)
    (hmul : 1 + 10 * β - 1 / 10 ≤
      1 / 4 + (3 / 4 : ℝ) *
        (Real.exp 2 * (1 + 1 / 10) + Real.exp (-2) * (1 + 40 * β + 1 / 10))) : False := by
  have he2_lt : Real.exp 2 < 7.4 := by
    have h1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith only [h1, Real.exp_pos 1]
  have hem2_lt : Real.exp (-2) < 0.137 := by
    have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2 : (7.3441 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      nlinarith only [h1]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith only [h2]
  have h1 : Real.exp 2 * (1 + 1 / 10) < 7.4 * (1 + 1 / 10) := by nlinarith only [he2_lt]
  have h2 : Real.exp (-2) * (1 + 40 * β + 1 / 10) < 0.137 * (1 + 40 * 1 + 1 / 10) := by
    nlinarith only [hem2_lt, hβ_ge, hβ_le, Real.exp_pos (-2)]
  linarith only [hmul, hβ_ge, h1, h2]

/-- **Theorem `thm:main`** (`commcomp-v7.tex:120-124, 330-357`):
there exist universal constants `ε, γ > 0` and a threshold `n₀ : ℕ` such that for all `n ≥ n₀`,
any two-way public-coin classical communication protocol (with Bob-local output) solving Distributed
Fourier Sampling on `n` qubits with `ℓ₁` inaccuracy `ε` communicates at least `γ * 2^n` bits. -/
theorem dfs_comm_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : PublicCoin (BooleanFunction n) (BooleanFunction n)
        (BooleanFunction n → BitString n)),
        SolvesDFS n ε μ → ∀ c : ℕ, μ.depth ≤ c → γ * (2 ^ n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨δ, hδ_pos, N₀, h10_le, htech⟩ := lem_tech (b := 10) (by norm_num)
  let ε : ℝ := (2000 * Real.exp 40)⁻¹
  have hε_pos : 0 < ε := by positivity
  let γ : ℝ := δ / 8
  have hγ_pos : 0 < γ := by positivity
  -- Choose `n₀` so that `N = 2 ^ (n - 1)` satisfies all asymptotic inequalities simultaneously.
  let M_req : ℕ := max (max N₀ 1)
    (max (Nat.ceil (400000 : ℝ))
      (max (Nat.ceil (8 / δ + 1)) (Nat.ceil (512 / δ ^ 2 + 1))))
  let n₀ : ℕ := M_req + 2
  refine ⟨ε, hε_pos, γ, hγ_pos, n₀, fun n hn μ hsol c hc => ?_⟩
  by_contra hlt
  push Not at hlt
  set m : ℕ := n - 1
  have hm_ge1 : 1 ≤ m := by omega
  have hn_eq : m + 1 = n := by omega
  set N : ℕ := 2 ^ m
  have hN_ge_m : m ≤ N := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have hM_le_m : M_req ≤ m := by omega
  have hM_le_N : M_req ≤ N := hM_le_m.trans hN_ge_m
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hM_le_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hM_le_N
    exact_mod_cast (by omega : 0 < N)
  have h2n_eq : (2 ^ n : ℝ) = 2 * (N : ℝ) := by
    rw [← hn_eq, pow_succ]
    simp [N]
    ring
  -- Transport `μ` from `n` to `m + 1`.
  let μ' : PublicCoin (BooleanFunction (m + 1)) (BooleanFunction (m + 1))
      (BooleanFunction (m + 1) → BitString (m + 1)) := hn_eq ▸ μ
  have hsol' : SolvesDFS (m + 1) ε μ' := solvesDFS_cast hn_eq hsol
  have hc' : μ'.depth ≤ c := by rw [depth_cast hn_eq]; exact hc
  -- Check `√(10 / N) ≤ 1 / 200` (from `N ≥ 400000`).
  have hN_400k : (400000 : ℝ) ≤ (N : ℝ) := by
    have h1 : (400000 : ℝ) ≤ (Nat.ceil (400000 : ℝ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (400000 : ℝ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_N
    linarith only [h1, h2]
  have hp_small : Real.sqrt (10 / (2 ^ m : ℝ)) ≤ 1 / 200 := by
    have hdiv : 10 / (2 ^ m : ℝ) ≤ (1 / 200 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (2 ^ m : ℝ) = (N : ℝ) := by simp [N]
      linarith only [hN_400k, hcast]
    calc
      Real.sqrt (10 / (2 ^ m : ℝ)) ≤ Real.sqrt ((1 / 200 : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 1 / 200 := Real.sqrt_sq (by norm_num)
  -- Apply Lemma `lem:prototoaccprob` with `b = 10`.
  obtain ⟨ν, hν_depth, hneg, hzero, hpos⟩ :=
    dfs_to_two_outcome_expectations hm_ge1 (b := 10) (by norm_num) hp_small hsol' hc'
  -- Set effective communication budget `c' = ⌊(δ / 2) * N⌋ ≥ c` so both `2 c' ≤ δ N` and
  -- `2^{-c'} ≤ 1 / (16 N)` hold even if `c` itself is very small.
  let c' : ℕ := Nat.floor ((δ / 2) * (N : ℝ))
  have hc_le_c' : c ≤ c' := by
    have h1 : (c : ℝ) < (δ / 4) * (N : ℝ) := by
      have hγN : γ * (2 ^ n : ℝ) = (δ / 4) * (N : ℝ) := by
        dsimp only [γ]; rw [h2n_eq]; ring
      linarith only [hlt, hγN]
    have hN_δ : 8 / δ + 1 ≤ (N : ℝ) := by
      have h1' : 8 / δ + 1 ≤ (Nat.ceil (8 / δ + 1) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (8 / δ + 1) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          hM_le_N
      linarith only [h1', h2']
    have hδN : 4 ≤ (δ / 2) * (N : ℝ) := by
      have hle := (div_le_iff₀ hδ_pos).mp (show 8 / δ ≤ (N : ℝ) by linarith only [hN_δ])
      linarith only [hle]
    have hfloor : (δ / 2) * (N : ℝ) - 1 < (c' : ℝ) := Nat.sub_one_lt_floor _
    have hc_lt_c' : (c : ℝ) < (c' : ℝ) := by linarith only [h1, hδN, hfloor]
    exact_mod_cast hc_lt_c'.le
  have hν_depth' : ν.depth ≤ c' := hν_depth.trans (by exact_mod_cast hc_le_c')
  -- Apply Lemma `lem:proto` to `ν` with budget `c'`.
  obtain ⟨ρ, hρ_nonneg, hproto⟩ := proto_rectangle_characterization ν c' hν_depth'
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set p : ℝ := Real.sqrt (10 / (N : ℝ))
  have hp_nonneg : 0 ≤ p := Real.sqrt_nonneg _
  have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
  have hpm : -p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [hp_le], by linarith only [hp_nonneg]⟩
  have hpp : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [hp_nonneg], by linarith only [hp_le]⟩
  obtain ⟨_, η, _, hη_lt, hsplit0⟩ := hproto (xiDist N 0 h0_mem)
  obtain ⟨hsum_neg, _⟩ := hproto (xiDist N (-p) hpm)
  obtain ⟨hsum_pos, _⟩ := hproto (xiDist N p hpp)
  -- For every large rectangle (`rectProb ≥ 2^{-2c'}`), `xiRectProb ≥ 2^{-δ N}` so `lem_tech`
  -- applies with `s = 2`.
  have hlarge_tech (R : Finset (BitString N) × Finset (BitString N))
      (hR : ((2 ^ (2 * c') : ℝ))⁻¹ ≤ rectProb (xiDist N 0 h0_mem) R) :
      rectProb (xiDist N 0 h0_mem) R ≤
        (3 / 4 : ℝ) * (Real.exp 2 * rectProb (xiDist N (-p) hpm) R +
          Real.exp (-2) * rectProb (xiDist N p hpp) R) := by
    have h2c' : (2 * c' : ℝ) ≤ δ * (N : ℝ) := by
      have hfl : (c' : ℝ) ≤ (δ / 2) * (N : ℝ) := Nat.floor_le (by positivity)
      linarith only [hfl]
    have hpow_le : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ ((2 ^ (2 * c') : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * c'), ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h2c'])
    have hxi0 : (2 : ℝ) ^ (-δ * (N : ℝ)) ≤ xiRectProb 0 h0_mem R.1 R.2 := by
      rw [← rectProb_xiDist]
      exact hpow_le.trans hR
    have ht := htech N hN_ge_N₀ R.1 R.2 hxi0 2
    rw [rectProb_xiDist, rectProb_xiDist, rectProb_xiDist]
    dsimp only [p] at *
    linarith only [ht]
  -- Upper-bound `p₀ := bobAcceptProb ν (xiDist N 0)` via `hsplit0`, `hlarge_tech`, `hsum_neg`,
  -- `hsum_pos`.
  have hp0_upper :
      bobAcceptProb ν (xiDist N 0 h0_mem) ≤
        ((2 ^ c' : ℝ))⁻¹ +
          (3 / 4 : ℝ) * (Real.exp 2 * bobAcceptProb ν (xiDist N (-p) hpm) +
            Real.exp (-2) * bobAcceptProb ν (xiDist N p hpp)) := by
    have hsum_le :
        ∑ R : Finset (BitString N) × Finset (BitString N) with
            ((2 ^ (2 * c') : ℝ))⁻¹ ≤ rectProb (xiDist N 0 h0_mem) R,
          ρ R * rectProb (xiDist N 0 h0_mem) R ≤
          (3 / 4 : ℝ) * (Real.exp 2 * bobAcceptProb ν (xiDist N (-p) hpm) +
            Real.exp (-2) * bobAcceptProb ν (xiDist N p hpp)) := by
      calc
        ∑ R with ((2 ^ (2 * c') : ℝ))⁻¹ ≤ rectProb (xiDist N 0 h0_mem) R,
            ρ R * rectProb (xiDist N 0 h0_mem) R
            ≤ ∑ R with ((2 ^ (2 * c') : ℝ))⁻¹ ≤ rectProb (xiDist N 0 h0_mem) R,
                ρ R * ((3 / 4 : ℝ) * (Real.exp 2 * rectProb (xiDist N (-p) hpm) R +
                  Real.exp (-2) * rectProb (xiDist N p hpp) R)) :=
              Finset.sum_le_sum fun R hR =>
                mul_le_mul_of_nonneg_left (hlarge_tech R (Finset.mem_filter.mp hR).2) (hρ_nonneg R)
        _ ≤ ∑ R : Finset (BitString N) × Finset (BitString N),
              ρ R * ((3 / 4 : ℝ) * (Real.exp 2 * rectProb (xiDist N (-p) hpm) R +
                Real.exp (-2) * rectProb (xiDist N p hpp) R)) :=
              Finset.sum_le_univ_sum_of_nonneg fun R =>
                mul_nonneg (hρ_nonneg R) (mul_nonneg (by norm_num)
                  (add_nonneg (mul_nonneg (Real.exp_pos _).le (rectProb_nonneg _ _))
                    (mul_nonneg (Real.exp_pos _).le (rectProb_nonneg _ _))))
        _ = (3 / 4 : ℝ) *
              (Real.exp 2 * ∑ R, ρ R * rectProb (xiDist N (-p) hpm) R +
                Real.exp (-2) * ∑ R, ρ R * rectProb (xiDist N p hpp) R) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun R _ => by ring
        _ = (3 / 4 : ℝ) * (Real.exp 2 * bobAcceptProb ν (xiDist N (-p) hpm) +
              Real.exp (-2) * bobAcceptProb ν (xiDist N p hpp)) := by
              rw [hsum_neg, hsum_pos]
    linarith only [hsplit0, hη_lt, hsum_le]
  -- Bound `((2 ^ c' : ℝ))⁻¹ ≤ 1 / (16 * N)`.
  have h2c'_inv : ((2 ^ c' : ℝ))⁻¹ ≤ 1 / (16 * (N : ℝ)) := by
    have hN_δ2 : 512 / δ ^ 2 + 1 ≤ (N : ℝ) := by
      have h1' : 512 / δ ^ 2 + 1 ≤ (Nat.ceil (512 / δ ^ 2 + 1) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (512 / δ ^ 2 + 1) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          hM_le_N
      linarith only [h1', h2']
    have hN_δ1 : 8 / δ + 1 ≤ (N : ℝ) := by
      have h1' : 8 / δ + 1 ≤ (Nat.ceil (8 / δ + 1) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (8 / δ + 1) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          hM_le_N
      linarith only [h1', h2']
    have hc'_ge : (δ / 4) * (N : ℝ) ≤ (c' : ℝ) := by
      have hfl : (δ / 2) * (N : ℝ) - 1 < (c' : ℝ) := Nat.sub_one_lt_floor _
      have h1 : 1 ≤ (δ / 4) * (N : ℝ) := by
        have hle := (div_le_iff₀ hδ_pos).mp (show 8 / δ ≤ (N : ℝ) by linarith only [hN_δ1])
        linarith only [hle]
      linarith only [hfl, h1]
    have h2pow_ge : 16 * (N : ℝ) ≤ (2 ^ c' : ℝ) := by
      have hsq := sq_le_two_mul_two_pow c'
      have h1 : ((δ / 4) * (N : ℝ)) ^ 2 ≤ (c' : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hc'_ge 2
      have h2 : 32 * (N : ℝ) ≤ ((δ / 4) * (N : ℝ)) ^ 2 := by
        have h3 : 512 ≤ δ ^ 2 * (N : ℝ) := by
          have hle := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp
            (show 512 / δ ^ 2 ≤ (N : ℝ) by linarith only [hN_δ2])
          linarith only [hle]
        have h4 : 32 * (N : ℝ) ≤ (δ ^ 2 / 16) * (N : ℝ) ^ 2 := by nlinarith only [h3, hN_pos]
        have h5 : ((δ / 4) * (N : ℝ)) ^ 2 = (δ ^ 2 / 16) * (N : ℝ) ^ 2 := by ring
        linarith only [h4, h5]
      linarith only [hsq, h1, h2]
    rw [one_div]
    exact inv_anti₀ (by positivity) h2pow_ge
  -- Numerical bounds for `b = 10, s = 2`: `β ∈ [0.98, 1]`, `ε' = 1 / 10`.
  set β : ℝ := (1 - 1 / (N : ℝ)) / (1 + p) ^ 2
  set ε' : ℝ := 200 * Real.exp (4 * 10) * ε
  have hε'_eq : ε' = 1 / 10 := by
    dsimp only [ε', ε]
    have h40 : (4 * 10 : ℝ) = 40 := by norm_num
    rw [h40]
    field_simp [(Real.exp_pos 40).ne']
    norm_num
  have hβ_le : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one (by positivity)]
    have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
    nlinarith only [h1, hp_nonneg]
  have hβ_ge : 98 / 100 ≤ β := by
    dsimp only [β]
    rw [le_div_iff₀ (by positivity)]
    have hinv : 1 / (N : ℝ) ≤ 1 / 400000 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      linarith only [hN_400k]
    nlinarith only [hinv, hp_le, hp_nonneg]
  -- Multiply the contradiction inequality by `4 * N > 0`.
  have hzero_lo : (1 + 10 * β - ε') / (4 * (N : ℝ)) ≤ bobAcceptProb ν (xiDist N 0 h0_mem) := by
    have h := (abs_le.mp hzero).1
    have hring : (1 + 10 * β - ε') / (4 * (N : ℝ)) =
        (1 + 10 * β) / (4 * (N : ℝ)) - ε' / (4 * (N : ℝ)) := by ring
    linarith only [h, hring]
  have hneg_hi : bobAcceptProb ν (xiDist N (-p) hpm) ≤ (1 + ε') / (4 * (N : ℝ)) := by
    have h := (abs_le.mp hneg).2
    have hring : (1 + ε') / (4 * (N : ℝ)) = 1 / (4 * (N : ℝ)) + ε' / (4 * (N : ℝ)) := by ring
    linarith only [h, hring]
  have hpos_hi : bobAcceptProb ν (xiDist N p hpp) ≤ (1 + 40 * β + ε') / (4 * (N : ℝ)) := by
    have h := (abs_le.mp hpos).2
    have h410 : (4 * 10 * β : ℝ) = 40 * β := by ring
    rw [h410] at h
    have hring : (1 + 40 * β + ε') / (4 * (N : ℝ)) =
        (1 + 40 * β) / (4 * (N : ℝ)) + ε' / (4 * (N : ℝ)) := by ring
    linarith only [h, hring]
  have hcomb :
      (1 + 10 * β - ε') / (4 * (N : ℝ)) ≤
        1 / (16 * (N : ℝ)) +
          (3 / 4 : ℝ) * (Real.exp 2 * ((1 + ε') / (4 * (N : ℝ))) +
            Real.exp (-2) * ((1 + 40 * β + ε') / (4 * (N : ℝ)))) := by
    calc
      (1 + 10 * β - ε') / (4 * (N : ℝ)) ≤ bobAcceptProb ν (xiDist N 0 h0_mem) := hzero_lo
      _ ≤ ((2 ^ c' : ℝ))⁻¹ +
            (3 / 4 : ℝ) * (Real.exp 2 * bobAcceptProb ν (xiDist N (-p) hpm) +
              Real.exp (-2) * bobAcceptProb ν (xiDist N p hpp)) := hp0_upper
      _ ≤ 1 / (16 * (N : ℝ)) +
            (3 / 4 : ℝ) * (Real.exp 2 * ((1 + ε') / (4 * (N : ℝ))) +
              Real.exp (-2) * ((1 + 40 * β + ε') / (4 * (N : ℝ)))) := by gcongr
  have hmul4N := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
  have hlhs_simp : (4 * (N : ℝ)) * ((1 + 10 * β - ε') / (4 * (N : ℝ))) = 1 + 10 * β - ε' := by
    field_simp [hN_pos.ne']
  have hrhs_simp :
      (4 * (N : ℝ)) * (1 / (16 * (N : ℝ)) +
          (3 / 4 : ℝ) * (Real.exp 2 * ((1 + ε') / (4 * (N : ℝ))) +
            Real.exp (-2) * ((1 + 40 * β + ε') / (4 * (N : ℝ))))) =
        1 / 4 + (3 / 4 : ℝ) * (Real.exp 2 * (1 + ε') + Real.exp (-2) * (1 + 40 * β + ε')) := by
    field_simp [hN_pos.ne']
    ring
  rw [hlhs_simp, hrhs_simp, hε'_eq] at hmul4N
  exact dfs_final_arith hβ_ge hβ_le hmul4N

/-- **Theorem `thm:main` (transcript-output version)** (`commcomp-v7.tex:120-124`). -/
theorem dfs_transcript_comm_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : PublicCoin (BooleanFunction n) (BooleanFunction n) (BitString n)),
        SolvesDFSTranscript n ε μ → ∀ c : ℕ, μ.depth ≤ c → γ * (2 ^ n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨ε, hε, γ, hγ, n₀, hmain⟩ := dfs_comm_lower_bound
  refine ⟨ε, hε, γ, hγ, n₀, fun n hn μ hsol c hc => ?_⟩
  exact hmain n hn (embedTranscriptProtocol μ) hsol.toSolvesDFS c
    ((depth_embedTranscriptProtocol_le μ).trans hc)

/-- **Distributed Quantum Sampling `Ω(2^n)` classical communication lower bound**
(`commcomp-v7.tex:125-133`): any two-way public-coin classical protocol solving Distributed Quantum
Sampling on `n` qubits with `ℓ₁` inaccuracy `ε` communicates at least `γ * 2^n` bits. -/
theorem dqs_comm_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : PublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
        (Cslib.Quantum.POVM (BitString n) (BitString n))
        (Cslib.Quantum.POVM (BitString n) (BitString n) → BitString n)),
        SolvesDQS n ε μ → ∀ c : ℕ, μ.depth ≤ c → γ * (2 ^ n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨ε, hε, γ, hγ, n₀, hmain⟩ := dfs_comm_lower_bound
  refine ⟨ε, hε, γ, hγ, n₀, fun n hn μ hsol c hc => ?_⟩
  obtain ⟨ν, hν_depth, hν_sol⟩ := dfs_of_dqs hsol
  exact hmain n hn ν hν_sol c (hν_depth.trans hc)

/-! ### Corollary `cor:query`: `Ω(2^n)` randomized query complexity of Fourier Sampling -/

/-- Simulate a deterministic decision tree `t` on `x ↦ xor (f x) (g x)` using a two-way
communication protocol: each query `x` takes 2 bits (Alice sends `f x`, Bob sends `g x`). -/
def simDecisionTree {n : ℕ} {β : Type*} :
    DecisionTree (BitString n) β → Protocol (BooleanFunction n) (BooleanFunction n) β
  | .leaf b => .output b
  | .node x t₀ t₁ =>
    .alice (fun f => f x)
      (.bob (fun g => g x) (simDecisionTree t₀) (simDecisionTree t₁))
      (.bob (fun g => g x) (simDecisionTree t₁) (simDecisionTree t₀))

/-- `simDecisionTree t` computes `t.eval (fun x => xor (f x) (g x))`. -/
theorem simDecisionTree_run {n : ℕ} {β : Type*} (t : DecisionTree (BitString n) β)
    (f g : BooleanFunction n) :
    (simDecisionTree t).run f g = t.eval (fun x => xor (f x) (g x)) := by
  induction t with
  | leaf b => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [simDecisionTree, Protocol.run, DecisionTree.eval]
    cases hf : f x <;> cases hg : g x <;> simp [ih₀, ih₁]

/-- `simDecisionTree t` communicates at most `2 * t.depth` bits. -/
theorem simDecisionTree_depth_le {n : ℕ} {β : Type*} (t : DecisionTree (BitString n) β) :
    (simDecisionTree t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf b => simp [simDecisionTree, DecisionTree.depth]
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [simDecisionTree, Protocol.depth, DecisionTree.depth_node]
    omega

/-- **Corollary `cor:query`** (`commcomp-v7.tex:160-165`):
there exist universal constants `ε, γ > 0` and a threshold `n₀ : ℕ` such that for all `n ≥ n₀`,
any randomized classical query algorithm solving Fourier Sampling on `n` qubits with `ℓ₁`
inaccuracy `ε` must make at least `γ * 2^n` queries. -/
theorem rand_query_fourier_sampling_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : RandQuerySampler (BitString n) (BitString n)),
        SolvesFourierSampling n ε μ → ∀ q : ℕ, μ.depth ≤ q → γ * (2 ^ n : ℝ) ≤ (q : ℝ) := by
  obtain ⟨ε, hε, γ, hγ, n₀, hmain⟩ := dfs_transcript_comm_lower_bound
  refine ⟨ε, hε, γ / 2, by positivity, n₀, fun n hn μ hsol q hq => ?_⟩
  let ν : PublicCoin (BooleanFunction n) (BooleanFunction n) (BitString n) :=
    μ.map simDecisionTree
  have hν_depth : ν.depth ≤ (2 * q : ℕ) := by
    rw [PublicCoin.depth_le_iff]
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have ht_le : (t.depth : ℕ∞) ≤ q := by
      have h1 : (t.depth : ℕ∞) ≤ μ.depth := by
        rw [RandQuerySampler.depth_eq_maxCost]
        exact Cslib.Probability.PMF.le_maxCost ht
      exact h1.trans hq
    have ht_nat : t.depth ≤ q := by exact_mod_cast ht_le
    exact_mod_cast (simDecisionTree_depth_le t).trans (Nat.mul_le_mul_left 2 ht_nat)
  have hν_sol : SolvesDFSTranscript n ε ν := by
    intro f g
    have hdist : transcriptOutputDist ν f g = μ.outputDist (fun x => xor (f x) (g x)) := by
      rw [transcriptOutputDist_eq_map, RandQuerySampler.outputDist_eq_map, PMF.map_comp]
      congr 1
      funext t
      exact simDecisionTree_run t f g
    rw [hdist, dfsDist_eq_fourierSamplingDist]
    exact hsol (fun x => xor (f x) (g x))
  have hbound := hmain n hn ν hν_sol (2 * q) hν_depth
  push_cast at hbound
  linarith

/-- Companion statement of Corollary `cor:query` phrased directly on
`Cslib.RandomizedDecisionTree`. -/
theorem cslib_randomizedDecisionTree_fourier_sampling_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : Cslib.RandomizedDecisionTree (BitString n) (BitString n)),
        (∀ h : BooleanFunction n,
          l1Dist ((Cslib.Probability.PMF.ofStdSimplex μ).map fun t => t.eval h)
            (fourierSamplingDist n h) ≤ ε) →
        γ * (2 ^ n : ℝ) ≤ (μ.depth : ℝ) := by
  obtain ⟨ε, hε, γ, hγ, n₀, hmain⟩ := rand_query_fourier_sampling_lower_bound
  refine ⟨ε, hε, γ, hγ, n₀, fun n hn μ hsol => ?_⟩
  let ν : RandQuerySampler (BitString n) (BitString n) :=
    Cslib.Probability.PMF.ofStdSimplex μ
  have hν_sol : SolvesFourierSampling n ε ν := fun h => by
    simpa only [RandQuerySampler.outputDist_eq_map] using hsol h
  have hν_depth : ν.depth ≤ (μ.depth : ℕ) := by
    rw [RandQuerySampler.depth_eq_maxCost, Cslib.Probability.PMF.maxCost_le_iff]
    intro t ht
    have hmem : t ∈ μ.weights.support := by
      by_contra hnot
      rw [PMF.mem_support_iff] at ht
      apply ht
      rw [show ν t = ENNReal.ofReal (μ.weights t) from rfl,
        Finsupp.notMem_support_iff.mp hnot, ENNReal.ofReal_zero]
    exact_mod_cast Cslib.RandomizedDecisionTree.depth_le_depth hmem
  exact hmain n hn ν hν_sol μ.depth hν_depth

/-! ### Corollary `cor:ddfs`: `Ω(2^n)` classical communication lower bound for DDFS -/

/-- Data-processing inequality for `ℓ₁` distance between PMFs on finite types:
`l1Dist (p.map h) (q.map h) ≤ l1Dist p q`. -/
theorem l1Dist_map_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (h : α → β) :
    l1Dist (p.map h) (q.map h) ≤ l1Dist p q := by
  classical
  rw [l1Dist_eq_sum, l1Dist_eq_sum]
  have hfiber (b : β) :
      |(p.map h b).toReal - (q.map h b).toReal| ≤
        ∑ a ∈ Finset.univ.filter (fun a => h a = b), |(p a).toReal - (q a).toReal| := by
    have hp : (p.map h b).toReal = ∑ a ∈ Finset.univ.filter (fun a => h a = b), (p a).toReal := by
      rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : h a = b
      · simp [hab]
      · have hba : b ≠ h a := Ne.symm hab
        simp [hab, hba]
    have hq : (q.map h b).toReal = ∑ a ∈ Finset.univ.filter (fun a => h a = b), (q a).toReal := by
      rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : h a = b
      · simp [hab]
      · have hba : b ≠ h a := Ne.symm hab
        simp [hab, hba]
    rw [hp, hq, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    ∑ b : β, |(p.map h b).toReal - (q.map h b).toReal|
        ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => h a = b), |(p a).toReal - (q a).toReal| :=
          Finset.sum_le_sum fun b _ => hfiber b
    _ = ∑ a : α, |(p a).toReal - (q a).toReal| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Alice sends a `k`-bit string `s x` bit-by-bit to Bob, then outputs `cont (s x)`. -/
def sendBitString {X Y β : Type*} :
    ∀ k : ℕ, (X → BitString k) → (BitString k → β) → Protocol X Y β
  | 0, _, cont => .output (cont Fin.elim0)
  | k + 1, s, cont =>
    .alice (fun x => s x 0)
      (sendBitString k (fun x i => s x i.succ) fun r => cont (Fin.cons false r))
      (sendBitString k (fun x i => s x i.succ) fun r => cont (Fin.cons true r))

/-- Running `sendBitString k s cont` produces `cont (s x)`. -/
theorem sendBitString_run {X Y β : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (cont : BitString k → β) (x : X) (y : Y),
      (sendBitString k s cont).run x y = cont (s x)
  | 0, s, cont, x, _ => by
      simp only [sendBitString, Protocol.run]
      congr 1
      funext i; exact Fin.elim0 i
  | k + 1, s, cont, x, y => by
      simp only [sendBitString, Protocol.run]
      cases h0 : s x 0
      · simp only [Bool.cond_false]
        rw [sendBitString_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · simp only [Bool.cond_true]
        rw [sendBitString_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp

/-- Sending a `k`-bit string communicates at most `k` bits. -/
theorem sendBitString_depth_le {X Y β : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (cont : BitString k → β),
      (sendBitString (Y := Y) k s cont).depth ≤ k
  | 0, _, _ => by simp [sendBitString]
  | k + 1, s, cont => by
      simp only [sendBitString, Protocol.depth]
      have h0 := sendBitString_depth_le (Y := Y) k (fun x i => s x i.succ)
        fun r => cont (Fin.cons false r)
      have h1 := sendBitString_depth_le (Y := Y) k (fun x i => s x i.succ)
        fun r => cont (Fin.cons true r)
      omega

/-- Append Alice sending her `n`-bit output to Bob at every leaf of a DDFS protocol, so Bob
outputs `s ⊕ t`. -/
def ddfsProtoToDFS {X Y : Type*} {n : ℕ} :
    Protocol X Y ((X → BitString n) × (Y → BitString n)) → Protocol X Y (Y → BitString n)
  | .output out => sendBitString n out.1 fun s y i => xor (s i) (out.2 y i)
  | .alice f p₀ p₁ => .alice f (ddfsProtoToDFS p₀) (ddfsProtoToDFS p₁)
  | .bob g p₀ p₁ => .bob g (ddfsProtoToDFS p₀) (ddfsProtoToDFS p₁)

private theorem ddfsProtoToDFS_run {X Y : Type*} {n : ℕ}
    (p : Protocol X Y ((X → BitString n) × (Y → BitString n))) (x : X) (y : Y) :
    (ddfsProtoToDFS p).run x y y = fun i => xor ((p.run x y).1 x i) ((p.run x y).2 y i) := by
  induction p with
  | output out =>
    simp only [ddfsProtoToDFS, Protocol.run]
    rw [sendBitString_run]
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [ddfsProtoToDFS, Protocol.run]
    cases f x <;> simp [ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [ddfsProtoToDFS, Protocol.run]
    cases g y <;> simp [ih₀, ih₁]

private theorem ddfsProtoToDFS_depth_le {X Y : Type*} {n : ℕ}
    (p : Protocol X Y ((X → BitString n) × (Y → BitString n))) :
    (ddfsProtoToDFS p).depth ≤ p.depth + n := by
  induction p with
  | output out =>
    simpa [ddfsProtoToDFS, Protocol.depth] using
      sendBitString_depth_le n out.1 (fun s y i => xor (s i) (out.2 y i))
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [ddfsProtoToDFS, Protocol.depth]
    omega
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [ddfsProtoToDFS, Protocol.depth]
    omega

/-- **Corollary `cor:ddfs`** (`commcomp-v7.tex:203-209`):
there exist universal constants `ε, γ > 0` and a threshold `n₀ : ℕ` such that for all `n ≥ n₀`,
any two-way public-coin classical communication protocol solving Doubly Distributed Fourier
Sampling on `n` qubits with `ℓ₁` inaccuracy `ε` must communicate at least `γ * 2^n` bits. -/
theorem ddfs_comm_lower_bound :
    ∃ ε > 0, ∃ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (μ : PublicCoin (BooleanFunction n) (BooleanFunction n)
        ((BooleanFunction n → BitString n) × (BooleanFunction n → BitString n))),
        SolvesDDFS n ε μ → ∀ c : ℕ, μ.depth ≤ c → γ * (2 ^ n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨ε, hε, γ, hγ, n₀, hmain⟩ := dfs_comm_lower_bound
  let n₁ : ℕ := max n₀ (Nat.ceil (4 / γ) + 2)
  refine ⟨ε, hε, γ / 2, by positivity, n₁, fun n hn μ hsol c hc => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  let ν : PublicCoin (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n) :=
    μ.map ddfsProtoToDFS
  have hν_depth : ν.depth ≤ (c + n : ℕ) := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hp_le : p.depth ≤ c := by
      exact_mod_cast (PublicCoin.depth_le_depth hp).trans hc
    exact_mod_cast (ddfsProtoToDFS_depth_le p).trans (Nat.add_le_add_right hp_le n)
  have hν_sol : SolvesDFS n ε ν := by
    intro f g
    obtain ⟨q, hq_target, hq_dist⟩ := hsol f g
    have hbob : bobOutputDist ν f g =
        (localPairOutputDist μ f g).map (fun st => fun i => xor (st.1 i) (st.2 i)) := by
      rw [bobOutputDist_eq_map, localPairOutputDist_eq_map, PMF.map_comp, PMF.map_comp]
      congr 1
      funext p
      exact ddfsProtoToDFS_run p f g
    rw [hbob, ← hq_target]
    exact (l1Dist_map_le (localPairOutputDist μ f g) q _).trans hq_dist
  have hbound := hmain n hn₀ ν hν_sol (c + n) hν_depth
  -- Absorb the `+ n` overhead into `(γ / 2) * 2^n` via `n² ≤ 2 * 2^n`.
  have hn_small : (n : ℝ) ≤ (γ / 2) * (2 ^ n : ℝ) := by
    have hsq := sq_le_two_mul_two_pow n
    have hn_ge : 4 / γ ≤ (n : ℝ) := by
      have h1 : 4 / γ ≤ (Nat.ceil (4 / γ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 / γ) : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith
    have h4 : 4 ≤ γ * (n : ℝ) := by linarith [(div_le_iff₀ hγ).mp hn_ge]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 ≤ n := by omega
      exact_mod_cast (by omega : 0 < n)
    nlinarith
  push_cast at hbound
  linarith

/-! ### Unconditional non-degenerate non-vacuity witnesses -/

/-- Build a deterministic decision tree querying every coordinate of `ι` (in list order) and
returning `f` applied to the full input string. -/
private def fullQueryTree {ι β : Type*} [DecidableEq ι] :
    List ι → (ι → Bool) → ((ι → Bool) → β) → DecisionTree ι β
  | [], acc, out => .leaf (out acc)
  | i :: rest, acc, out =>
    .node i
      (fullQueryTree rest (Function.update acc i false) out)
      (fullQueryTree rest (Function.update acc i true) out)

private theorem fullQueryTree_eval {ι β : Type*} [DecidableEq ι]
    (l : List ι) (acc h : ι → Bool) (out : (ι → Bool) → β)
    (hagree : ∀ j, j ∉ l → acc j = h j) :
    (fullQueryTree l acc out).eval h = out h := by
  induction l generalizing acc with
  | nil =>
    simp only [fullQueryTree, DecisionTree.eval]
    congr 1
    funext j
    exact hagree j (by simp)
  | cons i rest ih =>
    simp only [fullQueryTree, DecisionTree.eval]
    cases hi : h i
    · simp only [Bool.cond_false]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [Function.update_of_ne hji, hagree j (by simp [hji, hj])]
    · simp only [Bool.cond_true]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [Function.update_of_ne hji, hagree j (by simp [hji, hj])]

private theorem fullQueryTree_depth_le {ι β : Type*} [DecidableEq ι]
    (l : List ι) (acc : ι → Bool) (out : (ι → Bool) → β) :
    (fullQueryTree l acc out).depth ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [fullQueryTree]
  | cons i rest ih =>
    simp only [fullQueryTree, DecisionTree.depth_node, List.length_cons]
    have h0 := ih (Function.update acc i false)
    have h1 := ih (Function.update acc i true)
    omega

/-- Discrete inverse-CDF sampler mapping `k : Fin K` into a finite type `α` according to a PMF `q`,
approximating `q` within `ℓ₁` distance `2 * Fintype.card α / K`. -/
private noncomputable def approxSample {α : Type*} [Fintype α] [Nonempty α] (q : PMF α) (K : ℕ)
    (k : Fin K) : α := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let cdf : ℕ → ℝ := fun m =>
    ∑ j : Fin (Fintype.card α) with j.val < m, (q (e.symm j)).toReal
  have hnonempty : (Finset.univ.filter fun j : Fin (Fintype.card α) =>
      (k.val : ℝ) / (K : ℝ) < cdf (j.val + 1)).Nonempty := by
    have hcard : 0 < Fintype.card α := Fintype.card_pos
    refine ⟨⟨Fintype.card α - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hcdf1 : cdf (Fintype.card α - 1 + 1) = 1 := by
      have heq : Finset.univ.filter (fun j : Fin (Fintype.card α) =>
          j.val < Fintype.card α - 1 + 1) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := j.isLt; omega
      dsimp only [cdf]
      rw [heq, Equiv.sum_comp e.symm (fun a => (q a).toReal), Cslib.Probability.PMF.sum_toReal]
    rw [hcdf1, div_lt_one (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)]
    exact_mod_cast k.isLt
  exact e.symm ((Finset.univ.filter fun j : Fin (Fintype.card α) =>
    (k.val : ℝ) / (K : ℝ) < cdf (j.val + 1)).min' hnonempty)

/-- The `approxSample` distribution on `Fin K` approximates `q` in `ℓ₁` distance within
`2 * Fintype.card α / K`. -/
private theorem l1Dist_approxSample_le {α : Type*} [Fintype α] [Nonempty α] (q : PMF α)
    {K : ℕ} [NeZero K] :
    l1Dist ((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (approxSample q K)) q ≤
      2 * (Fintype.card α : ℝ) / (K : ℝ) := by
  classical
  have hK : 0 < K := NeZero.pos K
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let cdf : ℕ → ℝ := fun m =>
    ∑ j : Fin (Fintype.card α) with j.val < m, (q (e.symm j)).toReal
  have hcdf_mono : Monotone cdf := fun m₁ m₂ hm =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hm⟩)
      (fun _ _ _ => ENNReal.toReal_nonneg)
  have hcdf_step (j : Fin (Fintype.card α)) :
      cdf (j.val + 1) - cdf j.val = (q (e.symm j)).toReal := by
    dsimp only [cdf]
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < j.val + 1) =
        insert j (Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < j.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsub, Finset.sum_insert (by simp)]
    ring
  have hiff (a : α) (k : Fin K) :
      approxSample q K k = a ↔
        cdf (e a).val ≤ (k.val : ℝ) / (K : ℝ) ∧ (k.val : ℝ) / (K : ℝ) < cdf ((e a).val + 1) := by
    unfold approxSample
    dsimp only
    set S := Finset.univ.filter fun j : Fin (Fintype.card α) =>
      (k.val : ℝ) / (K : ℝ) < cdf (j.val + 1)
    have hS : S.Nonempty := by
      have hcard : 0 < Fintype.card α := Fintype.card_pos
      refine ⟨⟨Fintype.card α - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hcdf1 : cdf (Fintype.card α - 1 + 1) = 1 := by
        have heq : Finset.univ.filter (fun j : Fin (Fintype.card α) =>
            j.val < Fintype.card α - 1 + 1) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := j.isLt; omega
        dsimp only [cdf]
        rw [heq, Equiv.sum_comp e.symm (fun x => (q x).toReal), Cslib.Probability.PMF.sum_toReal]
      rw [hcdf1, div_lt_one (by exact_mod_cast hK)]
      exact_mod_cast k.isLt
    change e.symm (S.min' hS) = a ↔ _
    rw [Equiv.symm_apply_eq]
    constructor
    · intro hmin
      have hmem : e a ∈ S := hmin ▸ Finset.min'_mem S hS
      refine ⟨?_, (Finset.mem_filter.mp hmem).2⟩
      by_cases h0 : (e a).val = 0
      · have hcdf0 : cdf (e a).val = 0 := by simp [h0, cdf]
        rw [hcdf0]
        positivity
      · let prev : Fin (Fintype.card α) := ⟨(e a).val - 1, by omega⟩
        have hprev_lt : prev < e a := by
          change prev.val < (e a).val
          dsimp only [prev]; omega
        have hnot : prev ∉ S := fun hp =>
          not_le.mpr hprev_lt (hmin ▸ Finset.min'_le S prev hp)
        have hle := not_lt.mp (by simpa [S] using hnot)
        have hpeq : prev.val + 1 = (e a).val := by simp [prev]; omega
        rwa [hpeq] at hle
    · rintro ⟨hlo, hhi⟩
      have hmem : e a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
      apply le_antisymm (Finset.min'_le S (e a) hmem)
      by_contra hlt
      push Not at hlt
      have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hle_val : (S.min' hS).val + 1 ≤ (e a).val := hlt
      have hmono := hcdf_mono hle_val
      linarith
  -- For each `a : α`, `|{k : Fin K | cdf (e a) ≤ k / K < cdf (e a + 1)}|` differs from
  -- `K * q(a)` by at most `2`.
  have hpoint (a : α) :
      |(((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (approxSample q K)) a).toReal -
          (q a).toReal| ≤ 2 / (K : ℝ) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hprob :
        (((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (approxSample q K)) a).toReal =
          ((Finset.univ.filter fun k : Fin K => approxSample q K k = a).card : ℝ) / (K : ℝ) := by
      rw [Cslib.Probability.PMF.map_apply_toReal]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, eq_comm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob]
    set lo : ℝ := cdf (e a).val
    set hi : ℝ := cdf ((e a).val + 1)
    have hlo0 : 0 ≤ lo := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hhi1 : hi ≤ 1 := by
      calc
        hi ≤ ∑ j : Fin (Fintype.card α), (q (e.symm j)).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := by
          rw [Equiv.sum_comp e.symm (fun x => (q x).toReal), Cslib.Probability.PMF.sum_toReal]
    have hdiff : hi - lo = (q a).toReal := by
      simpa [lo, hi] using hcdf_step (e a)
    -- Count integers `m ∈ {0, ..., K - 1}` with `K * lo ≤ m < K * hi`.
    let m₁ : ℕ := Nat.ceil ((K : ℝ) * lo)
    let m₂ : ℕ := Nat.ceil ((K : ℝ) * hi)
    have hm1_le_K : m₁ ≤ K := by
      have : (K : ℝ) * lo ≤ (K : ℝ) := by nlinarith [hdiff, ENNReal.toReal_nonneg (a := q a)]
      exact Nat.ceil_le.mpr this
    have hm2_le_K : m₂ ≤ K := Nat.ceil_le.mpr (by nlinarith)
    have hm1_le_m2 : m₁ ≤ m₂ := Nat.ceil_mono (by nlinarith [hdiff, ENNReal.toReal_nonneg (a :=
      q a)])
    have hcard_eq :
        (Finset.univ.filter fun k : Fin K => approxSample q K k = a).card = m₂ - m₁ := by
      have hset :
          (Finset.univ.filter fun k : Fin K => approxSample q K k = a) =
            Finset.univ.filter fun k : Fin K => m₁ ≤ k.val ∧ k.val < m₂ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        have h1 : lo ≤ (k.val : ℝ) / (K : ℝ) ↔ m₁ ≤ k.val := by
          rw [le_div_iff₀ hKpos, mul_comm, ← Nat.ceil_le]
        have h2 : (k.val : ℝ) / (K : ℝ) < hi ↔ k.val < m₂ := by
          rw [div_lt_iff₀ hKpos, mul_comm, ← Nat.lt_ceil]
        exact and_congr h1 h2
      rw [hset]
      have himg :
          (Finset.univ.filter fun k : Fin K => m₁ ≤ k.val ∧ k.val < m₂) =
            (Finset.Ico m₁ m₂).attach.image fun x =>
              ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hm2_le_K⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
        constructor
        · intro hk; exact ⟨k.val, hk, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [himg, Finset.card_image_of_injective _ (fun x y h => by
            ext; exact congrArg Fin.val h),
        Finset.card_attach, Nat.card_Ico]
    rw [hcard_eq, Nat.cast_sub hm1_le_m2, ← hdiff]
    have h1lo : (K : ℝ) * lo ≤ (m₁ : ℝ) := Nat.le_ceil _
    have h1hi : (m₁ : ℝ) < (K : ℝ) * lo + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2lo : (K : ℝ) * hi ≤ (m₂ : ℝ) := Nat.le_ceil _
    have h2hi : (m₂ : ℝ) < (K : ℝ) * hi + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [abs_le]
    constructor
    · have hlo_bd : hi - lo - 1 / (K : ℝ) ≤ ((m₂ : ℝ) - (m₁ : ℝ)) / (K : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]
        linarith
      have hneg_bd : -(2 / (K : ℝ)) ≤ -(1 / (K : ℝ)) := by
        rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by norm_num) hKpos.le
      linarith
    · have hhi_bd : ((m₂ : ℝ) - (m₁ : ℝ)) / (K : ℝ) ≤ hi - lo + 1 / (K : ℝ) := by
        rw [le_iff_lt_or_eq]
        left
        rw [div_lt_iff₀ hKpos]
        have hKeq : (hi - lo + 1 / (K : ℝ)) * (K : ℝ) = (K : ℝ) * hi - (K : ℝ) * lo + 1 := by
          field_simp [hKpos.ne']
        linarith
      have hpos_bd : 1 / (K : ℝ) ≤ 2 / (K : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hKpos.le
      linarith
  rw [l1Dist_eq_sum]
  calc
    ∑ a : α, |(((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (approxSample q K)) a).toReal -
        (q a).toReal|
        ≤ ∑ _a : α, (2 / (K : ℝ)) := Finset.sum_le_sum fun a _ => hpoint a
    _ = 2 * (Fintype.card α : ℝ) / (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Non-vacuity witness for `SolvesDFS` and `SolvesDFSTranscript`**: for every `n ≥ 1` and
`ε > 0`, there exists a public-coin protocol solving DFS on `n` qubits within `ℓ₁` error `ε` using
`2^n` bits of communication (Alice sends `f`, Bob runs `approxSample`). -/
theorem exists_solvesDFS_nondegenerate (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : PublicCoin (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n),
      SolvesDFS n ε μ ∧ μ.depth ≤ (2 ^ n : ℕ) := by
  classical
  let K : ℕ := Nat.ceil (2 * (2 ^ n : ℝ) / ε) + 1
  have hK : 0 < K := by omega
  have : NeZero K := ⟨by omega⟩
  let e : BitString n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  let protoOf (k : Fin K) :
      Protocol (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n) :=
    sendBitString (2 ^ n) (fun f i => f (e.symm i))
      (fun bits g => approxSample (dfsDist n (fun x => bits (e x)) g) K k)
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map protoOf
  refine ⟨μ, fun f g => ?_, ?_⟩
  · have hbob : bobOutputDist μ f g =
        (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (approxSample (dfsDist n f g) K) := by
      rw [bobOutputDist_eq_map, PMF.map_comp]
      congr 1
      funext k
      simp only [Function.comp_apply, protoOf, sendBitString_run]
      congr 2
      funext x; simp
    rw [hbob]
    have hle := l1Dist_approxSample_le (dfsDist n f g) (K := K)
    have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
    rw [hcard] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hK)]
    have h1 : 2 * (2 ^ n : ℝ) / ε ≤ (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : 2 * (2 ^ n : ℝ) ≤ (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) * ε :=
      (div_le_iff₀ hε).mp h1
    have hKcast : (K : ℝ) = (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) + 1 := by simp [K]
    nlinarith
  · rw [PublicCoin.depth_le_iff]
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨k, _, rfl⟩ := hp
    dsimp only [protoOf]
    exact Nat.cast_le.mpr (sendBitString_depth_le (2 ^ n) _ _)

/-- **Non-vacuity witness for `SolvesDDFS`**: for every `n` and `ε > 0`, there exists a classical
protocol solving DDFS within `ℓ₁` error `ε` (Alice outputs `0`, Bob runs the DFS protocol). -/
theorem exists_solvesDDFS_nondegenerate (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : PublicCoin (BooleanFunction n) (BooleanFunction n)
        ((BooleanFunction n → BitString n) × (BooleanFunction n → BitString n)),
      SolvesDDFS n ε μ ∧ μ.depth ≤ (2 ^ n : ℕ) := by
  obtain ⟨ν, hν_sol, hν_depth⟩ := exists_solvesDFS_nondegenerate n hε
  let zeroStr : BitString n := fun _ => false
  let lift : Protocol (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n) →
      Protocol (BooleanFunction n) (BooleanFunction n)
        ((BooleanFunction n → BitString n) × (BooleanFunction n → BitString n)) :=
    Protocol.map fun out => (fun _ => zeroStr, out)
  refine ⟨ν.map lift, fun f g => ?_, ?_⟩
  · refine ⟨(dfsDist n f g).map fun t => (zeroStr, t), ?_, ?_⟩
    · rw [isDDFSTarget_iff]
      rw [PMF.map_comp]
      have hid : ((fun st : BitString n × BitString n => fun i => xor (st.1 i) (st.2 i)) ∘
          fun t => (zeroStr, t)) = id := by
        funext t i; simp [zeroStr]
      rw [hid, PMF.map_id]
    · have hpair : localPairOutputDist (ν.map lift) f g =
          (bobOutputDist ν f g).map fun t => (zeroStr, t) := by
        rw [localPairOutputDist_eq_map, bobOutputDist_eq_map, PMF.map_comp, PMF.map_comp]
        congr 1
        funext p
        simp [lift]
      rw [hpair]
      exact (l1Dist_map_le (bobOutputDist ν f g) (dfsDist n f g) _).trans (hν_sol f g)
  · rw [PublicCoin.depth_le_iff]
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hle : ((lift q).depth : ℕ∞) ≤ ν.depth := by
      simpa [lift] using PublicCoin.depth_le_depth hq
    exact hle.trans hν_depth

/-- **Non-vacuity witness for `SolvesFourierSampling` and `SolvesFourierSamplingDet`**:
querying all `2^n` bits of `h` solves Fourier Sampling exactly (deterministic) and within any
`ε > 0` (randomized). -/
theorem exists_solvesFourierSamplingDet_nondegenerate (n : ℕ) :
    ∃ T : DetQuerySampler (BitString n) (BitString n),
      SolvesFourierSamplingDet n 0 T ∧ T.depth ≤ 2 ^ n := by
  classical
  let l : List (BitString n) := Finset.univ.toList
  let T : DetQuerySampler (BitString n) (BitString n) :=
    fullQueryTree l (fun _ => false) (fourierSamplingDist n)
  refine ⟨T, fun h => ?_, ?_⟩
  · have hev : T.eval h = fourierSamplingDist n h :=
      fullQueryTree_eval l (fun _ => false) h (fourierSamplingDist n) fun j hj => by
        exfalso; exact hj (Finset.mem_toList.mpr (Finset.mem_univ j))
    rw [hev, l1Dist_self]
  · calc
      T.depth ≤ l.length := fullQueryTree_depth_le l _ _
      _ = 2 ^ n := by simp [l]

theorem exists_solvesFourierSampling_nondegenerate (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandQuerySampler (BitString n) (BitString n),
      SolvesFourierSampling n ε μ ∧ μ.depth ≤ (2 ^ n : ℕ) := by
  classical
  let K : ℕ := Nat.ceil (2 * (2 ^ n : ℝ) / ε) + 1
  have hK : 0 < K := by omega
  have : NeZero K := ⟨by omega⟩
  let l : List (BitString n) := Finset.univ.toList
  let treeOf (k : Fin K) : DecisionTree (BitString n) (BitString n) :=
    fullQueryTree l (fun _ => false) fun h => approxSample (fourierSamplingDist n h) K k
  let μ : RandQuerySampler (BitString n) (BitString n) :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map treeOf
  refine ⟨μ, fun h => ?_, ?_⟩
  · have hout : μ.outputDist h =
        (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map
          (approxSample (fourierSamplingDist n h) K) := by
      rw [RandQuerySampler.outputDist_eq_map, PMF.map_comp]
      congr 1
      funext k
      exact fullQueryTree_eval l (fun _ => false) h _ fun j hj => by
        exfalso; exact hj (Finset.mem_toList.mpr (Finset.mem_univ j))
    rw [hout]
    have hle := l1Dist_approxSample_le (fourierSamplingDist n h) (K := K)
    have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
    rw [hcard] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hK)]
    have h1 : 2 * (2 ^ n : ℝ) / ε ≤ (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : 2 * (2 ^ n : ℝ) ≤ (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) * ε :=
      (div_le_iff₀ hε).mp h1
    have hKcast : (K : ℝ) = (Nat.ceil (2 * (2 ^ n : ℝ) / ε) : ℝ) + 1 := by simp [K]
    nlinarith
  · rw [RandQuerySampler.depth_eq_maxCost, Cslib.Probability.PMF.maxCost_le_iff]
    intro t ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨k, _, rfl⟩ := ht
    have hd : (treeOf k).depth ≤ 2 ^ n :=
      (fullQueryTree_depth_le l _ _).trans (by simp [l])
    exact_mod_cast hd

/-- **Non-vacuity witness for `SolvesDQS`**: for every `n` and `ε > 0`, there exists a finite-bit
public-coin protocol solving Distributed Quantum Sampling on `n` qubits within `ℓ₁` error `ε`
(Alice sends the index of a finite `ε`-net approximation of `|ψ⟩`; Bob applies `M` and samples via
`approxSample`). -/
theorem exists_solvesDQS_nondegenerate (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℕ) (μ : PublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
        (Cslib.Quantum.POVM (BitString n) (BitString n))
        (Cslib.Quantum.POVM (BitString n) (BitString n) → BitString n)),
      SolvesDQS n ε μ ∧ μ.depth ≤ c := by
  classical
  let E := EuclideanSpace ℂ (BitString n)
  let S := Metric.sphere (0 : E) 1
  -- Compactness of the unit sphere yields a finite `r`-net `Nset ⊆ S` with `r = ε / (8 * 2^n)`.
  let r : ℝ := ε / (8 * (2 ^ n : ℝ))
  have hr : 0 < r := by positivity
  have hcomp : IsCompact (closure S) := by
    rw [(Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).closure_eq]
    exact isCompact_sphere (0 : E) 1
  obtain ⟨Nset, hNsub, hNfin, hNcov⟩ := exists_finite_cover_balls_of_isCompact_closure hcomp hr
  have hNne : Nset.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let e₀ : E := WithLp.toLp 2 fun x => if x = (fun _ => false) then (1 : ℂ) else 0
    have he₀ : e₀ ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ x : BitString n, ‖(e₀ : E).ofLp x‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [e₀]
        · intro x _ hx; simp [e₀, hx]
        · simp
      rw [hsum, Real.sqrt_one]
    have hmem := hNcov he₀
    simp [hempty] at hmem
  let F : Finset E := hNfin.toFinset
  have hFne : F.Nonempty := by simpa [F] using hNne
  let m : ℕ := F.card
  let eNet : F ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  -- Alice maps any `ψ ∈ S` to the binary encoding (length `m`) of an element `φ ∈ F` with
  -- `dist ψ φ < r`.
  have hpick (ψ : S) : ∃ φ : F, dist ψ.1 φ.1 < r := by
    have hmem := hNcov ψ.2
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨φ, hφ_mem, hdist⟩ := hmem
    exact ⟨⟨φ, hNfin.mem_toFinset.mpr hφ_mem⟩, hdist⟩
  let nearestIdx (ψ : S) : Fin m := eNet (Classical.choose (hpick ψ))
  let encodeIdx (j : Fin m) : BitString m := fun i => decide (i = j)
  let decodeIdx (bits : BitString m) : F :=
    if h : ∃ j : Fin m, bits j = true then eNet.symm (Classical.choose h)
    else ⟨hFne.choose, hFne.choose_spec⟩
  have hdecode (ψ : S) : decodeIdx (encodeIdx (nearestIdx ψ)) = Classical.choose (hpick ψ) := by
    have hex : ∃ j : Fin m, encodeIdx (nearestIdx ψ) j = true :=
      ⟨nearestIdx ψ, by simp [encodeIdx]⟩
    simp only [decodeIdx, hex, ↓reduceDIte]
    have hch : encodeIdx (nearestIdx ψ) (Classical.choose hex) = true := Classical.choose_spec hex
    have heq : Classical.choose hex = nearestIdx ψ := decide_eq_true_eq.mp hch
    rw [heq]
    simp [nearestIdx]
  let K : ℕ := Nat.ceil (4 * (2 ^ n : ℝ) / ε) + 1
  have hK : 0 < K := by omega
  have : NeZero K := ⟨by omega⟩
  let protoOf (k : Fin K) : Protocol S (Cslib.Quantum.POVM (BitString n) (BitString n))
      (Cslib.Quantum.POVM (BitString n) (BitString n) → BitString n) :=
    sendBitString m (fun ψ => encodeIdx (nearestIdx ψ)) fun bits M =>
      let φ := decodeIdx bits
      have hφ_norm : ‖φ.1‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hNsub (hNfin.mem_toFinset.mp φ.2))
      approxSample (M.measure φ.1 hφ_norm) K k
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map protoOf
  refine ⟨m, μ, fun ψ M => ?_, ?_⟩
  · let φ : F := Classical.choose (hpick ψ)
    have hφ_norm : ‖φ.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hNsub (hNfin.mem_toFinset.mp φ.2))
    have hψ_norm : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
    have hdist_r : ‖ψ.1 - φ.1‖ < r := by
      rw [← dist_eq_norm]
      exact Classical.choose_spec (hpick ψ)
    have hbob : bobOutputDist μ ψ M =
        (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map
          (approxSample (M.measure φ.1 hφ_norm) K) := by
      rw [bobOutputDist_eq_map, PMF.map_comp]
      congr 1
      funext k
      simp only [Function.comp_apply, protoOf, sendBitString_run, hdecode, φ]
    -- Bound `l1Dist (M.measure φ) (M.measure ψ) ≤ ε / 2` using `‖E_s‖_op ≤ 1` for POVM effects.
    have hprob_lip (s : BitString n) :
        |((M.measure φ.1 hφ_norm) s).toReal - ((M.measure ψ.1 hψ_norm) s).toReal| ≤
          4 * ‖ψ.1 - φ.1‖ := by
      rw [Cslib.Quantum.POVM.measure_apply, Cslib.Quantum.POVM.measure_apply,
        ENNReal.toReal_ofReal (M.prob_nonneg φ.1 s), ENNReal.toReal_ofReal (M.prob_nonneg ψ.1 s)]
      have hdiff :
          ((M.prob φ.1 s - M.prob ψ.1 s : ℝ) : ℂ) =
            star (φ.1.ofLp - ψ.1.ofLp) ⬝ᵥ (M.effect s *ᵥ φ.1.ofLp) +
              star ψ.1.ofLp ⬝ᵥ (M.effect s *ᵥ (φ.1.ofLp - ψ.1.ofLp)) := by
        rw [Complex.ofReal_sub, M.ofReal_prob, M.ofReal_prob]
        simp only [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
        ring
      have hnorm_E (v : E) : ‖WithLp.toLp 2 (M.effect s *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
        -- For every POVM effect `0 ≤ E_s ≤ I`, `E_s` is positive semidefinite with `E_s ≤ 1`,
        -- hence `‖E_s v‖² = ⟨v | E_s² | v⟩ ≤ ⟨v | E_s | v⟩ ≤ ⟨v | v⟩ = ‖v‖²`.
        have hpos_E := M.posSemidef s
        -- Use `E_s ≤ 1` via `∑_t M.prob w t = ‖w‖²` and Cauchy-Schwarz for `E_s`.
        have hE_le_I : ∀ w : E, (star w.ofLp ⬝ᵥ (M.effect s *ᵥ w.ofLp)).re ≤ ‖w‖ ^ 2 := by
          intro w
          have hsum_w : ∑ t : BitString n, M.prob w t = ‖w‖ ^ 2 := M.sum_prob w
          rw [← hsum_w]
          exact Finset.single_le_sum (fun t _ => M.prob_nonneg w t) (Finset.mem_univ s)
        -- For Hermitian `E_s` with `0 ≤ E_s ≤ I`, `‖E_s v‖² = ⟨E_s v, E_s v⟩ = ⟨v, E_s² v⟩ ≤ ‖v‖²`
        -- by Cauchy-Schwarz on the PSD form `B(x, y) = ⟨x, E_s y⟩`:
        -- `|⟨x, E_s y⟩|² ≤ ⟨x, E_s x⟩ ⟨y, E_s y⟩` applied to `x = E_s v, y = v`!
        let w : E := WithLp.toLp 2 (M.effect s *ᵥ v.ofLp)
        have hw_sq : ‖w‖ ^ 2 = (star w.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)).re := by
          have hc : w.ofLp ⬝ᵥ star w.ofLp = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
            rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
            norm_cast
          rw [dotProduct_comm] at hc
          have hre := congrArg Complex.re hc
          rw [Complex.ofReal_re] at hre
          exact hre.symm
        -- Real quadratic `t ↦ ⟨w + t v, E_s (w + t v)⟩ ≥ 0` has nonpositive discriminant!
        have hdisc : ((star w.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)).re) ^ 2 ≤
            (star w.ofLp ⬝ᵥ (M.effect s *ᵥ w.ofLp)).re *
              (star v.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)).re := by
          set A : ℝ := (star w.ofLp ⬝ᵥ (M.effect s *ᵥ w.ofLp)).re
          set B : ℝ := (star w.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)).re
          set C : ℝ := (star v.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)).re
          have hsym : (star v.ofLp ⬝ᵥ (M.effect s *ᵥ w.ofLp)).re = B := by
            have hH : (M.effect s).IsHermitian := hpos_E.1
            have hconj : star (star w.ofLp ⬝ᵥ (M.effect s *ᵥ v.ofLp)) =
                star v.ofLp ⬝ᵥ (M.effect s *ᵥ w.ofLp) := by
              rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
                ← Matrix.dotProduct_mulVec, hH.eq, Matrix.dotProduct_mulVec, dotProduct_comm]
            have hre := congrArg Complex.re hconj
            simpa [B] using hre.symm
          have hquad (t : ℝ) : 0 ≤ A + 2 * B * t + C * t ^ 2 := by
            have hnn : 0 ≤ (star (w.ofLp + (t : ℂ) • v.ofLp) ⬝ᵥ
                (M.effect s *ᵥ (w.ofLp + (t : ℂ) • v.ofLp))).re :=
              M.prob_nonneg (w + (t : ℂ) • v) s
            have hexp : (star (w.ofLp + (t : ℂ) • v.ofLp) ⬝ᵥ
                (M.effect s *ᵥ (w.ofLp + (t : ℂ) • v.ofLp))).re = A + 2 * B * t + C * t ^ 2 := by
              simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
                Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
                smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [hsym]
              dsimp only [A, B, C]
              ring
            linarith
          have hC0 : 0 ≤ C := M.prob_nonneg v s
          rcases eq_or_lt_of_le hC0 with hCeq | hCpos
          · have hB0 : B = 0 := by
              by_contra hBne
              have := hquad ((-A - 1) / (2 * B))
              have h2B : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hBne
              rw [← hCeq] at this
              have hval : A + 2 * B * ((-A - 1) / (2 * B)) + 0 * ((-A - 1) / (2 * B)) ^ 2 = -1 := by
                field_simp [h2B]; ring
              linarith
            rw [hB0, ← hCeq]; simp
          · have := hquad (-B / C)
            have hval : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
              field_simp [hCpos.ne']; ring
            rw [hval, div_nonneg_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have hw4 : (‖w‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
          conv_lhs => rw [hw_sq]
          exact hdisc.trans (mul_le_mul (hE_le_I w) (hE_le_I v)
            (M.prob_nonneg v s) (sq_nonneg ‖w‖))
        have hw_le : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rcases eq_or_lt_of_le (sq_nonneg ‖w‖) with hw0 | hwpos
          · rw [← hw0]; exact sq_nonneg ‖v‖
          · exact le_of_mul_le_mul_left (by nlinarith) hwpos
        nlinarith [norm_nonneg w, norm_nonneg v]
      have hterm1 : ‖star (φ.1.ofLp - ψ.1.ofLp) ⬝ᵥ (M.effect s *ᵥ φ.1.ofLp)‖ ≤ ‖ψ.1 - φ.1‖ := by
        have heq : star (φ.1.ofLp - ψ.1.ofLp) ⬝ᵥ (M.effect s *ᵥ φ.1.ofLp) =
            @inner ℂ E _ (φ.1 - ψ.1) (WithLp.toLp 2 (M.effect s *ᵥ φ.1.ofLp)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
        rw [heq]
        calc
          ‖@inner ℂ E _ (φ.1 - ψ.1) (WithLp.toLp 2 (M.effect s *ᵥ φ.1.ofLp))‖
              ≤ ‖φ.1 - ψ.1‖ * ‖WithLp.toLp 2 (M.effect s *ᵥ φ.1.ofLp)‖ :=
                norm_inner_le_norm _ _
          _ ≤ ‖φ.1 - ψ.1‖ * ‖φ.1‖ := mul_le_mul_of_nonneg_left (hnorm_E φ.1) (norm_nonneg _)
          _ = ‖ψ.1 - φ.1‖ := by rw [hφ_norm, mul_one, norm_sub_rev]
      have hterm2 : ‖star ψ.1.ofLp ⬝ᵥ (M.effect s *ᵥ (φ.1.ofLp - ψ.1.ofLp))‖ ≤ ‖ψ.1 - φ.1‖ := by
        have heq : star ψ.1.ofLp ⬝ᵥ (M.effect s *ᵥ (φ.1.ofLp - ψ.1.ofLp)) =
            @inner ℂ E _ ψ.1 (WithLp.toLp 2 (M.effect s *ᵥ (φ.1 - ψ.1).ofLp)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
        rw [heq]
        calc
          ‖@inner ℂ E _ ψ.1 (WithLp.toLp 2 (M.effect s *ᵥ (φ.1 - ψ.1).ofLp))‖
              ≤ ‖ψ.1‖ * ‖WithLp.toLp 2 (M.effect s *ᵥ (φ.1 - ψ.1).ofLp)‖ :=
                norm_inner_le_norm _ _
          _ ≤ ‖ψ.1‖ * ‖φ.1 - ψ.1‖ := mul_le_mul_of_nonneg_left (hnorm_E (φ.1 - ψ.1)) (norm_nonneg _)
          _ = ‖ψ.1 - φ.1‖ := by rw [hψ_norm, one_mul, norm_sub_rev]
      have habs : |M.prob φ.1 s - M.prob ψ.1 s| ≤ 2 * ‖ψ.1 - φ.1‖ := by
        have h1 : |M.prob φ.1 s - M.prob ψ.1 s| = ‖((M.prob φ.1 s - M.prob ψ.1 s : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h1, hdiff]
        exact (norm_add_le _ _).trans (by linarith)
      linarith [norm_nonneg (ψ.1 - φ.1)]
    have hl1_net : l1Dist (M.measure φ.1 hφ_norm) (M.measure ψ.1 hψ_norm) ≤ ε / 2 := by
      rw [l1Dist_eq_sum]
      calc
        ∑ s : BitString n,
            |((M.measure φ.1 hφ_norm) s).toReal - ((M.measure ψ.1 hψ_norm) s).toReal|
            ≤ ∑ _s : BitString n, (4 * r) :=
              Finset.sum_le_sum fun s _ => (hprob_lip s).trans (by linarith)
        _ = (2 ^ n : ℝ) * (4 * r) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ε / 2 := by
              dsimp only [r]
              field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]
              ring
    have hl1_samp : l1Dist (bobOutputDist μ ψ M) (M.measure φ.1 hφ_norm) ≤ ε / 2 := by
      rw [hbob]
      have hle := l1Dist_approxSample_le (M.measure φ.1 hφ_norm) (K := K)
      have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
      rw [hcard] at hle
      refine hle.trans ?_
      rw [div_le_iff₀ (by exact_mod_cast hK)]
      have h1 : 4 * (2 ^ n : ℝ) / ε ≤ (Nat.ceil (4 * (2 ^ n : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : 4 * (2 ^ n : ℝ) ≤ (Nat.ceil (4 * (2 ^ n : ℝ) / ε) : ℝ) * ε :=
        (div_le_iff₀ hε).mp h1
      have hKcast : (K : ℝ) = (Nat.ceil (4 * (2 ^ n : ℝ) / ε) : ℝ) + 1 := by simp [K]
      nlinarith
    have htri : l1Dist (bobOutputDist μ ψ M) (M.measure ψ.1 hψ_norm) ≤
        l1Dist (bobOutputDist μ ψ M) (M.measure φ.1 hφ_norm) +
          l1Dist (M.measure φ.1 hφ_norm) (M.measure ψ.1 hψ_norm) := by
      rw [l1Dist_eq_sum, l1Dist_eq_sum, l1Dist_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => abs_sub_le _ _ _
    linarith
  · rw [PublicCoin.depth_le_iff]
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨k, _, rfl⟩ := hp
    dsimp only [protoOf]
    exact Nat.cast_le.mpr (sendBitString_depth_le m _ _)

end Papers.arxiv_1612_06546
