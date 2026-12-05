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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Probability.StatisticalDistance
public import Cslib.Probability.PMF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Classical Communication Complexity of Quantum State Transmission

This module defines the shared mathematical objects used throughout the formalization of
Ashley Montanaro, *Quantum states cannot be transmitted efficiently classically*
(`arXiv:1612.06546`, *Quantum* 3, 154 (2019)):

- The correlated hypercube distributions `xiDist` ($\xi_p^N$, Definition 1 / `dfn:xi`) and
  correlated multivariate Gaussian distributions `gaussCorrelated` ($\Xi_p$, Section 4).
- The Fourier sampling distribution `fourierSamplingDist` ($p_h$) and Distributed Fourier Sampling
  distribution `dfsDist` ($p_{fg}$, eq. `eq:pfg`).
- Classical two-way public-coin communication protocols for sampling (built on
  `Cslib.Communication.PublicCoin`), including Distributed Quantum Sampling (`SolvesDQS`),
  Distributed Fourier Sampling (`SolvesDFS`), and Doubly Distributed Fourier Sampling
  (`SolvesDDFS`).
- Classical randomized and deterministic query samplers (built on `Cslib.DecisionTree` and
  `Cslib.RandomizedDecisionTree`).
- The Vector in Subspace problem and measure-valued public-coin protocols for Appendix A.
-/

public section

open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open MeasureTheory ProbabilityTheory Matrix Cslib Cslib.BitString Cslib.Communication
  Cslib.Probability

namespace Papers.arxiv_1612_06546

/-! ### Bit-string utilities, inner products, and `ℓ₁` distance -/

/-- Canonical equivalence between `n`-bit strings `BitString n` and subsets `Finset (Fin n)`. -/
@[expose] def bitStringEquivFinset (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun i => s i = true
  invFun S := fun i => decide (i ∈ S)
  left_inv s := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

@[simp]
theorem mem_bitStringEquivFinset {n : ℕ} (s : BitString n) (i : Fin n) :
    i ∈ bitStringEquivFinset n s ↔ s i = true := by
  simp [bitStringEquivFinset]

@[simp]
theorem bitStringEquivFinset_zero (n : ℕ) :
    bitStringEquivFinset n (fun _ => false) = ∅ := by
  ext i
  simp [bitStringEquivFinset]

/-- The `±1` inner product `⟨x, y⟩ = ∑ i, signVal (x i) * signVal (y i)` of two bit strings
interpreted in `{±1}^N`. -/
noncomputable def pmInner {N : ℕ} (x y : BitString N) : ℝ :=
  ∑ i : Fin N, signVal (x i) * signVal (y i)

/-- Explicit sum formula for `pmInner`. -/
theorem pmInner_eq_sum {N : ℕ} (x y : BitString N) :
    pmInner x y = ∑ i : Fin N, signVal (x i) * signVal (y i) := by rfl

/-- The `±1` inner product is symmetric. -/
theorem pmInner_comm {N : ℕ} (x y : BitString N) : pmInner x y = pmInner y x := by
  unfold pmInner
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The `±1` inner product of any two length-`N` strings has absolute value at most `N`. -/
theorem abs_pmInner_le {N : ℕ} (x y : BitString N) : |pmInner x y| ≤ N := by
  unfold pmInner
  calc
    |∑ i : Fin N, signVal (x i) * signVal (y i)|
        ≤ ∑ i : Fin N, |signVal (x i) * signVal (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_signVal, abs_signVal, mul_one]
    _ = N := by simp

/-- The `ℓ₁` distance `‖p - q‖₁ = ∑ a, |p(a) - q(a)|` between two probability mass functions on a
finite type. -/
noncomputable def l1Dist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a : α, |(p a).toReal - (q a).toReal|

/-- Explicit sum formula for `l1Dist`. -/
theorem l1Dist_eq_sum {α : Type*} [Fintype α] (p q : PMF α) :
    l1Dist p q = ∑ a : α, |(p a).toReal - (q a).toReal| := by rfl

/-- The `ℓ₁` distance is nonnegative. -/
theorem l1Dist_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The `ℓ₁` distance is twice the finite statistical distance `dist p q`. -/
theorem l1Dist_eq_two_mul_dist {α : Type*} [Fintype α] (p q : PMF α) :
    l1Dist p q = 2 * dist p q := by
  rw [Cslib.Probability.PMF.dist_eq, l1Dist]
  ring

/-- The `ℓ₁` distance is symmetric. -/
theorem l1Dist_comm {α : Type*} [Fintype α] (p q : PMF α) : l1Dist p q = l1Dist q p := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, dist_comm]

/-- The `ℓ₁` distance between a distribution and itself is zero. -/
@[simp]
theorem l1Dist_self {α : Type*} [Fintype α] (p : PMF α) : l1Dist p p = 0 := by
  simp [l1Dist]

/-- Triangle inequality for `ℓ₁` distance. -/
theorem l1Dist_triangle {α : Type*} [Fintype α] (p q r : PMF α) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist]
  linarith [dist_triangle p q r]

/-! ### Correlated hypercube distribution `ξ_p^N` (Definition `dfn:xi`) -/

/-- The single-coordinate weight `(1 + p * signVal a * signVal b) / 4` of a `p`-correlated pair
of bits. -/
noncomputable def xiCoordWeight (p : ℝ) (a b : Bool) : ℝ :=
  (1 + p * (signVal a * signVal b)) / 4

/-- Explicit formula for `xiCoordWeight`. -/
theorem xiCoordWeight_eq (p : ℝ) (a b : Bool) :
    xiCoordWeight p a b = (1 + p * (signVal a * signVal b)) / 4 := by rfl

/-- For `p ∈ [-1, 1]`, the single-coordinate weight is nonnegative. -/
theorem xiCoordWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (a b : Bool) :
    0 ≤ xiCoordWeight p a b := by
  unfold xiCoordWeight
  cases a <;> cases b <;> simp only [signVal_false, signVal_true] <;> linarith [hp.1, hp.2]

/-- The single-coordinate weights sum to `1` over `(a, b) ∈ Bool × Bool`. -/
theorem sum_xiCoordWeight (p : ℝ) :
    ∑ ab : Bool × Bool, xiCoordWeight p ab.1 ab.2 = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, xiCoordWeight, signVal_false, signVal_true]
  ring

/-- The real mass function of `ξ_p^N` on pairs of `N`-bit strings. -/
noncomputable def xiWeight (N : ℕ) (p : ℝ) (xy : BitString N × BitString N) : ℝ :=
  ∏ i : Fin N, xiCoordWeight p (xy.1 i) (xy.2 i)

/-- Explicit product formula for `xiWeight`. -/
theorem xiWeight_eq_prod (N : ℕ) (p : ℝ) (xy : BitString N × BitString N) :
    xiWeight N p xy = ∏ i : Fin N, xiCoordWeight p (xy.1 i) (xy.2 i) := by rfl

/-- For `p ∈ [-1, 1]`, `xiWeight N p xy ≥ 0`. -/
theorem xiWeight_nonneg {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (xy : BitString N × BitString N) : 0 ≤ xiWeight N p xy :=
  Finset.prod_nonneg fun _ _ => xiCoordWeight_nonneg hp _ _

/-- The weights `xiWeight N p` sum to `1` over all pairs in `{±1}^N × {±1}^N`. -/
theorem sum_xiWeight (N : ℕ) (p : ℝ) :
    ∑ xy : BitString N × BitString N, xiWeight N p xy = 1 := by
  let e : (Fin N → Bool × Bool) ≃ (BitString N × BitString N) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun xy i => (xy.1 i, xy.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  have hterm : ∀ f : Fin N → Bool × Bool,
      xiWeight N p (e f) = ∏ i : Fin N, xiCoordWeight p (f i).1 (f i).2 := fun _ => rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (ab : Bool × Bool) => xiCoordWeight p ab.1 ab.2)]
  simp [sum_xiCoordWeight]

/-- **Definition `dfn:xi`** (`commcomp-v7.tex:291-294`): for `p ∈ [-1, 1]`, `xiDist N p hp` is the
distribution `ξ_p^N` on `(x, y) ∈ {±1}^N × {±1}^N` obtained by picking `x` uniformly at random and
independently setting `y_i = x_i` with probability `(1 + p) / 2` and `y_i = -x_i` with probability
`(1 - p) / 2`. -/
noncomputable def xiDist (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    PMF (BitString N × BitString N) :=
  PMF.ofFintype (fun xy => ENNReal.ofReal (xiWeight N p xy)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ => xiWeight_nonneg hp xy, sum_xiWeight,
      ENNReal.ofReal_one]

/-- Pointwise real probability mass of `xiDist N p hp`. -/
theorem toReal_xiDist_apply {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (xy : BitString N × BitString N) :
    (xiDist N p hp xy).toReal = xiWeight N p xy := by
  simp [xiDist, ENNReal.toReal_ofReal (xiWeight_nonneg hp xy)]

/-- At `p = 0`, `xiDist N 0` is the uniform distribution on `{±1}^N × {±1}^N`. -/
theorem xiDist_zero_eq_uniform (N : ℕ) :
    xiDist N 0 ⟨by norm_num, by norm_num⟩ =
      PMF.uniformOfFintype (BitString N × BitString N) := by
  ext xy
  simp only [xiDist, PMF.ofFintype_apply, PMF.uniformOfFintype_apply, xiWeight, xiCoordWeight,
    zero_mul, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : (1 / 4 : ℝ) ^ N = (((2 ^ N * 2 ^ N : ℕ) : ℝ))⁻¹ := by
    push_cast
    rw [← mul_pow, one_div, inv_pow]
    norm_num
  rw [hpow, ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_cast

/-- The `ξ_p^N`-probability of a rectangle `A × B` (as a real number). -/
noncomputable def xiRectProb {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (A B : Finset (BitString N)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, (xiDist N p hp (x, y)).toReal

/-- Explicit sum formula for `xiRectProb`. -/
theorem xiRectProb_eq_sum {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (A B : Finset (BitString N)) :
    xiRectProb p hp A B = ∑ x ∈ A, ∑ y ∈ B, (xiDist N p hp (x, y)).toReal := by rfl

/-- `xiRectProb` is nonnegative. -/
theorem xiRectProb_nonneg {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (A B : Finset (BitString N)) : 0 ≤ xiRectProb p hp A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- `xiRectProb` equals `((xiDist N p hp).toOuterMeasure (A ×ˢ B)).toReal`. -/
theorem xiRectProb_eq_toOuterMeasure {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (A B : Finset (BitString N)) :
    xiRectProb p hp A B =
      ((xiDist N p hp).toOuterMeasure
        ((A : Set (BitString N)) ×ˢ (B : Set (BitString N)))).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hset : ∑ xy : BitString N × BitString N,
      (if xy ∈ (A : Set (BitString N)) ×ˢ (B : Set (BitString N)) then (xiDist N p hp xy).toReal
       else 0) =
      ∑ x ∈ A, ∑ y ∈ B, (xiDist N p hp (x, y)).toReal := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : BitString N, ∑ y : BitString N,
          (if (x, y) ∈ (A : Set (BitString N)) ×ˢ (B : Set (BitString N)) then
            (xiDist N p hp (x, y)).toReal else 0)
          = ∑ x : BitString N, if x ∈ A then ∑ y ∈ B, (xiDist N p hp (x, y)).toReal else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ A
              · simp [hx, Finset.sum_ite_mem]
              · simp [hx]
      _ = ∑ x ∈ A, ∑ y ∈ B, (xiDist N p hp (x, y)).toReal := by
            simp [Finset.sum_ite_mem]
  rw [xiRectProb, ← hset]
  refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> rfl

/-! ### Fourier Sampling and Distributed Fourier Sampling distributions -/

/-- The Fourier sampling distribution `p_h(s) = (2^{-n} ∑_x (-1)^{s · x} h(x))^2` on `BitString n`
for a Boolean function `h : BitString n → Bool` read as `±1` via `signVal`. -/
noncomputable def fourierSamplingDist (n : ℕ) (h : BooleanFunction n) : PMF (BitString n) :=
  PMF.ofFintype
    (fun s => ENNReal.ofReal (fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2))
    <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        Equiv.sum_comp (bitStringEquivFinset n)
          (fun S => fourierCoeff (fun x => signVal (h x)) S ^ 2),
        sum_fourierCoeff_sq_signVal, ENNReal.ofReal_one]

/-- Pointwise `ℝ≥0∞` probability mass of `fourierSamplingDist n h`. -/
theorem fourierSamplingDist_apply (n : ℕ) (h : BooleanFunction n) (s : BitString n) :
    fourierSamplingDist n h s =
      ENNReal.ofReal (fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2) := by
  rw [fourierSamplingDist, PMF.ofFintype_apply]

/-- Pointwise real probability mass of `fourierSamplingDist n h`. -/
theorem toReal_fourierSamplingDist_apply (n : ℕ) (h : BooleanFunction n) (s : BitString n) :
    (fourierSamplingDist n h s).toReal =
      fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2 := by
  simp [fourierSamplingDist, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The Distributed Fourier Sampling target distribution `p_{fg}` (eq. `eq:pfg`) for Alice's
input `f` and Bob's input `g`. Since `signVal (xor (f x) (g x)) = signVal (f x) * signVal (g x)`,
this is the Fourier sampling distribution of `x ↦ f(x) g(x)`. -/
noncomputable def dfsDist (n : ℕ) (f g : BooleanFunction n) : PMF (BitString n) :=
  fourierSamplingDist n fun x => xor (f x) (g x)

/-- `dfsDist n f g` equals `fourierSamplingDist n (fun x => xor (f x) (g x))`. -/
theorem dfsDist_eq_fourierSamplingDist (n : ℕ) (f g : BooleanFunction n) :
    dfsDist n f g = fourierSamplingDist n (fun x => xor (f x) (g x)) := by rfl

/-- At `s = 0^n`, `dfsDist n f g (0^n)` equals `(2^{-n} ∑_x f(x) g(x))^2`. -/
theorem toReal_dfsDist_zero (n : ℕ) (f g : BooleanFunction n) :
    (dfsDist n f g (fun _ => false)).toReal =
      ((∑ x : BitString n, signVal (f x) * signVal (g x)) / 2 ^ n) ^ 2 := by
  rw [dfsDist, toReal_fourierSamplingDist_apply, bitStringEquivFinset_zero,
    fourierCoeff_eq_sum]
  simp only [chi_empty, mul_one, signVal_xor, Fintype.card_fin]

/-- Explicit formula for `dfsDist n f g s` matching eq. `eq:pfg` (`commcomp-v7.tex:146`). -/
theorem toReal_dfsDist_apply (n : ℕ) (f g : BooleanFunction n) (s : BitString n) :
    (dfsDist n f g s).toReal =
      ((∑ x : BitString n,
        chi ℝ (bitStringEquivFinset n s) x * signVal (f x) * signVal (g x)) / 2 ^ n) ^ 2 := by
  rw [dfsDist, toReal_fourierSamplingDist_apply, fourierCoeff_eq_sum, Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [signVal_xor]
  ring

/-! ### Communication sampling protocols (DFS, DQS, DDFS) -/

/-- Output distribution of a public-coin protocol with Bob-local output `PublicCoin X Y (Y → Z)`
on inputs `(x, y)`. -/
noncomputable def bobOutputDist {X Y Z : Type*} (μ : PublicCoin X Y (Y → Z)) (x : X) (y : Y) :
    PMF Z :=
  μ.map fun p => p.run x y y

/-- Pushforward formula for `bobOutputDist`. -/
theorem bobOutputDist_eq_map {X Y Z : Type*} (μ : PublicCoin X Y (Y → Z)) (x : X) (y : Y) :
    bobOutputDist μ x y = μ.map fun p => p.run x y y := by rfl

/-- Output distribution of a transcript-output public-coin protocol `PublicCoin X Y Z` on
`(x, y)`. -/
noncomputable def transcriptOutputDist {X Y Z : Type*} (μ : PublicCoin X Y Z) (x : X) (y : Y) :
    PMF Z :=
  μ.map fun p => p.run x y

/-- Pushforward formula for `transcriptOutputDist`. -/
theorem transcriptOutputDist_eq_map {X Y Z : Type*} (μ : PublicCoin X Y Z) (x : X) (y : Y) :
    transcriptOutputDist μ x y = μ.map fun p => p.run x y := by rfl

/-- Embed a transcript-output public-coin protocol into a Bob-local-output protocol without
changing its depth or output distribution. -/
noncomputable def embedTranscriptProtocol {X Y Z : Type*} (μ : PublicCoin X Y Z) :
    PublicCoin X Y (Y → Z) :=
  μ.map (Protocol.map fun z _ => z)

/-- Embedding a transcript-output protocol preserves its output distribution. -/
theorem bobOutputDist_embedTranscriptProtocol {X Y Z : Type*} (μ : PublicCoin X Y Z)
    (x : X) (y : Y) :
    bobOutputDist (embedTranscriptProtocol μ) x y = transcriptOutputDist μ x y := by
  unfold bobOutputDist embedTranscriptProtocol transcriptOutputDist
  rw [PMF.map_comp]
  congr 1
  funext p
  simp

/-- Embedding a transcript-output protocol does not increase its depth. -/
theorem depth_embedTranscriptProtocol_le {X Y Z : Type*} (μ : PublicCoin X Y Z) :
    (embedTranscriptProtocol μ).depth ≤ μ.depth := by
  rw [PublicCoin.depth_le_iff]
  intro q hq
  rw [embedTranscriptProtocol, PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  simpa only [Protocol.depth_map] using PublicCoin.depth_le_depth hp

/-- A two-way public-coin protocol (with Bob-local output) solves Distributed Fourier Sampling on
`n` qubits with `ℓ₁` inaccuracy `ε` if for all `f, g : {0, 1}^n → {±1}`, Bob's output distribution
is within `ℓ₁` distance `ε` of `p_{fg}`. -/
@[expose] def SolvesDFS (n : ℕ) (ε : ℝ)
    (μ : PublicCoin (BooleanFunction n) (BooleanFunction n) (BooleanFunction n → BitString n)) :
    Prop :=
  ∀ f g : BooleanFunction n, l1Dist (bobOutputDist μ f g) (dfsDist n f g) ≤ ε

/-- Transcript-output specialization of `SolvesDFS`. -/
@[expose] def SolvesDFSTranscript (n : ℕ) (ε : ℝ)
    (μ : PublicCoin (BooleanFunction n) (BooleanFunction n) (BitString n)) : Prop :=
  ∀ f g : BooleanFunction n, l1Dist (transcriptOutputDist μ f g) (dfsDist n f g) ≤ ε

/-- Any transcript-output DFS protocol yields a Bob-local-output DFS protocol of at most the same
depth. -/
theorem SolvesDFSTranscript.toSolvesDFS {n : ℕ} {ε : ℝ}
    {μ : PublicCoin (BooleanFunction n) (BooleanFunction n) (BitString n)}
    (h : SolvesDFSTranscript n ε μ) :
    SolvesDFS n ε (embedTranscriptProtocol μ) := by
  intro f g
  rw [bobOutputDist_embedTranscriptProtocol]
  exact h f g

/-- A two-way public-coin protocol solves Distributed Quantum Sampling on `n` qubits with `ℓ₁`
inaccuracy `ε` if for every pure `n`-qubit unit state `|ψ⟩` held by Alice and every `2^n`-outcome
POVM `M` held by Bob, Bob's output distribution is within `ℓ₁` distance `ε` of `M.measure ψ`. -/
@[expose] def SolvesDQS (n : ℕ) (ε : ℝ)
    (μ : PublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
      (Cslib.Quantum.POVM (BitString n) (BitString n))
      (Cslib.Quantum.POVM (BitString n) (BitString n) → BitString n)) : Prop :=
  ∀ (ψ : Metric.sphere (0 : EuclideanSpace ℂ (BitString n)) 1)
    (M : Cslib.Quantum.POVM (BitString n) (BitString n)),
    l1Dist (bobOutputDist μ ψ M) (M.measure ψ.1 (mem_sphere_zero_iff_norm.mp ψ.2)) ≤ ε

/-- Joint output distribution of a two-output public-coin protocol where Alice locally outputs a
value in `S` and Bob locally outputs a value in `T`. -/
noncomputable def localPairOutputDist {X Y S T : Type*}
    (μ : PublicCoin X Y ((X → S) × (Y → T))) (x : X) (y : Y) : PMF (S × T) :=
  μ.map fun p => ((p.run x y).1 x, (p.run x y).2 y)

/-- Pushforward formula for `localPairOutputDist`. -/
theorem localPairOutputDist_eq_map {X Y S T : Type*}
    (μ : PublicCoin X Y ((X → S) × (Y → T))) (x : X) (y : Y) :
    localPairOutputDist μ x y = μ.map fun p => ((p.run x y).1 x, (p.run x y).2 y) := by rfl

/-- A distribution `q` on `{0,1}^n × {0,1}^n` is a valid Doubly Distributed Fourier Sampling
target for `(f, g)` if `Pr_{(s, t) ~ q}[s ⊕ t = u] = p_{fg}(u)` for all `u ∈ {0,1}^n`. -/
@[expose] def IsDDFSTarget (n : ℕ) (f g : BooleanFunction n) (q : PMF (BitString n × BitString n)) :
    Prop :=
  q.map (fun st => fun i => xor (st.1 i) (st.2 i)) = dfsDist n f g

/-- Characterization of `IsDDFSTarget` via the XOR pushforward of `q`. -/
theorem isDDFSTarget_iff {n : ℕ} {f g : BooleanFunction n}
    {q : PMF (BitString n × BitString n)} :
    IsDDFSTarget n f g q ↔
      q.map (fun st => fun i => xor (st.1 i) (st.2 i)) = dfsDist n f g :=
  Iff.rfl

/-- A two-way public-coin protocol solves Doubly Distributed Fourier Sampling (DDFS) on `n` qubits
with `ℓ₁` inaccuracy `ε` if for all `f, g`, its joint output distribution `(s, t)` is within `ℓ₁`
distance `ε` of some valid DDFS target distribution `q_{fg}`. -/
@[expose] def SolvesDDFS (n : ℕ) (ε : ℝ)
    (μ : PublicCoin (BooleanFunction n) (BooleanFunction n)
      ((BooleanFunction n → BitString n) × (BooleanFunction n → BitString n))) : Prop :=
  ∀ f g : BooleanFunction n,
    ∃ q : PMF (BitString n × BitString n),
      IsDDFSTarget n f g q ∧ l1Dist (localPairOutputDist μ f g) q ≤ ε

/-! ### Classical query sampling models (Corollary `cor:query` and Appendix B) -/

/-- A randomized classical query algorithm for sampling: a distribution over deterministic decision
trees. -/
abbrev RandQuerySampler (ι β : Type*) : Type _ :=
  PMF (DecisionTree ι β)

/-- Worst-case query depth of a randomized query sampler. -/
noncomputable def RandQuerySampler.depth {ι β : Type*} (μ : RandQuerySampler ι β) : ℕ∞ :=
  Cslib.Probability.PMF.maxCost DecisionTree.depth μ

/-- `maxCost` characterization of `RandQuerySampler.depth`. -/
theorem RandQuerySampler.depth_eq_maxCost {ι β : Type*} (μ : RandQuerySampler ι β) :
    μ.depth = Cslib.Probability.PMF.maxCost DecisionTree.depth μ := by rfl

/-- Output distribution of a randomized query sampler on input `h`. -/
noncomputable def RandQuerySampler.outputDist {ι β : Type*} (μ : RandQuerySampler ι β)
    (h : ι → Bool) : PMF β :=
  μ.map fun t => t.eval h

/-- Pushforward formula for `RandQuerySampler.outputDist`. -/
theorem RandQuerySampler.outputDist_eq_map {ι β : Type*} (μ : RandQuerySampler ι β)
    (h : ι → Bool) : μ.outputDist h = μ.map fun t => t.eval h := by rfl

/-- A randomized query sampler solves Fourier Sampling on `n` qubits with `ℓ₁` inaccuracy `ε`. -/
@[expose] def SolvesFourierSampling (n : ℕ) (ε : ℝ)
    (μ : RandQuerySampler (BitString n) (BitString n)) : Prop :=
  ∀ h : BooleanFunction n, l1Dist (μ.outputDist h) (fourierSamplingDist n h) ≤ ε

/-- A deterministic classical query algorithm for sampling (Appendix B): a deterministic decision
tree whose leaves are probability distributions over outputs. -/
abbrev DetQuerySampler (ι β : Type*) : Type _ :=
  DecisionTree ι (PMF β)

/-- A deterministic query sampler solves Fourier Sampling on `n` qubits with `ℓ₁` inaccuracy `ε`. -/
@[expose] def SolvesFourierSamplingDet (n : ℕ) (ε : ℝ)
    (T : DetQuerySampler (BitString n) (BitString n)) : Prop :=
  ∀ h : BooleanFunction n, l1Dist (T.eval h) (fourierSamplingDist n h) ≤ ε

/-! ### Correlated Gaussian distribution `Ξ_η` (Section 4) -/

/-- The standard `N`-dimensional Gaussian measure `γ^N` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def stdGaussN (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  stdGaussian (EuclideanSpace ℝ (Fin N))

/-- Characterization of `stdGaussN`. -/
theorem stdGaussN_eq (N : ℕ) :
    stdGaussN N = stdGaussian (EuclideanSpace ℝ (Fin N)) := by rfl

instance isProbabilityMeasure_stdGaussN (N : ℕ) : IsProbabilityMeasure (stdGaussN N) := by
  unfold stdGaussN
  infer_instance

/-- The correlated Gaussian distribution `Ξ_η` on `ℝ^N × ℝ^N` formed by drawing independent
`x, z ~ γ^N` and returning `(x, η x + √(1 - η²) z)` (`commcomp-v7.tex:462`). -/
noncomputable def gaussCorrelated (N : ℕ) (η : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  ((stdGaussN N).prod (stdGaussN N)).map
    fun p => (p.1, η • p.1 + Real.sqrt (1 - η ^ 2) • p.2)

/-- Pushforward formula for `gaussCorrelated`. -/
theorem gaussCorrelated_eq (N : ℕ) (η : ℝ) :
    gaussCorrelated N η =
      ((stdGaussN N).prod (stdGaussN N)).map
        fun p => (p.1, η • p.1 + Real.sqrt (1 - η ^ 2) • p.2) := by rfl

instance isProbabilityMeasure_gaussCorrelated (N : ℕ) (η : ℝ) :
    IsProbabilityMeasure (gaussCorrelated N η) := by
  refine ⟨?_⟩
  unfold gaussCorrelated
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-! ### Vector in Subspace and measure-valued public-coin protocols (Appendix A) -/

/-- A two-outcome projective measurement `{M, I - M}` on `ℂ^N`, represented by its Hermitian
idempotent projection matrix `M`. -/
@[ext]
structure ProjectiveMeasurement (N : ℕ) where
  /-- The projection matrix `M`. -/
  mat : Matrix (Fin N) (Fin N) ℂ
  /-- `M` is Hermitian. -/
  isHermitian : mat.IsHermitian
  /-- `M` is idempotent (`M² = M`). -/
  mul_self : mat * mat = mat

/-- The acceptance probability `⟨ψ|M|ψ⟩ = Re(ψ† M ψ)` of a projective measurement `M` on `ψ`. -/
noncomputable def ProjectiveMeasurement.acceptProb {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (star ψ.ofLp ⬝ᵥ (M.mat *ᵥ ψ.ofLp)).re

/-- Explicit formula for `ProjectiveMeasurement.acceptProb`. -/
theorem ProjectiveMeasurement.acceptProb_eq {N : ℕ} (M : ProjectiveMeasurement N)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    M.acceptProb ψ = (star ψ.ofLp ⬝ᵥ (M.mat *ᵥ ψ.ofLp)).re := by rfl

/-- A measure-valued public-coin classical communication protocol with arbitrary measurable shared
randomness space `(Ω, μ)` and deterministic two-way protocols `proto ω` of worst-case depth at
most `cost`. -/
structure MeasurePublicCoin (X Y Z : Type*) where
  /-- The shared randomness sample space. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Shared randomness probability measure. -/
  μ : @Measure Ω mΩ
  /-- `μ` is a probability measure. -/
  isProb : @IsProbabilityMeasure Ω mΩ μ
  /-- Deterministic protocol run for each random seed `ω`. -/
  proto : Ω → Protocol X Y Z
  /-- Worst-case communication bit bound. -/
  cost : ℕ
  /-- Every deterministic protocol communicates at most `cost` bits. -/
  depth_le : ∀ ω, (proto ω).depth ≤ cost

/-- A measure-valued public-coin protocol solves the bounded-error Vector in Subspace problem on
`ℂ^N` with failure probability at most `δ` if it outputs `true` with probability `≥ 1 - δ`
whenever `⟨ψ|M|ψ⟩ ≥ 2/3` and `false` with probability `≥ 1 - δ` whenever `⟨ψ|M|ψ⟩ ≤ 1/3`. -/
@[expose] def MeasurePublicCoin.SolvesVectorInSubspace {N : ℕ}
    (P : MeasurePublicCoin (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (ProjectiveMeasurement N) Bool)
    (δ : ℝ) : Prop :=
  ∀ (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (M : ProjectiveMeasurement N),
    (2 / 3 ≤ M.acceptProb ψ.1 →
      P.μ.real {ω | (P.proto ω).run ψ M = false} ≤ δ) ∧
    (M.acceptProb ψ.1 ≤ 1 / 3 →
      P.μ.real {ω | (P.proto ω).run ψ M = true} ≤ δ)

end Papers.arxiv_1612_06546
