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
public import Papers.arxiv_1612_06546.XiFacts

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity Lemmas (Section 3.1 / Section 3)

This module formalizes Section 3 (`commcomp-v7.tex:304-321, 361-454`) of Ashley Montanaro,
*Quantum states cannot be transmitted efficiently classically* (`arXiv:1612.06546`):

- **Lemma `lem:proto`** (`proto_rectangle_characterization` and
  `proto_rectangle_characterization_transcript`): any two-outcome public-coin communication protocol
  communicating at most `c` bits admits a nonnegative weight function `ρ` on rectangles such that
  for every input distribution `μ`, its acceptance probability is `∑_R ρ(R) μ(R)` and equals
  `η + ∑_{R : μ(R) ≥ 2^{-2c}} ρ(R) μ(R)` for some `η ∈ [0, 2^{-c})`.
- **Lemma `lem:prototoaccprob`** (`dfs_to_two_outcome_expectations` and
  `dfs_to_two_outcome_expectations_literal`): reduction from a Distributed Fourier Sampling
  protocol to a two-outcome communication protocol whose expected acceptance probabilities under
  `ξ_{-√(b/N)}`, `ξ_0`, and `ξ_{√(b/N)}` lie tightly near `1 / (4N)`, `(b + 1) β / (4N)`, and
  `(4b + 1) β / (4N)`.
-/

public section

open scoped BigOperators ENNReal
open Cslib Cslib.BitString Cslib.Communication Cslib.Probability

namespace Papers.arxiv_1612_06546

/-! ### Lemma `lem:proto`: rectangle characterization of public-coin protocols -/

/-- The probability of a combinatorial rectangle `R = (A, B)` under a finite distribution `ν`. -/
noncomputable def rectProb {X Y : Type*} (ν : PMF (X × Y)) (R : Finset X × Finset Y) : ℝ :=
  ∑ x ∈ R.1, ∑ y ∈ R.2, (ν (x, y)).toReal

/-- `rectProb` is nonnegative. -/
theorem rectProb_nonneg {X Y : Type*} (ν : PMF (X × Y)) (R : Finset X × Finset Y) :
    0 ≤ rectProb ν R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- `rectProb` under `xiDist` coincides with `xiRectProb`. -/
theorem rectProb_xiDist {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (R : Finset (BitString N) × Finset (BitString N)) :
    rectProb (xiDist N p hp) R = xiRectProb p hp R.1 R.2 := by
  rw [rectProb, xiRectProb_eq_sum]

/-- Acceptance probability of a Bob-local-output two-outcome public-coin protocol `μ` on inputs
drawn from `ν`. -/
noncomputable def bobAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (ν : PMF (X × Y)) : ℝ :=
  ∑ xy : X × Y, (ν xy).toReal * ((bobOutputDist μ xy.1 xy.2) true).toReal

/-- Acceptance probability of a deterministic Bob-local-output protocol `p` on inputs
drawn from `ν`. -/
noncomputable def detAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (ν : PMF (X × Y)) : ℝ :=
  ∑ xy : X × Y, (ν xy).toReal * (if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0)

/-- The accepting rectangle associated with leaf `i` of a Bob-local-output deterministic
protocol. -/
noncomputable def acceptLeafRect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (i : Fin p.leafCount) : Finset X × Finset Y := by
  classical
  exact
    (Finset.univ.filter fun x => x ∈ p.leafAlice i,
     Finset.univ.filter fun y => y ∈ p.leafBob i ∧ p.leafOutput i y = true)

/-- The set of nonempty accepting rectangles of a deterministic Bob-local-output protocol. -/
noncomputable def acceptRects {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) : Finset (Finset X × Finset Y) := by
  classical
  exact (Finset.univ.filter fun i : Fin p.leafCount =>
      (acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty).image
    (acceptLeafRect p)

/-- A deterministic protocol of depth `d` has at most `2 ^ d` nonempty accepting rectangles. -/
theorem card_acceptRects_le_two_pow_depth {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) :
    (acceptRects p).card ≤ 2 ^ p.depth := by
  classical
  calc
    (acceptRects p).card
        ≤ (Finset.univ.filter fun i : Fin p.leafCount =>
            (acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty).card :=
          Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin p.leafCount)).card := Finset.card_filter_le _ _
    _ = p.leafCount := by simp
    _ ≤ 2 ^ p.depth := p.leafCount_le_two_pow_depth

/-- Distinct leaves with nonempty accepting rectangles produce distinct rectangles. -/
private theorem acceptLeafRect_injOn {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) :
    Set.InjOn (acceptLeafRect p)
      {i : Fin p.leafCount | (acceptLeafRect p i).1.Nonempty ∧
        (acceptLeafRect p i).2.Nonempty} := by
  classical
  intro i hi j hj heq
  obtain ⟨x, hx⟩ := hi.1
  obtain ⟨y, hy⟩ := hi.2
  have hxi : x ∈ p.leafAlice i := by
    simpa [acceptLeafRect] using hx
  have hyi : y ∈ p.leafBob i := by
    have : y ∈ p.leafBob i ∧ p.leafOutput i y = true := by simpa [acceptLeafRect] using hy
    exact this.1
  have hxj : x ∈ p.leafAlice j := by
    have hx' : x ∈ (acceptLeafRect p j).1 := heq ▸ hx
    simpa [acceptLeafRect] using hx'
  have hyj : y ∈ p.leafBob j := by
    have hy' : y ∈ (acceptLeafRect p j).2 := heq ▸ hy
    have : y ∈ p.leafBob j ∧ p.leafOutput j y = true := by simpa [acceptLeafRect] using hy'
    exact this.1
  exact (Protocol.leaf_eq_iff.mpr ⟨hxi, hyi⟩).symm.trans (Protocol.leaf_eq_iff.mpr ⟨hxj, hyj⟩)

/-- The acceptance probability of a deterministic protocol equals the sum of `rectProb ν R` over
its nonempty accepting rectangles. -/
theorem detAcceptProb_eq_sum_acceptRects {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (ν : PMF (X × Y)) :
    detAcceptProb p ν = ∑ R ∈ acceptRects p, rectProb ν R := by
  classical
  have hsum_leaves :
      detAcceptProb p ν = ∑ i : Fin p.leafCount, rectProb ν (acceptLeafRect p i) := by
    unfold detAcceptProb
    rw [Fintype.sum_prod_type, Protocol.sum_eq_sum_leaves p]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rectProb acceptLeafRect
    dsimp only
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxa : x ∈ p.leafAlice i := (Finset.mem_filter.mp hx).2
    have hfilt :
        (Finset.univ.filter fun y => y ∈ p.leafBob i ∧ p.leafOutput i y = true) =
          (Finset.univ.filter fun y => y ∈ p.leafBob i).filter fun y => p.leafOutput i y =
            true := by
      ext y; simp
    conv_rhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyb : y ∈ p.leafBob i := (Finset.mem_filter.mp hy).2
    rw [Protocol.run_eq_leafOutput hxa hyb]
    cases p.leafOutput i y <;> simp
  rw [hsum_leaves, acceptRects, Finset.sum_image]
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hnot : ¬ ((acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty) := by
      simpa using hi
    rcases not_and_or.mp hnot with h1 | h2
    · rw [rectProb, Finset.not_nonempty_iff_eq_empty.mp h1, Finset.sum_empty]
    · rw [rectProb]
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.sum_empty]
  · intro i hi j hj heq
    exact acceptLeafRect_injOn p (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 heq

/-- For a public-coin protocol, `bobAcceptProb μ ν` is the `μ`-expectation of
`detAcceptProb p ν`. -/
private theorem bobAcceptProb_eq_tsum_detAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (ν : PMF (X × Y)) :
    bobAcceptProb μ ν = ∑' p : Protocol X Y (Y → Bool), (μ p).toReal * detAcceptProb p ν := by
  have hμ_sum : Summable fun p => (μ p).toReal := by
    have h1 : Summable fun p => (μ p).toNNReal :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal] using NNReal.summable_coe.mpr h1
  have hpoint (x : X) (y : Y) :
      ((bobOutputDist μ x y) true).toReal =
        ∑' p : Protocol X Y (Y → Bool),
          (μ p).toReal * (if p.run x y y then (1 : ℝ) else 0) := by
    rw [bobOutputDist_eq_map, PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun p => by
        split_ifs
        · exact μ.apply_ne_top p
        · exact ENNReal.zero_ne_top)]
    refine tsum_congr fun p => ?_
    cases p.run x y y <;> simp
  unfold bobAcceptProb detAcceptProb
  simp_rw [hpoint, ← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (f := fun xy p =>
      (ν xy).toReal * ((μ p).toReal * if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0))]
  · refine tsum_congr fun p => ?_
    refine Finset.sum_congr rfl fun xy _ => by ring
  · intro xy _
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hμ_sum
    have hν1 : (ν xy).toReal ≤ 1 := by
      have h := PMF.coe_le_one ν xy
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
    have hite : (if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc
      (ν xy).toReal * ((μ p).toReal * if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0)
          ≤ 1 * ((μ p).toReal * 1) := by gcongr
      _ = (μ p).toReal := by ring

/-- **Lemma `lem:proto`** (`commcomp-v7.tex:304-311, 366-388`):
let `μ` be a two-outcome public-coin communication protocol communicating at most `c` bits.
Then there exists a nonnegative function `ρ` on rectangles `R = A × B` such that for every input
distribution `ν`,
`Pr[μ accepts (x, y)] = ∑_R ρ(R) ν(R) = η + ∑_{R : ν(R) ≥ 2^{-2c}} ρ(R) ν(R)`
for some `η ∈ [0, 2^{-c})`. -/
theorem proto_rectangle_characterization {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (c : ℕ) (hc : μ.depth ≤ c) :
    ∃ ρ : Finset X × Finset Y → ℝ,
      (∀ R, 0 ≤ ρ R) ∧
      ∀ ν : PMF (X × Y),
        bobAcceptProb μ ν = ∑ R : Finset X × Finset Y, ρ R * rectProb ν R ∧
        ∃ η : ℝ, 0 ≤ η ∧ η < ((2 ^ c : ℝ))⁻¹ ∧
          bobAcceptProb μ ν =
            η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
              ρ R * rectProb ν R := by
  classical
  have hμ_sum : Summable fun p => (μ p).toReal := by
    have h1 : Summable fun p => (μ p).toNNReal :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal] using NNReal.summable_coe.mpr h1
  have hμ_tsum_one : ∑' p : Protocol X Y (Y → Bool), (μ p).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun p => μ.apply_ne_top p), μ.tsum_coe, ENNReal.toReal_one]
  let ρ : Finset X × Finset Y → ℝ := fun R =>
    ∑' p : Protocol X Y (Y → Bool), if R ∈ acceptRects p then (μ p).toReal else 0
  have hρ_summable (R : Finset X × Finset Y) :
      Summable fun p : Protocol X Y (Y → Bool) => if R ∈ acceptRects p then (μ p).toReal else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hμ_sum
  refine ⟨ρ, fun R => tsum_nonneg fun p => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl],
    fun ν => ?_⟩
  have htotal : bobAcceptProb μ ν = ∑ R : Finset X × Finset Y, ρ R * rectProb ν R := by
    rw [bobAcceptProb_eq_tsum_detAcceptProb]
    simp_rw [detAcceptProb_eq_sum_acceptRects]
    have hinner (p : Protocol X Y (Y → Bool)) :
        (μ p).toReal * ∑ R ∈ acceptRects p, rectProb ν R =
          ∑ R : Finset X × Finset Y,
            (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R := by
      rw [Finset.mul_sum]
      symm
      calc
        ∑ R : Finset X × Finset Y,
            (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R
            = ∑ R : Finset X × Finset Y,
                if R ∈ acceptRects p then (μ p).toReal * rectProb ν R else 0 :=
              Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
        _ = ∑ R ∈ Finset.univ.filter (fun R => R ∈ acceptRects p),
              (μ p).toReal * rectProb ν R := (Finset.sum_filter _ _).symm
        _ = ∑ R ∈ acceptRects p, (μ p).toReal * rectProb ν R := by
              congr 1; ext R; simp
    simp_rw [hinner]
    rw [Summable.tsum_finsetSum (fun R _ => (hρ_summable R).mul_right (rectProb ν R))]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [tsum_mul_right]
  refine ⟨htotal, ?_⟩
  -- Split into small rectangles (`rectProb ν R < 2^{-2c}`) and large rectangles (`≥ 2^{-2c}`).
  let η : ℝ :=
    ∑ R : Finset X × Finset Y with rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹,
      ρ R * rectProb ν R
  have hsplit :
      bobAcceptProb μ ν =
        η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
          ρ R * rectProb ν R := by
    rw [htotal]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset X × Finset Y))
      (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹) (fun R => ρ R * rectProb ν R)).symm
    simpa only [not_lt] using hpart
  refine ⟨η, ?_, ?_, hsplit⟩
  · exact Finset.sum_nonneg fun R _ => mul_nonneg
      (tsum_nonneg fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (rectProb_nonneg ν R)
  · -- Show `η < 2^{-c}` by writing `η` as a `μ`-average of terms strictly `< 2^{-c}`.
    have hη_eq :
        η = ∑' p : Protocol X Y (Y → Bool),
          (μ p).toReal *
            ∑ R ∈ (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹),
              rectProb ν R := by
      dsimp only [η, ρ]
      have hterm (R : Finset X × Finset Y) :
          (∑' p, if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R =
            ∑' p, (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R :=
        (tsum_mul_right).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun R _ => (hρ_summable R).mul_right (rectProb ν R))]
      refine tsum_congr fun p => ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      have hf :
          ∑ R : Finset X × Finset Y,
              (if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R else 0) =
            ∑ R ∈ acceptRects p,
              if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                (μ p).toReal * rectProb ν R else 0 := by
        calc
          ∑ R : Finset X × Finset Y,
              (if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R else 0)
              = ∑ R : Finset X × Finset Y,
                  if R ∈ acceptRects p then
                    (if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                      (μ p).toReal * rectProb ν R else 0)
                  else 0 :=
                Finset.sum_congr rfl fun R _ => by
                  by_cases h1 : R ∈ acceptRects p <;>
                    by_cases h2 : rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ <;>
                    simp [h1, h2]
          _ = ∑ R ∈ Finset.univ.filter (fun R => R ∈ acceptRects p),
                if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                  (μ p).toReal * rectProb ν R else 0 := (Finset.sum_filter _ _).symm
          _ = ∑ R ∈ acceptRects p,
                if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                  (μ p).toReal * rectProb ν R else 0 := by
                congr 1; ext R; simp
      exact hf
    rw [hη_eq]
    let g : Protocol X Y (Y → Bool) → ℝ := fun p =>
      ∑ R ∈ (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹), rectProb ν R
    have hg_lt (p : Protocol X Y (Y → Bool)) (hp : p ∈ μ.support) :
        g p < ((2 ^ c : ℝ))⁻¹ := by
      have hpdepth : p.depth ≤ c := by
        have h := (PublicCoin.depth_le_iff.mp hc) p hp
        exact_mod_cast h
      set S := (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹)
      by_cases hS : S.Nonempty
      · have hlt : ∑ R ∈ S, rectProb ν R < ∑ _R ∈ S, ((2 ^ (2 * c) : ℝ))⁻¹ :=
          Finset.sum_lt_sum_of_nonempty hS fun R hR => (Finset.mem_filter.mp hR).2
        have hcard : S.card ≤ 2 ^ c :=
          (Finset.card_filter_le _ _).trans ((card_acceptRects_le_two_pow_depth p).trans
            (Nat.pow_le_pow_right (by norm_num) hpdepth))
        have hle : (S.card : ℝ) * ((2 ^ (2 * c) : ℝ))⁻¹ ≤ ((2 ^ c : ℝ))⁻¹ := by
          calc
            (S.card : ℝ) * ((2 ^ (2 * c) : ℝ))⁻¹
                ≤ ((2 ^ c : ℝ)) * ((2 ^ (2 * c) : ℝ))⁻¹ := by
                  gcongr
                  exact_mod_cast hcard
            _ = ((2 ^ c : ℝ))⁻¹ := by
                  rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
                    one_mul]
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        exact lt_of_lt_of_le hlt hle
      · dsimp only [g]
        change ∑ R ∈ S, rectProb ν R < ((2 ^ c : ℝ))⁻¹
        rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        positivity
    -- Since `μ.support` is nonempty and `g p < 2^{-c}` for every `p ∈ μ.support`, the `μ`-average
    -- is strictly less than `2^{-c}`.
    obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
    have hdiff_nonneg (p : Protocol X Y (Y → Bool)) :
        0 ≤ (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) := by
      by_cases hp : p ∈ μ.support
      · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg_lt p hp).le)
      · rw [(PMF.apply_eq_zero_iff μ p).mpr hp, ENNReal.toReal_zero, zero_mul]
    have hdiff_pos : 0 < (μ p₀).toReal * (((2 ^ c : ℝ))⁻¹ - g p₀) := by
      have hμp₀ : 0 < (μ p₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff μ p₀).mp hp₀) (μ.apply_ne_top p₀)
      exact mul_pos hμp₀ (sub_pos.mpr (hg_lt p₀ hp₀))
    have hsum_g : Summable fun p => (μ p).toReal * g p := by
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => rectProb_nonneg ν _))
        (fun p => ?_) (hμ_sum.mul_right (((2 ^ c : ℝ))⁻¹))
      by_cases hp : p ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hg_lt p hp).le ENNReal.toReal_nonneg
      · rw [(PMF.apply_eq_zero_iff μ p).mpr hp, ENNReal.toReal_zero, zero_mul, zero_mul]
    have hsum_diff : Summable fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) := by
      have heq : (fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p)) =
          fun p => (μ p).toReal * ((2 ^ c : ℝ))⁻¹ - (μ p).toReal * g p := by
        ext p; ring
      rw [heq]
      exact (hμ_sum.mul_right _).sub hsum_g
    have htsum_pos : 0 < ∑' p, (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) :=
      lt_of_lt_of_le hdiff_pos (hsum_diff.le_tsum p₀ fun p _ => hdiff_nonneg p)
    have htsum_eq :
        ∑' p, (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) =
          ((2 ^ c : ℝ))⁻¹ - ∑' p, (μ p).toReal * g p := by
      have heq : (fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p)) =
          fun p => (μ p).toReal * ((2 ^ c : ℝ))⁻¹ - (μ p).toReal * g p := by
        ext p; ring
      rw [heq, (hμ_sum.mul_right _).tsum_sub hsum_g, tsum_mul_right, hμ_tsum_one, one_mul]
    linarith

/-- Transcript-output specialization of Lemma `lem:proto`. -/
theorem proto_rectangle_characterization_transcript {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y Bool) (c : ℕ) (hc : μ.depth ≤ c) :
    ∃ ρ : Finset X × Finset Y → ℝ,
      (∀ R, 0 ≤ ρ R) ∧
      ∀ ν : PMF (X × Y),
        (∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal) =
          ∑ R : Finset X × Finset Y, ρ R * rectProb ν R ∧
        ∃ η : ℝ, 0 ≤ η ∧ η < ((2 ^ c : ℝ))⁻¹ ∧
          (∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal) =
            η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
              ρ R * rectProb ν R := by
  have hc' : (embedTranscriptProtocol μ).depth ≤ c :=
    (depth_embedTranscriptProtocol_le μ).trans hc
  obtain ⟨ρ, hρ, hmain⟩ := proto_rectangle_characterization (embedTranscriptProtocol μ) c hc'
  refine ⟨ρ, hρ, fun ν => ?_⟩
  have heq :
      bobAcceptProb (embedTranscriptProtocol μ) ν =
        ∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal := by
    unfold bobAcceptProb
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [bobOutputDist_embedTranscriptProtocol]
  rw [← heq]
  exact hmain ν

/-! ### Lemma `lem:prototoaccprob`: from Distributed Fourier Sampling to two-outcome protocols -/

/-- Step 1 of Lemma `lem:prototoaccprob` (eq. `eq:accuracy`, `commcomp-v7.tex:414-422`):
from a DFS protocol on `m` qubits (`M = 2 ^ m`) with `ℓ₁` inaccuracy `ε` and depth `≤ d`,
construct a two-outcome protocol on `BitString M × BitString M` of depth `≤ d` whose acceptance
probability satisfies `𝔼_{(x,y) ~ ξ_0}[|p̃_{xy} - (⟨x, y⟩ / M)²|] ≤ ε / M`. -/
theorem dfs_to_two_outcome_accuracy {m : ℕ} {ε : ℝ} {d : ℕ∞}
    {μ : PublicCoin (BooleanFunction m) (BooleanFunction m) (BooleanFunction m → BitString m)}
    (hsol : SolvesDFS m ε μ) (hd : μ.depth ≤ d) :
    ∃ ν : PublicCoin (BitString (2 ^ m)) (BitString (2 ^ m)) (BitString (2 ^ m) → Bool),
      ν.depth ≤ d ∧
      ∑ xy : BitString (2 ^ m) × BitString (2 ^ m),
          (xiDist (2 ^ m) 0 ⟨by norm_num, by norm_num⟩ xy).toReal *
            |((bobOutputDist ν xy.1 xy.2) true).toReal -
              (pmInner xy.1 xy.2 / (2 ^ m : ℝ)) ^ 2| ≤
        ε / (2 ^ m : ℝ) := by
  classical
  -- Average the `ℓ₁` bound over uniform `(f, g) ∈ BooleanFunction m × BooleanFunction m`.
  let U := PMF.uniformOfFintype (BooleanFunction m × BooleanFunction m)
  have havg :
      ∑ s : BitString m,
        ∑ fg : BooleanFunction m × BooleanFunction m,
          (U fg).toReal * |(bobOutputDist μ fg.1 fg.2 s).toReal - (dfsDist m fg.1 fg.2 s).toReal| ≤
        ε := by
    rw [Finset.sum_comm]
    calc
      ∑ fg : BooleanFunction m × BooleanFunction m,
          ∑ s : BitString m,
            (U fg).toReal *
              |(bobOutputDist μ fg.1 fg.2 s).toReal - (dfsDist m fg.1 fg.2 s).toReal|
          = ∑ fg : BooleanFunction m × BooleanFunction m,
              (U fg).toReal * l1Dist (bobOutputDist μ fg.1 fg.2) (dfsDist m fg.1 fg.2) := by
            refine Finset.sum_congr rfl fun fg _ => ?_
            rw [← Finset.mul_sum, l1Dist_eq_sum]
      _ ≤ ∑ fg : BooleanFunction m × BooleanFunction m, (U fg).toReal * ε :=
            Finset.sum_le_sum fun fg _ =>
              mul_le_mul_of_nonneg_left (hsol fg.1 fg.2) ENNReal.toReal_nonneg
      _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  -- By pigeonhole over `s ∈ BitString m` (card `2 ^ m`), pick `s₀` with average error `≤ ε / 2^m`.
  have hex_s₀ :
      ∃ s₀ : BitString m,
        ∑ fg : BooleanFunction m × BooleanFunction m,
            (U fg).toReal *
              |(bobOutputDist μ fg.1 fg.2 s₀).toReal - (dfsDist m fg.1 fg.2 s₀).toReal| ≤
          ε / (2 ^ m : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hstrict :
        ∑ _s : BitString m, (ε / (2 ^ m : ℝ)) <
          ∑ s : BitString m,
            ∑ fg : BooleanFunction m × BooleanFunction m,
              (U fg).toReal *
                |(bobOutputDist μ fg.1 fg.2 s).toReal - (dfsDist m fg.1 fg.2 s).toReal| :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hnone s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)] at hstrict
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  -- Identify `BitString m ≃ Fin (2 ^ m)` and shift Alice's input by `parityOn S₀`.
  let e : BitString m ≃ Fin (2 ^ m) :=
    Fintype.equivFinOfCardEq (by simp)
  let S₀ : Finset (Fin m) := bitStringEquivFinset m s₀
  let toAlice : BitString (2 ^ m) → BooleanFunction m :=
    fun x z => xor (x (e z)) (parityOn S₀ z)
  let toBob : BitString (2 ^ m) → BooleanFunction m :=
    fun y z => y (e z)
  let transform :
      Protocol (BooleanFunction m) (BooleanFunction m) (BooleanFunction m → BitString m) →
      Protocol (BitString (2 ^ m)) (BitString (2 ^ m)) (BitString (2 ^ m) → Bool) :=
    fun p => (p.comap toAlice toBob).map fun out y => decide (out (toBob y) = s₀)
  refine ⟨μ.map transform, ?_, ?_⟩
  · rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hle : ((transform p).depth : ℕ∞) ≤ μ.depth := by
      simpa [transform] using PublicCoin.depth_le_depth hp
    exact hle.trans hd
  · -- Compare the acceptance probability on `(x, y)` with
    -- `bobOutputDist μ (toAlice x) (toBob y) s₀`.
    have hacc (x y : BitString (2 ^ m)) :
        ((bobOutputDist (μ.map transform) x y) true).toReal =
          ((bobOutputDist μ (toAlice x) (toBob y)) s₀).toReal := by
      rw [bobOutputDist_eq_map, bobOutputDist_eq_map, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      congr 1
      refine tsum_congr fun p => ?_
      simp [transform, eq_comm]
    have hdistsq (x y : BitString (2 ^ m)) :
        (dfsDist m (toAlice x) (toBob y) s₀).toReal = (pmInner x y / (2 ^ m : ℝ)) ^ 2 := by
      rw [toReal_dfsDist_apply]
      congr 2
      have hsum :
          ∑ z : BitString m,
              chi ℝ (bitStringEquivFinset m s₀) z * signVal (toAlice x z) * signVal (toBob y z) =
            pmInner x y := by
        rw [pmInner_eq_sum, ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [toAlice, toBob, signVal_xor, chi_eq_signVal_parityOn, S₀]
        calc
          signVal (parityOn (bitStringEquivFinset m s₀) z) *
              (signVal (x (e z)) * signVal (parityOn (bitStringEquivFinset m s₀) z)) *
              signVal (y (e z))
              = (signVal (parityOn (bitStringEquivFinset m s₀) z) *
                  signVal (parityOn (bitStringEquivFinset m s₀) z)) *
                (signVal (x (e z)) * signVal (y (e z))) := by ring
          _ = signVal (x (e z)) * signVal (y (e z)) := by rw [signVal_mul_self, one_mul]
      rw [hsum]
    -- Reindex the sum using the bijection `(x, y) ↦ (toAlice x, toBob y)`.
    let bij : (BitString (2 ^ m) × BitString (2 ^ m)) ≃
        (BooleanFunction m × BooleanFunction m) :=
      { toFun := fun xy => (toAlice xy.1, toBob xy.2)
        invFun := fun fg =>
          (fun i => xor (fg.1 (e.symm i)) (parityOn S₀ (e.symm i)),
           fun i => fg.2 (e.symm i))
        left_inv := fun ⟨x, y⟩ => by
          ext i
          · dsimp only [toAlice]
            rw [e.apply_symm_apply]
            cases x i <;> cases parityOn S₀ (e.symm i) <;> decide
          · dsimp only [toBob]
            rw [e.apply_symm_apply]
        right_inv := fun ⟨f, g⟩ => by
          ext z
          · dsimp only [toAlice]
            rw [e.symm_apply_apply]
            cases f z <;> cases parityOn S₀ z <;> decide
          · dsimp only [toBob]
            rw [e.symm_apply_apply] }
    have hcard_eq :
        Fintype.card (BitString (2 ^ m) × BitString (2 ^ m)) =
          Fintype.card (BooleanFunction m × BooleanFunction m) :=
      Fintype.card_congr bij
    have hterm (xy : BitString (2 ^ m) × BitString (2 ^ m)) :
        (xiDist (2 ^ m) 0 ⟨by norm_num, by norm_num⟩ xy).toReal *
            |((bobOutputDist (μ.map transform) xy.1 xy.2) true).toReal -
              (pmInner xy.1 xy.2 / (2 ^ m : ℝ)) ^ 2| =
          (U (bij xy)).toReal *
            |(bobOutputDist μ (bij xy).1 (bij xy).2 s₀).toReal -
              (dfsDist m (bij xy).1 (bij xy).2 s₀).toReal| := by
      rw [hacc, ← hdistsq, xiDist_zero_eq_uniform]
      simp only [U, bij, Equiv.coe_fn_mk, PMF.uniformOfFintype_apply, hcard_eq]
    simp_rw [hterm]
    rw [Equiv.sum_comp bij (fun fg => (U fg).toReal *
      |(bobOutputDist μ fg.1 fg.2 s₀).toReal - (dfsDist m fg.1 fg.2 s₀).toReal|)]
    exact hs₀

/-! ### Shared-randomness correlation shift (`commcomp-v7.tex:424-429`) -/

/-- Seed distribution for the shared-randomness correlation shift with parameter `q ∈ [0, 1]`:
for each coordinate `i : Fin N`, independently set `mask i = true` with probability `q` and pick
a uniform bit `c i ∈ Bool`. -/
private noncomputable def shiftSeedWeight (N : ℕ) (q : ℝ) (mc : BitString N × BitString N) : ℝ :=
  ∏ i : Fin N, if mc.1 i then q / 2 else (1 - q) / 2

private theorem shiftSeedWeight_nonneg {N : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (mc : BitString N × BitString N) : 0 ≤ shiftSeedWeight N q mc :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [hq.1, hq.2]

private theorem sum_shiftSeedWeight (N : ℕ) (q : ℝ) :
    ∑ mc : BitString N × BitString N, shiftSeedWeight N q mc = 1 := by
  let e : (Fin N → Bool × Bool) ≃ (BitString N × BitString N) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun xy i => (xy.1 i, xy.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  have hterm (f : Fin N → Bool × Bool) :
      shiftSeedWeight N q (e f) = ∏ i : Fin N, if (f i).1 then q / 2 else (1 - q) / 2 := rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (ab : Bool × Bool) =>
    if ab.1 then q / 2 else (1 - q) / 2)]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- PMF of the shared-randomness shift seed `(mask, c)`. -/
private noncomputable def shiftSeedDist (N : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    PMF (BitString N × BitString N) :=
  PMF.ofFintype (fun mc => ENNReal.ofReal (shiftSeedWeight N q mc)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun mc _ => shiftSeedWeight_nonneg hq mc,
      sum_shiftSeedWeight, ENNReal.ofReal_one]

/-- Apply the local coordinate-replacement shift `(mask, c)` to a bit string `x`. -/
private def applyShift {N : ℕ} (mc : BitString N × BitString N) (x : BitString N) : BitString N :=
  fun i => if mc.1 i then mc.2 i else x i

/-- Applying the shared-randomness shift `(mask, c) ~ shiftSeedDist N q` to `(x, y) ~ xiDist N r`
produces `xiDist N (r + q - r * q)` (`commcomp-v7.tex:424-429`). -/
private theorem xiDist_bind_shift {N : ℕ} {r q : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((xiDist N r hr).bind fun xy =>
      (shiftSeedDist N q hq).map fun mc => (applyShift mc xy.1, applyShift mc xy.2)) =
    xiDist N (r + q - r * q)
      ⟨by nlinarith [hr.1, hr.2, hq.1, hq.2], by nlinarith [hr.1, hr.2, hq.1, hq.2]⟩ := by
  have hrq : r + q - r * q ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [hr.1, hr.2, hq.1, hq.2], by nlinarith [hr.1, hr.2, hq.1, hq.2]⟩
  ext ab
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ ab) (PMF.apply_ne_top _ ab)).mp ?_
  rw [toReal_xiDist_apply, Cslib.Probability.PMF.bind_apply_toReal]
  have hinner (xy : BitString N × BitString N) :
      (((shiftSeedDist N q hq).map fun mc => (applyShift mc xy.1, applyShift mc xy.2)) ab).toReal =
        ∑ mc : BitString N × BitString N,
          shiftSeedWeight N q mc *
            (if applyShift mc xy.1 = ab.1 ∧ applyShift mc xy.2 = ab.2 then (1 : ℝ) else 0) := by
    rw [Cslib.Probability.PMF.map_apply_toReal]
    refine Finset.sum_congr rfl fun mc _ => ?_
    simp only [shiftSeedDist, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (shiftSeedWeight_nonneg hq mc), Prod.ext_iff, eq_comm]
    split_ifs <;> ring
  simp_rw [toReal_xiDist_apply, hinner, Finset.mul_sum]
  -- Rewrite the double sum over `(xy, mc)` as a product over `i : Fin N`.
  let e : ((BitString N × BitString N) × (BitString N × BitString N)) ≃
      (Fin N → (Bool × Bool) × (Bool × Bool)) :=
    { toFun := fun ⟨⟨x, y⟩, ⟨m, c⟩⟩ i => ((x i, y i), (m i, c i))
      invFun := fun f =>
        ((fun i => (f i).1.1, fun i => (f i).1.2), (fun i => (f i).2.1, fun i => (f i).2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  let G : Fin N → (Bool × Bool) × (Bool × Bool) → ℝ := fun i p =>
    xiCoordWeight r p.1.1 p.1.2 * (if p.2.1 then q / 2 else (1 - q) / 2) *
      (if (if p.2.1 then p.2.2 else p.1.1) = ab.1 i ∧
          (if p.2.1 then p.2.2 else p.1.2) = ab.2 i then 1 else 0)
  have hprod (f : Fin N → (Bool × Bool) × (Bool × Bool)) :
      xiWeight N r (e.symm f).1 *
          (shiftSeedWeight N q (e.symm f).2 *
            (if applyShift (e.symm f).2 (e.symm f).1.1 = ab.1 ∧
                applyShift (e.symm f).2 (e.symm f).1.2 = ab.2 then (1 : ℝ) else 0)) =
        ∏ i : Fin N, G i (f i) := by
    have hind :
        (if applyShift (e.symm f).2 (e.symm f).1.1 = ab.1 ∧
            applyShift (e.symm f).2 (e.symm f).1.2 = ab.2 then (1 : ℝ) else 0) =
          ∏ i : Fin N,
            if (if (f i).2.1 then (f i).2.2 else (f i).1.1) = ab.1 i ∧
               (if (f i).2.1 then (f i).2.2 else (f i).1.2) = ab.2 i then (1 : ℝ) else 0 := by
      by_cases h : applyShift (e.symm f).2 (e.symm f).1.1 = ab.1 ∧
          applyShift (e.symm f).2 (e.symm f).1.2 = ab.2
      · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have h1 : (if (f i).2.1 then (f i).2.2 else (f i).1.1) = ab.1 i := congrFun h.1 i
        have h2 : (if (f i).2.1 then (f i).2.2 else (f i).1.2) = ab.2 i := congrFun h.2 i
        exact ite_eq_left_iff.mpr fun hn => absurd ⟨h1, h2⟩ hn
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
        have hex : ∃ i : Fin N,
            ¬ ((if (f i).2.1 then (f i).2.2 else (f i).1.1) = ab.1 i ∧
               (if (f i).2.1 then (f i).2.2 else (f i).1.2) = ab.2 i) := by
          by_contra hall
          push Not at hall
          apply h
          constructor <;> funext i
          · exact (hall i).1
          · exact (hall i).2
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (ite_eq_right_iff.mpr fun hp => absurd hp hi₀)
    rw [hind]
    rw [xiWeight_eq_prod]
    unfold shiftSeedWeight
    rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum G, xiWeight_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [G]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, xiCoordWeight_eq, signVal_false, signVal_true]
  cases ab.1 i <;> cases ab.2 i <;> simp <;> ring

/-- Half-ones bit string of length `2 * m`, orthogonal to the all-false string. -/
private def orthPairY (m : ℕ) : BitString (2 * m) := fun i => decide (i.val < m)

private theorem pmInner_orthPair (m : ℕ) : pmInner (fun _ => false) (orthPairY m) = 0 := by
  rw [pmInner_eq_sum]
  have hterm (i : Fin (2 * m)) :
      signVal false * signVal (orthPairY m i) =
        if i.val < m then (-1 : ℝ) else 1 := by
    simp only [orthPairY, signVal_false, one_mul]
    by_cases h : i.val < m <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hlt : (Finset.univ.filter fun i : Fin (2 * m) => i.val < m).card = m := by
    have heq : (Finset.univ.filter fun i : Fin (2 * m) => i.val < m) =
        Finset.univ.image (Fin.castLE (by omega : m ≤ 2 * m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hge : (Finset.univ.filter fun i : Fin (2 * m) => ¬ i.val < m).card = m := by
    let shift : Fin m → Fin (2 * m) := fun j => ⟨m + j.val, by omega⟩
    have hinj : Function.Injective shift := fun a b hab => by
      ext; have := congrArg Fin.val hab; dsimp only [shift] at this; omega
    have heq :
        (Finset.univ.filter fun i : Fin (2 * m) => ¬ i.val < m) = Finset.univ.image shift := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, shift]
      constructor
      · intro hi; refine ⟨⟨i.val - m, by omega⟩, ?_⟩; ext; simp; omega
      · rintro ⟨j, rfl⟩; simp
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hlt, hge]
  ring

/-- **Lemma `lem:prototoaccprob` (exact form for all `b > 0` and `ε ≥ 0`)**
(`commcomp-v7.tex:313-321, 404-454`): given a Distributed Fourier Sampling protocol on `n + 1`
qubits (`2N = 2^{n+1}`, `n ≥ 1`, `N = 2^n`) with inaccuracy `ε` and depth `≤ d`, for any `b > 0`
with `p := √(b / N) ≤ 1 / 200`, there exists a two-outcome protocol `ν` on `BitString N²` of depth
`≤ d` whose acceptance probabilities under `ξ_{-p}`, `ξ_0`, and `ξ_p` satisfy the tight bounds
around `1 / (4N)`, `(1 + b β) / (4N)`, and `(1 + 4 b β) / (4N)` with
`β = (1 - 1 / N) / (1 + √(b / N))²` and `ε' = 200 * exp (4 * b) * ε`. -/
theorem dfs_to_two_outcome_expectations {n : ℕ} (hn : 1 ≤ n) {ε b : ℝ} {d : ℕ∞}
    (hb : 0 < b) (hp_small : Real.sqrt (b / (2 ^ n : ℝ)) ≤ 1 / 200)
    {μ : PublicCoin (BooleanFunction (n + 1)) (BooleanFunction (n + 1))
      (BooleanFunction (n + 1) → BitString (n + 1))}
    (hsol : SolvesDFS (n + 1) ε μ) (hd : μ.depth ≤ d) :
    let N : ℕ := 2 ^ n
    let p : ℝ := Real.sqrt (b / (N : ℝ))
    let β : ℝ := (1 - 1 / (N : ℝ)) / (1 + p) ^ 2
    let ε' : ℝ := 200 * Real.exp (4 * b) * ε
    have hpm : -p ∈ Set.Icc (-1 : ℝ) 1 := by
      have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
      exact ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))],
        by linarith [Real.sqrt_nonneg (b / (N : ℝ))]⟩
    have hpp : p ∈ Set.Icc (-1 : ℝ) 1 := by
      have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
      exact ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))], by linarith⟩
    ∃ ν : PublicCoin (BitString N) (BitString N) (BitString N → Bool),
      ν.depth ≤ d ∧
      |bobAcceptProb ν (xiDist N (-p) hpm) - 1 / (4 * (N : ℝ))| ≤ ε' / (4 * (N : ℝ)) ∧
      |bobAcceptProb ν (xiDist N 0 ⟨by norm_num, by norm_num⟩) -
        (1 + b * β) / (4 * (N : ℝ))| ≤ ε' / (4 * (N : ℝ)) ∧
      |bobAcceptProb ν (xiDist N p hpp) -
        (1 + 4 * b * β) / (4 * (N : ℝ))| ≤ ε' / (4 * (N : ℝ)) := by
  classical
  set N : ℕ := 2 ^ n
  set m : ℕ := 2 ^ (n - 1)
  have hm_pos : 0 < m := Nat.pow_pos (by norm_num)
  have hN_eq : N = 2 * m := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [show N = 2 ^ n from rfl, h1, pow_succ, mul_comm]
  have h2N_eq : 2 ^ (n + 1) = 2 * N := by rw [pow_succ, mul_comm]
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set p : ℝ := Real.sqrt (b / (N : ℝ))
  have hp_nonneg : 0 ≤ p := Real.sqrt_nonneg _
  have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
  have hp_sq : p ^ 2 = b / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hpm : -p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpp : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set β : ℝ := (1 - 1 / (N : ℝ)) / (1 + p) ^ 2
  set ε' : ℝ := 200 * Real.exp (4 * b) * ε
  -- Step 1: get two-outcome protocol `μ₁` on `BitString (2 * N)` from
  -- `dfs_to_two_outcome_accuracy`.
  obtain ⟨μ₁raw, hμ₁raw_depth, hμ₁raw_acc⟩ := dfs_to_two_outcome_accuracy hsol hd
  let cast2N : BitString (2 * N) ≃ BitString (2 ^ (n + 1)) :=
    Equiv.arrowCongr (finCongr h2N_eq.symm) (Equiv.refl Bool)
  let μ₁ : PublicCoin (BitString (2 * N)) (BitString (2 * N)) (BitString (2 * N) → Bool) :=
    μ₁raw.map fun P => (P.comap cast2N cast2N).map fun out y => out (cast2N y)
  have hμ₁_depth : μ₁.depth ≤ d := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨P, hP, rfl⟩ := hq
    have hle : (((P.comap cast2N cast2N).map fun out y => out (cast2N y)).depth : ℕ∞) ≤
        μ₁raw.depth := by
      simpa using PublicCoin.depth_le_depth hP
    exact hle.trans hμ₁raw_depth
  have hμ₁_acc :
      ∑ ab : BitString (2 * N) × BitString (2 * N),
          (xiDist (2 * N) 0 h0_mem ab).toReal *
            |((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
              (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2| ≤
        ε / (2 * (N : ℝ)) := by
    let bij2 : (BitString (2 * N) × BitString (2 * N)) ≃
        (BitString (2 ^ (n + 1)) × BitString (2 ^ (n + 1))) :=
      Equiv.prodCongr cast2N cast2N
    have hcard : Fintype.card (BitString (2 * N) × BitString (2 * N)) =
        Fintype.card (BitString (2 ^ (n + 1)) × BitString (2 ^ (n + 1))) :=
      Fintype.card_congr bij2
    have hterm (ab : BitString (2 * N) × BitString (2 * N)) :
        (xiDist (2 * N) 0 h0_mem ab).toReal *
            |((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
              (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2| =
          (xiDist (2 ^ (n + 1)) 0 h0_mem (bij2 ab)).toReal *
            |((bobOutputDist μ₁raw (bij2 ab).1 (bij2 ab).2) true).toReal -
              (pmInner (bij2 ab).1 (bij2 ab).2 / (2 ^ (n + 1) : ℝ)) ^ 2| := by
      have hout :
          bobOutputDist μ₁ ab.1 ab.2 = bobOutputDist μ₁raw (cast2N ab.1) (cast2N ab.2) := by
        rw [bobOutputDist_eq_map, bobOutputDist_eq_map, PMF.map_comp]
        congr 1
        funext P
        simp
      have hinner : pmInner ab.1 ab.2 = pmInner (cast2N ab.1) (cast2N ab.2) := by
        rw [pmInner_eq_sum, pmInner_eq_sum, ← Equiv.sum_comp (finCongr h2N_eq.symm)]
        rfl
      have h2cast : (2 * (N : ℝ)) = (2 ^ (n + 1) : ℝ) := by
        exact_mod_cast h2N_eq.symm
      rw [hout, hinner, h2cast, xiDist_zero_eq_uniform, xiDist_zero_eq_uniform]
      simp [bij2, hcard]
    simp_rw [hterm]
    rw [Equiv.sum_comp bij2 (fun xy => (xiDist (2 ^ (n + 1)) 0 h0_mem xy).toReal *
      |((bobOutputDist μ₁raw xy.1 xy.2) true).toReal -
        (pmInner xy.1 xy.2 / (2 ^ (n + 1) : ℝ)) ^ 2|),
      show (2 * (N : ℝ)) = (2 ^ (n + 1) : ℝ) by exact_mod_cast h2N_eq.symm]
    exact hμ₁raw_acc
  -- Step 2: construct the shifted, orthogonally padded, permuted, sign-randomized protocol `ν`.
  set q : ℝ := p / (1 + p)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp_nonneg (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  let x'' : BitString N := fun _ => false
  let y'' : BitString N := fun i => orthPairY m (finCongr hN_eq i)
  have hxy'' : pmInner x'' y'' = 0 := by
    have h := pmInner_orthPair m
    rw [pmInner_eq_sum] at h ⊢
    rwa [← Equiv.sum_comp (finCongr hN_eq)] at h
  -- Joint seed distribution for `(mc, σ, u)`.
  let seedDist :
      PMF ((BitString N × BitString N) × Equiv.Perm (Fin (2 * N)) × BitString (2 * N)) :=
    (shiftSeedDist N q hq).bind fun mc =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).bind fun σ =>
        (PMF.uniformOfFintype (BitString (2 * N))).map fun u => (mc, σ, u)
  let mapA : (BitString N × BitString N) × Equiv.Perm (Fin (2 * N)) × BitString (2 * N) →
      BitString N → BitString (2 * N) :=
    fun s x => xorBitString s.2.2 (permBitString s.2.1 (concatBitString (applyShift s.1 x) x''))
  let mapB : (BitString N × BitString N) × Equiv.Perm (Fin (2 * N)) × BitString (2 * N) →
      BitString N → BitString (2 * N) :=
    fun s y => xorBitString s.2.2 (permBitString s.2.1 (concatBitString (applyShift s.1 y) y''))
  let ν : PublicCoin (BitString N) (BitString N) (BitString N → Bool) :=
    seedDist.bind fun s =>
      μ₁.map fun P => (P.comap (mapA s) (mapB s)).map fun out y => out (mapB s y)
  have hν_depth : ν.depth ≤ d := by
    rw [PublicCoin.depth_le_iff]
    intro Q hQ
    rw [PMF.mem_support_bind_iff] at hQ
    obtain ⟨s, _, hQ⟩ := hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    have hle : (((P.comap (mapA s) (mapB s)).map fun out y => out (mapB s y)).depth : ℕ∞) ≤
        μ₁.depth := by
      simpa using PublicCoin.depth_le_depth hP
    exact hle.trans hμ₁_depth
  -- Relate `bobAcceptProb ν (xiDist N r hr)` to `bobAcceptProb μ₁ (xiPaddedSignedDist r' hr' x''
  -- y'')`.
  have hpush (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
      let r' : ℝ := r + q - r * q
      have hr' : r' ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [hr.1, hr.2, hq.1, hq.2], by nlinarith [hr.1, hr.2, hq.1, hq.2]⟩
      bobAcceptProb ν (xiDist N r hr) =
        bobAcceptProb μ₁ (xiPaddedSignedDist r' hr' x'' y'') := by
    intro r' hr'
    have hmap_dist :
        ((xiDist N r hr).bind fun xy => seedDist.map fun s => (mapA s xy.1, mapB s xy.2)) =
          xiPaddedSignedDist r' hr' x'' y'' := by
      rw [xiPaddedSignedDist_eq, xiPaddedDist_eq, ← xiDist_bind_shift hr hq]
      simp only [seedDist, mapA, mapB, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
      congr 1; funext xy
      simp only [PMF.bind_map]
      rfl
    have hacc_bind (xy : BitString N × BitString N) :
        ((bobOutputDist ν xy.1 xy.2) true).toReal =
          ∑ ab : BitString (2 * N) × BitString (2 * N),
            ((seedDist.map fun s => (mapA s xy.1, mapB s xy.2)) ab).toReal *
              ((bobOutputDist μ₁ ab.1 ab.2) true).toReal := by
      have hout :
          bobOutputDist ν xy.1 xy.2 =
            (seedDist.map fun s => (mapA s xy.1, mapB s xy.2)).bind
              fun ab => bobOutputDist μ₁ ab.1 ab.2 := by
        simp only [bobOutputDist_eq_map, ν, PMF.map_bind, PMF.bind_map, PMF.map_comp]
        congr 1; funext s; congr 1; funext P; simp
      rw [hout, Cslib.Probability.PMF.bind_apply_toReal]
    unfold bobAcceptProb
    simp_rw [hacc_bind]
    rw [← Cslib.Probability.PMF.sum_bind_mul, hmap_dist]
  -- Core error bound for any `r' ∈ [-1/100, 1/100]` with `r'^2 * N ≤ 4 * b`.
  have herr_bound (r' : ℝ) (hr'_small : r' ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100))
      (hr' : r' ∈ Set.Icc (-1 : ℝ) 1) (hr'sq : r' ^ 2 * (N : ℝ) ≤ 4 * b) :
      |bobAcceptProb μ₁ (xiPaddedSignedDist r' hr' x'' y'') -
          (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * r' ^ 2) / 4| ≤
        ε' / (4 * (N : ℝ)) := by
    -- Exact expectation of `(pmInner / (2 * N))²` under `xiPaddedSignedDist r' hr' x'' y''`.
    have hexact :
        ∑ ab : BitString (2 * N) × BitString (2 * N),
            (xiPaddedSignedDist r' hr' x'' y'' ab).toReal *
              (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2 =
          (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * r' ^ 2) / 4 := by
      rw [xiPaddedSignedDist_eq, xiPaddedDist_eq]
      rw [Cslib.Probability.PMF.sum_bind_mul]
      have h1 (ab : BitString (2 * N) × BitString (2 * N)) :
          ∑ cd : BitString (2 * N) × BitString (2 * N),
              ((PMF.uniformOfFintype (BitString (2 * N))).map
                (fun u => (xorBitString u ab.1, xorBitString u ab.2)) cd).toReal *
                (pmInner cd.1 cd.2 / (2 * (N : ℝ))) ^ 2 =
            (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2 := by
        rw [Cslib.Probability.PMF.sum_map_mul]
        simp_rw [pmInner_xorBitString]
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      simp_rw [h1]
      rw [Cslib.Probability.PMF.sum_bind_mul]
      have h2 (xy : BitString N × BitString N) :
          ∑ ab : BitString (2 * N) × BitString (2 * N),
              ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).map
                (fun σ => (permBitString σ (concatBitString xy.1 x''),
                  permBitString σ (concatBitString xy.2 y''))) ab).toReal *
                (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2 =
            ((pmInner xy.1 xy.2 / (N : ℝ)) ^ 2) / 4 := by
        rw [Cslib.Probability.PMF.sum_map_mul]
        have hperm (σ : Equiv.Perm (Fin (2 * N))) :
            (pmInner (permBitString σ (concatBitString xy.1 x''))
              (permBitString σ (concatBitString xy.2 y'')) / (2 * (N : ℝ))) ^ 2 =
              ((pmInner xy.1 xy.2 / (N : ℝ)) ^ 2) / 4 := by
          rw [pmInner_permBitString, pmInner_concatBitString, hxy'', add_zero]
          ring
        simp_rw [hperm]
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      simp_rw [h2]
      rw [show ∑ xy : BitString N × BitString N,
          (xiDist N r' hr' xy).toReal * ((pmInner xy.1 xy.2 / (N : ℝ)) ^ 2 / 4) =
          (∑ xy : BitString N × BitString N,
            (xiDist N r' hr' xy).toReal * (pmInner xy.1 xy.2 / (N : ℝ)) ^ 2) / 4 by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun _ _ => by ring]
      rw [xiDist_expect_sq_inner_div hN_pos hr']
    -- Pointwise domination by `xiDist (2 * N) 0` via `xiPaddedSignedDist_le_uniform`.
    have hpt (ab : BitString (2 * N) × BitString (2 * N)) :
        (xiPaddedSignedDist r' hr' x'' y'' ab).toReal ≤
          100 * Real.exp (r' ^ 2 * (N : ℝ)) * (xiDist (2 * N) 0 h0_mem ab).toReal := by
      let cN : BitString N ≃ BitString (2 * m) :=
        Equiv.arrowCongr (finCongr hN_eq) (Equiv.refl Bool)
      let c2N : BitString (2 * N) ≃ BitString (2 * (2 * m)) :=
        Equiv.arrowCongr (finCongr (by omega : 2 * N = 2 * (2 * m))) (Equiv.refl Bool)
      have hcast := xiPaddedSignedDist_le_uniform hm_pos hr'_small (pmInner_orthPair m)
        (c2N ab.1, c2N ab.2)
      have hNcast : (2 * (m : ℝ)) = (N : ℝ) := by exact_mod_cast hN_eq.symm
      rw [hNcast] at hcast
      -- Transport along `hN_eq : N = 2 * m`.
      have hsubst : ∀ (N' : ℕ) (hEq : N' = 2 * m)
          (ab' : BitString (2 * N') × BitString (2 * N')),
          (xiPaddedSignedDist r' hr'
            (fun _ => false)
            (fun i => orthPairY m (finCongr hEq i)) ab').toReal ≤
            100 * Real.exp (r' ^ 2 * (N' : ℝ)) * (xiDist (2 * N') 0 h0_mem ab').toReal := by
        intro N' hEq ab'
        subst hEq
        simpa [finCongr] using
          xiPaddedSignedDist_le_uniform hm_pos hr'_small (pmInner_orthPair m) ab'
      exact hsubst N hN_eq ab
    rw [← hexact, bobAcceptProb, ← Finset.sum_sub_distrib]
    calc
      |∑ ab : BitString (2 * N) × BitString (2 * N),
          ((xiPaddedSignedDist r' hr' x'' y'' ab).toReal *
              ((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
            (xiPaddedSignedDist r' hr' x'' y'' ab).toReal *
              (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2)|
          ≤ ∑ ab : BitString (2 * N) × BitString (2 * N),
              (xiPaddedSignedDist r' hr' x'' y'' ab).toReal *
                |((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
                  (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ ab : BitString (2 * N) × BitString (2 * N),
            100 * Real.exp (r' ^ 2 * (N : ℝ)) * (xiDist (2 * N) 0 h0_mem ab).toReal *
              |((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
                (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2| :=
            Finset.sum_le_sum fun ab _ =>
              mul_le_mul_of_nonneg_right (hpt ab) (abs_nonneg _)
      _ = 100 * Real.exp (r' ^ 2 * (N : ℝ)) *
            ∑ ab : BitString (2 * N) × BitString (2 * N),
              (xiDist (2 * N) 0 h0_mem ab).toReal *
                |((bobOutputDist μ₁ ab.1 ab.2) true).toReal -
                  (pmInner ab.1 ab.2 / (2 * (N : ℝ))) ^ 2| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 100 * Real.exp (r' ^ 2 * (N : ℝ)) * (ε / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hμ₁_acc (by positivity)
      _ ≤ 100 * Real.exp (4 * b) * (ε / (2 * (N : ℝ))) := by
            have hε0 : 0 ≤ ε := (l1Dist_nonneg _ _).trans (hsol (fun _ => false) (fun _ => false))
            have hexp : Real.exp (r' ^ 2 * (N : ℝ)) ≤ Real.exp (4 * b) := Real.exp_le_exp.mpr hr'sq
            have h1 : 0 ≤ ε / (2 * (N : ℝ)) := by positivity
            nlinarith
      _ = ε' / (4 * (N : ℝ)) := by
            dsimp only [ε']
            field_simp [hN_real.ne']
            ring
  -- Step 3: apply `hpush` and `herr_bound` to `r = -p, 0, p`.
  refine ⟨ν, hν_depth, ?_, ?_, ?_⟩
  · -- `r = -p`, shifted `r' = 0`.
    have hr' : -p + q - (-p) * q = 0 := by
      dsimp only [q]; field_simp [show (1 + p : ℝ) ≠ 0 by linarith]; ring
    have h1 := hpush (-p) hpm
    dsimp only at h1
    rw [h1]
    have h2 := herr_bound 0 ⟨by norm_num, by norm_num⟩ h0_mem
      (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; linarith)
    have heq : xiPaddedSignedDist (-p + q - (-p) * q)
        ⟨by nlinarith [hpm.1, hpm.2, hq.1, hq.2], by nlinarith [hpm.1, hpm.2, hq.1, hq.2]⟩ x'' y'' =
        xiPaddedSignedDist 0 h0_mem x'' y'' := by
      congr 1
    rw [heq]
    have h0mean : (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * (0 : ℝ) ^ 2) / 4 = 1 / (4 * (N : ℝ)) := by
      ring
    rw [h0mean] at h2
    exact h2
  · -- `r = 0`, shifted `r' = q = p / (1 + p)`.
    have hq_small : q ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100) :=
      ⟨by linarith [hq.1], (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
    have hq_sq : q ^ 2 * (N : ℝ) ≤ 4 * b := by
      have hqle : q ≤ p := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      have hsq : q ^ 2 ≤ p ^ 2 := by nlinarith [hq.1]
      calc
        q ^ 2 * (N : ℝ) ≤ p ^ 2 * (N : ℝ) := by gcongr
        _ = b := by rw [hp_sq, div_mul_cancel₀ _ hN_real.ne']
        _ ≤ 4 * b := by linarith
    have h1 := hpush 0 h0_mem
    dsimp only at h1
    rw [h1]
    have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq_small.1], by linarith [hq_small.2]⟩
    have h2 := herr_bound q hq_small hq_mem hq_sq
    have hmean :
        (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * q ^ 2) / 4 = (1 + b * β) / (4 * (N : ℝ)) := by
      dsimp only [β, q]
      rw [div_pow, hp_sq]
      field_simp [hN_real.ne', show (1 + p : ℝ) ≠ 0 by linarith]
    have heq : xiPaddedSignedDist (0 + q - 0 * q)
        ⟨by nlinarith [h0_mem.1, h0_mem.2, hq.1, hq.2],
         by nlinarith [h0_mem.1, h0_mem.2, hq.1, hq.2]⟩ x'' y'' =
        xiPaddedSignedDist q hq_mem x'' y'' := by
      congr 1
      ring
    rw [heq, ← hmean]
    exact h2
  · -- `r = p`, shifted `r' = 2 * p / (1 + p)`.
    set r' : ℝ := 2 * p / (1 + p)
    have hr'_eq : p + q - p * q = r' := by
      dsimp only [r', q]; field_simp [show (1 + p : ℝ) ≠ 0 by linarith]; ring
    have hr'_small : r' ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100) := by
      constructor
      · have : 0 ≤ r' := div_nonneg (by linarith) (by linarith)
        linarith
      · rw [div_le_iff₀ (by linarith)]
        linarith
    have hr'_sq : r' ^ 2 * (N : ℝ) ≤ 4 * b := by
      have hrle : r' ≤ 2 * p := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      have hr0 : 0 ≤ r' := div_nonneg (by linarith) (by linarith)
      have hsq : r' ^ 2 ≤ (2 * p) ^ 2 := by nlinarith
      calc
        r' ^ 2 * (N : ℝ) ≤ (2 * p) ^ 2 * (N : ℝ) := by gcongr
        _ = 4 * (p ^ 2 * (N : ℝ)) := by ring
        _ = 4 * b := by rw [hp_sq, div_mul_cancel₀ _ hN_real.ne']
    have h1 := hpush p hpp
    dsimp only at h1
    rw [h1]
    have hr'_mem : r' ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hr'_small.1], by linarith [hr'_small.2]⟩
    have h2 := herr_bound r' hr'_small hr'_mem hr'_sq
    have hmean :
        (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * r' ^ 2) / 4 = (1 + 4 * b * β) / (4 * (N : ℝ)) := by
      dsimp only [β, r']
      rw [div_pow, mul_pow, hp_sq]
      field_simp [hN_real.ne', show (1 + p : ℝ) ≠ 0 by linarith]
      ring
    have heq : xiPaddedSignedDist (p + q - p * q)
        ⟨by nlinarith [hpp.1, hpp.2, hq.1, hq.2], by nlinarith [hpp.1, hpp.2, hq.1, hq.2]⟩ x'' y'' =
        xiPaddedSignedDist r' hr'_mem x'' y'' := by
      congr 1
    rw [heq, ← hmean]
    exact h2

/-- **Lemma `lem:prototoaccprob` (literal statement for `b ≥ 1` and `ε > 0`)**
(`commcomp-v7.tex:313-321`): for `b ≥ 1`, `ε > 0`, and sufficiently large `n` (`N = 2^n`),
taking `ε' = exp (10 * b) * ε`, the three expected acceptance probabilities lie in
`[(1 - ε') / (4N), (1 + ε') / (4N)]`, `[(b + 1) β - ε', (b + 1) β + ε'] / (4N)`, and
`[(4b + 1) β - ε', (4b + 1) β + ε'] / (4N)` with `β = (1 - 1 / N) / (1 + √(b / N))² → 1`. -/
theorem dfs_to_two_outcome_expectations_literal {n : ℕ} (hn : 1 ≤ n) {ε b : ℝ} {d : ℕ∞}
    (hε : 0 < ε) (hb : 1 ≤ b)
    (hp_small : Real.sqrt (b / (2 ^ n : ℝ)) ≤ 1 / 200)
    (hβ_close : 1 - (1 - 1 / (2 ^ n : ℝ)) / (1 + Real.sqrt (b / (2 ^ n : ℝ))) ^ 2 ≤ ε)
    {μ : PublicCoin (BooleanFunction (n + 1)) (BooleanFunction (n + 1))
      (BooleanFunction (n + 1) → BitString (n + 1))}
    (hsol : SolvesDFS (n + 1) ε μ) (hd : μ.depth ≤ d) :
    let N : ℕ := 2 ^ n
    let p : ℝ := Real.sqrt (b / (N : ℝ))
    let β : ℝ := (1 - 1 / (N : ℝ)) / (1 + p) ^ 2
    let ε' : ℝ := Real.exp (10 * b) * ε
    have hpm : -p ∈ Set.Icc (-1 : ℝ) 1 := by
      have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
      exact ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))],
        by linarith [Real.sqrt_nonneg (b / (N : ℝ))]⟩
    have hpp : p ∈ Set.Icc (-1 : ℝ) 1 := by
      have hp_le : p ≤ 1 / 200 := by simpa [p, N] using hp_small
      exact ⟨by linarith [Real.sqrt_nonneg (b / (N : ℝ))], by linarith⟩
    ∃ ν : PublicCoin (BitString N) (BitString N) (BitString N → Bool),
      ν.depth ≤ d ∧
      bobAcceptProb ν (xiDist N (-p) hpm) ∈
        Set.Icc ((1 - ε') / (4 * (N : ℝ))) ((1 + ε') / (4 * (N : ℝ))) ∧
      bobAcceptProb ν (xiDist N 0 ⟨by norm_num, by norm_num⟩) ∈
        Set.Icc (((b + 1) * β - ε') / (4 * (N : ℝ))) (((b + 1) * β + ε') / (4 * (N : ℝ))) ∧
      bobAcceptProb ν (xiDist N p hpp) ∈
        Set.Icc (((4 * b + 1) * β - ε') / (4 * (N : ℝ)))
          (((4 * b + 1) * β + ε') / (4 * (N : ℝ))) := by
  set N : ℕ := 2 ^ n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set p : ℝ := Real.sqrt (b / (N : ℝ))
  set β : ℝ := (1 - 1 / (N : ℝ)) / (1 + p) ^ 2
  have hβ_le : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one (by positivity)]
    have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
    have hp0 : 0 ≤ p := Real.sqrt_nonneg _
    nlinarith
  have hconst : 200 * Real.exp (4 * b) + 1 ≤ Real.exp (10 * b) := by
    have he6 : (201 : ℝ) ≤ Real.exp (6 * b) := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (201 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
      have h3 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      have h4 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : Real.exp 6 ≤ Real.exp (6 * b) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmul : Real.exp (4 * b) * Real.exp (6 * b) = Real.exp (10 * b) := by
      rw [← Real.exp_add]; ring_nf
    have hexp4 : 1 ≤ Real.exp (4 * b) := Real.one_le_exp (by linarith)
    nlinarith
  obtain ⟨ν, hνd, hneg, hzero, hpos⟩ :=
    dfs_to_two_outcome_expectations hn (by linarith) hp_small hsol hd
  have hβc : 1 - β ≤ ε := by simpa [β, p, N] using hβ_close
  have hε_le : (200 * Real.exp (4 * b) * ε) + (1 - β) ≤ Real.exp (10 * b) * ε := by
    nlinarith
  refine ⟨ν, hνd, ?_, ?_, ?_⟩
  · rw [abs_le] at hneg
    have hle : 200 * Real.exp (4 * b) * ε ≤ Real.exp (10 * b) * ε := by nlinarith
    constructor
    · have hdiv : (1 - Real.exp (10 * b) * ε) / (4 * (N : ℝ)) ≤
          1 / (4 * (N : ℝ)) - 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [hneg.1]
    · have hdiv : 1 / (4 * (N : ℝ)) + 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) ≤
          (1 + Real.exp (10 * b) * ε) / (4 * (N : ℝ)) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [hneg.2]
  · rw [abs_le] at hzero
    constructor
    · have hdiv : ((b + 1) * β - Real.exp (10 * b) * ε) / (4 * (N : ℝ)) ≤
          (1 + b * β) / (4 * (N : ℝ)) - 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [hzero.1]
    · have hdiv : (1 + b * β) / (4 * (N : ℝ)) + 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) ≤
          ((b + 1) * β + Real.exp (10 * b) * ε) / (4 * (N : ℝ)) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [hzero.2]
  · rw [abs_le] at hpos
    constructor
    · have hdiv : ((4 * b + 1) * β - Real.exp (10 * b) * ε) / (4 * (N : ℝ)) ≤
          (1 + 4 * b * β) / (4 * (N : ℝ)) - 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [hpos.1]
    · have hdiv : (1 + 4 * b * β) / (4 * (N : ℝ)) + 200 * Real.exp (4 * b) * ε / (4 * (N : ℝ)) ≤
          ((4 * b + 1) * β + Real.exp (10 * b) * ε) / (4 * (N : ℝ)) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith [hpos.2]

end Papers.arxiv_1612_06546
