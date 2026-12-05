module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Chao, Ben W. Reichardt, Chris
   Sutherland, Thomas Vidick, "Test for a large amount of entanglement, using few measurements",
   arXiv:1610.00771, https://arxiv.org/abs/1610.00771, DOI:
   https://doi.org/10.22331/q-2018-09-03-92. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_00771.CHSHRigidity

/-!
# Section 3.2 (Setup): Quantum Protocol Strategies and Acceptance Probabilities

Defines the complete 4-outcome projective measurements (`TwoBitProjMeas`), general two-player
quantum strategies (`ProtocolStrategy`), marginal observables (`margObsA`, `margObsB`),
sub-protocol acceptance probabilities (`subProtocol1Prob`, `subProtocol2Prob`, `subProtocol3Prob`,
`acceptProb`), and the optimal acceptance probability `ω_opt = (1/3)(1 + 2 cos²(π/8))`
(Eq. `(\ref{e:omegaoptdef})`) for Section 3.2 of Chao–Reichardt–Sutherland–Vidick
(`arXiv:1610.00771`), together with Tsirelson optimality `acceptProb ≤ omegaOpt`.

## Main definitions

* `Papers.arxiv_1610_00771.TwoBitProjMeas`: complete 4-outcome projective measurement
  `{Π_{x,y} : x, y ∈ {±1}}` with commuting marginal reflections `margFirst` and `margSecond`.
* `Papers.arxiv_1610_00771.ProtocolStrategy`: general two-player quantum strategy for the
  `n`-qubit test (Section 3.2.2, L588–596).
* `Papers.arxiv_1610_00771.omegaOpt`: optimal acceptance probability
  `(1/3)(1 + 2 cos²(π/8))` (Eq. `(\ref{e:omegaoptdef})`).
* `Papers.arxiv_1610_00771.acceptProb`: overall verifier acceptance probability across
  sub-protocols 1, 2, and 3.

## Main results

* `Papers.arxiv_1610_00771.acceptProb_le_omegaOpt`: Tsirelson optimality
  (`acceptProb S ≤ omegaOpt`).
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker

/-! ### Complete 4-outcome projective measurements and commuting marginals -/

/-- A complete set of four mutually orthogonal projections `{Π_{x,y} : x, y ∈ Bool}` on `ℂ^ι`
(Section 3.2.2, L595; `false` encodes outcome `+1` and `true` encodes `-1`). -/
@[ext]
structure TwoBitProjMeas (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Orthogonal projection for two-bit outcome `(x, y)`. -/
  proj : Bool → Bool → Matrix ι ι ℂ
  /-- Each projection is Hermitian. -/
  isHermitian : ∀ x y, (proj x y).IsHermitian
  /-- Each projection is idempotent. -/
  mul_self : ∀ x y, proj x y * proj x y = proj x y
  /-- Distinct outcomes have orthogonal projections. -/
  orth : ∀ x y x' y', (x, y) ≠ (x', y') → proj x y * proj x' y' = 0
  /-- The four projections sum to the identity. -/
  sum_eq_one : ∑ x : Bool, ∑ y : Bool, proj x y = 1

/-- Sign `±1` associated with a Boolean outcome (`false ↦ +1`, `true ↦ -1`). -/
def bitSign (b : Bool) : ℂ :=
  if b then (-1 : ℂ) else 1

@[simp] theorem bitSign_false : bitSign false = 1 := by rfl
@[simp] theorem bitSign_true : bitSign true = -1 := by rfl

theorem star_bitSign (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

namespace TwoBitProjMeas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marginal reflection for the first bit: `∑_{x,y} s_x Π_{x,y}` (L615). -/
def margFirst (M : TwoBitProjMeas ι) : Matrix ι ι ℂ :=
  ∑ x : Bool, ∑ y : Bool, bitSign x • M.proj x y

/-- Marginal reflection for the second bit: `∑_{x,y} s_y Π_{x,y}` (L618). -/
def margSecond (M : TwoBitProjMeas ι) : Matrix ι ι ℂ :=
  ∑ x : Bool, ∑ y : Bool, bitSign y • M.proj x y

/-- Characterization of `margFirst` as a signed sum of the four measurement projections. -/
theorem margFirst_eq (M : TwoBitProjMeas ι) :
    M.margFirst = ∑ x : Bool, ∑ y : Bool, bitSign x • M.proj x y := by
  rw [margFirst]

/-- Characterization of `margSecond` as a signed sum of the four measurement projections. -/
theorem margSecond_eq (M : TwoBitProjMeas ι) :
    M.margSecond = ∑ x : Bool, ∑ y : Bool, bitSign y • M.proj x y := by
  rw [margSecond]

private theorem lincomb_isHermitian (M : TwoBitProjMeas ι) (c : Bool → Bool → Bool) :
    (∑ x : Bool, ∑ y : Bool, bitSign (c x y) • M.proj x y).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_smul, star_bitSign, (M.isHermitian x y).eq]

private theorem lincomb_mul (M : TwoBitProjMeas ι) (c d : Bool → Bool → Bool) :
    (∑ x : Bool, ∑ y : Bool, bitSign (c x y) • M.proj x y) *
      (∑ x' : Bool, ∑ y' : Bool, bitSign (d x' y') • M.proj x' y') =
      ∑ x : Bool, ∑ y : Bool, (bitSign (c x y) * bitSign (d x y)) • M.proj x y := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [M.mul_self, mul_comm]
    · intro y' _ hy'
      rw [M.orth x y x y' (fun h => hy' (congrArg Prod.snd h).symm), smul_zero]
    · intro hn; exact absurd (Finset.mem_univ y) hn
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [M.orth x y x' y' (fun h => hx' (congrArg Prod.fst h).symm), smul_zero]
  · intro hn; exact absurd (Finset.mem_univ x) hn

theorem margFirst_isReflection (M : TwoBitProjMeas ι) : IsReflection M.margFirst := by
  refine IsReflection.of_parts (M.lincomb_isHermitian fun x _ => x) ?_
  rw [margFirst, M.lincomb_mul]
  simp only [bitSign_mul_self, one_smul, M.sum_eq_one]

theorem margSecond_isReflection (M : TwoBitProjMeas ι) : IsReflection M.margSecond := by
  refine IsReflection.of_parts (M.lincomb_isHermitian fun _ y => y) ?_
  rw [margSecond, M.lincomb_mul]
  simp only [bitSign_mul_self, one_smul, M.sum_eq_one]

/-- Eq. `(\ref{e:commutingmeasurements})`: `[margFirst M, margSecond M] = 0`. -/
theorem margFirst_commute_margSecond (M : TwoBitProjMeas ι) :
    commutator M.margFirst M.margSecond = 0 := by
  rw [commutator_eq, margFirst, margSecond, M.lincomb_mul, M.lincomb_mul]
  have heq : (∑ x : Bool, ∑ y : Bool, (bitSign x * bitSign y) • M.proj x y) =
      ∑ x : Bool, ∑ y : Bool, (bitSign y * bitSign x) • M.proj x y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  rw [heq, sub_self]

omit [Fintype ι] in
private theorem sum_half_one_add_bitSign (R : Matrix ι ι ℂ) :
    ∑ b : Bool, ((2 : ℂ)⁻¹) • (1 + bitSign b • R) = 1 := by
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_smul, neg_one_smul, ← smul_add]
  have h2 : (1 + -R) + (1 + R) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul]; simp only [one_smul]; abel
  rw [h2, smul_smul]; norm_num

omit [Fintype ι] in
private theorem sum_bitSign_half_one_add_bitSign (R : Matrix ι ι ℂ) :
    ∑ b : Bool, bitSign b • (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) = R := by
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_smul, neg_one_smul, ← smul_neg, ← smul_add]
  have h2 : -(1 + -R) + (1 + R) = (2 : ℂ) • R := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul]; simp only [one_smul]; abel
  rw [h2, smul_smul]; norm_num

/-- Construct a complete 4-outcome projective measurement from any pair of commuting reflections. -/
noncomputable def ofCommutingReflections (R₁ R₂ : Matrix ι ι ℂ)
    (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂)
    (hcomm : commutator R₁ R₂ = 0) : TwoBitProjMeas ι where
  proj x y := (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂))
  isHermitian x y := by
    have hc : R₁ * R₂ = R₂ * R₁ := commutator_eq_zero_iff.mp hcomm
    rw [IsHermitian, conjTranspose_mul, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_add, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_smul, star_bitSign, star_bitSign, hR₁.conjTranspose_eq,
      hR₂.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc]
    rw [mul_comm (bitSign y) (bitSign x)]; abel
  mul_self x y := by
    have hc : R₁ * R₂ = R₂ * R₁ := commutator_eq_zero_iff.mp hcomm
    have hp (R : Matrix ι ι ℂ) (hR : IsReflection R) (b : Bool) :
        (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) * (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) =
          ((2 : ℂ)⁻¹) • (1 + bitSign b • R) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hR.mul_self, bitSign_mul_self, one_smul]
      have h2 : (1 + bitSign b • R) + (bitSign b • R + 1) = (2 : ℂ) • (1 + bitSign b • R) := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul]; simp only [one_smul]; abel
      rw [h2, smul_smul]; norm_num
    have hpc : (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) =
        (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hc]
      rw [mul_comm (bitSign y) (bitSign x)]; abel
    calc _ = (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) *
            ((((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) *
            (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) := by simp only [Matrix.mul_assoc]
      _ = ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) *
            ((((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂))) := by
          rw [hpc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp R₁ hR₁ x, hp R₂ hR₂ y]
  orth x y x' y' hne := by
    have hc : R₁ * R₂ = R₂ * R₁ := commutator_eq_zero_iff.mp hcomm
    have hpc : (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign x' • R₁)) =
        (((2 : ℂ)⁻¹) • (1 + bitSign x' • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hc]
      rw [mul_comm (bitSign y) (bitSign x')]; abel
    have hzero (R : Matrix ι ι ℂ) (hR : IsReflection R) {a b : Bool} (hab : a ≠ b) :
        (((2 : ℂ)⁻¹) • (1 + bitSign a • R)) * (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) = 0 := by
      have hsum : bitSign a + bitSign b = 0 := by cases a <;> cases b <;> simp_all
      have hmul : bitSign b * bitSign a = -1 := by cases a <;> cases b <;> simp_all
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hR.mul_self, hmul, neg_one_smul]
      have h0 : (1 + bitSign b • R) + (bitSign a • R + -1) = (bitSign a + bitSign b) • R := by
        rw [add_smul]; abel
      rw [h0, hsum, zero_smul, smul_zero]
    have hreg : ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂))) *
        ((((2 : ℂ)⁻¹) • (1 + bitSign x' • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y' • R₂))) =
        ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign x' • R₁))) *
          ((((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign y' • R₂))) := by
      calc _ = (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) *
              ((((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign x' • R₁))) *
              (((2 : ℂ)⁻¹) • (1 + bitSign y' • R₂)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hpc]; simp only [Matrix.mul_assoc]
    rw [hreg]
    by_cases hx : x ≠ x'
    · rw [hzero R₁ hR₁ hx, Matrix.zero_mul]
    · push Not at hx
      have hy : y ≠ y' := fun hy => hne (Prod.ext hx hy)
      rw [hzero R₂ hR₂ hy, Matrix.mul_zero]
  sum_eq_one := by
    simp_rw [← Finset.mul_sum, sum_half_one_add_bitSign, Matrix.mul_one, sum_half_one_add_bitSign]

theorem margFirst_ofCommutingReflections (R₁ R₂ : Matrix ι ι ℂ)
    (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) (hcomm : commutator R₁ R₂ = 0) :
    (ofCommutingReflections R₁ R₂ hR₁ hR₂ hcomm).margFirst = R₁ := by
  rw [margFirst, ofCommutingReflections]; dsimp only
  simp_rw [← Finset.smul_sum, ← Finset.mul_sum, sum_half_one_add_bitSign, Matrix.mul_one]
  exact sum_bitSign_half_one_add_bitSign R₁

theorem margSecond_ofCommutingReflections (R₁ R₂ : Matrix ι ι ℂ)
    (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) (hcomm : commutator R₁ R₂ = 0) :
    (ofCommutingReflections R₁ R₂ hR₁ hR₂ hcomm).margSecond = R₂ := by
  rw [margSecond, ofCommutingReflections]; dsimp only
  simp_rw [← Matrix.mul_smul, ← Finset.mul_sum, sum_bitSign_half_one_add_bitSign,
    ← Finset.sum_mul, sum_half_one_add_bitSign, Matrix.one_mul]

end TwoBitProjMeas

/-! ### Protocol strategy and acceptance probability -/

/-- General two-player quantum strategy for the `n`-qubit test (Section 3.2.2, L588–596). -/
@[ext] structure ProtocolStrategy (n : ℕ) (ιA ιB : Type*)
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] where
  /-- Shared bipartite pure state `|ψ⟩ ∈ H_A ⊗ H_B`. -/
  state : EuclideanSpace ℂ (ιA × ιB)
  /-- Normalization `‖|ψ⟩‖ = 1`. -/
  norm_state : ‖state‖ = 1
  /-- Alice's single-question Pauli-Z reflections `(Z_i)_A` (`a = 0`). -/
  Z_A : Fin n → Matrix ιA ιA ℂ
  /-- Alice's single-question Pauli-X reflections `(X_i)_A` (`a = 1`). -/
  X_A : Fin n → Matrix ιA ιA ℂ
  /-- Bob's single-question Pauli-Z reflections `(Z_i)_B` (`a = 0`). -/
  Z_B : Fin n → Matrix ιB ιB ℂ
  /-- Bob's single-question Pauli-X reflections `(X_i)_B` (`a = 1`). -/
  X_B : Fin n → Matrix ιB ιB ℂ
  isReflection_Z_A : ∀ i, IsReflection (Z_A i)
  isReflection_X_A : ∀ i, IsReflection (X_A i)
  isReflection_Z_B : ∀ i, IsReflection (Z_B i)
  isReflection_X_B : ∀ i, IsReflection (X_B i)
  /-- Alice's two-question projective measurements for `i < j` and `b, c ∈ {0, 1}`. -/
  measA : (i j : Fin n) → i < j → Bool → Bool → TwoBitProjMeas ιA
  /-- Bob's two-question projective measurements for `i < j` and `b, c ∈ {0, 1}`. -/
  measB : (i j : Fin n) → i < j → Bool → Bool → TwoBitProjMeas ιB

namespace ProtocolStrategy

variable {n : ℕ} {ιA ιB : Type*}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Marginal reflection `(R^{jc}_{ib})_A` measured by Alice for `(i, b)` given dummy `(j, c)`
(L615–618). -/
def margObsA (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
    Matrix ιA ιA ℂ :=
  if h : i < j then (S.measA i j h b c).margFirst
  else (S.measA j i (lt_of_le_of_ne (not_lt.mp h) hij.symm) c b).margSecond

/-- Marginal reflection `(R^{jc}_{ib})_B` measured by Bob for `(i, b)` given dummy `(j, c)`
(L615–618). -/
def margObsB (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
    Matrix ιB ιB ℂ :=
  if h : i < j then (S.measB i j h b c).margFirst
  else (S.measB j i (lt_of_le_of_ne (not_lt.mp h) hij.symm) c b).margSecond

/-- Explicit piecewise formula for Alice's marginal reflection `margObsA`. -/
theorem margObsA_eq (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
    S.margObsA i j hij b c =
      if h : i < j then (S.measA i j h b c).margFirst
      else (S.measA j i (lt_of_le_of_ne (not_lt.mp h) hij.symm) c b).margSecond := by
  rw [margObsA]

/-- Explicit piecewise formula for Bob's marginal reflection `margObsB`. -/
theorem margObsB_eq (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
    S.margObsB i j hij b c =
      if h : i < j then (S.measB i j h b c).margFirst
      else (S.measB j i (lt_of_le_of_ne (not_lt.mp h) hij.symm) c b).margSecond := by
  rw [margObsB]

theorem margObsA_isReflection (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j)
    (b c : Bool) : IsReflection (S.margObsA i j hij b c) := by
  rw [margObsA]
  split_ifs
  · exact TwoBitProjMeas.margFirst_isReflection _
  · exact TwoBitProjMeas.margSecond_isReflection _

theorem margObsB_isReflection (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j)
    (b c : Bool) : IsReflection (S.margObsB i j hij b c) := by
  rw [margObsB]
  split_ifs
  · exact TwoBitProjMeas.margFirst_isReflection _
  · exact TwoBitProjMeas.margSecond_isReflection _

/-- Eq. `(\ref{e:commutingmeasurements})` for Alice: `[R^{jc}_{ib}, R^{ib}_{jc}]_A = 0`. -/
theorem margObsA_commute (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j)
    (b c : Bool) :
    commutator (S.margObsA i j hij b c) (S.margObsA j i hij.symm c b) = 0 := by
  rw [margObsA, margObsA]
  by_cases h : i < j
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt h)
    rw [dite_eq_left h, dite_eq_right hnot]
    exact TwoBitProjMeas.margFirst_commute_margSecond _
  · have hlt : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    rw [dite_eq_right h, dite_eq_left hlt, commutator_eq, ← neg_sub, ← commutator_eq,
      TwoBitProjMeas.margFirst_commute_margSecond, neg_zero]

/-- Eq. `(\ref{e:commutingmeasurements})` for Bob: `[R^{jc}_{ib}, R^{ib}_{jc}]_B = 0`. -/
theorem margObsB_commute (S : ProtocolStrategy n ιA ιB) (i j : Fin n) (hij : i ≠ j)
    (b c : Bool) :
    commutator (S.margObsB i j hij b c) (S.margObsB j i hij.symm c b) = 0 := by
  rw [margObsB, margObsB]
  by_cases h : i < j
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt h)
    rw [dite_eq_left h, dite_eq_right hnot]
    exact TwoBitProjMeas.margFirst_commute_margSecond _
  · have hlt : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    rw [dite_eq_right h, dite_eq_left hlt, commutator_eq, ← neg_sub, ← commutator_eq,
      TwoBitProjMeas.margFirst_commute_margSecond, neg_zero]

/-- Swap the roles of Alice and Bob in a strategy (relating sub-protocols 2 and 3). -/
noncomputable def swap (S : ProtocolStrategy n ιA ιB) : ProtocolStrategy n ιB ιA where
  state := reindexVec (Equiv.prodComm ιA ιB) S.state
  norm_state := by rw [norm_reindexVec, S.norm_state]
  Z_A := S.Z_B
  X_A := S.X_B
  Z_B := S.Z_A
  X_B := S.X_A
  isReflection_Z_A := S.isReflection_Z_B
  isReflection_X_A := S.isReflection_X_B
  isReflection_Z_B := S.isReflection_Z_A
  isReflection_X_B := S.isReflection_X_A
  measA := S.measB
  measB := S.measA

@[simp] theorem swap_state (S : ProtocolStrategy n ιA ιB) :
    S.swap.state = reindexVec (Equiv.prodComm ιA ιB) S.state := by rfl
@[simp] theorem swap_Z_A (S : ProtocolStrategy n ιA ιB) : S.swap.Z_A = S.Z_B := by rfl
@[simp] theorem swap_X_A (S : ProtocolStrategy n ιA ιB) : S.swap.X_A = S.X_B := by rfl
@[simp] theorem swap_Z_B (S : ProtocolStrategy n ιA ιB) : S.swap.Z_B = S.Z_A := by rfl
@[simp] theorem swap_X_B (S : ProtocolStrategy n ιA ιB) : S.swap.X_B = S.X_A := by rfl
@[simp] theorem swap_measA (S : ProtocolStrategy n ιA ιB) : S.swap.measA = S.measB := by rfl
@[simp] theorem swap_measB (S : ProtocolStrategy n ιA ιB) : S.swap.measB = S.measA := by rfl

/-- Swapping Alice and Bob twice recovers the original strategy. -/
theorem swap_swap (S : ProtocolStrategy n ιA ιB) : S.swap.swap = S := by
  cases S; simp only [swap]
  congr 1; ext ⟨a, b⟩; simp [reindexVec_apply]

end ProtocolStrategy

/-- Optimal acceptance probability `ω_opt := (1/3)(1 + 2 cos²(π/8))`
(Eq. `(\ref{e:omegaoptdef})`). -/
noncomputable def omegaOpt : ℝ :=
  (1 / 3 : ℝ) * (1 + 2 * Real.cos (Real.pi / 8) ^ 2)

/-- Closed-form expression for `omegaOpt`. -/
theorem omegaOpt_eq : omegaOpt = (1 / 3 : ℝ) * (1 + 2 * Real.cos (Real.pi / 8) ^ 2) := by
  rw [omegaOpt]

/-- Agreement probability `(1/2)(1 + ⟨ψ | A ⊗ B | ψ⟩.re)` for two reflections `A, B`. -/
noncomputable def agreeProb {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) : ℝ :=
  (1 / 2 : ℝ) * (1 + (star ψ.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) ψ).ofLp).re)

/-- Closed-form expression for `agreeProb`. -/
theorem agreeProb_eq {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    agreeProb ψ A B = (1 / 2 : ℝ) * (1 + (star ψ.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) ψ).ofLp).re) := by
  rw [agreeProb]

theorem agreeProb_eq_one_sub_quarter_norm_sq {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    {A : Matrix ιA ιA ℂ} {B : Matrix ιB ιB ℂ}
    (hA : IsReflection A) (hB : IsReflection B) :
    agreeProb ψ A B = 1 - (1 / 4 : ℝ) * ‖applyOp (A ⊗ₖ B) ψ - ψ‖ ^ 2 := by
  have hR : IsReflection (A ⊗ₖ B) := hA.kronecker hB
  have hsq : ‖applyOp (A ⊗ₖ B) ψ - ψ‖ ^ 2 =
      2 - 2 * (star ψ.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) ψ).ofLp).re := by
    have hsub : applyOp (A ⊗ₖ B) ψ - ψ = applyOp (A ⊗ₖ B - 1) ψ := by
      rw [applyOp_sub, applyOp_one]
    rw [hsub, norm_applyOp_sq_eq]
    have hmul : (A ⊗ₖ B - 1)ᴴ * (A ⊗ₖ B - 1) = (2 : ℂ) • (1 - A ⊗ₖ B) := by
      rw [conjTranspose_sub, hR.conjTranspose_eq, conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, hR.mul_self, Matrix.one_mul, Matrix.mul_one]
      ext p q; simp; ring
    have hself : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
      have h := inner_eq_star_dotProduct ψ ψ
      rw [inner_self_eq_norm_sq_to_K, hψ] at h
      simpa using h.symm
    rw [hmul, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, one_mulVec,
      dotProduct_sub, hself]
    have hre : ((2 : ℂ) * (1 - star ψ.ofLp ⬝ᵥ (A ⊗ₖ B) *ᵥ ψ.ofLp)).re =
        2 - 2 * (star ψ.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) ψ).ofLp).re := by
      have hvec : (applyOp (A ⊗ₖ B) ψ).ofLp = (A ⊗ₖ B) *ᵥ ψ.ofLp := by
        ext p; exact applyOp_apply _ _ p
      rw [hvec, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re,
        Complex.one_re]
      ring
    exact hre
  rw [agreeProb, hsq]; ring

theorem agreeProb_le_one {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    {A : Matrix ιA ιA ℂ} {B : Matrix ιB ιB ℂ}
    (hA : IsReflection A) (hB : IsReflection B) :
    agreeProb ψ A B ≤ 1 := by
  rw [agreeProb_eq_one_sub_quarter_norm_sq hψ hA hB]
  nlinarith [sq_nonneg ‖applyOp (A ⊗ₖ B) ψ - ψ‖]

/-- Acceptance probability of sub-protocol 1 (L548). -/
noncomputable def subProtocol1Prob {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    ∑ i : Fin n, (agreeProb S.state (S.Z_A i) (S.Z_B i) +
      agreeProb S.state (S.X_A i) (S.X_B i))

/-- Average-over-qubits expression for `subProtocol1Prob`. -/
theorem subProtocol1Prob_eq {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    subProtocol1Prob S = (1 / (2 * (n : ℝ))) *
      ∑ i : Fin n, (agreeProb S.state (S.Z_A i) (S.Z_B i) +
        agreeProb S.state (S.X_A i) (S.X_B i)) := by
  rw [subProtocol1Prob]

/-- Acceptance probability of sub-protocol 2 (L549). -/
noncomputable def subProtocol2Prob {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) : ℝ :=
  (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) *
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
      ∑ c : Bool,
        chshWinProb S.state (S.Z_A p.1.1) (S.X_A p.1.1)
          (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
          (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c)

/-- Average-over-pairs expression for `subProtocol2Prob`. -/
theorem subProtocol2Prob_eq {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    subProtocol2Prob S = (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) *
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
        ∑ c : Bool,
          chshWinProb S.state (S.Z_A p.1.1) (S.X_A p.1.1)
            (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
            (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) := by
  rw [subProtocol2Prob]

/-- Acceptance probability of sub-protocol 3 (L550): sub-protocol 2 with Alice and Bob swapped. -/
noncomputable def subProtocol3Prob {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) : ℝ :=
  subProtocol2Prob S.swap

/-- Sub-protocol 3 equals sub-protocol 2 on the swapped strategy `S.swap`. -/
theorem subProtocol3Prob_eq {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    subProtocol3Prob S = subProtocol2Prob S.swap := by
  rw [subProtocol3Prob]

/-- Overall verifier acceptance probability across the three sub-protocols (L546–551). -/
noncomputable def acceptProb {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) : ℝ :=
  (1 / 3 : ℝ) * (subProtocol1Prob S + subProtocol2Prob S + subProtocol3Prob S)

/-- Average-of-sub-protocols expression for `acceptProb`. -/
theorem acceptProb_eq {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    acceptProb S =
      (1 / 3 : ℝ) * (subProtocol1Prob S + subProtocol2Prob S + subProtocol3Prob S) := by
  rw [acceptProb]

theorem card_offDiag_fin (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h1 : (Finset.univ : Finset (Fin n)).offDiag.card = n * n - n := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [h1, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring

theorem subProtocol1Prob_le_one {n : ℕ} (hn : 1 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    subProtocol1Prob S ≤ 1 := by
  rw [subProtocol1Prob]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hsum : ∑ i : Fin n, (agreeProb S.state (S.Z_A i) (S.Z_B i) +
      agreeProb S.state (S.X_A i) (S.X_B i)) ≤ ∑ _i : Fin n, (2 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [agreeProb_le_one S.norm_state (S.isReflection_Z_A i) (S.isReflection_Z_B i),
      agreeProb_le_one S.norm_state (S.isReflection_X_A i) (S.isReflection_X_B i)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h2n : 0 < 2 * (n : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ h2n]
  linarith

theorem subProtocol2Prob_le_cos_sq {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    subProtocol2Prob S ≤ Real.cos (Real.pi / 8) ^ 2 := by
  rw [subProtocol2Prob]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsum :
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
        ∑ c : Bool,
          chshWinProb S.state (S.Z_A p.1.1) (S.X_A p.1.1)
            (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
            (S.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) ≤
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
        (2 * Real.cos (Real.pi / 8) ^ 2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Fintype.sum_bool]
    have h0 := chshWinProb_le_cos_sq_pi_div_eight S.norm_state
      (S.isReflection_Z_A p.1.1) (S.isReflection_X_A p.1.1)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false false)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true false)
    have h1 := chshWinProb_le_cos_sq_pi_div_eight S.norm_state
      (S.isReflection_Z_A p.1.1) (S.isReflection_X_A p.1.1)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false true)
      (S.margObsB_isReflection p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true true)
    linarith
  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, card_offDiag_fin n] at hsum
  rw [one_div, inv_mul_le_iff₀ hden]
  nlinarith

/-- No quantum strategy exceeds `ω_opt` in the `n`-qubit test (`n ≥ 2`). -/
theorem acceptProb_le_omegaOpt {n : ℕ} (hn : 2 ≤ n) {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ProtocolStrategy n ιA ιB) :
    acceptProb S ≤ omegaOpt := by
  rw [acceptProb, omegaOpt, subProtocol3Prob]
  have h1 := subProtocol1Prob_le_one (le_trans (by decide) hn) S
  have h2 := subProtocol2Prob_le_cos_sq hn S
  have h3 := subProtocol2Prob_le_cos_sq hn S.swap
  linarith

end Papers.arxiv_1610_00771
