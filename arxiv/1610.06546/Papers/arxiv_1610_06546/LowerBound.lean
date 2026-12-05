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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_1610_06546.Defs

import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Papers.arxiv_1610_06546.JacobiAnger
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Query-Complexity Lower Bound via the PARITY Spin-Chain Hamiltonian

Unconditional quantum query-complexity lower bound matching the sharp upper bound in
Guang Hao Low and Isaac L. Chuang, *"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`,
Thm. 1 & Sec. 5, `main.tex:207-214, 586`), via the 2-sparse PARITY spin-chain Hamiltonian
construction of Berry–Childs–Cleve–Kothari–Somma (2014/2015) and the polynomial method on
`CslibFrontier`'s quantum query model (`Cslib.Quantum.measureProb_run_mem_lowDegree`).

## Main definitions

* `chainWeight`: tridiagonal coupling weight `√((k + 1)(M - k)) / M` for `k < M`.
* `spinChainHam`: `M + 1`-site tridiagonal XY spin-chain Hamiltonian with exact perfect state
  transfer at `t = M π / 2`.
* `paritySpinHamiltonian`: `2`-sparse, `1`-bit-local Hermitian Hamiltonian on `Fin (M + 1) × Bool`
  encoding `Cslib.parity M x` in the transition `(0, false) → (Fin.last M, parity M x)`.

## Main results

* `isHermitian_paritySpinHamiltonian`, `paritySpinHamiltonian_two_sparse`,
  `norm_paritySpinHamiltonian_entry_le`, `paritySpinHamiltonian_depends_one_bit`,
  `norm_toEuclideanCLM_paritySpinHamiltonian_le_one`: structural and norm properties of the
  2-sparse PARITY Hamiltonian family.
* `exp_paritySpinHamiltonian_amplitude`: exact transition amplitude
  `⟨M, b | exp(-i t H_x) | 0, false⟩ = δ_{b, parity(x)} (-i sin(t / M))^M`.
* `hamiltonian_simulation_query_lower_bound`: for all `t > 0` and `0 < ε ≤ 1 / 8`, any `T`-query
  quantum algorithm simulating `α • paritySpinHamiltonian M x` to transition-probability error `ε`
  across all `M ≥ 1` and `α ∈ (0, 1]` obeys `optQueryComplexity t ε ≤ 30 * T + 25`.
* `literal_thm1_complexity_refutation`: refutation of the literal uniform
  `Θ(t + log(1/ε)/loglog(1/ε))` scaling of Eq. (17)–(18) / Thm. 1 (`main.tex:208-214, 569-578`)
  along `t = log(1/ε)/loglog(1/ε)`.

## References

* G. H. Low and I. L. Chuang, *Hamiltonian Simulation by Qubitization*,
  Quantum 3, 163 (2019), `arXiv:1610.06546`, Thm. 1 and Sec. 5.
* D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, and R. D. Somma,
  *Exponential improvement in precision for simulating sparse Hamiltonians*, STOC 2014.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_1610_06546

section SpinChainHamiltonian

private theorem xor_cancel_right (a b : Bool) : (a ^^ b) ^^ b = a := by
  cases a <;> cases b <;> rfl

private theorem xor_eq_iff (a b c : Bool) : (a = (b ^^ c)) ↔ (b = (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Coupling weight `√((k + 1)(M - k)) / M` between sites `k` and `k + 1` of the length-`M`
spin-chain Hamiltonian. -/
noncomputable def chainWeight (M k : ℕ) : ℝ :=
  Real.sqrt (((k + 1 : ℕ) : ℝ) * ((M - k : ℕ) : ℝ)) / (M : ℝ)

/-- `0 ≤ chainWeight M k`. -/
theorem chainWeight_nonneg (M k : ℕ) : 0 ≤ chainWeight M k := by
  unfold chainWeight
  positivity

/-- For `M ≥ 1` and `k < M`, `chainWeight M k ≤ 1`. -/
theorem chainWeight_le_one {M k : ℕ} (hM : 1 ≤ M) (hk : k < M) : chainWeight M k ≤ 1 := by
  unfold chainWeight
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hMpos]
  have hprod : ((k + 1 : ℕ) : ℝ) * ((M - k : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hnat : (k + 1) * (M - k) ≤ M * M :=
      Nat.mul_le_mul (by omega) (Nat.sub_le M k)
    have hcast : (((k + 1) * (M - k) : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, sq] using hcast
  calc Real.sqrt (((k + 1 : ℕ) : ℝ) * ((M - k : ℕ) : ℝ))
      ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = (M : ℝ) := Real.sqrt_sq hMpos.le

/-- Length-`M` tridiagonal XY spin-chain Hamiltonian on `Fin (M + 1)`. -/
noncomputable def spinChainHam (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then (chainWeight M i.val : ℂ)
    else if i.val = j.val + 1 then (chainWeight M j.val : ℂ)
    else 0

/-- `spinChainHam M` is Hermitian. -/
theorem isHermitian_spinChainHam (M : ℕ) : (spinChainHam M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinChainHam, Matrix.of_apply]
  split_ifs <;> first | omega | simp

/-- Prefix parity `x_0 ⊕ x_1 ⊕ ⋯ ⊕ x_{k-1}` of a bitstring `x : Fin M → Bool`. -/
def prefixParity (M : ℕ) (x : Fin M → Bool) (k : Fin (M + 1)) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun j : Fin M => j.val < k.val) x

/-- `prefixParity M x 0 = false`. -/
theorem prefixParity_zero (M : ℕ) (x : Fin M → Bool) : prefixParity M x 0 = false := by
  unfold prefixParity
  have hemp : (Finset.univ.filter fun j : Fin M => j.val < (0 : Fin (M + 1)).val) = ∅ := by
    ext j
    simp
  rw [hemp, Cslib.parityOn_empty]

/-- `prefixParity M x (Fin.last M) = Cslib.parity M x`. -/
theorem prefixParity_last (M : ℕ) (x : Fin M → Bool) :
    prefixParity M x (Fin.last M) = Cslib.parity M x := by
  unfold prefixParity Cslib.parity
  have huniv : (Finset.univ.filter fun j : Fin M => j.val < (Fin.last M).val) = Finset.univ := by
    ext j
    simp [Fin.val_last]
  rw [huniv]

/-- One-step recurrence for `prefixParity`: advancing from `k` to `k + 1` XORs in `x k`. -/
theorem prefixParity_step {M : ℕ} (x : Fin M → Bool) (k : Fin M) :
    prefixParity M x k.succ = (x k ^^ prefixParity M x k.castSucc) := by
  unfold prefixParity
  have hset : (Finset.univ.filter fun j : Fin M => j.val < k.succ.val) =
      insert k (Finset.univ.filter fun j : Fin M => j.val < k.castSucc.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc]
    constructor
    · intro h
      by_cases hjk : j = k
      · exact Or.inl hjk
      · right
        have hne : j.val ≠ k.val := fun heq => hjk (Fin.ext heq)
        omega
    · rintro (rfl | h) <;> omega
  have hnotmem : k ∉ (Finset.univ.filter fun j : Fin M => j.val < k.castSucc.val) := by
    simp
  rw [hset, Cslib.parityOn_insert hnotmem]

/-- The 2-sparse, 1-bit-local PARITY spin-chain Hamiltonian on `Fin (M + 1) × Bool`
(`Berry2014`, cited in `arXiv:1610.06546`, Sec. 5, `main.tex:586`). -/
noncomputable def paritySpinHamiltonian (M : ℕ) (x : Fin M → Bool) :
    Matrix (Fin (M + 1) × Bool) (Fin (M + 1) × Bool) ℂ :=
  Matrix.of fun p q =>
    if h : q.1.val = p.1.val + 1 then
      if q.2 = (p.2 ^^ x ⟨p.1.val, by omega⟩) then (chainWeight M p.1.val : ℂ) else 0
    else if h' : p.1.val = q.1.val + 1 then
      if p.2 = (q.2 ^^ x ⟨q.1.val, by omega⟩) then (chainWeight M q.1.val : ℂ) else 0
    else 0

/-- `paritySpinHamiltonian M x` is Hermitian. -/
theorem isHermitian_paritySpinHamiltonian (M : ℕ) (x : Fin M → Bool) :
    (paritySpinHamiltonian M x).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, paritySpinHamiltonian, Matrix.of_apply]
  split_ifs <;> first | omega | simp

/-- Every row of `paritySpinHamiltonian M x` has at most `2` nonzero entries (`2`-sparse). -/
theorem paritySpinHamiltonian_two_sparse (M : ℕ) (x : Fin M → Bool) (p : Fin (M + 1) × Bool) :
    (Finset.univ.filter fun q : Fin (M + 1) × Bool =>
      paritySpinHamiltonian M x p q ≠ 0).card ≤ 2 := by
  let S1 : Finset (Fin (M + 1) × Bool) :=
    if h : p.1.val + 1 < M + 1 then
      {(⟨p.1.val + 1, h⟩, p.2 ^^ x ⟨p.1.val, by omega⟩)}
    else ∅
  let S2 : Finset (Fin (M + 1) × Bool) :=
    if h : 0 < p.1.val then
      {(⟨p.1.val - 1, by omega⟩, p.2 ^^ x ⟨p.1.val - 1, by omega⟩)}
    else ∅
  have hsub : (Finset.univ.filter fun q => paritySpinHamiltonian M x p q ≠ 0) ⊆ S1 ∪ S2 := by
    intro q hq
    have hq' : paritySpinHamiltonian M x p q ≠ 0 := (Finset.mem_filter.mp hq).2
    simp only [paritySpinHamiltonian, Matrix.of_apply] at hq'
    rw [Finset.mem_union]
    by_cases h1 : q.1.val = p.1.val + 1
    · left
      simp only [h1, ↓reduceDIte] at hq'
      have hb : q.2 = (p.2 ^^ x ⟨p.1.val, by omega⟩) := by
        by_contra hc; simp [hc] at hq'
      have hlt : p.1.val + 1 < M + 1 := by omega
      simp only [S1, hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Prod.ext (Fin.ext h1) hb
    · right
      simp only [h1, ↓reduceDIte] at hq'
      have h2 : p.1.val = q.1.val + 1 := by
        by_contra hc; simp [hc] at hq'
      simp only [h2, ↓reduceDIte] at hq'
      have hb : p.2 = (q.2 ^^ x ⟨q.1.val, by omega⟩) := by
        by_contra hc; simp [hc] at hq'
      have hpos : 0 < p.1.val := by omega
      simp only [S2, hpos, ↓reduceDIte, Finset.mem_singleton]
      refine Prod.ext (Fin.ext (by dsimp only; omega)) ?_
      have hqidx : (⟨q.1.val, by omega⟩ : Fin M) = ⟨p.1.val - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← hqidx, (xor_eq_iff _ _ _).mp hb]
  have hc1 : S1.card ≤ 1 := by
    dsimp only [S1]
    split_ifs <;> simp
  have hc2 : S2.card ≤ 1 := by
    dsimp only [S2]
    split_ifs <;> simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (by omega))

/-- Every matrix entry of `paritySpinHamiltonian M x` has norm at most `1` (`‖H_x‖_max ≤ 1`). -/
theorem norm_paritySpinHamiltonian_entry_le {M : ℕ} (hM : 1 ≤ M) (x : Fin M → Bool)
    (p q : Fin (M + 1) × Bool) :
    ‖paritySpinHamiltonian M x p q‖ ≤ 1 := by
  simp only [paritySpinHamiltonian, Matrix.of_apply]
  split_ifs with h1 _ h2 _
  · rw [Complex.norm_real, Real.norm_of_nonneg (chainWeight_nonneg M p.1.val)]
    exact chainWeight_le_one hM (by omega)
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (chainWeight_nonneg M q.1.val)]
    exact chainWeight_le_one hM (by omega)
  · simp
  · simp

/-- Each entry `(p, q)` of `paritySpinHamiltonian M x` depends on at most one bit of `x` (1-bit
oracle locality). -/
theorem paritySpinHamiltonian_depends_one_bit (M : ℕ) (p q : Fin (M + 1) × Bool) :
    (∀ x y : Fin M → Bool, paritySpinHamiltonian M x p q = paritySpinHamiltonian M y p q) ∨
      ∃ j : Fin M, ∀ x y : Fin M → Bool, x j = y j →
        paritySpinHamiltonian M x p q = paritySpinHamiltonian M y p q := by
  by_cases h1 : q.1.val = p.1.val + 1
  · right
    refine ⟨⟨p.1.val, by omega⟩, fun x y hxy => ?_⟩
    simp only [paritySpinHamiltonian, Matrix.of_apply, h1, ↓reduceDIte, hxy]
  · by_cases h2 : p.1.val = q.1.val + 1
    · right
      refine ⟨⟨q.1.val, by omega⟩, fun x y hxy => ?_⟩
      simp only [paritySpinHamiltonian, Matrix.of_apply]
      split_ifs <;> first | rfl | omega | (rw [hxy] at *; contradiction)
    · left
      intro x y
      simp only [paritySpinHamiltonian, Matrix.of_apply, h1, h2, ↓reduceDIte]

/-- Prefix-parity diagonal-block permutation matrix `P_x |k, b⟩ = |k, b ⊕ prefixParity M x k⟩`. -/
private def prefixParityMat (M : ℕ) (x : Fin M → Bool) :
    Matrix (Fin (M + 1) × Bool) (Fin (M + 1) × Bool) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = (q.2 ^^ prefixParity M x p.1) then 1 else 0

private theorem prefixParityMat_conjTranspose (M : ℕ) (x : Fin M → Bool) :
    (prefixParityMat M x)ᴴ = prefixParityMat M x := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.conjTranspose_apply, prefixParityMat, Matrix.of_apply]
  by_cases h : p1 = q1
  · subst h
    have hiff : (p1 = p1 ∧ q2 = (p2 ^^ prefixParity M x p1)) ↔
        (p1 = p1 ∧ p2 = (q2 ^^ prefixParity M x p1)) := by
      simp only [true_and, xor_eq_iff]
    rw [apply_ite star, star_one, star_zero]
    exact if_congr hiff rfl rfl
  · have h' : q1 ≠ p1 := Ne.symm h
    simp [h, h']

private theorem prefixParityMat_mul_self (M : ℕ) (x : Fin M → Bool) :
    prefixParityMat M x * prefixParityMat M x = 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, prefixParityMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p1, p2 ^^ prefixParity M x p1)]
  · simp only [Prod.mk.injEq]
    by_cases hpq : p1 = q1 ∧ p2 = q2
    · rcases hpq with ⟨rfl, rfl⟩; simp
    · simp [hpq]
  · intro ⟨r1, r2⟩ _ hr
    have hnot : ¬ (p1 = r1 ∧ p2 = (r2 ^^ prefixParity M x p1)) := by
      rintro ⟨rfl, h2'⟩
      apply hr
      exact Prod.ext rfl ((xor_eq_iff p2 r2 _).mp h2')
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem paritySpinHamiltonian_eq_conj (M : ℕ) (x : Fin M → Bool) :
    paritySpinHamiltonian M x =
      prefixParityMat M x * (spinChainHam M ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        prefixParityMat M x := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, prefixParityMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have hinner : ∀ r : Fin (M + 1) × Bool,
      (∑ s : Fin (M + 1) × Bool,
        (if p1 = s.1 ∧ p2 = (s.2 ^^ prefixParity M x p1) then (1 : ℂ) else 0) *
          (spinChainHam M s.1 r.1 * if s.2 = r.2 then 1 else 0)) =
      spinChainHam M p1 r.1 *
        if (p2 ^^ prefixParity M x p1) = r.2 then 1 else 0 := fun r => by
    rw [Finset.sum_eq_single (p1, p2 ^^ prefixParity M x p1)]
    · simp
    · intro ⟨s1, s2⟩ _ hs
      have hnot : ¬ (p1 = s1 ∧ p2 = (s2 ^^ prefixParity M x p1)) := by
        rintro ⟨rfl, h2'⟩
        apply hs
        exact Prod.ext rfl ((xor_eq_iff p2 s2 _).mp h2')
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (q1, q2 ^^ prefixParity M x q1)]
  · simp only [true_and, ↓reduceIte, mul_one]
    simp only [paritySpinHamiltonian, spinChainHam, Matrix.of_apply]
    by_cases hup : q1.val = p1.val + 1
    · have hdn : ¬ (p1.val = q1.val + 1) := by omega
      let k : Fin M := ⟨p1.val, by omega⟩
      have hq_eq : q1 = k.succ := Fin.ext (by simp [k, hup])
      have hp_eq : p1 = k.castSucc := Fin.ext rfl
      have hstep := prefixParity_step x k
      rw [← hq_eq, ← hp_eq] at hstep
      have hiff : (q2 = (p2 ^^ x k)) ↔
          ((p2 ^^ prefixParity M x p1) = (q2 ^^ prefixParity M x q1)) := by
        rw [hstep]
        cases p2 <;> cases q2 <;> cases x k <;> cases prefixParity M x p1 <;> decide
      split_ifs <;> first | omega | (exfalso; dsimp only [k] at hiff; tauto) | simp
    · by_cases hdn : p1.val = q1.val + 1
      · let k : Fin M := ⟨q1.val, by omega⟩
        have hp_eq : p1 = k.succ := Fin.ext (by simp [k, hdn])
        have hq_eq : q1 = k.castSucc := Fin.ext rfl
        have hstep := prefixParity_step x k
        rw [← hp_eq, ← hq_eq] at hstep
        have hiff : (p2 = (q2 ^^ x k)) ↔
            ((p2 ^^ prefixParity M x p1) = (q2 ^^ prefixParity M x q1)) := by
          rw [hstep]
          cases p2 <;> cases q2 <;> cases x k <;> cases prefixParity M x q1 <;> decide
        split_ifs <;> first | omega | (exfalso; dsimp only [k] at hiff; tauto) | simp
      · split_ifs <;> first | omega | simp
  · intro ⟨r1, r2⟩ _ hr
    have hnot : ¬ (r1 = q1 ∧ r2 = (q2 ^^ prefixParity M x r1)) := by
      rintro ⟨rfl, h2'⟩
      exact hr (Prod.ext rfl h2')
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

end SpinChainHamiltonian

section DickeIsometryAndExponential

private def hammingWeight {M : ℕ} (s : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin M => s j = true).card

private theorem hammingWeight_le {M : ℕ} (s : Fin M → Bool) : hammingWeight s ≤ M := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem card_hammingWeight_eq_choose (M k : ℕ) :
    (Finset.univ.filter fun s : Fin M → Bool => hammingWeight s = k).card = M.choose k := by
  have hbij : (Finset.univ.filter fun s : Fin M → Bool => hammingWeight s = k).card =
      ((Finset.univ : Finset (Fin M)).powersetCard k).card := by
    refine Finset.card_bij (fun s _ => Finset.univ.filter fun j : Fin M => s j = true) ?_ ?_ ?_
    · intro s hs
      have hw : hammingWeight s = k := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hw⟩
    · intro s₁ _ s₂ _ h
      funext j
      have hj : j ∈ (Finset.univ.filter fun i : Fin M => s₁ i = true) ↔
          j ∈ (Finset.univ.filter fun i : Fin M => s₂ i = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun j => decide (j ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWeight
        have heq : (Finset.univ.filter fun j : Fin M => decide (j ∈ A) = true) = A := by
          ext j; simp
        rw [heq, hA.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem hammingWeight_eq_zero_iff {M : ℕ} (s : Fin M → Bool) :
    hammingWeight s = 0 ↔ s = fun _ => false := by
  unfold hammingWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext j
    have := h (Finset.mem_univ j)
    cases hj : s j <;> simp_all
  · rintro rfl j _
    simp

private theorem hammingWeight_eq_full_iff {M : ℕ} (s : Fin M → Bool) :
    hammingWeight s = M ↔ s = fun _ => true := by
  unfold hammingWeight
  constructor
  · intro h
    have hsub : (Finset.univ.filter fun j : Fin M => s j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h.ge)
    funext j
    have hj : j ∈ (Finset.univ.filter fun i : Fin M => s i = true) := by
      rw [hsub]; exact Finset.mem_univ j
    simpa using hj
  · rintro rfl
    simp

private theorem hammingWeight_update_true {M : ℕ} (s : Fin M → Bool) (j : Fin M)
    (hj : s j = false) :
    hammingWeight (Function.update s j (!s j)) = hammingWeight s + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter fun i : Fin M => Function.update s j (!s j) i = true) =
      insert j (Finset.univ.filter fun i : Fin M => s i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  have hnotmem : j ∉ (Finset.univ.filter fun i : Fin M => s i = true) := by
    simp [hj]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private theorem hammingWeight_update_false {M : ℕ} (s : Fin M → Bool) (j : Fin M)
    (hj : s j = true) :
    hammingWeight (Function.update s j (!s j)) + 1 = hammingWeight s := by
  unfold hammingWeight
  have hset : (Finset.univ.filter fun i : Fin M => s i = true) =
      insert j (Finset.univ.filter fun i : Fin M => Function.update s j (!s j) i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  have hnotmem : j ∉ (Finset.univ.filter fun i : Fin M => Function.update s j (!s j) i = true) := by
    simp [hj]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private noncomputable def dickeIsometry (M : ℕ) : Matrix (Fin M → Bool) (Fin (M + 1)) ℂ :=
  Matrix.of fun s k =>
    if hammingWeight s = k.val then ((Real.sqrt (M.choose k.val : ℝ) : ℝ) : ℂ)⁻¹ else 0

private theorem dickeIsometry_conjTranspose_mul (M : ℕ) :
    (dickeIsometry M)ᴴ * dickeIsometry M = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dickeIsometry, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hpos : (0 : ℝ) < (M.choose k.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt))
    have hterm : ∀ s : Fin M → Bool,
        star (if hammingWeight s = k.val then ((Real.sqrt (M.choose k.val : ℝ) : ℝ) : ℂ)⁻¹
          else 0) *
        (if hammingWeight s = k.val then ((Real.sqrt (M.choose k.val : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
        if hammingWeight s = k.val then ((M.choose k.val : ℝ) : ℂ)⁻¹ else 0 := fun s => by
      by_cases hw : hammingWeight s = k.val
      · simp only [hw, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      · simp [hw]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_hammingWeight_eq_choose]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  · simp only [hkl, ↓reduceIte]
    have hklv : k.val ≠ l.val := fun h => hkl (Fin.ext h)
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hw : hammingWeight s = k.val
    · simp [hw, hklv]
    · simp [hw]

private def flipMat {M : ℕ} (j : Fin M) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun s s' => if s' = Function.update s j (!s j) then 1 else 0

private theorem flipMat_isHermitian {M : ℕ} (j : Fin M) : (flipMat j).IsHermitian := by
  ext s s'
  simp only [Matrix.conjTranspose_apply, flipMat, Matrix.of_apply]
  have hiff : (s = Function.update s' j (!s' j)) ↔ (s' = Function.update s j (!s j)) := by
    constructor <;> rintro rfl <;> funext i <;> by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
    · subst hij; simp
    · simp [hij]
  rw [apply_ite star, star_one, star_zero]
  exact if_congr hiff rfl rfl

private theorem flipMat_mul_self {M : ℕ} (j : Fin M) : flipMat j * flipMat j = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, flipMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update s j (!s j))]
  · simp only [↓reduceIte, one_mul]
    have hinv : Function.update (Function.update s j (!s j)) j (!(Function.update s j (!s j) j)) =
        s := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hinv]
    by_cases h : s' = s
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem flipMat_mem_unitaryGroup {M : ℕ} (j : Fin M) :
    flipMat j ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (flipMat_isHermitian j).eq,
    flipMat_mul_self]

private theorem flipMat_commute {M : ℕ} (i j : Fin M) : Commute (flipMat i) (flipMat j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · ext s s'
    simp only [Matrix.mul_apply, flipMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Function.update s i (!s i)),
      Finset.sum_eq_single (Function.update s j (!s j))]
    · simp only [↓reduceIte, one_mul]
      have hcomm :
          Function.update (Function.update s i (!s i)) j (!(Function.update s i (!s i) j)) =
          Function.update (Function.update s j (!s j)) i (!(Function.update s j (!s j) i)) := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [hki, hkj]
      rw [hcomm]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def hypercubeHam (M : ℕ) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  ((M : ℂ)⁻¹) • ∑ j : Fin M, flipMat j

private theorem norm_toEuclideanCLM_hypercubeHam_le_one {M : ℕ} (hM : 1 ≤ M) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hypercubeHam M)‖ ≤ 1 := by
  unfold hypercubeHam
  rw [map_smul, norm_smul, map_sum, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ j : Fin M, Matrix.toEuclideanCLM (𝕜 := ℂ) (flipMat j)‖ ≤ (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin M, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (flipMat j)‖
        ≤ ∑ _j : Fin M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]
            exact le_of_eq
              ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
                (flipMat_mem_unitaryGroup j) v)
      _ = (M : ℝ) := by simp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (M : ℝ)⁻¹ * ‖∑ j : Fin M, Matrix.toEuclideanCLM (𝕜 := ℂ) (flipMat j)‖
      ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hMpos.ne'

private theorem hypercubeHam_mul_dickeIsometry {M : ℕ} (hM : 1 ≤ M) :
    hypercubeHam M * dickeIsometry M = dickeIsometry M * spinChainHam M := by
  ext s k
  set w := hammingWeight s
  have hw_le : w ≤ M := hammingWeight_le s
  have hLHS : (hypercubeHam M * dickeIsometry M) s k =
      ((M : ℂ)⁻¹) * ∑ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k := by
    unfold hypercubeHam
    rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update s j (!s j))]
    · simp [flipMat]
    · intro t _ ht; simp [flipMat, ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS : (dickeIsometry M * spinChainHam M) s k =
      ((Real.sqrt (M.choose w : ℝ) : ℝ) : ℂ)⁻¹ * spinChainHam M ⟨w, by omega⟩ k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨w, by omega⟩ : Fin (M + 1))]
    · simp [dickeIsometry, w]
    · intro l _ hl
      have hne : w ≠ l.val := fun h => hl (Fin.ext h.symm)
      simp [dickeIsometry, w, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS]
  have hcard_false : (Finset.univ.filter fun j : Fin M => s j = false).card = M - w := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin M => s j = true)
        (Finset.univ.filter fun j : Fin M => s j = false) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun j : Fin M => s j = true) ∪
        (Finset.univ.filter fun j : Fin M => s j = false) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s j <;> simp
    have hsum_c : w + (Finset.univ.filter fun j : Fin M => s j = false).card = M := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      simpa [w, hammingWeight] using this.symm
    omega
  by_cases hup : k.val = w + 1
  · have hsum_val : (∑ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k) =
        ((M - w : ℕ) : ℂ) * ((Real.sqrt (M.choose (w + 1) : ℝ) : ℝ) : ℂ)⁻¹ := by
      have hterm : ∀ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k =
          if s j = false then ((Real.sqrt (M.choose (w + 1) : ℝ) : ℝ) : ℂ)⁻¹ else 0 := fun j => by
        simp only [dickeIsometry, Matrix.of_apply]
        cases hj : s j
        · have hw' := hammingWeight_update_true s j hj
          rw [hj] at hw'
          simp only [hw', w, hup, ↓reduceIte]
        · have hw' := hammingWeight_update_false s j hj
          rw [hj] at hw'
          have hne : hammingWeight (Function.update s j (!true)) ≠ k.val := by omega
          simp only [hne, Bool.true_eq_false, ↓reduceIte]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, hcard_false]
    rw [hsum_val]
    have hsc : spinChainHam M ⟨w, by omega⟩ k = (chainWeight M w : ℂ) := by
      simp [spinChainHam, hup]
    rw [hsc]
    unfold chainWeight
    have hw_lt : w < M := by omega
    have hc0 : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw_le)
    have hc1 : (0 : ℝ) < (M.choose (w + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbinom : ((M.choose (w + 1) : ℝ)) * ((w + 1 : ℕ) : ℝ) =
        (M.choose w : ℝ) * ((M - w : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq M w
    have hreal : (M : ℝ)⁻¹ * (((M - w : ℕ) : ℝ) * (Real.sqrt (M.choose (w + 1) : ℝ))⁻¹) =
        (Real.sqrt (M.choose w : ℝ))⁻¹ *
          (Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) / (M : ℝ)) := by
      have hs0 : 0 < Real.sqrt (M.choose w : ℝ) := Real.sqrt_pos.mpr hc0
      have hs1 : 0 < Real.sqrt (M.choose (w + 1) : ℝ) := Real.sqrt_pos.mpr hc1
      have hsq_eq : ((M - w : ℕ) : ℝ) * Real.sqrt (M.choose w : ℝ) =
          Real.sqrt (M.choose (w + 1) : ℝ) *
            Real.sqrt (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul hc1.le]
        have hpos_lhs : 0 ≤ ((M - w : ℕ) : ℝ) * Real.sqrt (M.choose w : ℝ) := by positivity
        have hsq : (((M - w : ℕ) : ℝ) * Real.sqrt (M.choose w : ℝ)) ^ 2 =
            (M.choose (w + 1) : ℝ) * (((w + 1 : ℕ) : ℝ) * ((M - w : ℕ) : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt hc0.le]
          linear_combination ((M - w : ℕ) : ℝ) * hbinom.symm
        rw [← hsq, Real.sqrt_sq hpos_lhs]
      field_simp [hMpos.ne', hs0.ne', hs1.ne']
      rw [mul_comm ((w + 1 : ℕ) : ℝ)] at hsq_eq
      linarith
    have hC := congr_arg Complex.ofReal hreal
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  · by_cases hdn : w = k.val + 1
    · have hsum_val : (∑ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k) =
          ((k.val + 1 : ℕ) : ℂ) * ((Real.sqrt (M.choose k.val : ℝ) : ℝ) : ℂ)⁻¹ := by
        have hterm : ∀ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k =
            if s j = true then ((Real.sqrt (M.choose k.val : ℝ) : ℝ) : ℂ)⁻¹ else 0 := fun j => by
          simp only [dickeIsometry, Matrix.of_apply]
          cases hj : s j
          · have hw' := hammingWeight_update_true s j hj
            rw [hj] at hw'
            have hne : hammingWeight (Function.update s j (!false)) ≠ k.val := by omega
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
          · have hw' := hammingWeight_update_false s j hj
            rw [hj] at hw'
            have heq : hammingWeight (Function.update s j (!true)) = k.val := by omega
            simp only [heq, ↓reduceIte]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
        have hcw : (Finset.univ.filter fun j : Fin M => s j = true).card = k.val + 1 := by
          simpa [w, hammingWeight] using hdn
        rw [hcw]
      rw [hsum_val]
      have hsc : spinChainHam M ⟨w, by omega⟩ k = (chainWeight M k.val : ℂ) := by
        have hne : k.val ≠ k.val + 1 + 1 := by omega
        simp only [spinChainHam, Matrix.of_apply, hdn, hne, ↓reduceIte]
      rw [hsc]
      unfold chainWeight
      have hc0 : (0 : ℝ) < (M.choose k.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hc1 : (0 : ℝ) < (M.choose (k.val + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbinom : (M.choose (k.val + 1) : ℝ) * ((k.val + 1 : ℕ) : ℝ) =
          (M.choose k.val : ℝ) * ((M - k.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq M k.val
      have hw_eq : M.choose w = M.choose (k.val + 1) := by rw [hdn]
      rw [hw_eq]
      have hreal : (M : ℝ)⁻¹ * (((k.val + 1 : ℕ) : ℝ) * (Real.sqrt (M.choose k.val : ℝ))⁻¹) =
          (Real.sqrt (M.choose (k.val + 1) : ℝ))⁻¹ *
            (Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((M - k.val : ℕ) : ℝ)) / (M : ℝ)) := by
        have hs0 : 0 < Real.sqrt (M.choose k.val : ℝ) := Real.sqrt_pos.mpr hc0
        have hs1 : 0 < Real.sqrt (M.choose (k.val + 1) : ℝ) := Real.sqrt_pos.mpr hc1
        have hsq_eq : ((k.val + 1 : ℕ) : ℝ) * Real.sqrt (M.choose (k.val + 1) : ℝ) =
            Real.sqrt (M.choose k.val : ℝ) *
              Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((M - k.val : ℕ) : ℝ)) := by
          rw [← Real.sqrt_mul hc0.le]
          have hpos_lhs : 0 ≤ ((k.val + 1 : ℕ) : ℝ) * Real.sqrt (M.choose (k.val + 1) : ℝ) := by
            positivity
          have hsq : (((k.val + 1 : ℕ) : ℝ) * Real.sqrt (M.choose (k.val + 1) : ℝ)) ^ 2 =
              (M.choose k.val : ℝ) * (((k.val + 1 : ℕ) : ℝ) * ((M - k.val : ℕ) : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt hc1.le]
            linear_combination ((k.val + 1 : ℕ) : ℝ) * hbinom
          rw [← hsq, Real.sqrt_sq hpos_lhs]
        field_simp [hMpos.ne', hs0.ne', hs1.ne']
        linarith
      have hC := congr_arg Complex.ofReal hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hC
    · have hsc : spinChainHam M ⟨w, by omega⟩ k = 0 := by simp [spinChainHam, hup, hdn]
      rw [hsc, mul_zero]
      have hsum0 : (∑ j : Fin M, dickeIsometry M (Function.update s j (!s j)) k) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [dickeIsometry, Matrix.of_apply]
        cases hj : s j
        · have hw' := hammingWeight_update_true s j hj
          rw [hj] at hw'
          have hne : hammingWeight (Function.update s j (!false)) ≠ k.val := by omega
          simp only [hne, ↓reduceIte]
        · have hw' := hammingWeight_update_false s j hj
          rw [hj] at hw'
          have hne : hammingWeight (Function.update s j (!true)) ≠ k.val := by omega
          simp only [hne, ↓reduceIte]
      rw [hsum0, mul_zero]

private theorem norm_toEuclideanCLM_spinChainHam_le_one {M : ℕ} (hM : 1 ≤ M) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  let applyV : EuclideanSpace ℂ (Fin (M + 1)) → EuclideanSpace ℂ (Fin M → Bool) :=
    fun w => WithLp.toLp 2 (dickeIsometry M *ᵥ w.ofLp)
  have hiso : ∀ w : EuclideanSpace ℂ (Fin (M + 1)), ‖applyV w‖ = ‖w‖ := fun w => by
    have hsq : ‖applyV w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hdot : star (applyV w).ofLp ⬝ᵥ (applyV w).ofLp = star w.ofLp ⬝ᵥ w.ofLp := by
        dsimp only [applyV]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          dickeIsometry_conjTranspose_mul, Matrix.vecMul_one]
      have hnormC : ∀ {ι : Type} [Fintype ι] (z : EuclideanSpace ℂ ι),
          ((‖z‖ ^ 2 : ℝ) : ℂ) = star z.ofLp ⬝ᵥ z.ofLp := fun z => by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.star_apply, Complex.star_def, Complex.ofReal_pow,
          mul_comm (starRingEnd ℂ (z.ofLp i)), Complex.mul_conj']
      exact Complex.ofReal_injective (by rw [hnormC, hnormC, hdot])
    nlinarith [norm_nonneg (applyV w), norm_nonneg w]
  have hinter : applyV (Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (hypercubeHam M) (applyV v) := by
    ext s
    simp only [applyV, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      hypercubeHam_mul_dickeIsometry hM]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) v‖
      = ‖applyV (Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) v)‖ := (hiso _).symm
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hypercubeHam M) (applyV v)‖ := by rw [hinter]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hypercubeHam M)‖ * ‖applyV v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by
        rw [hiso v]
        exact mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_hypercubeHam_le_one hM)
          (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- Operator norm bound `‖paritySpinHamiltonian M x‖ ≤ 1` for all `M ≥ 1` and `x`. -/
theorem norm_toEuclideanCLM_paritySpinHamiltonian_le_one {M : ℕ} (hM : 1 ≤ M) (x : Fin M → Bool) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (paritySpinHamiltonian M x)‖ ≤ 1 := by
  have hPunit : prefixParityMat M x ∈ Matrix.unitaryGroup (Fin (M + 1) × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      prefixParityMat_conjTranspose, prefixParityMat_mul_self]
  have hPnorm : ∀ z : EuclideanSpace ℂ (Fin (M + 1) × Bool),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (prefixParityMat M x) z‖ = ‖z‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hPunit
  rw [paritySpinHamiltonian_eq_conj]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hPnorm]
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) (prefixParityMat M x) v
  have hw_norm : ‖w‖ = ‖v‖ := hPnorm v
  rw [← hw_norm]
  have hkron_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (spinChainHam M ⊗ₖ (1 : Matrix Bool Bool ℂ)) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    let slice : Bool → EuclideanSpace ℂ (Fin (M + 1)) := fun b =>
      WithLp.toLp 2 (fun i => w.ofLp (i, b))
    have hslice_eq : ∀ b : Bool,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) (slice b)‖ ^ 2 ≤ ‖slice b‖ ^ 2 := by
      intro b
      have h1 := (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M))
        (slice b)).trans (mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_spinChainHam_le_one hM)
          (norm_nonneg _))
      rw [one_mul] at h1
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) (slice b)),
        norm_nonneg (slice b)]
    have hLHS :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M ⊗ₖ (1 : Matrix Bool Bool ℂ)) w‖ ^ 2 =
        ∑ b : Bool, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (spinChainHam M) (slice b)‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, slice]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS : ‖w‖ ^ 2 = ∑ b : Bool, ‖slice b‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type_right]
    rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun b _ => hslice_eq b
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (spinChainHam M ⊗ₖ (1 : Matrix Bool Bool ℂ)) w), norm_nonneg w]

private theorem exp_mul_eq_mul_exp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (V : Matrix m n ℂ)
    (hAV : A * V = V * B) :
    NormedSpace.exp A * V = V * NormedSpace.exp B := by
  have hpow : ∀ k : ℕ, A ^ k * V = V * B ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  ext i j
  have hL : HasSum (fun k : ℕ => ∑ r : m, ((k.factorial⁻¹ : ℚ) • (A ^ k) i r) * V r j)
      ((NormedSpace.exp A * V) i j) := by
    simpa [Matrix.mul_apply] using
      hasSum_sum fun r _ => (Matrix.exp_series_hasSum_exp_apply A i r).mul_right (V r j)
  have hR : HasSum (fun k : ℕ => ∑ s : n, V i s * ((k.factorial⁻¹ : ℚ) • (B ^ k) s j))
      ((V * NormedSpace.exp B) i j) := by
    simpa [Matrix.mul_apply] using
      hasSum_sum fun s _ => (Matrix.exp_series_hasSum_exp_apply B s j).mul_left (V i s)
  have hterm : ∀ k : ℕ,
      (∑ r : m, ((k.factorial⁻¹ : ℚ) • (A ^ k) i r) * V r j) =
      (∑ s : n, V i s * ((k.factorial⁻¹ : ℚ) • (B ^ k) s j)) := fun k => by
    have h1 : (∑ r : m, ((k.factorial⁻¹ : ℚ) • (A ^ k) i r) * V r j) =
        (k.factorial⁻¹ : ℚ) • ((A ^ k * V) i j) := by
      simp only [Matrix.mul_apply, Rat.smul_def, Finset.mul_sum, mul_assoc]
    have h2 : (∑ s : n, V i s * ((k.factorial⁻¹ : ℚ) • (B ^ k) s j)) =
        (k.factorial⁻¹ : ℚ) • ((V * B ^ k) i j) := by
      simp only [Matrix.mul_apply, Rat.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [h1, h2, hpow k]
  simp_rw [hterm] at hL
  exact hL.unique hR

private theorem exp_kronecker_one {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  have hpow : ∀ k : ℕ,
      (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hi : i = j <;> by_cases ha : a = b <;> simp [hi, ha, Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i, a⟩ ⟨j, b⟩
  have hL := Matrix.exp_series_hasSum_exp_apply (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) (i, a) (j, b)
  simp_rw [hpow, Matrix.kroneckerMap_apply, Matrix.one_apply] at hL
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one] at hL
    have hR := Matrix.exp_series_hasSum_exp_apply A i j
    simpa [Matrix.kroneckerMap_apply] using hL.unique hR
  · simp only [hab, ↓reduceIte, mul_zero, smul_zero] at hL
    simpa [Matrix.kroneckerMap_apply, hab] using hL.unique hasSum_zero

private theorem exp_neg_I_smul_involution {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ} (hF_herm : F.IsHermitian) (hF_sq : F * F = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * θ) • F) =
      (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) - (Complex.I * (Real.sin θ : ℂ)) • F := by
  rw [← hermitianFunc_exp hF_herm θ]
  have heig : ∀ j : n, hF_herm.eigenvalues j = 1 ∨ hF_herm.eigenvalues j = -1 := fun j => by
    have hv := hF_herm.mulVec_eigenvectorBasis j
    have h2 : F.mulVec (F.mulVec (hF_herm.eigenvectorBasis j)) =
        (hF_herm.eigenvalues j * hF_herm.eigenvalues j : ℝ) •
          (hF_herm.eigenvectorBasis j : n → ℂ) := by
      rw [hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [Matrix.mulVec_mulVec, hF_sq, Matrix.one_mulVec] at h2
    have hne : (hF_herm.eigenvectorBasis j : n → ℂ) ≠ 0 := by
      intro h0
      have hn := hF_herm.eigenvectorBasis.orthonormal.1 j
      have : hF_herm.eigenvectorBasis j = 0 := by ext i; exact congr_fun h0 i
      rw [this, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hci := congr_fun h2 i
    simp only [Pi.smul_apply, Complex.real_smul] at hci
    have hsq1 : ((hF_herm.eigenvalues j * hF_herm.eigenvalues j : ℝ) : ℂ) = 1 :=
      mul_right_cancel₀ hi (by simpa using hci.symm)
    have hsqR : hF_herm.eigenvalues j ^ 2 = 1 := by
      have : hF_herm.eigenvalues j * hF_herm.eigenvalues j = 1 := by exact_mod_cast hsq1
      linarith [sq (hF_herm.eigenvalues j)]
    exact sq_eq_one_iff.mp hsqR
  refine (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (ContinuousLinearMap.ext fun v => ?_)
  change Matrix.toEuclideanCLM (𝕜 := ℂ) _ v = Matrix.toEuclideanCLM (𝕜 := ℂ) _ v
  rw [← hF_herm.eigenvectorBasis.sum_repr' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, hermitianFunc_mulVec_eigenvectorBasis, map_sub, map_smul, map_smul,
    map_one, sub_apply, smul_apply, smul_apply, one_apply_eq_self]
  have hFv : Matrix.toEuclideanCLM (𝕜 := ℂ) F (hF_herm.eigenvectorBasis j) =
      (hF_herm.eigenvalues j : ℂ) • hF_herm.eigenvectorBasis j := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, hF_herm.mulVec_eigenvectorBasis j, PiLp.smul_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hFv, smul_smul, smul_smul, ← sub_smul, smul_smul]
  congr 2
  rcases heig j with hj | hj <;> rw [hj]
  · rw [show -Complex.I * ((1 : ℝ) : ℂ) * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  · rw [show -Complex.I * ((-1 : ℝ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring

private theorem matrix_exp_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_add_of_commute h

private theorem exp_sum_flipMat {M : ℕ} (θ : ℝ) (S : Finset (Fin M)) (u v : Fin M → Bool) :
    NormedSpace.exp (∑ j ∈ S, (-Complex.I * (θ : ℂ)) • flipMat j) u v =
      if ∀ j ∉ S, u j = v j then
        ∏ j ∈ S, if u j = v j then (Real.cos θ : ℂ) else -Complex.I * (Real.sin θ : ℂ)
      else 0 := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.sum_empty, NormedSpace.exp_zero, Matrix.one_apply, Finset.notMem_empty,
      not_false_eq_true, forall_const, Finset.prod_empty]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : ¬ ∀ j : Fin M, u j = v j := fun h => huv (funext h)
      simp [huv, hne]
  | insert i S hi ih =>
    have hcomm : Commute ((-Complex.I * (θ : ℂ)) • flipMat i)
        (∑ j ∈ S, (-Complex.I * (θ : ℂ)) • flipMat j) :=
      Commute.sum_right _ _ _ fun j _ => ((flipMat_commute i j).smul_left _).smul_right _
    have hmat : NormedSpace.exp (∑ j ∈ insert i S, (-Complex.I * (θ : ℂ)) • flipMat j) =
        ((Real.cos θ : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) -
          (Complex.I * (Real.sin θ : ℂ)) • flipMat i) *
        NormedSpace.exp (∑ j ∈ S, (-Complex.I * (θ : ℂ)) • flipMat j) := by
      rw [Finset.sum_insert hi, matrix_exp_add_of_commute hcomm,
        exp_neg_I_smul_involution (flipMat_isHermitian i) (flipMat_mul_self i) θ]
    rw [congr_fun (congr_fun hmat u) v, Matrix.mul_apply]
    set c : ℂ := (Real.cos θ : ℂ)
    set s : ℂ := -Complex.I * (Real.sin θ : ℂ)
    have hsplit : ∀ t : Fin M → Bool,
        (c • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) -
          (Complex.I * (Real.sin θ : ℂ)) • flipMat i) u t =
        (if u = t then c else 0) + (if t = Function.update u i (!u i) then s else 0) := fun t => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, flipMat, Matrix.of_apply,
        smul_eq_mul, s]
      split_ifs <;> ring
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
    have hsum1 : (∑ t : Fin M → Bool, (if u = t then c else 0) *
        NormedSpace.exp (∑ j ∈ S, (-Complex.I * (θ : ℂ)) • flipMat j) t v) =
        c * (if ∀ j ∉ S, u j = v j then ∏ j ∈ S, (if u j = v j then c else s) else 0) := by
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, ih u]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    let u' := Function.update u i (!u i)
    have hsum2 : (∑ t : Fin M → Bool, (if t = u' then s else 0) *
        NormedSpace.exp (∑ j ∈ S, (-Complex.I * (θ : ℂ)) • flipMat j) t v) =
        s * (if ∀ j ∉ S, u' j = v j then ∏ j ∈ S, (if u' j = v j then c else s) else 0) := by
      rw [Finset.sum_eq_single u']
      · simp only [↓reduceIte, ih u']
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, Finset.prod_insert hi]
    have hprod_eq : (∏ j ∈ S, if u' j = v j then c else s) =
        ∏ j ∈ S, if u j = v j then c else s := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [u', hji]
    rw [hprod_eq]
    by_cases hout : ∀ j ∉ insert i S, u j = v j
    · simp only [eq_true hout, ↓reduceIte]
      by_cases hui : u i = v i
      · have h1 : ∀ j ∉ S, u j = v j := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hui
          · exact hout j (by simp [Finset.mem_insert, hji, hj])
        have h2 : ¬ ∀ j ∉ S, u' j = v j := fun h => by
          have := h i hi
          simp [u', hui] at this
        simp only [eq_true hui, eq_true h1, eq_false h2, ↓reduceIte, mul_zero, add_zero, c]
      · have h1 : ¬ ∀ j ∉ S, u j = v j := fun h => hui (h i hi)
        have h2 : ∀ j ∉ S, u' j = v j := fun j hj => by
          by_cases hji : j = i
          · subst hji
            simp only [u', Function.update_self]
            cases hu : u j <;> cases hv : v j <;> simp_all
          · simp only [u', Function.update_of_ne hji]
            exact hout j (by simp [Finset.mem_insert, hji, hj])
        simp only [eq_false hui, eq_false h1, eq_true h2, ↓reduceIte, mul_zero, zero_add, s]
    · simp only [eq_false hout, ↓reduceIte]
      have h1 : ¬ ∀ j ∉ S, u j = v j := fun h =>
        hout fun j hj => h j (fun hjS => hj (Finset.mem_insert_of_mem hjS))
      have h2 : ¬ ∀ j ∉ S, u' j = v j := fun h => by
        apply hout
        intro j hj
        have hji : j ≠ i := fun heq => hj (heq ▸ Finset.mem_insert_self i S)
        have hjS : j ∉ S := fun hjS => hj (Finset.mem_insert_of_mem hjS)
        simpa [u', Function.update_of_ne hji] using h j hjS
      simp only [eq_false h1, eq_false h2, ↓reduceIte, mul_zero, add_zero]

/-- **Exact transition amplitude of the PARITY spin-chain Hamiltonian** (`Berry2014`, used in
`arXiv:1610.06546`, Sec. 5, `main.tex:586`): for every `M ≥ 1`, bitstring `x : Fin M → Bool`,
real evolution time `t`, and target spin `b : Bool`,
`⟨M, b | exp(-i t H_x) | 0, false⟩ = if b = parity M x then (-i sin(t / M))^M else 0`. -/
theorem exp_paritySpinHamiltonian_amplitude {M : ℕ} (hM : 1 ≤ M) (x : Fin M → Bool) (t : ℝ)
    (b : Bool) :
    NormedSpace.exp ((-Complex.I * t) • paritySpinHamiltonian M x) (Fin.last M, b) (0, false) =
      if b = Cslib.parity M x then (-Complex.I * (Real.sin (t / (M : ℝ)) : ℂ)) ^ M else 0 := by
  have hchain_entry :
      NormedSpace.exp ((-Complex.I * t) • spinChainHam M) (Fin.last M) 0 =
        (-Complex.I * (Real.sin (t / (M : ℝ)) : ℂ)) ^ M := by
    have hAV : ((-Complex.I * t) • hypercubeHam M) * dickeIsometry M =
        dickeIsometry M * ((-Complex.I * t) • spinChainHam M) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hypercubeHam_mul_dickeIsometry hM]
    have hexp_pull : NormedSpace.exp ((-Complex.I * t) • spinChainHam M) =
        (dickeIsometry M)ᴴ * NormedSpace.exp ((-Complex.I * t) • hypercubeHam M) *
          dickeIsometry M := by
      rw [Matrix.mul_assoc, exp_mul_eq_mul_exp _ _ _ hAV, ← Matrix.mul_assoc,
        dickeIsometry_conjTranspose_mul, Matrix.one_mul]
    rw [hexp_pull]
    have hV_last : ∀ s : Fin M → Bool,
        dickeIsometry M s (Fin.last M) = if s = (fun _ => true) then 1 else 0 := fun s => by
      simp only [dickeIsometry, Matrix.of_apply, Fin.val_last, Nat.choose_self, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, inv_one, hammingWeight_eq_full_iff]
    have hV_zero : ∀ s : Fin M → Bool,
        dickeIsometry M s 0 = if s = (fun _ => false) then 1 else 0 := fun s => by
      simp only [dickeIsometry, Matrix.of_apply, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, inv_one, hammingWeight_eq_zero_iff]
    have hentry_K :
        ((dickeIsometry M)ᴴ * NormedSpace.exp ((-Complex.I * t) • hypercubeHam M) *
            dickeIsometry M) (Fin.last M) 0 =
          NormedSpace.exp ((-Complex.I * t) • hypercubeHam M) (fun _ => true) (fun _ => false) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV_last, hV_zero]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hentry_K]
    have hK_sum : (-Complex.I * t) • hypercubeHam M =
        ∑ j : Fin M, (-Complex.I * ((t / (M : ℝ) : ℝ) : ℂ)) • flipMat j := by
      unfold hypercubeHam
      rw [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
    rw [hK_sum, exp_sum_flipMat]
    simp
  have hPunit : IsUnit (prefixParityMat M x) :=
    ⟨⟨prefixParityMat M x, prefixParityMat M x, prefixParityMat_mul_self M x,
      prefixParityMat_mul_self M x⟩, rfl⟩
  have hPinv : (prefixParityMat M x)⁻¹ = prefixParityMat M x :=
    Matrix.inv_eq_right_inv (prefixParityMat_mul_self M x)
  have hmat : (-Complex.I * t) • paritySpinHamiltonian M x =
      prefixParityMat M x * ((-Complex.I * t) • (spinChainHam M ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
        (prefixParityMat M x)⁻¹ := by
    rw [hPinv, paritySpinHamiltonian_eq_conj, Matrix.mul_smul, Matrix.smul_mul]
  have hconj_exp : NormedSpace.exp ((-Complex.I * t) • paritySpinHamiltonian M x) =
      prefixParityMat M x *
        (NormedSpace.exp ((-Complex.I * t) • spinChainHam M) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        prefixParityMat M x := by
    rw [hmat, Matrix.exp_conj _ _ hPunit, hPinv, ← Matrix.smul_kronecker, exp_kronecker_one]
  rw [hconj_exp]
  simp only [Matrix.mul_apply, prefixParityMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((0 : Fin (M + 1)), false)]
  · simp only [prefixParity_zero, Bool.xor_false, true_and, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Fin.last M, b ^^ Cslib.parity M x)]
    · have hiff : ((b ^^ Cslib.parity M x) = false) ↔ (b = Cslib.parity M x) := by
        cases b <;> cases Cslib.parity M x <;> decide
      simp only [prefixParity_last, hchain_entry]
      by_cases hb : b = Cslib.parity M x
      · simp [hb]
      · simp [hb, mt hiff.mp hb]
    · intro ⟨r1, r2⟩ _ hr
      have hnot : ¬ (Fin.last M = r1 ∧ b = (r2 ^^ prefixParity M x (Fin.last M))) := by
        rintro ⟨rfl, h2⟩
        apply hr
        rw [prefixParity_last] at h2
        exact Prod.ext rfl ((xor_eq_iff b r2 _).mp h2)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ⟨r1, r2⟩ _ hr
    have hnot : ¬ (r1 = 0 ∧ r2 = (false ^^ prefixParity M x r1)) := by
      rintro ⟨rfl, h2⟩
      apply hr
      exact Prod.ext rfl (by simpa [prefixParity_zero] using h2)
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end DickeIsometryAndExponential

section QueryLowerBound

/-- Polynomial-method lower bound for PARITY with arbitrary strict probability separation
`p₀ < p₁` (using `Cslib.Quantum.measureProb_run_mem_lowDegree` and
`Cslib.BitString.fourierCoeff_eq_zero_of_mem_lowDegree`). -/
theorem parity_query_lower_bound_of_gap {M T : ℕ} (hM : 1 ≤ M)
    {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State M W →ₗᵢ[ℂ] Cslib.Quantum.State M W)
    (ψ₀ : Cslib.Quantum.State M W) (S : Finset (Fin M × Bool × W))
    {p₀ p₁ : ℝ} (hp : p₀ < p₁)
    (heven : ∀ x : Fin M → Bool, Cslib.parity M x = false →
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S ≤ p₀)
    (hodd : ∀ x : Fin M → Bool, Cslib.parity M x = true →
      p₁ ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S) :
    M ≤ 2 * T := by
  by_contra hlt
  push Not at hlt
  let f : (Fin M → Bool) → ℝ := fun x => Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S
  have hdeg : f ∈ Cslib.BitString.lowDegree ℝ (Fin M) (2 * T) :=
    Cslib.Quantum.measureProb_run_mem_lowDegree U ψ₀ T S
  have hcard : 2 * T < (Finset.univ : Finset (Fin M)).card := by simpa using hlt
  have hfc0 : Cslib.BitString.fourierCoeff f Finset.univ = 0 :=
    Cslib.BitString.fourierCoeff_eq_zero_of_mem_lowDegree hdeg hcard
  rw [Cslib.BitString.fourierCoeff_eq_sum] at hfc0
  have hsum0 : (∑ x : Fin M → Bool, f x * Cslib.BitString.chi ℝ Finset.univ x) = 0 := by
    have hpow_ne : ((2 : ℝ) ^ Fintype.card (Fin M)) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp hfc0).resolve_right hpow_ne
  let E : Finset (Fin M → Bool) := Finset.univ.filter fun x => Cslib.parity M x = false
  let O : Finset (Fin M → Bool) := Finset.univ.filter fun x => Cslib.parity M x = true
  have hsplit : (∑ x : Fin M → Bool, f x * Cslib.BitString.chi ℝ Finset.univ x) =
      (∑ x ∈ E, f x) - (∑ x ∈ O, f x) := by
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; rw [h1] at h2; cases h2
    have hunion : E ∪ O = Finset.univ := by
      ext x; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Cslib.parity M x <;> simp
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hpx : Cslib.parity M x = false := (Finset.mem_filter.mp hx).2
      rw [Cslib.BitString.chi_eq_neg_one_pow_parityOn]
      change f x * (-1 : ℝ) ^ (Cslib.parity M x).toNat = f x
      rw [hpx]; simp
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hpx : Cslib.parity M x = true := (Finset.mem_filter.mp hx).2
      rw [Cslib.BitString.chi_eq_neg_one_pow_parityOn]
      change f x * (-1 : ℝ) ^ (Cslib.parity M x).toNat = -f x
      rw [hpx]; simp
  have hE_le : ∑ x ∈ E, f x ≤ (E.card : ℝ) * p₀ := by
    calc ∑ x ∈ E, f x ≤ ∑ _x ∈ E, p₀ :=
          Finset.sum_le_sum fun x hx => heven x (Finset.mem_filter.mp hx).2
      _ = (E.card : ℝ) * p₀ := by simp
  have hO_ge : (O.card : ℝ) * p₁ ≤ ∑ x ∈ O, f x := by
    calc (O.card : ℝ) * p₁ = ∑ _x ∈ O, p₁ := by simp
      _ ≤ ∑ x ∈ O, f x := Finset.sum_le_sum fun x hx => hodd x (Finset.mem_filter.mp hx).2
  have hE_card : E.card = 2 ^ (M - 1) := Cslib.card_filter_parity_eq_false hM
  have hO_card : O.card = 2 ^ (M - 1) := Cslib.card_filter_parity_eq_true hM
  have hpow_pos : (0 : ℝ) < (2 ^ (M - 1) : ℝ) := by positivity
  rw [hE_card, Nat.cast_pow, Nat.cast_ofNat] at hE_le
  rw [hO_card, Nat.cast_pow, Nat.cast_ofNat] at hO_ge
  nlinarith

/-- **Unconditional Hamiltonian-simulation query-complexity lower bound**
(`arXiv:1610.06546`, Thm. 1 & Sec. 5, `main.tex:207-214, 586`; sharp repair of uniform scaling):
for every evolution time `t > 0`, error `0 < ε ≤ 1 / 8`, and query budget `T : ℕ`, if for every
chain length `M ≥ 1` and norm rescaling `α ∈ (0, 1]` there exists a `T`-query quantum algorithm
`(W, U, ψ₀, S)` whose measurement probability `measureProb (run U ψ₀ x T) S` approximates the
exact `(Fin.last M, true)` transition probability of `exp(-i t (α • paritySpinHamiltonian M x))`
from `|0, false⟩` within `ε` for all `x : Fin M → Bool`, then
`optQueryComplexity t ε ≤ 30 * T + 25`. -/
theorem hamiltonian_simulation_query_lower_bound {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε)
    (hε8 : ε ≤ 1 / 8) (T : ℕ)
    (halg : ∀ (M : ℕ), 1 ≤ M → ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∃ (W : Type) (_ : Fintype W)
        (U : ℕ → Cslib.Quantum.State M W →ₗᵢ[ℂ] Cslib.Quantum.State M W)
        (ψ₀ : Cslib.Quantum.State M W) (S : Finset (Fin M × Bool × W)),
        ∀ x : Fin M → Bool,
          |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
            ‖NormedSpace.exp ((-Complex.I * t) •
              ((α : ℂ) • paritySpinHamiltonian M x)) (Fin.last M, true) (0, false)‖ ^ 2| ≤ ε) :
    optQueryComplexity t ε ≤ 30 * (T : ℝ) + 25 := by
  set y : ℝ := Real.log (1 / ε)
  have hy_gt2 : 2 < y := by
    have h8_le : (8 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have he2 : Real.exp 2 < 8 := by
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 h8_le)
    rwa [Real.log_exp] at this
  have hy_pos : 0 < y := by linarith
  set D : ℝ := Real.log (Real.exp 1 + y / t)
  have hD_ge1 : 1 ≤ D := by
    have := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (div_nonneg hy_pos.le ht.le))
    rwa [Real.log_exp] at this
  have hD_pos : 0 < D := by linarith
  have hamp_prob : ∀ (M : ℕ) (hM : 1 ≤ M) (α : ℝ) (x : Fin M → Bool),
      ‖NormedSpace.exp ((-Complex.I * t) •
        ((α : ℂ) • paritySpinHamiltonian M x)) (Fin.last M, true) (0, false)‖ ^ 2 =
      if Cslib.parity M x = true then |Real.sin (α * t / (M : ℝ))| ^ (2 * M) else 0 := by
    intro M hM α x
    have hsmul : (-Complex.I * t) • ((α : ℂ) • paritySpinHamiltonian M x) =
        (-Complex.I * ((α * t : ℝ) : ℂ)) • paritySpinHamiltonian M x := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [hsmul, exp_paritySpinHamiltonian_amplitude hM x (α * t) true]
    cases hp : Cslib.parity M x
    · simp
    · simp only [↓reduceIte, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm M 2]
  rw [optQueryComplexity_eq]
  change t + y / D ≤ 30 * (T : ℝ) + 25
  by_cases hcase : t + 1 ≤ y / (8 * D)
  · -- Regime A: precision-dominated (`y / (8 D) ≥ t + 1`)
    set M : ℕ := ⌊y / (8 * D)⌋₊
    have hM_le : (M : ℝ) ≤ y / (8 * D) := Nat.floor_le (by positivity)
    have hM_gt : y / (8 * D) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (y / (8 * D))
      linarith
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by norm_cast; linarith)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_lt_M : t < (M : ℝ) := by linarith
    have hsin_lb : t / (2 * (M : ℝ)) < Real.sin (t / (M : ℝ)) := by
      have hx0 : 0 < t / (M : ℝ) := div_pos ht hM_pos
      have hx1 : t / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr ht_lt_M
      have hsc := Real.sin_gt_sub_cube hx0
      have hsq : (t / (M : ℝ)) ^ 2 < 1 := by nlinarith
      have h1 : t / (M : ℝ) / 2 ≤ t / (M : ℝ) - (t / (M : ℝ)) ^ 3 / 6 := by
        have hcube : (t / (M : ℝ)) ^ 3 = (t / (M : ℝ)) * (t / (M : ℝ)) ^ 2 := by ring
        rw [hcube]; nlinarith
      have h2 : t / (2 * (M : ℝ)) = t / (M : ℝ) / 2 := by ring
      linarith
    have hlog_bound : Real.log (2 * (M : ℝ) / t) ≤ D := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : 2 * (M : ℝ) / t ≤ y / (4 * D * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]
        have h2 : (M : ℝ) * (8 * D) ≤ y := (le_div_iff₀ (by positivity)).mp hM_le
        nlinarith
      have h2 : y / (4 * D * t) ≤ y / t :=
        div_le_div_of_nonneg_left hy_pos.le ht (by nlinarith)
      linarith [Real.exp_pos 1]
    have h2Mlog : 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / t) ≤ y / 4 := by
      calc 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / t)
          ≤ 2 * (y / (8 * D)) * D := by
            have hlog_nonneg : 0 ≤ Real.log (2 * (M : ℝ) / t) :=
              Real.log_nonneg ((one_le_div ht).mpr (by linarith))
            exact mul_le_mul (by linarith) hlog_bound hlog_nonneg (by positivity)
        _ = y / 4 := by field_simp [hD_pos.ne']; ring
    have hgap : 2 * ε < |Real.sin (t / (M : ℝ))| ^ (2 * M) := by
      have hlog2 : Real.log 2 < 1 := by
        have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have := Real.log_lt_log (by norm_num) he
        rwa [Real.log_exp] at this
      have h2ε_eq : 2 * ε = Real.exp (Real.log 2 - y) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by positivity)]
        field_simp [hε0.ne']
      have hpow_eq : (t / (2 * (M : ℝ))) ^ (2 * M) =
          Real.exp (-(2 * (M : ℝ) * Real.log (2 * (M : ℝ) / t))) := by
        rw [Real.exp_neg, show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
      have hlt_exp : 2 * ε < (t / (2 * (M : ℝ))) ^ (2 * M) := by
        rw [h2ε_eq, hpow_eq]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hsin_le_abs : t / (2 * (M : ℝ)) < |Real.sin (t / (M : ℝ))| :=
        lt_of_lt_of_le hsin_lb (le_abs_self _)
      have hpow_lt : (t / (2 * (M : ℝ))) ^ (2 * M) < |Real.sin (t / (M : ℝ))| ^ (2 * M) :=
        pow_lt_pow_left₀ hsin_le_abs (by positivity) (by omega)
      linarith
    obtain ⟨W, _, U, ψ₀, S, happrox⟩ := halg M hM_ge1 1 zero_lt_one le_rfl
    have hM_le_2T : M ≤ 2 * T := by
      refine parity_query_lower_bound_of_gap hM_ge1 U ψ₀ S
        (p₀ := ε) (p₁ := |Real.sin (t / (M : ℝ))| ^ (2 * M) - ε) (by linarith) ?_ ?_
      · intro x hpx
        have h1 := happrox x
        rw [hamp_prob M hM_ge1 1 x, hpx] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
        exact (abs_le.mp h1).2
      · intro x hpx
        have h1 := happrox x
        rw [hamp_prob M hM_ge1 1 x, hpx] at h1
        simp only [↓reduceIte, one_mul] at h1
        linarith [(abs_le.mp h1).1]
    have hM_le_2TR : (M : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hM_le_2T
    have hyD_lt : y / D < 8 * ((M : ℝ) + 1) := by
      have h1 : y / (8 * D) < (M : ℝ) + 1 := by linarith
      have h2 : y / D = 8 * (y / (8 * D)) := by field_simp [hD_pos.ne']
      linarith
    linarith
  · -- Regime B: time-dominated (`y / (8 D) < t + 1`)
    push Not at hcase
    have hyD_lt : y / D < 8 * t + 8 := by
      have h1 : y / D = 8 * (y / (8 * D)) := by field_simp [hD_pos.ne']
      linarith
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    by_cases hts : t < Real.pi / 2
    · linarith [Nat.cast_nonneg (α := ℝ) T]
    · push Not at hts
      set M : ℕ := ⌊2 * t / Real.pi⌋₊
      have hM_ge1 : 1 ≤ M := by
        have h1 : (1 : ℝ) ≤ 2 * t / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]; linarith
        exact Nat.le_floor (by norm_cast)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_le : (M : ℝ) ≤ 2 * t / Real.pi := Nat.floor_le (by positivity)
      have hM_gt : 2 * t / Real.pi < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * t / Real.pi)
      set α : ℝ := (M : ℝ) * (Real.pi / 2) / t
      have hα_pos : 0 < α := by dsimp only [α]; positivity
      have hα_le1 : α ≤ 1 := by
        dsimp only [α]
        rw [div_le_one ht]
        have := (le_div_iff₀ Real.pi_pos).mp hM_le
        linarith
      have hα_arg : α * t / (M : ℝ) = Real.pi / 2 := by
        dsimp only [α]
        field_simp [ht.ne', hM_pos.ne']
      obtain ⟨W, _, U, ψ₀, S, happrox⟩ := halg M hM_ge1 α hα_pos hα_le1
      have hM_le_2T : M ≤ 2 * T := by
        refine parity_query_lower_bound_of_gap hM_ge1 U ψ₀ S
          (p₀ := ε) (p₁ := 1 - ε) (by linarith) ?_ ?_
        · intro x hpx
          have h1 := happrox x
          rw [hamp_prob M hM_ge1 α x, hpx] at h1
          simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
          exact (abs_le.mp h1).2
        · intro x hpx
          have h1 := happrox x
          rw [hamp_prob M hM_ge1 α x, hpx, hα_arg, Real.sin_pi_div_two] at h1
          simp only [↓reduceIte, abs_one, one_pow] at h1
          linarith [(abs_le.mp h1).1]
      have hM_le_2TR : (M : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hM_le_2T
      have ht_lt : t < ((M : ℝ) + 1) * (Real.pi / 2) := by
        have := (div_lt_iff₀ Real.pi_pos).mp hM_gt
        linarith
      have ht_le : t < (2 * (T : ℝ) + 1) * (3.15 / 2) := by
        have h1 : ((M : ℝ) + 1) * (Real.pi / 2) ≤ (2 * (T : ℝ) + 1) * (3.15 / 2) := by
          gcongr
        linarith
      linarith

/-- **Refutation of the literal uniform query complexity in Thm. 1 / Eq. (17)–(18)**
(`arXiv:1610.06546`, `main.tex:208-214, 569-578`): for every constant `C > 0`, there exist
`t > 0` and `0 < ε < e^{-e}` (in particular `ε ≤ 1 / 8`) such that EVERY `T`-query quantum
algorithm capable of simulating the 1-bounded 2-sparse PARITY spin-chain Hamiltonians
`α • paritySpinHamiltonian M x` to transition-probability error `ε` must satisfy
`C * claimedQueryComplexity t ε < 30 * T + 25` — so no uniform `O(t + log(1/ε)/loglog(1/ε))`
algorithm can exist across all `(t, ε)`. -/
theorem literal_thm1_complexity_refutation (C : ℝ) (hC : 0 < C) :
    ∃ t ε : ℝ, 0 < t ∧ 0 < ε ∧ ε < Real.exp (-Real.exp 1) ∧
      ∀ T : ℕ,
        (∀ (M : ℕ), 1 ≤ M → ∀ (α : ℝ), 0 < α → α ≤ 1 →
          ∃ (W : Type) (_ : Fintype W)
            (U : ℕ → Cslib.Quantum.State M W →ₗᵢ[ℂ] Cslib.Quantum.State M W)
            (ψ₀ : Cslib.Quantum.State M W) (S : Finset (Fin M × Bool × W)),
            ∀ x : Fin M → Bool,
              |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
                ‖NormedSpace.exp ((-Complex.I * t) •
                  ((α : ℂ) • paritySpinHamiltonian M x)) (Fin.last M, true) (0, false)‖ ^ 2| ≤ ε) →
        C * claimedQueryComplexity t ε < 30 * (T : ℝ) + 25 := by
  obtain ⟨t, ε, ht, hε0, hε_lt, hsep, _⟩ := claimed_query_complexity_truncation_counterexample C hC
  refine ⟨t, ε, ht, hε0, hε_lt, fun T halg => ?_⟩
  have hε8 : ε ≤ 1 / 8 := by
    have he2 : (8 : ℝ) < Real.exp (Real.exp 1) := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (8 : ℝ) < Real.exp (2.2 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.2 by norm_num) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          pow_zero, pow_one, div_one, zero_add, Nat.mul_one] at hsum
        norm_num at hsum
        linarith
      exact h3.trans (Real.exp_lt_exp.mpr (by linarith))
    have hinv : Real.exp (-Real.exp 1) < 1 / 8 := by
      rw [Real.exp_neg, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith
    linarith
  have hlb := hamiltonian_simulation_query_lower_bound ht hε0 hε8 T halg
  linarith

end QueryLowerBound

end Papers.arxiv_1610_06546
