module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Vladimir Lysikov,
"On degeneration of tensors and algebras", arXiv:1606.04253 (arXiv:1606.04253v1),
https://arxiv.org/abs/1606.04253 (MFCS 2016, LIPIcs vol. 58, pp. 19:1–19:11, 2016,
DOI: 10.4230/LIPIcs.MFCS.2016.19). Copyright © 2016 Markus Bläser and Vladimir Lysikov,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_1606_04253.CoppersmithWinogradDegeneration
public import Papers.arxiv_1606_04253.TensorPowers

import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases

/-!
# Border Rank Lower Bound for Powers of the Easy Coppersmith–Winograd Tensor

This module formalizes Section 4.1 (lines 486–531) of Bläser and Lysikov (`arXiv:1606.04253v1`),
defining the easy Coppersmith–Winograd tensor `T_cw`, establishing `R̲(T_cw) ≤ q + 2` by
restriction from `cwTensor`, constructing the equivalent bilinear map `φ_cw : M ⊗ M → R` via the
radical `R` of `A_CW`, proving the slice-rank lower bound `m(φ_cw ⊗ ψ) ≥ 2 m(ψ)` for `q ≥ 2`, and
deducing `R̲(T_cw^{⊗ n}) ≥ (q + 1)^n + 2^n - 1` and `R̲(T_cw) = q + 2`.

## Main declarations

* `Papers.arxiv_1606_04253.easyCw0`, `Papers.arxiv_1606_04253.easyCw1`,
  `Papers.arxiv_1606_04253.easyCwVec₀`, `Papers.arxiv_1606_04253.easyCwVec₁`,
  `Papers.arxiv_1606_04253.easyCwDual₀`, `Papers.arxiv_1606_04253.easyCwDual₁`,
  `Papers.arxiv_1606_04253.easyCwTensor`,
  `Papers.arxiv_1606_04253.easyCwTensor_isRestriction_cwTensor`,
  `Papers.arxiv_1606_04253.borderRank_easyCwTensor_le`: easy Coppersmith–Winograd tensor
  `T_cw` and upper bound `R̲(T_cw) ≤ q + 2`.
* `Papers.arxiv_1606_04253.cwXSubmodule`, `Papers.arxiv_1606_04253.cwMSubmodule`,
  `Papers.arxiv_1606_04253.cwRadIdeal`, `Papers.arxiv_1606_04253.cwRSubmodule`,
  `Papers.arxiv_1606_04253.cwRadIdeal_eq_nilradical`,
  `Papers.arxiv_1606_04253.cwRadIdeal_eq_jacobson`,
  `Papers.arxiv_1606_04253.cwMBasis`, `Papers.arxiv_1606_04253.cwRBasis`,
  `Papers.arxiv_1606_04253.cwRadProj`, `Papers.arxiv_1606_04253.easyCwBilin`,
  `Papers.arxiv_1606_04253.isEquivalent_easyCwTensor_easyCwBilin`: subspaces `X`, `M`,
  radical `R`, projection `ρ`, bilinear map `φ_cw`, and `T_cw ∼ φ_cw`.
* `Papers.arxiv_1606_04253.two_mul_minBilinSliceRank_le_tensorProdBilin_easyCwBilin`,
  `Papers.arxiv_1606_04253.minBilinSliceRank_tensorPowBilin_easyCwBilin`,
  `Papers.arxiv_1606_04253.minSliceRank_tensorPowTensor3_easyCwTensor`,
  `Papers.arxiv_1606_04253.borderRank_easyCwTensorPow_ge`,
  `Papers.arxiv_1606_04253.borderRank_easyCwTensor_eq`,
  `Papers.arxiv_1606_04253.easyCw_nonvacuity_witness`: slice-rank amplification lemma,
  power border-rank lower bound `(q + 1)^n + 2^n - 1 ≤ R̲(T_cw^{⊗ n})`, exact border rank
  `R̲(T_cw) = q + 2`, and concrete `AlgebraicClosure ℚ` joint non-vacuity check.

## Source correspondence

* Section 4.1 (lines 486–531, Lemma 4.3 and Corollary 4.4) of `20-blaeser-lysikov.tex`
  (`arXiv:1606.04253v1`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

/-! ### Section 1: The easy Coppersmith–Winograd tensor and its restriction bound -/

section EasyCWTensor

/-- Index `0` in `Fin (q + 1)`, corresponding to `e^{[0]}` in `easyCwTensor`. -/
def easyCw0 (q : ℕ) : Fin (q + 1) := 0
/-- Index `i + 1` in `Fin (q + 1)` for `i : Fin q`, corresponding to `e^{[1]}_i`. -/
def easyCw1 {q : ℕ} (i : Fin q) : Fin (q + 1) := i.succ
theorem easyCw0_def (q : ℕ) : easyCw0 q = 0 := by rfl
theorem easyCw1_def {q : ℕ} (i : Fin q) : easyCw1 i = i.succ := by rfl
@[simp] theorem easyCw0_ne_easyCw1 (q : ℕ) (i : Fin q) : easyCw0 q ≠ easyCw1 i := by
  rw [easyCw0_def, easyCw1_def]; exact (Fin.succ_ne_zero i).symm
@[simp] theorem easyCw1_ne_easyCw0 (q : ℕ) (i : Fin q) : easyCw1 i ≠ easyCw0 q :=
  (easyCw0_ne_easyCw1 q i).symm
@[simp] theorem easyCw1_inj {q : ℕ} {i j : Fin q} : easyCw1 i = easyCw1 j ↔ i = j := by
  simp [easyCw1_def]
@[elab_as_elim] theorem easyCw_cases {q : ℕ} {P : Fin (q + 1) → Prop}
    (h0 : P (easyCw0 q)) (h1 : ∀ i : Fin q, P (easyCw1 i)) (x : Fin (q + 1)) : P x :=
  Fin.cases h0 h1 x

section CommRing
variable (k : Type*) [CommRing k]

/-- Basis vector `e^{[0]}` in `Fin (q + 1) → k`. -/
def easyCwVec₀ (q : ℕ) : Fin (q + 1) → k := Pi.single (easyCw0 q) 1
/-- Basis vector `e^{[1]}_i` in `Fin (q + 1) → k`. -/
def easyCwVec₁ {q : ℕ} (i : Fin q) : Fin (q + 1) → k := Pi.single (easyCw1 i) 1
theorem easyCwVec₀_def (q : ℕ) : easyCwVec₀ k q = Pi.single (easyCw0 q) 1 := by rfl
theorem easyCwVec₁_def {q : ℕ} (i : Fin q) : easyCwVec₁ k i = Pi.single (easyCw1 i) 1 := by rfl
@[simp] theorem easyCwVec₀_apply (q : ℕ) (j : Fin (q + 1)) :
    easyCwVec₀ k q j = if j = easyCw0 q then 1 else 0 := by
  simp [easyCwVec₀_def, Pi.single_apply]
@[simp] theorem easyCwVec₁_apply {q : ℕ} (i : Fin q) (j : Fin (q + 1)) :
    easyCwVec₁ k i j = if j = easyCw1 i then 1 else 0 := by
  simp [easyCwVec₁_def, Pi.single_apply]

/-- Dual basis vector `α^{[0]}` in `Module.Dual k (Fin (q + 1) → k)`. -/
def easyCwDual₀ (q : ℕ) : Module.Dual k (Fin (q + 1) → k) := LinearMap.proj (easyCw0 q)
/-- Dual basis vector `α^{[1]}_i` in `Module.Dual k (Fin (q + 1) → k)`. -/
def easyCwDual₁ {q : ℕ} (i : Fin q) : Module.Dual k (Fin (q + 1) → k) :=
  LinearMap.proj (easyCw1 i)
theorem easyCwDual₀_def (q : ℕ) : easyCwDual₀ k q = LinearMap.proj (easyCw0 q) := by rfl
theorem easyCwDual₁_def {q : ℕ} (i : Fin q) :
    easyCwDual₁ k i = LinearMap.proj (easyCw1 i) := by rfl
@[simp] theorem easyCwDual₀_apply (q : ℕ) (v : Fin (q + 1) → k) :
    easyCwDual₀ k q v = v (easyCw0 q) := by rfl
@[simp] theorem easyCwDual₁_apply {q : ℕ} (i : Fin q) (v : Fin (q + 1) → k) :
    easyCwDual₁ k i v = v (easyCw1 i) := by rfl

/-- The easy Coppersmith–Winograd tensor `T_cw` (`20-blaeser-lysikov.tex`, lines 490–494). -/
def easyCwTensor (q : ℕ) : Tensor3 k (Fin (q + 1) → k) (Fin (q + 1) → k) (Fin (q + 1) → k) :=
  ∑ i : Fin q, (pureTensor3 (easyCwVec₀ k q) (easyCwVec₁ k i) (easyCwVec₁ k i) +
    pureTensor3 (easyCwVec₁ k i) (easyCwVec₀ k q) (easyCwVec₁ k i) +
    pureTensor3 (easyCwVec₁ k i) (easyCwVec₁ k i) (easyCwVec₀ k q))
theorem easyCwTensor_def (q : ℕ) : easyCwTensor k q =
    ∑ i : Fin q, (pureTensor3 (easyCwVec₀ k q) (easyCwVec₁ k i) (easyCwVec₁ k i) +
      pureTensor3 (easyCwVec₁ k i) (easyCwVec₀ k q) (easyCwVec₁ k i) +
      pureTensor3 (easyCwVec₁ k i) (easyCwVec₁ k i) (easyCwVec₀ k q)) := by rfl

/-- Projection from `Fin (q + 2) → k` to `Fin (q + 1) → k` along `e^{[2]}`. -/
def easyCwProj (q : ℕ) : (Fin (q + 2) → k) →ₗ[k] (Fin (q + 1) → k) where
  toFun v j := v j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem easyCwProj_cwVec₀ (q : ℕ) : easyCwProj k q (cwVec₀ k q) = easyCwVec₀ k q := by
  ext j; refine easyCw_cases ?_ ?_ j <;> simp [easyCwProj, cw0_eq_castSucc, easyCw0_def,
    easyCw1_def]
@[simp] theorem easyCwProj_cwVec₁ {q : ℕ} (i : Fin q) :
    easyCwProj k q (cwVec₁ k i) = easyCwVec₁ k i := by
  ext j; refine easyCw_cases ?_ ?_ j <;> simp [easyCwProj, cw1_eq_castSucc, easyCw0_def,
    easyCw1_def, Fin.ext_iff]
@[simp] theorem easyCwProj_cwVec₂ (q : ℕ) : easyCwProj k q (cwVec₂ k q) = 0 := by
  ext j; simp [easyCwProj, cw2_eq_last, Fin.ext_iff, j.isLt.ne]

/-- `easyCwTensor k q` is a restriction of `cwTensor k q` via `(easyCwProj, easyCwProj,
easyCwProj)`. -/
theorem easyCwTensor_isRestriction_cwTensor (q : ℕ) :
    IsRestriction (easyCwTensor k q) (cwTensor k q) :=
  isRestriction_iff.mpr ⟨easyCwProj k q, easyCwProj k q, easyCwProj k q, by
    rw [cwTensor_def, easyCwTensor_def]
    simp [map_add, map_sum]⟩
end CommRing

/-- Over any infinite field `k`, `borderRank (easyCwTensor k q) ≤ q + 2`. -/
theorem borderRank_easyCwTensor_le (k : Type*) [Field k] [Infinite k] (q : ℕ) :
    borderRank (easyCwTensor k q) ≤ q + 2 :=
  (easyCwTensor_isRestriction_cwTensor k q).borderRank_le.trans (borderRank_cwTensor_le k q)
end EasyCWTensor

/-! ### Section 2: Radical `R`, subspaces `X, M`, projection `ρ`, and `φ_cw` -/

section EasyCWBilin
section CommRing
variable (k : Type*) [CommRing k]

/-- Subspace `X ≤ CWAlg k q` spanned by the generators `x_1, ..., x_q`. -/
noncomputable def cwXSubmodule (q : ℕ) : Submodule k (CWAlg k q) :=
  Submodule.span k (Set.range (cwAlgGen k q))
theorem cwXSubmodule_def (q : ℕ) :
    cwXSubmodule k q = Submodule.span k (Set.range (cwAlgGen k q)) := by rfl

/-- Subspace `M ≤ CWAlg k q` spanned by `1` and `X`. -/
noncomputable def cwMSubmodule (q : ℕ) : Submodule k (CWAlg k q) :=
  Submodule.span k (insert (1 : CWAlg k q) (Set.range (cwAlgGen k q)))
theorem cwMSubmodule_def (q : ℕ) :
    cwMSubmodule k q = Submodule.span k (insert (1 : CWAlg k q) (Set.range (cwAlgGen k q))) := by
  rfl

/-- Radical ideal `R = ⟨x_1, ..., x_q⟩` of `CWAlg k q`. -/
noncomputable def cwRadIdeal (q : ℕ) : Ideal (CWAlg k q) :=
  Ideal.span (Set.range (cwAlgGen k q))
theorem cwRadIdeal_def (q : ℕ) : cwRadIdeal k q = Ideal.span (Set.range (cwAlgGen k q)) := by rfl

/-- The radical `R` viewed as a `k`-submodule of `CWAlg k q`. -/
noncomputable def cwRSubmodule (q : ℕ) : Submodule k (CWAlg k q) :=
  (cwRadIdeal k q).restrictScalars k
theorem cwRSubmodule_def (q : ℕ) : cwRSubmodule k q = (cwRadIdeal k q).restrictScalars k := by rfl

@[simp] theorem mem_cwRSubmodule_iff {q : ℕ} {a : CWAlg k q} :
    a ∈ cwRSubmodule k q ↔ a ∈ cwRadIdeal k q := Iff.rfl
theorem one_mem_cwMSubmodule (q : ℕ) : (1 : CWAlg k q) ∈ cwMSubmodule k q :=
  Submodule.subset_span (Set.mem_insert _ _)
theorem cwAlgGen_mem_cwMSubmodule {q : ℕ} (i : Fin q) : cwAlgGen k q i ∈ cwMSubmodule k q :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
theorem cwAlgGen_mem_cwRSubmodule {q : ℕ} (i : Fin q) : cwAlgGen k q i ∈ cwRSubmodule k q :=
  Ideal.subset_span (Set.mem_range_self i)
theorem cwAlgGen_sq_mem_cwRSubmodule {q : ℕ} (i : Fin q) :
    cwAlgGen k q i ^ 2 ∈ cwRSubmodule k q := by
  rw [pow_two]; exact (cwRadIdeal k q).mul_mem_left _ (cwAlgGen_mem_cwRSubmodule k i)

private lemma cwAlgGen_mul_mul_eq_zero {q : ℕ} (i j l : Fin q) :
    cwAlgGen k q i * cwAlgGen k q j * cwAlgGen k q l = 0 := by
  by_cases hij : i = j
  · subst hij; rw [← pow_two, mul_comm, cwAlgGen_mul_sq_zero]
  · rw [cwAlgGen_mul_ne k hij, zero_mul]

/-- Every triple product of elements in `cwRadIdeal k q` vanishes. -/
theorem cwRadIdeal_mul_mul_eq_zero {q : ℕ} {a b c : CWAlg k q}
    (ha : a ∈ cwRadIdeal k q) (hb : b ∈ cwRadIdeal k q) (hc : c ∈ cwRadIdeal k q) :
    a * b * c = 0 := by
  have h1 : ∀ j l : Fin q, a * cwAlgGen k q j * cwAlgGen k q l = 0 := by
    let J₁ : Ideal (CWAlg k q) :=
      { carrier := {x | ∀ j l : Fin q, x * cwAlgGen k q j * cwAlgGen k q l = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun hx hy j l ↦ by
          rw [add_mul, add_mul, hx j l, hy j l, add_zero]
        smul_mem' := fun s x hx j l ↦ by
          change (s * x) * cwAlgGen k q j * cwAlgGen k q l = 0
          rw [mul_assoc, mul_assoc, ← mul_assoc x, hx j l, mul_zero] }
    rw [cwRadIdeal_def, Ideal.mem_span] at ha
    exact ha J₁ (by rintro _ ⟨i, rfl⟩ j l; exact cwAlgGen_mul_mul_eq_zero k i j l)
  have h2 : ∀ l : Fin q, a * b * cwAlgGen k q l = 0 := by
    let J₂ : Ideal (CWAlg k q) :=
      { carrier := {y | ∀ l : Fin q, a * y * cwAlgGen k q l = 0}
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun hx hy l ↦ by
          rw [mul_add, add_mul, hx l, hy l, add_zero]
        smul_mem' := fun s y hy l ↦ by
          change a * (s * y) * cwAlgGen k q l = 0
          calc a * (s * y) * cwAlgGen k q l = s * (a * y * cwAlgGen k q l) := by ring
            _ = 0 := by rw [hy l, mul_zero] }
    rw [cwRadIdeal_def, Ideal.mem_span] at hb
    exact hb J₂ (by rintro _ ⟨j, rfl⟩ l; exact h1 j l)
  let J₃ : Ideal (CWAlg k q) :=
    { carrier := {z | a * b * z = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by change a * b * _ = 0; rw [mul_add, hx, hy, add_zero]
      smul_mem' := fun s z hz ↦ by
        change a * b * (s * z) = 0
        calc a * b * (s * z) = s * (a * b * z) := by ring
          _ = 0 := by rw [hz, mul_zero] }
  rw [cwRadIdeal_def, Ideal.mem_span] at hc
  exact hc J₃ (by rintro _ ⟨l, rfl⟩; exact h2 l)

/-- Every element `r ∈ cwRadIdeal k q` satisfies `r ^ 3 = 0`. -/
theorem cwRadIdeal_cube_eq_zero {q : ℕ} {r : CWAlg k q} (hr : r ∈ cwRadIdeal k q) : r ^ 3 = 0 := by
  rw [pow_three, ← mul_assoc]
  exact cwRadIdeal_mul_mul_eq_zero k hr hr hr

private lemma cwAugKer {q : ℕ} : ∀ p ∈ cwIdeal k q,
    (MvPolynomial.aeval (R := k) fun _ : Fin q ↦ (0 : k)) p = 0 := by
  intro p hp
  rw [cwIdeal_def, Ideal.mem_span] at hp
  refine hp (RingHom.ker (MvPolynomial.aeval (R := k) fun _ : Fin q ↦ (0 : k)).toRingHom) ?_
  rintro _ ((⟨i, j, _, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) <;> simp [RingHom.mem_ker]

private noncomputable def cwAug (q : ℕ) : CWAlg k q →ₐ[k] k :=
  Ideal.Quotient.liftₐ (cwIdeal k q)
    (MvPolynomial.aeval (R := k) fun _ : Fin q ↦ (0 : k)) (cwAugKer k)

private lemma cwAug_cwAlgGen {q : ℕ} (i : Fin q) : cwAug k q (cwAlgGen k q i) = 0 := by
  rw [cwAlgGen_def]
  change (MvPolynomial.aeval (R := k) fun _ : Fin q ↦ (0 : k)) (MvPolynomial.X i) = 0
  simp

private lemma cwAug_eq_zero_of_mem_cwRadIdeal {q : ℕ} {r : CWAlg k q}
    (hr : r ∈ cwRadIdeal k q) : cwAug k q r = 0 := by
  rw [cwRadIdeal_def, Ideal.mem_span] at hr
  exact hr (RingHom.ker (cwAug k q).toRingHom)
    (by rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker, cwAug_cwAlgGen])

private lemma sub_smul_one_mem_cwRadIdeal {q : ℕ} (a : CWAlg k q) :
    a - cwAug k q a • (1 : CWAlg k q) ∈ cwRadIdeal k q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
    exact zero_mem _
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, add_smul, add_sub_add_comm]
    exact (cwRadIdeal k q).add_mem ih₁ ih₂
  | mul_X p j _ =>
    rw [map_mul, map_mul, ← cwAlgGen_def k q j, cwAug_cwAlgGen, mul_zero, zero_smul, sub_zero]
    exact (cwRadIdeal k q).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))

/-- Over any reduced commutative ring `k`, `cwRadIdeal k q` equals `nilradical (CWAlg k q)`. -/
theorem cwRadIdeal_eq_nilradical [IsReduced k] (q : ℕ) :
    cwRadIdeal k q = nilradical (CWAlg k q) := by
  refine le_antisymm (fun r hr ↦ ⟨3, cwRadIdeal_cube_eq_zero k hr⟩) (fun a ha ↦ ?_)
  rcases ha with ⟨m, hm⟩
  have hpow : (cwAug k q a) ^ m = 0 := by rw [← map_pow, hm, map_zero]
  have haug : cwAug k q a = 0 := IsNilpotent.eq_zero ⟨m, hpow⟩
  simpa [haug] using sub_smul_one_mem_cwRadIdeal k a

/-- Projection `ρ : CWAlg k q →ₗ[k] cwRSubmodule k q` onto the radical along `1`. -/
noncomputable def cwRadProj (q : ℕ) : CWAlg k q →ₗ[k] cwRSubmodule k q :=
  LinearMap.codRestrict (cwRSubmodule k q)
    (LinearMap.id - (LinearMap.toSpanSingleton k (CWAlg k q) 1).comp (cwAug k q).toLinearMap)
    (sub_smul_one_mem_cwRadIdeal k)

private lemma cwRadProj_coe {q : ℕ} (a : CWAlg k q) :
    (cwRadProj k q a : CWAlg k q) = a - cwAug k q a • (1 : CWAlg k q) := by rfl

@[simp] theorem cwRadProj_one (q : ℕ) : cwRadProj k q 1 = 0 := by
  ext; simp [cwRadProj_coe]

@[simp] theorem cwRadProj_of_mem {q : ℕ} {r : CWAlg k q} (hr : r ∈ cwRSubmodule k q) :
    (cwRadProj k q r : CWAlg k q) = r := by
  simp [cwRadProj_coe, cwAug_eq_zero_of_mem_cwRadIdeal k hr]

@[simp] theorem cwRadProj_cwAlgGen {q : ℕ} (i : Fin q) :
    (cwRadProj k q (cwAlgGen k q i) : CWAlg k q) = cwAlgGen k q i :=
  cwRadProj_of_mem k (cwAlgGen_mem_cwRSubmodule k i)

@[simp] theorem cwRadProj_cwAlgGen_sq {q : ℕ} (i : Fin q) :
    (cwRadProj k q (cwAlgGen k q i ^ 2) : CWAlg k q) = cwAlgGen k q i ^ 2 :=
  cwRadProj_of_mem k (cwAlgGen_sq_mem_cwRSubmodule k i)

section Bases
variable {k}

/-- Explicit `k`-basis `{1, x_1, ..., x_q}` of `cwMSubmodule k q` for `1 ≤ q`. -/
noncomputable def cwMBasis {q : ℕ} (hq : 1 ≤ q) : Module.Basis (Fin (q + 1)) k (cwMSubmodule k q) :=
  Module.Basis.mk
    (v := Fin.cases (⟨1, one_mem_cwMSubmodule k q⟩ : cwMSubmodule k q)
      (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwMSubmodule k i⟩))
    (by
      have hcomp : ((cwMSubmodule k q).subtype ∘
          Fin.cases (⟨1, one_mem_cwMSubmodule k q⟩ : cwMSubmodule k q)
            (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwMSubmodule k i⟩)) =
          (cwAlgBasis k hq) ∘ Fin.castSucc := by
        ext j
        refine easyCw_cases ?_ ?_ j
        · rw [easyCw0_def, Function.comp_apply, Function.comp_apply, Fin.castSucc_zero,
            ← cw0_def, cwAlgBasis_cw0]; simp
        · intro i
          rw [easyCw1_def, Function.comp_apply, Function.comp_apply,
            ← cw1_eq_castSucc, cwAlgBasis_cw1]; simp
      exact LinearIndependent.of_comp (cwMSubmodule k q).subtype
        (hcomp ▸ (cwAlgBasis k hq).linearIndependent.comp _ (Fin.castSucc_injective (q + 1))))
    (by
      rintro ⟨x, hx⟩ -
      rw [cwMSubmodule_def, Submodule.mem_span] at hx
      let S : Submodule k (CWAlg k q) := Submodule.map (cwMSubmodule k q).subtype
        (Submodule.span k (Set.range (Fin.cases
          (⟨1, one_mem_cwMSubmodule k q⟩ : cwMSubmodule k q)
          (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwMSubmodule k i⟩))))
      have hxS : x ∈ S := hx S (fun y hy ↦ by
        rcases hy with rfl | ⟨i, rfl⟩
        · exact ⟨⟨1, _⟩, Submodule.subset_span ⟨0, rfl⟩, rfl⟩
        · exact ⟨⟨cwAlgGen k q i, _⟩, Submodule.subset_span ⟨i.succ, rfl⟩, rfl⟩)
      rcases hxS with ⟨⟨y, hy⟩, hy_span, rfl⟩
      exact hy_span)

@[simp] theorem cwMBasis_easyCw0 {q : ℕ} (hq : 1 ≤ q) :
    (cwMBasis (k := k) hq (easyCw0 q) : CWAlg k q) = 1 := by
  rw [easyCw0_def]; simp [cwMBasis]

@[simp] theorem cwMBasis_easyCw1 {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    (cwMBasis (k := k) hq (easyCw1 i) : CWAlg k q) = cwAlgGen k q i := by
  rw [easyCw1_def]; simp [cwMBasis]

/-- Explicit `k`-basis `{x_1^2, x_1, ..., x_q}` of `cwRSubmodule k q` for `1 ≤ q`. -/
noncomputable def cwRBasis {q : ℕ} (hq : 1 ≤ q) : Module.Basis (Fin (q + 1)) k (cwRSubmodule k q) :=
  Module.Basis.mk
    (v := Fin.cases (⟨cwAlgGen k q ⟨0, hq⟩ ^ 2, cwAlgGen_sq_mem_cwRSubmodule k ⟨0, hq⟩⟩ :
        cwRSubmodule k q)
      (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwRSubmodule k i⟩))
    (by
      have hcomp : ((cwRSubmodule k q).subtype ∘
          Fin.cases (⟨cwAlgGen k q ⟨0, hq⟩ ^ 2, cwAlgGen_sq_mem_cwRSubmodule k ⟨0, hq⟩⟩ :
              cwRSubmodule k q)
            (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwRSubmodule k i⟩)) =
          (cwAlgBasis k hq) ∘ (Equiv.swap (cw0 q) (cw2 q) ∘ Fin.castSucc) := by
        ext j
        refine easyCw_cases ?_ ?_ j
        · rw [easyCw0_def, Function.comp_apply, Function.comp_apply, Function.comp_apply,
            Fin.castSucc_zero, ← cw0_def, Equiv.swap_apply_left, cwAlgBasis_cw2]; simp
        · intro i
          rw [easyCw1_def, Function.comp_apply, Function.comp_apply, Function.comp_apply,
            ← cw1_eq_castSucc,
            Equiv.swap_apply_of_ne_of_ne (cw1_ne_cw0 q i) (cw1_ne_cw2 i), cwAlgBasis_cw1]; simp
      exact LinearIndependent.of_comp (cwRSubmodule k q).subtype
        (hcomp ▸ (cwAlgBasis k hq).linearIndependent.comp _
          ((Equiv.swap (cw0 q) (cw2 q)).injective.comp (Fin.castSucc_injective (q + 1)))))
    (by
      rintro ⟨x, hx⟩ -
      let c := (cwAlgBasis k hq).repr x
      have haug_basis : cwAug k q x = c (cw0 q) := by
        conv_lhs => rw [← (cwAlgBasis k hq).sum_repr x]
        rw [map_sum, cwSum_eq q]
        simp only [map_smul, cwAlgBasis_cw0, cwAlgBasis_cw1, cwAlgBasis_cw2,
          map_one, cwAug_cwAlgGen, cwAug_eq_zero_of_mem_cwRadIdeal k
            (cwAlgGen_sq_mem_cwRSubmodule k ⟨0, hq⟩),
          smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
        rfl
      have hc0 : c (cw0 q) = 0 := by
        rw [← haug_basis]; exact cwAug_eq_zero_of_mem_cwRadIdeal k hx
      have hx_eq : x = c (cw2 q) • (cwAlgGen k q ⟨0, hq⟩ ^ 2) +
          ∑ i : Fin q, c (cw1 i) • cwAlgGen k q i := by
        have h := (cwAlgBasis k hq).sum_repr x
        rw [cwSum_eq q] at h
        simp only [c, hc0, zero_smul, zero_add, cwAlgBasis_cw1, cwAlgBasis_cw2] at h
        rw [← h, add_comm]
      let fR : Fin (q + 1) → cwRSubmodule k q := Fin.cases
        (⟨cwAlgGen k q ⟨0, hq⟩ ^ 2, cwAlgGen_sq_mem_cwRSubmodule k ⟨0, hq⟩⟩ : cwRSubmodule k q)
        (fun i ↦ ⟨cwAlgGen k q i, cwAlgGen_mem_cwRSubmodule k i⟩)
      let y : cwRSubmodule k q :=
        c (cw2 q) • fR 0 + ∑ i : Fin q, c (cw1 i) • fR i.succ
      have hy_mem : y ∈ Submodule.span k (Set.range fR) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩))
      have hxy : (⟨x, hx⟩ : cwRSubmodule k q) = y := Subtype.ext (by
        simpa [y, fR] using hx_eq)
      exact hxy ▸ hy_mem)

@[simp] theorem cwRBasis_easyCw0 {q : ℕ} (hq : 1 ≤ q) :
    (cwRBasis (k := k) hq (easyCw0 q) : CWAlg k q) = cwAlgGen k q ⟨0, hq⟩ ^ 2 := by
  rw [easyCw0_def]; simp [cwRBasis]

@[simp] theorem cwRBasis_easyCw1 {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    (cwRBasis (k := k) hq (easyCw1 i) : CWAlg k q) = cwAlgGen k q i := by
  rw [easyCw1_def]; simp [cwRBasis]

end Bases

/-- Bilinear map `φ_cw : M ⊗ M → R` defined by `φ_cw(a, b) = ρ(a * b)`
(`20-blaeser-lysikov.tex`, lines 500–501). -/
noncomputable def easyCwBilin (q : ℕ) :
    cwMSubmodule k q →ₗ[k] cwMSubmodule k q →ₗ[k] cwRSubmodule k q :=
  ((LinearMap.mul k (CWAlg k q)).compl₁₂ (cwMSubmodule k q).subtype
    (cwMSubmodule k q).subtype).compr₂ (cwRadProj k q)

@[simp] theorem easyCwBilin_apply {q : ℕ} (a b : cwMSubmodule k q) :
    easyCwBilin k q a b = cwRadProj k q (a.1 * b.1) := by rfl

end CommRing

section Field
variable (k : Type*) [Field k]

/-- Over any field `k`, `cwRadIdeal k q` equals the Jacobson radical `Ring.jacobson (CWAlg k q)`. -/
theorem cwRadIdeal_eq_jacobson (q : ℕ) : cwRadIdeal k q = Ring.jacobson (CWAlg k q) := by
  refine le_antisymm ?_ (fun a ha ↦ ?_)
  · rw [cwRadIdeal_eq_nilradical k q]; exact nilradical_le_jacobson (CWAlg k q)
  · by_cases haug : cwAug k q a = 0
    · simpa [haug] using sub_smul_one_mem_cwRadIdeal k a
    · exfalso
      have hu : IsUnit (a * (-(cwAug k q a)⁻¹ • (1 : CWAlg k q)) + 1) :=
        Ring.mem_jacobson_iff.1 ha _
      have h0 : cwAug k q (a * (-(cwAug k q a)⁻¹ • (1 : CWAlg k q)) + 1) = 0 := by
        rw [map_add, map_mul, map_smul, map_one, smul_eq_mul, mul_one, mul_neg,
          mul_inv_cancel₀ haug, neg_add_cancel]
      have hunit0 : IsUnit (0 : k) := h0 ▸ hu.map (cwAug k q).toRingHom
      exact hunit0.ne_zero rfl

/-- `cwMSubmodule k q` has dimension `q + 1` for `1 ≤ q`. -/
@[simp] theorem finrank_cwMSubmodule {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank k (cwMSubmodule k q) = q + 1 := by
  simpa using Module.finrank_eq_card_basis (cwMBasis (k := k) hq)

/-- `cwRSubmodule k q` has dimension `q + 1` for `1 ≤ q`. -/
@[simp] theorem finrank_cwRSubmodule {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank k (cwRSubmodule k q) = q + 1 := by
  simpa using Module.finrank_eq_card_basis (cwRBasis (k := k) hq)

/-- `easyCwTensor k q` is equivalent to `bilinEquivTensor (easyCwBilin k q)`
(`20-blaeser-lysikov.tex`, lines 500–501). -/
theorem isEquivalent_easyCwTensor_easyCwBilin (q : ℕ) :
    IsEquivalent (easyCwTensor k q) (bilinEquivTensor (easyCwBilin k q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hT0 : easyCwTensor k 0 = 0 := by simp [easyCwTensor_def]
    have hbot : cwRSubmodule k 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
      rw [mem_cwRSubmodule_iff, cwRadIdeal_def, Set.range_eq_empty, Ideal.span_empty] at hx
      exact hx
    have hRsub : Subsingleton (cwRSubmodule k 0) := by rw [hbot]; infer_instance
    have hB0 : bilinEquivTensor (easyCwBilin k 0) = 0 := Subsingleton.elim _ 0
    rw [hT0, hB0, isEquivalent_def, isRestriction_iff, isRestriction_iff]
    exact ⟨⟨0, 0, 0, by simp⟩, ⟨0, 0, 0, by simp⟩⟩
  · let bF := Pi.basisFun k (Fin (q + 1))
    let bM := cwMBasis (k := k) hq
    let bR := cwRBasis (k := k) hq
    let F : (Fin (q + 1) → k) ≃ₗ[k] Module.Dual k (cwMSubmodule k q) :=
      bF.equiv bM.dualBasis (Equiv.refl _)
    let G : (Fin (q + 1) → k) ≃ₗ[k] cwRSubmodule k q :=
      bF.equiv bR (Equiv.refl _)
    have hF0 : F (easyCwVec₀ k q) = bM.dualBasis (easyCw0 q) := by
      rw [easyCwVec₀_def, ← Pi.basisFun_apply k (Fin (q + 1))]
      exact bF.equiv_apply (easyCw0 q) bM.dualBasis (Equiv.refl _)
    have hF1 (i : Fin q) : F (easyCwVec₁ k i) = bM.dualBasis (easyCw1 i) := by
      rw [easyCwVec₁_def, ← Pi.basisFun_apply k (Fin (q + 1))]
      exact bF.equiv_apply (easyCw1 i) bM.dualBasis (Equiv.refl _)
    have hG0 : G (easyCwVec₀ k q) = bR (easyCw0 q) := by
      rw [easyCwVec₀_def, ← Pi.basisFun_apply k (Fin (q + 1))]
      exact bF.equiv_apply (easyCw0 q) bR (Equiv.refl _)
    have hG1 (i : Fin q) : G (easyCwVec₁ k i) = bR (easyCw1 i) := by
      rw [easyCwVec₁_def, ← Pi.basisFun_apply k (Fin (q + 1))]
      exact bF.equiv_apply (easyCw1 i) bR (Equiv.refl _)
    have hdb (j₁ j₂ : Fin (q + 1)) :
        bM.dualBasis j₁ (bM j₂) = if j₁ = j₂ then 1 else 0 := by
      rw [bM.dualBasis_apply_self]
      by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
    have heq : equivTensor3 F F G (easyCwTensor k q) = bilinEquivTensor (easyCwBilin k q) := by
      apply tensorToBilin_bijective.injective
      rw [tensorToBilin_bilinEquivTensor]
      refine bM.ext fun j₁ ↦ bM.ext fun j₂ ↦ Subtype.ext ?_
      rw [easyCwTensor_def, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      simp only [map_add, equivTensor3_pureTensor3, hF0, hF1, hG0, hG1,
        LinearMap.add_apply, tensorToBilin_pureTensor3, hdb, easyCwBilin_apply, cwRadProj_coe]
      refine easyCw_cases ?_ ?_ j₁ <;> refine easyCw_cases ?_ ?_ j₂
      · simp [bM, bR]
      · intro i₂; simp [bM, bR, cwAug_cwAlgGen]
      · intro i₁; simp [bM, bR, cwAug_cwAlgGen]
      · intro i₁ i₂
        simp only [easyCw0_ne_easyCw1, ite_false, zero_mul, mul_zero,
          zero_smul, zero_add, add_zero, easyCw1_inj, Submodule.coe_sum,
          Submodule.coe_smul_of_tower, bM, bR, cwMBasis_easyCw1]
        have hsum : (∑ x : Fin q,
            ((if x = i₂ then (1 : k) else 0) * if x = i₁ then (1 : k) else 0) •
              (cwRBasis (k := k) hq (easyCw0 q) : CWAlg k q)) =
            (if i₁ = i₂ then (1 : k) else 0) •
              (cwRBasis (k := k) hq (easyCw0 q) : CWAlg k q) := by
          rw [Finset.sum_eq_single i₂ (fun i _ hi ↦ by simp [hi]) (by simp)]
          simp [eq_comm]
        rw [hsum, cwRBasis_easyCw0]
        by_cases hij : i₁ = i₂
        · subst hij
          simp only [↓reduceIte, one_smul]
          rw [← pow_two, cwAug_eq_zero_of_mem_cwRadIdeal k (cwAlgGen_sq_mem_cwRSubmodule k i₁),
            zero_smul, sub_zero, cwAlgGen_sq_eq k i₁ ⟨0, hq⟩]
        · simp only [hij, ↓reduceIte, zero_smul]
          rw [mul_comm (cwAlgGen k q i₂), cwAlgGen_mul_ne k hij, map_zero, zero_smul, sub_zero]
    exact heq ▸ (IsEquivalent.of_equivTensor3 F F G (easyCwTensor k q)).symm

end Field

end EasyCWBilin

/-! ### Section 3: Slice-rank amplification and border-rank lower bound for `T_cw^{⊗ n}` -/

section EasyCWBounds

section Lemma43

variable {k U V W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private noncomputable def cwMCoord {q : ℕ} (hq : 1 ≤ q) (j : Fin (q + 1)) :
    (cwMSubmodule k q ⊗[k] U) →ₗ[k] U :=
  (TensorProduct.lid k U).toLinearMap ∘ₗ ((cwMBasis (k := k) hq).coord j).rTensor U

@[simp] private lemma cwMCoord_tmul {q : ℕ} (hq : 1 ≤ q) (j : Fin (q + 1))
    (m : cwMSubmodule k q) (u : U) :
    cwMCoord hq j (m ⊗ₜ[k] u) = (cwMBasis (k := k) hq).coord j m • u := by
  simp [cwMCoord]

private lemma cwMCoord_basis_tmul {q : ℕ} (hq : 1 ≤ q) (j₁ j₂ : Fin (q + 1)) (u : U) :
    cwMCoord hq j₁ (cwMBasis (k := k) hq j₂ ⊗ₜ[k] u) = if j₁ = j₂ then u else 0 := by
  rw [cwMCoord_tmul, Module.Basis.coord_apply, (cwMBasis (k := k) hq).repr_self,
    Finsupp.single_apply]
  by_cases h : j₁ = j₂ <;> simp [h, eq_comm]

private lemma sum_cwMBasis_tmul_cwMCoord {q : ℕ} (hq : 1 ≤ q) (a : cwMSubmodule k q ⊗[k] U) :
    ∑ j : Fin (q + 1), (cwMBasis (k := k) hq j) ⊗ₜ[k] cwMCoord hq j a = a := by
  induction a using TensorProduct.inductionOn with
  | tmul m u =>
    simp only [cwMCoord_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    exact (cwMBasis (k := k) hq).sum_repr m
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

private noncomputable def cwRCoord {q : ℕ} (hq : 1 ≤ q) (j : Fin (q + 1)) :
    (cwRSubmodule k q ⊗[k] W) →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap ∘ₗ ((cwRBasis (k := k) hq).coord j).rTensor W

@[simp] private lemma cwRCoord_tmul {q : ℕ} (hq : 1 ≤ q) (j : Fin (q + 1))
    (r : cwRSubmodule k q) (w : W) :
    cwRCoord hq j (r ⊗ₜ[k] w) = (cwRBasis (k := k) hq).coord j r • w := by
  simp [cwRCoord]

private lemma cwRCoord_basis_tmul {q : ℕ} (hq : 1 ≤ q) (j₁ j₂ : Fin (q + 1)) (w : W) :
    cwRCoord hq j₁ (cwRBasis (k := k) hq j₂ ⊗ₜ[k] w) = if j₁ = j₂ then w else 0 := by
  rw [cwRCoord_tmul, Module.Basis.coord_apply, (cwRBasis (k := k) hq).repr_self,
    Finsupp.single_apply]
  by_cases h : j₁ = j₂ <;> simp [h, eq_comm]

private lemma easyCwBilin_basis_00 {q : ℕ} (hq : 1 ≤ q) :
    easyCwBilin k q (cwMBasis (k := k) hq (easyCw0 q)) (cwMBasis (k := k) hq (easyCw0 q)) = 0 := by
  ext; simp

private lemma easyCwBilin_basis_01 {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    easyCwBilin k q (cwMBasis (k := k) hq (easyCw0 q)) (cwMBasis (k := k) hq (easyCw1 i)) =
      cwRBasis (k := k) hq (easyCw1 i) := by
  ext; simp

private lemma easyCwBilin_basis_10 {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    easyCwBilin k q (cwMBasis (k := k) hq (easyCw1 i)) (cwMBasis (k := k) hq (easyCw0 q)) =
      cwRBasis (k := k) hq (easyCw1 i) := by
  ext; simp

private lemma easyCwBilin_basis_11 {q : ℕ} (hq : 1 ≤ q) (i₁ i₂ : Fin q) :
    easyCwBilin k q (cwMBasis (k := k) hq (easyCw1 i₁)) (cwMBasis (k := k) hq (easyCw1 i₂)) =
      if i₁ = i₂ then cwRBasis (k := k) hq (easyCw0 q) else 0 := by
  ext
  simp only [easyCwBilin_apply, cwMBasis_easyCw1]
  by_cases hij : i₁ = i₂
  · subst hij
    simp only [↓reduceIte, cwRBasis_easyCw0, cwRadProj_coe, ← pow_two]
    rw [cwAug_eq_zero_of_mem_cwRadIdeal k (cwAlgGen_sq_mem_cwRSubmodule k i₁),
      zero_smul, sub_zero, cwAlgGen_sq_eq k i₁ ⟨0, hq⟩]
  · simp [hij, cwAlgGen_mul_ne k hij]

private lemma tensorProdBilin_easyCwBilin_apply_m0 {q : ℕ} (hq : 1 ≤ q)
    (ψ : U →ₗ[k] V →ₗ[k] W) (a : cwMSubmodule k q ⊗[k] U) (v : V) :
    tensorProdBilin (easyCwBilin k q) ψ a ((cwMBasis (k := k) hq (easyCw0 q)) ⊗ₜ[k] v) =
      ∑ i : Fin q, (cwRBasis (k := k) hq (easyCw1 i)) ⊗ₜ[k]
        ψ (cwMCoord hq (easyCw1 i) a) v := by
  conv_lhs => rw [← sum_cwMBasis_tmul_cwMCoord hq a, Fin.sum_univ_succ]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, tensorProdBilin_tmul,
    ← easyCw0_def, ← easyCw1_def, easyCwBilin_basis_00, easyCwBilin_basis_10,
    TensorProduct.zero_tmul, zero_add]

private lemma tensorProdBilin_easyCwBilin_apply_m1 {q : ℕ} (hq : 1 ≤ q)
    (ψ : U →ₗ[k] V →ₗ[k] W) (a : cwMSubmodule k q ⊗[k] U) (i₀ : Fin q) (v : V) :
    tensorProdBilin (easyCwBilin k q) ψ a ((cwMBasis (k := k) hq (easyCw1 i₀)) ⊗ₜ[k] v) =
      (cwRBasis (k := k) hq (easyCw1 i₀)) ⊗ₜ[k] ψ (cwMCoord hq (easyCw0 q) a) v +
        (cwRBasis (k := k) hq (easyCw0 q)) ⊗ₜ[k] ψ (cwMCoord hq (easyCw1 i₀) a) v := by
  conv_lhs => rw [← sum_cwMBasis_tmul_cwMCoord hq a, Fin.sum_univ_succ]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, tensorProdBilin_tmul,
    ← easyCw0_def, ← easyCw1_def, easyCwBilin_basis_01, easyCwBilin_basis_11]
  congr 1
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

/-- **Lemma 4.3** (`20-blaeser-lysikov.tex`, lines 502–520): for `2 ≤ q` and any bilinear map
`ψ : U →ₗ[k] V →ₗ[k] W` into a finite-dimensional space `W`, `2 * m(ψ) ≤ m(φ_cw ⊗ ψ)`. -/
theorem two_mul_minBilinSliceRank_le_tensorProdBilin_easyCwBilin [FiniteDimensional k W]
    {q : ℕ} (hq : 2 ≤ q) (ψ : U →ₗ[k] V →ₗ[k] W) :
    2 * minBilinSliceRank ψ ≤ minBilinSliceRank (tensorProdBilin (easyCwBilin k q) ψ) := by
  have hq1 : 1 ≤ q := by omega
  by_cases hU : Nontrivial U
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    have hMne : Nontrivial (cwMSubmodule k q ⊗[k] U) := ⟨⟨
      cwMBasis (k := k) hq1 (easyCw0 q) ⊗ₜ[k] u₀, 0, fun h0 ↦ hu₀ (by
        have h1 := congrArg (cwMCoord hq1 (easyCw0 q)) h0
        simpa [cwMCoord_basis_tmul] using h1)⟩⟩
    rw [le_minBilinSliceRank_iff]
    intro a ha
    have : FiniteDimensional k (cwRSubmodule k q) :=
      Module.Finite.of_basis (cwRBasis (k := k) hq1)
    let Φ := tensorProdBilin (easyCwBilin k q) ψ
    by_cases hzero : ∀ i : Fin q, cwMCoord hq1 (easyCw1 i) a = 0
    · let u₀ := cwMCoord hq1 (easyCw0 q) a
      have ha_eq : a = cwMBasis (k := k) hq1 (easyCw0 q) ⊗ₜ[k] u₀ := by
        conv_lhs => rw [← sum_cwMBasis_tmul_cwMCoord hq1 a, Fin.sum_univ_succ]
        simp [← easyCw0_def, ← easyCw1_def, hzero, u₀]
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ ha (by rw [ha_eq, h0, TensorProduct.tmul_zero])
      have hm_le : minBilinSliceRank ψ ≤ Module.finrank k (LinearMap.range (ψ u₀)) :=
        minBilinSliceRank_le_of_ne_zero ψ hu₀_ne
      let G : (Fin q → V) →ₗ[k] (cwRSubmodule k q ⊗[k] W) :=
        { toFun := fun f ↦ Φ a (∑ i : Fin q, cwMBasis (k := k) hq1 (easyCw1 i) ⊗ₜ[k] f i)
          map_add' := fun f g ↦ by
            simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, map_add]
          map_smul' := fun c f ↦ by
            simp only [RingHom.id_apply, Pi.smul_apply, TensorProduct.tmul_smul,
              ← Finset.smul_sum, map_smul] }
      have hG_eq (f : Fin q → V) :
          G f = ∑ i : Fin q, cwRBasis (k := k) hq1 (easyCw1 i) ⊗ₜ[k] ψ u₀ (f i) := by
        change Φ a (∑ i : Fin q, cwMBasis (k := k) hq1 (easyCw1 i) ⊗ₜ[k] f i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Φ]
        rw [tensorProdBilin_easyCwBilin_apply_m1 hq1 ψ a i (f i), hzero i, map_zero,
          LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
      have hG_le : LinearMap.range G ≤ LinearMap.range (Φ a) := by
        rintro _ ⟨f, rfl⟩
        exact ⟨∑ i : Fin q, cwMBasis (k := k) hq1 (easyCw1 i) ⊗ₜ[k] f i, rfl⟩
      let π : (cwRSubmodule k q ⊗[k] W) →ₗ[k] (Fin q → W) :=
        LinearMap.pi fun i ↦ cwRCoord hq1 (easyCw1 i)
      let inc : (Fin q → LinearMap.range (ψ u₀)) →ₗ[k] (Fin q → W) :=
        { toFun := fun g i ↦ (g i).1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinc_inj : Function.Injective inc := fun g₁ g₂ hg ↦
        funext fun i ↦ Subtype.ext (congrFun hg i)
      have hinc_le : LinearMap.range inc ≤ (LinearMap.range G).map π := by
        rintro _ ⟨g, rfl⟩
        have hex : ∀ i : Fin q, ∃ v : V, ψ u₀ v = (g i).1 := fun i ↦ (g i).2
        choose f hf using hex
        refine ⟨G f, ⟨f, rfl⟩, funext fun i ↦ ?_⟩
        simp only [π, LinearMap.pi_apply, hG_eq f, map_sum, cwRCoord_basis_tmul, easyCw1_inj]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
        simp [hf i, inc]
      have hdim_dom : Module.finrank k (Fin q → LinearMap.range (ψ u₀)) =
          q * Module.finrank k (LinearMap.range (ψ u₀)) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hdim_inc : Module.finrank k (LinearMap.range inc) =
          q * Module.finrank k (LinearMap.range (ψ u₀)) := by
        rw [LinearMap.finrank_range_of_inj hinc_inj, hdim_dom]
      have hdim_le : q * Module.finrank k (LinearMap.range (ψ u₀)) ≤
          Module.finrank k (LinearMap.range (Φ a)) := by
        calc q * Module.finrank k (LinearMap.range (ψ u₀))
            = Module.finrank k (LinearMap.range inc) := hdim_inc.symm
          _ ≤ Module.finrank k ((LinearMap.range G).map π) := Submodule.finrank_mono hinc_le
          _ ≤ Module.finrank k (LinearMap.range G) := Submodule.finrank_map_le π _
          _ ≤ Module.finrank k (LinearMap.range (Φ a)) := Submodule.finrank_mono hG_le
      nlinarith
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      let u₀ := cwMCoord hq1 (easyCw0 q) a
      let u₁ := cwMCoord hq1 (easyCw1 i₀) a
      have hm_le : minBilinSliceRank ψ ≤ Module.finrank k (LinearMap.range (ψ u₁)) :=
        minBilinSliceRank_le_of_ne_zero ψ hi₀
      let Rng := LinearMap.range (Φ a)
      let π₂ : (cwRSubmodule k q ⊗[k] W) →ₗ[k] (W × W) :=
        (cwRCoord hq1 (easyCw1 i₀)).prod (cwRCoord hq1 (easyCw0 q))
      let πRng : Rng →ₗ[k] (W × W) := π₂.comp Rng.subtype
      let p₂ : LinearMap.range πRng →ₗ[k] W :=
        (LinearMap.snd k W W).comp (LinearMap.range πRng).subtype
      have hm0 (v : V) : π₂ (Φ a ((cwMBasis (k := k) hq1 (easyCw0 q)) ⊗ₜ[k] v)) =
          (ψ u₁ v, 0) := by
        change (cwRCoord hq1 (easyCw1 i₀) _, cwRCoord hq1 (easyCw0 q) _) = _
        dsimp only [Φ]
        rw [tensorProdBilin_easyCwBilin_apply_m0 hq1 ψ a v]
        ext
        · simp only [map_sum, cwRCoord_basis_tmul, easyCw1_inj]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
          simp [u₁]
        · simp
      have hm1 (v : V) : π₂ (Φ a ((cwMBasis (k := k) hq1 (easyCw1 i₀)) ⊗ₜ[k] v)) =
          (ψ u₀ v, ψ u₁ v) := by
        dsimp only [π₂, LinearMap.prod_apply, Φ]
        rw [tensorProdBilin_easyCwBilin_apply_m1 hq1 ψ a i₀ v]
        ext <;> simp [u₀, u₁]
      have hrng_le : LinearMap.range (ψ u₁) ≤ LinearMap.range p₂ := by
        rintro _ ⟨v, rfl⟩
        have hmem : (ψ u₀ v, ψ u₁ v) ∈ LinearMap.range πRng :=
          ⟨⟨Φ a ((cwMBasis (k := k) hq1 (easyCw1 i₀)) ⊗ₜ[k] v), ⟨_, rfl⟩⟩, hm1 v⟩
        exact ⟨⟨(ψ u₀ v, ψ u₁ v), hmem⟩, rfl⟩
      have hker_mem (z : LinearMap.range (ψ u₁)) : (z.1, (0 : W)) ∈ LinearMap.range πRng := by
        obtain ⟨v, hv⟩ := z.2
        exact ⟨⟨Φ a ((cwMBasis (k := k) hq1 (easyCw0 q)) ⊗ₜ[k] v), ⟨_, rfl⟩⟩, by
          rw [← hv]; exact hm0 v⟩
      let inlKer : LinearMap.range (ψ u₁) →ₗ[k] LinearMap.ker p₂ :=
        { toFun := fun z ↦ ⟨⟨(z.1, 0), hker_mem z⟩, rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero (0 : W)).symm))
          map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm)) }
      have hinlKer_inj : Function.Injective inlKer := fun z₁ z₂ h ↦
        Subtype.ext (congrArg (fun t ↦ t.1.1.1) h)
      have hdim_rng : Module.finrank k (LinearMap.range (ψ u₁)) ≤
          Module.finrank k (LinearMap.range p₂) := Submodule.finrank_mono hrng_le
      have hdim_ker : Module.finrank k (LinearMap.range (ψ u₁)) ≤
          Module.finrank k (LinearMap.ker p₂) :=
        LinearMap.finrank_le_finrank_of_injective hinlKer_inj
      have h_rn := LinearMap.finrank_range_add_finrank_ker p₂
      have h_le_Rng : Module.finrank k (LinearMap.range πRng) ≤ Module.finrank k Rng :=
        LinearMap.finrank_range_le πRng
      dsimp only [Rng, Φ] at h_le_Rng
      omega
  · have : Subsingleton U := not_nontrivial_iff_subsingleton.1 hU
    have hset : {u : U | u ≠ 0} = ∅ := by ext u; simp [Subsingleton.elim u 0]
    simp [minBilinSliceRank_def, hset]

end Lemma43

section PowAndCorollary

variable (k : Type*) [Field k]

private noncomputable def cwX1Pow {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ n : ℕ, tensorPowSpace k (cwMSubmodule k q) n
  | 0 => (tensorPowSpaceZeroEquiv k (cwMSubmodule k q)).symm (fun _ ↦ 1)
  | n + 1 => (tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n).symm
      ((cwMBasis (k := k) hq1 (easyCw1 ⟨0, hq1⟩)) ⊗ₜ[k] cwX1Pow hq1 n)

private noncomputable def cwX1Coord {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ n : ℕ, tensorPowSpace k (cwMSubmodule k q) n →ₗ[k] k
  | 0 => (LinearMap.proj PUnit.unit).comp (tensorPowSpaceZeroEquiv k (cwMSubmodule k q)).toLinearMap
  | n + 1 => ((TensorProduct.lid k k).toLinearMap ∘ₗ
      TensorProduct.map ((cwMBasis (k := k) hq1).coord (easyCw1 ⟨0, hq1⟩))
        (cwX1Coord hq1 n)).comp (tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n).toLinearMap

private lemma cwX1Coord_cwX1Pow {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ n : ℕ, cwX1Coord k hq1 n (cwX1Pow k hq1 n) = 1
  | 0 => by simp [cwX1Coord, cwX1Pow]
  | n + 1 => by
    simp [cwX1Coord, cwX1Pow, cwX1Coord_cwX1Pow hq1 n]

private lemma cwX1Pow_ne_zero {q : ℕ} (hq1 : 1 ≤ q) (n : ℕ) : cwX1Pow k hq1 n ≠ 0 := by
  intro h0
  have h1 := congrArg (cwX1Coord k hq1 n) h0
  rw [cwX1Coord_cwX1Pow, map_zero] at h1
  exact one_ne_zero h1

private lemma finrank_range_tensorPowBilin_cwX1Pow_le {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ n : ℕ, Module.finrank k
      (LinearMap.range (tensorPowBilin (easyCwBilin k q) n (cwX1Pow k hq1 n))) ≤ 2 ^ n
  | 0 => by
    have : FiniteDimensional k (tensorPowSpace k (cwRSubmodule k q) 0) :=
      instFiniteDimensionalTensorPowSpace 0
    have htop := Submodule.finrank_le
      (LinearMap.range (tensorPowBilin (easyCwBilin k q) 0 (cwX1Pow k hq1 0)))
    rw [finrank_tensorPowSpace, pow_zero] at htop
    simpa using htop
  | n + 1 => by
    have ih := finrank_range_tensorPowBilin_cwX1Pow_le hq1 n
    let i₀ : Fin q := ⟨0, hq1⟩
    let v₁ : Fin 2 → cwRSubmodule k q :=
      ![cwRBasis (k := k) hq1 (easyCw0 q), cwRBasis (k := k) hq1 (easyCw1 i₀)]
    let S₁ : Submodule k (cwRSubmodule k q) := Submodule.span k (Set.range v₁)
    have hS₁_dim : Module.finrank k S₁ ≤ 2 := (finrank_range_le_card v₁).trans (by simp)
    let B := LinearMap.range (tensorPowBilin (easyCwBilin k q) n (cwX1Pow k hq1 n))
    let L : (S₁ ⊗[k] B) →ₗ[k] tensorPowSpace k (cwRSubmodule k q) (n + 1) :=
      (tensorPowSpaceSuccEquiv k (cwRSubmodule k q) n).symm.toLinearMap ∘ₗ
        TensorProduct.map S₁.subtype B.subtype
    have hmem_S₁ (m : cwMSubmodule k q) :
        easyCwBilin k q (cwMBasis (k := k) hq1 (easyCw1 i₀)) m ∈ S₁ := by
      rw [← (cwMBasis (k := k) hq1).sum_repr m, Fin.sum_univ_succ, map_add, map_sum]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ ↦ ?_)
      · rw [map_smul, ← easyCw0_def, easyCwBilin_basis_10]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · rw [map_smul, ← easyCw1_def, easyCwBilin_basis_11]
        by_cases hi : i₀ = i
        · subst hi
          simp only [↓reduceIte]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · simp [hi]
    have hrng_le :
        LinearMap.range (tensorPowBilin (easyCwBilin k q) (n + 1) (cwX1Pow k hq1 (n + 1))) ≤
          LinearMap.range L := by
      rintro _ ⟨y, rfl⟩
      have hy : y = (tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n).symm
          (tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n y) :=
        ((tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n).symm_apply_apply y).symm
      rw [hy]
      induction (tensorPowSpaceSuccEquiv k (cwMSubmodule k q) n y)
          using TensorProduct.inductionOn with
      | tmul m v' =>
        rw [cwX1Pow, tensorPowBilin_succ_tmul]
        exact ⟨⟨easyCwBilin k q (cwMBasis (k := k) hq1 (easyCw1 i₀)) m, hmem_S₁ m⟩ ⊗ₜ[k]
          ⟨tensorPowBilin (easyCwBilin k q) n (cwX1Pow k hq1 n) v', ⟨v', rfl⟩⟩, rfl⟩
      | add x z hx hz =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx hz
    have hL_le : Module.finrank k (LinearMap.range L) ≤ Module.finrank k (S₁ ⊗[k] B) :=
      LinearMap.finrank_range_le L
    have hSB : Module.finrank k (S₁ ⊗[k] B) = Module.finrank k S₁ * Module.finrank k B :=
      Module.finrank_tensorProduct
    calc Module.finrank k
          (LinearMap.range (tensorPowBilin (easyCwBilin k q) (n + 1) (cwX1Pow k hq1 (n + 1))))
        ≤ Module.finrank k (LinearMap.range L) := Submodule.finrank_mono hrng_le
      _ ≤ Module.finrank k (S₁ ⊗[k] B) := hL_le
      _ = Module.finrank k S₁ * Module.finrank k B := hSB
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul hS₁_dim ih
      _ = 2 ^ (n + 1) := by ring

/-- For `2 ≤ q` and every `n : ℕ`, `m(φ_cw^{⊗ n}) = 2 ^ n`
(`20-blaeser-lysikov.tex`, line 526). -/
theorem minBilinSliceRank_tensorPowBilin_easyCwBilin {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    minBilinSliceRank (tensorPowBilin (easyCwBilin k q) n) = 2 ^ n := by
  have hq1 : 1 ≤ q := by omega
  have hge : 2 ^ n ≤ minBilinSliceRank (tensorPowBilin (easyCwBilin k q) n) := by
    induction n with
    | zero =>
      have : Nontrivial (tensorPowSpace k (cwMSubmodule k q) 0) :=
        ⟨⟨cwX1Pow k hq1 0, 0, cwX1Pow_ne_zero k hq1 0⟩⟩
      rw [pow_zero, le_minBilinSliceRank_iff]
      intro x hx
      have hx0 : tensorPowSpaceZeroEquiv k (cwMSubmodule k q) x PUnit.unit ≠ 0 := fun h0 ↦
        hx ((tensorPowSpaceZeroEquiv k (cwMSubmodule k q)).injective
          (funext fun _ ↦ by simpa using h0))
      have hrng :
          LinearMap.range (tensorPowBilin (easyCwBilin k q) 0 x) = ⊤ := eq_top_iff.2 fun z _ ↦ by
        let y := (tensorPowSpaceZeroEquiv k (cwMSubmodule k q)).symm
          (fun _ ↦ (tensorPowSpaceZeroEquiv k (cwMSubmodule k q) x PUnit.unit)⁻¹ *
            tensorPowSpaceZeroEquiv k (cwRSubmodule k q) z PUnit.unit)
        refine ⟨y, (tensorPowSpaceZeroEquiv k (cwRSubmodule k q)).injective (funext fun _ ↦ ?_)⟩
        rw [tensorPowBilin_zero]
        simp [y, ← mul_assoc, mul_inv_cancel₀ hx0]
      rw [hrng, finrank_top, finrank_tensorPowSpace, pow_zero]
    | succ n ih =>
      rw [pow_succ', tensorPowBilin_succ, minBilinSliceRank_compl₁₂_compr₂]
      exact (Nat.mul_le_mul_left 2 ih).trans
        (two_mul_minBilinSliceRank_le_tensorProdBilin_easyCwBilin hq
          (tensorPowBilin (easyCwBilin k q) n))
  have hle : minBilinSliceRank (tensorPowBilin (easyCwBilin k q) n) ≤ 2 ^ n :=
    (minBilinSliceRank_le_of_ne_zero _ (cwX1Pow_ne_zero k hq1 n)).trans
      (finrank_range_tensorPowBilin_cwX1Pow_le k hq1 n)
  exact le_antisymm hle hge

/-- For `2 ≤ q` and `n : ℕ`, any dualization of mode 1 of `T_cw^{⊗ n}` has minimum nonzero slice
rank `2 ^ n` (`20-blaeser-lysikov.tex`, line 526). -/
theorem minSliceRank_tensorPowTensor3_easyCwTensor {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (E : tensorPowSpace k (Fin (q + 1) → k) n ≃ₗ[k]
      Module.Dual k (tensorPowSpace k (Fin (q + 1) → k) n)) :
    minSliceRank (equivTensor3 E (LinearEquiv.refl k _) (LinearEquiv.refl k _)
      (tensorPowTensor3 (easyCwTensor k q) n)) = 2 ^ n := by
  have hq1 : 1 ≤ q := by omega
  have heq : IsEquivalent
      (equivTensor3 E (LinearEquiv.refl k _) (LinearEquiv.refl k _)
        (tensorPowTensor3 (easyCwTensor k q) n))
      (bilinEquivTensor (tensorPowBilin (easyCwBilin k q) n)) :=
    (IsEquivalent.of_equivTensor3 _ _ _ _).trans
      (((isEquivalent_easyCwTensor_easyCwBilin k q).tensorPowTensor3 n).trans
        (isEquivalent_tensorPowTensor3_bilinEquivTensor (easyCwBilin k q) n))
  have hfinF : Module.finrank k (tensorPowSpace k (Fin (q + 1) → k) n) = (q + 1) ^ n := by
    rw [finrank_tensorPowSpace, Module.finrank_fin_fun]
  have hfinM : Module.finrank k (tensorPowSpace k (cwMSubmodule k q) n) = (q + 1) ^ n := by
    rw [finrank_tensorPowSpace, finrank_cwMSubmodule k hq1]
  have hfinR : Module.finrank k (tensorPowSpace k (cwRSubmodule k q) n) = (q + 1) ^ n := by
    rw [finrank_tensorPowSpace, finrank_cwRSubmodule k hq1]
  have hV₂ : Module.finrank k (tensorPowSpace k (Fin (q + 1) → k) n) =
      Module.finrank k (Module.Dual k (tensorPowSpace k (cwMSubmodule k q) n)) := by
    rw [Subspace.dual_finrank_eq, hfinF, hfinM]
  have hms := heq.minSliceRank_eq (hfinF.trans hfinM.symm) hV₂ (hfinF.trans hfinR.symm)
  rw [hms, minSliceRank_bilinEquivTensor, minBilinSliceRank_tensorPowBilin_easyCwBilin k hq n]

/-- **Corollary 4.4** (`20-blaeser-lysikov.tex`, lines 522–527): over an algebraically closed
field `k`, for `2 ≤ q` and any `n : ℕ`, `R̲(T_cw^{⊗ n}) ≥ (q + 1) ^ n + 2 ^ n - 1`. -/
theorem borderRank_easyCwTensorPow_ge [IsAlgClosed k] {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (q + 1) ^ n + 2 ^ n - 1 ≤ borderRank (tensorPowTensor3 (easyCwTensor k q) n) := by
  have hq1 : 1 ≤ q := by omega
  have heq : IsEquivalent (tensorPowTensor3 (easyCwTensor k q) n)
      (bilinEquivTensor (tensorPowBilin (easyCwBilin k q) n)) :=
    ((isEquivalent_easyCwTensor_easyCwBilin k q).tensorPowTensor3 n).trans
      (isEquivalent_tensorPowTensor3_bilinEquivTensor (easyCwBilin k q) n)
  have hnt : Nontrivial (tensorPowSpace k (cwMSubmodule k q) n) :=
    ⟨⟨cwX1Pow k hq1 n, 0, cwX1Pow_ne_zero k hq1 n⟩⟩
  have hms : minSliceRank (bilinEquivTensor (tensorPowBilin (easyCwBilin k q) n)) = 2 ^ n := by
    rw [minSliceRank_bilinEquivTensor, minBilinSliceRank_tensorPowBilin_easyCwBilin k hq n]
  have hpos : 1 ≤ minSliceRank (bilinEquivTensor (tensorPowBilin (easyCwBilin k q) n)) := by
    rw [hms]; exact Nat.one_le_two_pow
  have hsub := borderRank_ge_sub_one_add_minSliceRank_of_pos hpos
  have hdim : Module.finrank k (tensorPowSpace k (cwMSubmodule k q) n) = (q + 1) ^ n := by
    rw [finrank_tensorPowSpace, finrank_cwMSubmodule k hq1]
  have h1q : 1 ≤ (q + 1) ^ n := Nat.one_le_pow n (q + 1) (by omega)
  rw [hdim, hms, ← heq.borderRank_eq] at hsub
  omega

/-- Over an algebraically closed field `k`, for `2 ≤ q`, `R̲(T_cw) = q + 2`
(`20-blaeser-lysikov.tex`, lines 497–498 and 522–527). -/
theorem borderRank_easyCwTensor_eq [IsAlgClosed k] {q : ℕ} (hq : 2 ≤ q) :
    borderRank (easyCwTensor k q) = q + 2 := by
  have hle : borderRank (easyCwTensor k q) ≤ q + 2 := borderRank_easyCwTensor_le k q
  have hge : (q + 1) ^ 1 + 2 ^ 1 - 1 ≤ borderRank (tensorPowTensor3 (easyCwTensor k q) 1) :=
    borderRank_easyCwTensorPow_ge k hq 1
  rw [(isEquivalent_tensorPowTensor3_one (easyCwTensor k q)).borderRank_eq] at hge
  simp only [pow_one] at hge
  omega

/-- Concrete intended-domain joint non-vacuity witness over `AlgebraicClosure ℚ` for `q = 2` and
`n = 2`: `T_cw` has border rank `4` and `T_cw^{⊗ 2}` satisfies `12 ≤ R̲(T_cw^{⊗ 2})`. -/
theorem easyCw_nonvacuity_witness :
    borderRank (easyCwTensor (AlgebraicClosure ℚ) 2) = 4 ∧
      12 ≤ borderRank (tensorPowTensor3 (easyCwTensor (AlgebraicClosure ℚ) 2) 2) ∧
      minBilinSliceRank (tensorPowBilin (easyCwBilin (AlgebraicClosure ℚ) 2) 2) = 4 :=
  ⟨borderRank_easyCwTensor_eq (AlgebraicClosure ℚ) le_rfl,
    by simpa using borderRank_easyCwTensorPow_ge (AlgebraicClosure ℚ) le_rfl 2,
    by simpa using minBilinSliceRank_tensorPowBilin_easyCwBilin (AlgebraicClosure ℚ) le_rfl 2⟩

end PowAndCorollary

end EasyCWBounds

end Papers.arxiv_1606_04253
