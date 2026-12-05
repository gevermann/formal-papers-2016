module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tillay, "Spectra of Half-Infinite
   Quantum Graph Tubes", arXiv:1601.05029 (v1), https://arxiv.org/abs/1601.05029. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1601_05029.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence, Shift Symmetry, and Branch Decomposition of the Floquet Dispersion System

This module establishes the algebraic properties of the normalized exponential character `chi`
and branch phase factor `etaParam`, proves the equivalence between the three forms of the
Floquet dispersion system (`dispCond1`, `dispCond2`, `dispCond3`), constructs the root-of-unity
shift symmetry automorphism, and proves the disjoint branch decomposition of the Floquet
dispersion set for rolled square-lattice quantum graph tubes, under standard Lean axioms.

## Main declarations

* `chi_zero`, `chi_ne_zero`, `chi_add`, `chi_neg`, `chi_sub`, `chi_pow`, `chi_zpow`, `chi_int`,
  `chi_nat`, `norm_chi`, `chi_eq_one_iff`, `pow_eq_one_iff_exists_chi`: character identities.
* `norm_etaParam`, `etaParam_ne_zero`, `etaParam_inv_pow`: branch phase factor identities.
* `dispCond1_iff_exists_dispCond2`, `dispCond2_iff_existsUnique_dispCond3`,
  `dispCond2_iff_exists_dispCond3`: equivalence of the three dispersion formulations.
* `dispCond3_shift_invariant`, `rootsOfUnityTwistEquiv`,
  `rootsOfUnityTwistEquiv_apply_rootsOfUnityAddChar`: shift symmetry and root-of-unity twist.
* `dispCond1_set_eq_iUnion`, `dispersionBranch_pairwiseDisjoint`, `dispCond1_nonvacuity`:
  disjoint union decomposition into Floquet branches and concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_1601_05029

section Characters

/-- Evaluating `chi` at `0` yields `1`. -/
theorem chi_zero : chi 0 = 1 := by
  simp [chi_apply]

/-- The exponential character `chi t` is never zero. -/
theorem chi_ne_zero (t : ℝ) : chi t ≠ 0 := by
  rw [chi_apply]
  exact Complex.exp_ne_zero _

/-- Additivity of the exponential character `chi`. -/
theorem chi_add (s t : ℝ) : chi (s + t) = chi s * chi t := by
  simp only [chi_apply, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Negating the argument inverts `chi`. -/
theorem chi_neg (t : ℝ) : chi (-t) = (chi t)⁻¹ := by
  simp only [chi_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- Subtraction formula for the exponential character `chi`. -/
theorem chi_sub (s t : ℝ) : chi (s - t) = chi s / chi t := by
  rw [sub_eq_add_neg, chi_add, chi_neg, div_eq_mul_inv]

/-- Natural-number powers of `chi`. -/
theorem chi_pow (t : ℝ) (n : ℕ) : chi t ^ n = chi ((n : ℝ) * t) := by
  rw [chi_apply, chi_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Integer powers of `chi`. -/
theorem chi_zpow (t : ℝ) (n : ℤ) : chi t ^ n = chi ((n : ℝ) * t) := by
  rw [chi_apply, chi_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The exponential character `chi` is trivial on integers. -/
theorem chi_int (k : ℤ) : chi (k : ℝ) = 1 := by
  rw [chi_apply]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

/-- The exponential character `chi` is trivial on natural numbers. -/
theorem chi_nat (k : ℕ) : chi (k : ℝ) = 1 := by
  simpa using chi_int (k : ℤ)

/-- Every value of `chi` lies on the unit circle. -/
theorem norm_chi (t : ℝ) : ‖chi t‖ = 1 := by
  rw [chi_apply]
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t) using 2
  push_cast
  ring

/-- Kernel characterization of the exponential character `chi`. -/
theorem chi_eq_one_iff (t : ℝ) : chi t = 1 ↔ ∃ k : ℤ, t = k := by
  rw [chi_apply, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hnz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hct : (t : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hnz
      linear_combination hk
    exact_mod_cast hct
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- Complex `n`-th roots of unity are precisely the values `chi (ℓ / n)` for `ℓ : Fin n`. -/
theorem pow_eq_one_iff_exists_chi {n : ℕ} (hn : 0 < n) (w : ℂ) :
    w ^ n = 1 ↔ ∃ ℓ : Fin n, w = chi ((ℓ : ℝ) / n) := by
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hw
      exact zero_ne_one hw
    let u : ℂˣ := Units.mk0 w hw0
    have hu : u ∈ rootsOfUnity n ℂ := by
      rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
      exact hw
    obtain ⟨i, hi, hwi⟩ := (Complex.mem_rootsOfUnity n u).mp hu
    have hwi' : Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) / n)) = w := hwi
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [chi_apply, ← hwi']
    congr 1
    push_cast
    ring
  · rintro ⟨ℓ, rfl⟩
    rw [chi_pow]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul : (n : ℝ) * ((ℓ : ℝ) / n) = (ℓ : ℝ) := mul_div_cancel₀ _ hn0
    rw [hmul, chi_nat]

/-- The branch phase factor `etaParam` has unit modulus. -/
theorem norm_etaParam (β δ ℓ : ℕ) : ‖etaParam β δ ℓ‖ = 1 := by
  rw [etaParam_apply]
  exact norm_chi _

/-- The branch phase factor `etaParam` is never zero. -/
theorem etaParam_ne_zero (β δ ℓ : ℕ) : etaParam β δ ℓ ≠ 0 := by
  rw [etaParam_apply]
  exact chi_ne_zero _

/-- Raising `etaParam⁻¹` to the `β`-th power recovers the branch root of unity `chi (ℓ / δ)`. -/
theorem etaParam_inv_pow {β δ : ℕ} (hβ : β ≠ 0) (hδ : δ ≠ 0) (ℓ : ℕ) :
    (etaParam β δ ℓ)⁻¹ ^ β = chi ((ℓ : ℝ) / δ) := by
  rw [etaParam_apply, ← chi_neg, neg_div, neg_neg, chi_pow]
  have hβr : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ
  have hδr : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ
  congr 1
  field_simp

end Characters

section DispersionSystems

/-- Equivalence between the first and second dispersion conditions over `ℓ : Fin δ`. -/
theorem dispCond1_iff_exists_dispCond2 {α β δ : ℕ} (hδ : 0 < δ) (μ z₁ z₂ : ℂ) :
    dispCond1 α β δ μ z₁ z₂ ↔ ∃ ℓ : Fin δ, dispCond2 α β δ ℓ.1 μ z₁ z₂ := by
  have hpow : z₁ ^ (α * δ) * z₂ ^ (β * δ) = (z₁ ^ α * z₂ ^ β) ^ δ := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  simp only [dispCond1_iff, dispCond2_iff, hpow, pow_eq_one_iff_exists_chi hδ]
  constructor
  · rintro ⟨hz₁, hz₂, ⟨ℓ, hℓ⟩, hcos⟩
    exact ⟨ℓ, hz₁, hz₂, hcos, hℓ⟩
  · rintro ⟨ℓ, hz₁, hz₂, hcos, hℓ⟩
    exact ⟨hz₁, hz₂, ⟨ℓ, hℓ⟩, hcos⟩

private theorem eq_one_of_pow_coprime {α β : ℕ} (hcop : Nat.Coprime α β) {u : ℂ}
    (hu : u ≠ 0) (hα : u ^ α = 1) (hβ : u ^ β = 1) : u = 1 := by
  have hbez : (1 : ℤ) = (α : ℤ) * Nat.gcdA α β + (β : ℤ) * Nat.gcdB α β := by
    simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab α β
  calc
    u = u ^ (1 : ℤ) := (zpow_one u).symm
    _ = u ^ ((α : ℤ) * Nat.gcdA α β + (β : ℤ) * Nat.gcdB α β) := by rw [hbez]
    _ = u ^ ((α : ℤ) * Nat.gcdA α β) * u ^ ((β : ℤ) * Nat.gcdB α β) := zpow_add₀ hu _ _
    _ = (u ^ α) ^ Nat.gcdA α β * (u ^ β) ^ Nat.gcdB α β := by
      rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hα, hβ, one_zpow, one_zpow, one_mul]

private theorem dispCond3_unique {α β δ ℓ : ℕ} (hcop : Nat.Coprime α β) {μ z₁ z₂ z w : ℂ}
    (hz : dispCond3 α β δ ℓ μ z₁ z₂ z) (hw : dispCond3 α β δ ℓ μ z₁ z₂ w) : z = w := by
  rcases hz with ⟨hz0, -, rfl, hz2⟩
  rcases hw with ⟨hw0, -, hβ, hw2⟩
  have hη : (etaParam β δ ℓ)⁻¹ ≠ 0 := inv_ne_zero (etaParam_ne_zero β δ ℓ)
  have hinvα : (z⁻¹) ^ α = (w⁻¹) ^ α := mul_left_cancel₀ hη (hz2.symm.trans hw2)
  have hα : z ^ α = w ^ α := by
    have h := congrArg Inv.inv hinvα
    simpa only [← inv_pow, inv_inv] using h
  have hu0 : z * w⁻¹ ≠ 0 := mul_ne_zero hz0 (inv_ne_zero hw0)
  have huα : (z * w⁻¹) ^ α = 1 := by
    rw [mul_pow, inv_pow, hα, mul_inv_cancel₀ (pow_ne_zero α hw0)]
  have huβ : (z * w⁻¹) ^ β = 1 := by
    rw [mul_pow, inv_pow, ← hβ, mul_inv_cancel₀ (pow_ne_zero β hz0)]
  have hu1 : z * w⁻¹ = 1 := eq_one_of_pow_coprime hcop hu0 huα huβ
  calc
    z = (z * w⁻¹) * w := by rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    _ = w := by rw [hu1, one_mul]

private theorem dispCond3_of_dispCond2 {α β δ ℓ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) {μ z₁ z₂ : ℂ}
    (h : dispCond2 α β δ ℓ μ z₁ z₂) : ∃ z : ℂ, dispCond3 α β δ ℓ μ z₁ z₂ z := by
  rcases h with ⟨hz₁, hz₂, hcos, hprod⟩
  set η : ℂ := etaParam β δ ℓ
  have hη0 : η ≠ 0 := etaParam_ne_zero β δ ℓ
  have hαc : (α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  let w₁ : ℂ := Complex.exp (Complex.log z₁ / β)
  let w₂ : ℂ := Complex.exp (Complex.log ((η * z₂)⁻¹) / α)
  have hw₁0 : w₁ ≠ 0 := Complex.exp_ne_zero _
  have hw₂0 : w₂ ≠ 0 := Complex.exp_ne_zero _
  have hw₁pow : w₁ ^ β = z₁ := by
    dsimp [w₁]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hβc, Complex.exp_log hz₁]
  have hw₂pow : w₂ ^ α = (η * z₂)⁻¹ := by
    dsimp [w₂]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hαc,
      Complex.exp_log (inv_ne_zero (mul_ne_zero hη0 hz₂))]
  have hw₂inv : (w₂⁻¹) ^ α = η * z₂ := by
    rw [inv_pow, hw₂pow, inv_inv]
  have hηβ : η ^ β * chi ((ℓ : ℝ) / δ) = 1 := by
    rw [← etaParam_inv_pow hβ.ne' hδ.ne' ℓ, inv_pow, mul_inv_cancel₀ (pow_ne_zero β hη0)]
  have hpowαβ : (w₁ * w₂⁻¹) ^ (α * β) = 1 := by
    calc
      (w₁ * w₂⁻¹) ^ (α * β) = (w₁ ^ β) ^ α * ((w₂⁻¹) ^ α) ^ β := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm α β]
      _ = z₁ ^ α * (η * z₂) ^ β := by rw [hw₁pow, hw₂inv]
      _ = η ^ β * (z₁ ^ α * z₂ ^ β) := by rw [mul_pow]; ring
      _ = η ^ β * chi ((ℓ : ℝ) / δ) := by rw [hprod]
      _ = 1 := hηβ
  obtain ⟨r, hr⟩ := (pow_eq_one_iff_exists_chi (mul_pos hα hβ) (w₁ * w₂⁻¹)).mp hpowαβ
  have hbez : (1 : ℤ) = (α : ℤ) * Nat.gcdA α β + (β : ℤ) * Nat.gcdB α β := by
    simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab α β
  let m : ℤ := -(r : ℤ) * Nat.gcdA α β
  let n : ℤ := (r : ℤ) * Nat.gcdB α β
  have hrint : (r : ℤ) = -m * α + n * β := by
    dsimp [m, n]
    linear_combination (r : ℤ) * hbez
  have hαR : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hβR : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hfrac : (r : ℝ) / ((α * β : ℕ) : ℝ) = -(m : ℝ) / β + (n : ℝ) / α := by
    have hreal : (r : ℝ) = -(m : ℝ) * α + (n : ℝ) * β := by exact_mod_cast hrint
    rw [Nat.cast_mul, hreal]
    field_simp
  have hratio : w₁ * w₂⁻¹ = chi (-(m : ℝ) / β) * chi ((n : ℝ) / α) := by
    rw [hr, hfrac, chi_add]
  let z : ℂ := w₁ * chi ((m : ℝ) / β)
  have hz_alt : z = w₂ * chi ((n : ℝ) / α) := by
    have hcancel : -(m : ℝ) / β + (m : ℝ) / β = 0 := by ring
    calc
      z = (w₁ * w₂⁻¹) * chi ((m : ℝ) / β) * w₂ := by
        change w₁ * chi ((m : ℝ) / β) = _
        rw [mul_right_comm, mul_assoc w₁ w₂⁻¹ w₂, inv_mul_cancel₀ hw₂0, mul_one]
      _ = chi (-(m : ℝ) / β) * chi ((n : ℝ) / α) * chi ((m : ℝ) / β) * w₂ := by
        rw [hratio]
      _ = (chi (-(m : ℝ) / β) * chi ((m : ℝ) / β)) * chi ((n : ℝ) / α) * w₂ := by ring
      _ = chi ((n : ℝ) / α) * w₂ := by rw [← chi_add, hcancel, chi_zero, one_mul]
      _ = w₂ * chi ((n : ℝ) / α) := mul_comm _ _
  have hz0 : z ≠ 0 := mul_ne_zero hw₁0 (chi_ne_zero _)
  have hz1_eq : z ^ β = z₁ := by
    have hchiβ : chi ((m : ℝ) / β) ^ β = 1 := by
      rw [chi_pow, mul_div_cancel₀ _ hβR, chi_int]
    change (w₁ * chi ((m : ℝ) / β)) ^ β = z₁
    rw [mul_pow, hw₁pow, hchiβ, mul_one]
  have hz2_eq : η⁻¹ * (z⁻¹) ^ α = z₂ := by
    have hchiα : chi ((n : ℝ) / α) ^ α = 1 := by
      rw [chi_pow, mul_div_cancel₀ _ hαR, chi_int]
    rw [hz_alt, mul_inv, mul_pow, hw₂inv, inv_pow, hchiα, inv_one, mul_one,
      ← mul_assoc, inv_mul_cancel₀ hη0, one_mul]
  have hdisp : z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α = 4 * Complex.cos μ := by
    have hinv1 : (z⁻¹) ^ β = z₁⁻¹ := by rw [← hz1_eq, inv_pow]
    have hinv2 : η * z ^ α = z₂⁻¹ := by
      calc
        η * z ^ α = (η⁻¹ * (z⁻¹) ^ α)⁻¹ := by
          rw [mul_inv, inv_inv, inv_pow, inv_inv]
        _ = z₂⁻¹ := by rw [hz2_eq]
    rw [hz1_eq, hinv1, hinv2, hz2_eq]
    linear_combination hcos
  exact ⟨z, hz0, hdisp, hz1_eq.symm, hz2_eq.symm⟩

private theorem dispCond2_of_dispCond3 {α β δ ℓ : ℕ} (hβ : 0 < β) (hδ : 0 < δ)
    {μ z₁ z₂ z : ℂ} (h : dispCond3 α β δ ℓ μ z₁ z₂ z) :
    dispCond2 α β δ ℓ μ z₁ z₂ := by
  rcases h with ⟨hz0, hdisp, rfl, rfl⟩
  have hη0 : etaParam β δ ℓ ≠ 0 := etaParam_ne_zero β δ ℓ
  have hz1 : z ^ β ≠ 0 := pow_ne_zero β hz0
  have hz2 : (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α ≠ 0 :=
    mul_ne_zero (inv_ne_zero hη0) (pow_ne_zero α (inv_ne_zero hz0))
  refine ⟨hz1, hz2, ?_, ?_⟩
  · have h1 : (z ^ β)⁻¹ = (z⁻¹) ^ β := (inv_pow z β).symm
    have h2 : ((etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α)⁻¹ = etaParam β δ ℓ * z ^ α := by
      rw [mul_inv, inv_inv, inv_pow, inv_inv]
    rw [h1, h2]
    linear_combination hdisp
  · calc
      (z ^ β) ^ α * ((etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α) ^ β
          = (etaParam β δ ℓ)⁻¹ ^ β * ((z * z⁻¹) ^ (α * β)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_comm β α]
            ring
      _ = (etaParam β δ ℓ)⁻¹ ^ β := by
            rw [mul_inv_cancel₀ hz0, one_pow, mul_one]
      _ = chi ((ℓ : ℝ) / δ) := etaParam_inv_pow hβ.ne' hδ.ne' ℓ

/-- Characterization of the second dispersion condition by unique existence in the third form. -/
theorem dispCond2_iff_existsUnique_dispCond3 {α β δ ℓ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ z₁ z₂ : ℂ) :
    dispCond2 α β δ ℓ μ z₁ z₂ ↔ ∃! z : ℂ, dispCond3 α β δ ℓ μ z₁ z₂ z := by
  constructor
  · intro h2
    obtain ⟨z, hz⟩ := dispCond3_of_dispCond2 hα hβ hcop hδ h2
    exact ⟨z, hz, fun w hw ↦ dispCond3_unique hcop hw hz⟩
  · rintro ⟨z, hz, -⟩
    exact dispCond2_of_dispCond3 hβ hδ hz

/-- Existence characterization of the second dispersion condition by the third form. -/
theorem dispCond2_iff_exists_dispCond3 {α β δ ℓ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ z₁ z₂ : ℂ) :
    dispCond2 α β δ ℓ μ z₁ z₂ ↔ ∃ z : ℂ, dispCond3 α β δ ℓ μ z₁ z₂ z := by
  rw [dispCond2_iff_existsUnique_dispCond3 hα hβ hcop hδ]
  exact ⟨fun ⟨z, hz, _⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz, fun w hw ↦ dispCond3_unique hcop hw hz⟩⟩

end DispersionSystems

section ShiftSymmetry

/-- Shifting `(z, η)` by `(χ(j / β), χ(-j * α / β))` preserves `z ^ β`, `η⁻¹ * (z⁻¹) ^ α`,
and the dispersion expression `z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α`. -/
theorem dispCond3_shift_invariant (α β : ℕ) (hβ : 0 < β) (η z : ℂ) (j : ℤ) :
    let z' := chi ((j : ℝ) / β) * z
    let η' := chi (-(j : ℝ) * α / β) * η
    z' ^ β = z ^ β ∧
      η'⁻¹ * (z'⁻¹) ^ α = η⁻¹ * (z⁻¹) ^ α ∧
      z' ^ β + (z'⁻¹) ^ β + η' * z' ^ α + η'⁻¹ * (z'⁻¹) ^ α =
        z ^ β + (z⁻¹) ^ β + η * z ^ α + η⁻¹ * (z⁻¹) ^ α := by
  dsimp only
  have hβr : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hchiβ : chi ((j : ℝ) / β) ^ β = 1 := by
    rw [chi_pow, mul_div_cancel₀ _ hβr, chi_int]
  have hzβ : (chi ((j : ℝ) / β) * z) ^ β = z ^ β := by
    rw [mul_pow, hchiβ, one_mul]
  have htwist : chi (-(j : ℝ) * α / β) * chi ((j : ℝ) / β) ^ α = 1 := by
    rw [chi_pow, ← chi_add]
    have hzero : -(j : ℝ) * α / β + α * ((j : ℝ) / β) = 0 := by ring
    rw [hzero, chi_zero]
  have htwist_inv :
      (chi (-(j : ℝ) * α / β))⁻¹ * (chi ((j : ℝ) / β))⁻¹ ^ α = 1 := by
    rw [inv_pow, ← mul_inv, htwist, inv_one]
  have hterm1 :
      (chi (-(j : ℝ) * α / β) * η)⁻¹ * ((chi ((j : ℝ) / β) * z)⁻¹) ^ α =
        η⁻¹ * (z⁻¹) ^ α := by
    rw [mul_inv, mul_inv, mul_pow]
    calc
      (chi (-(j : ℝ) * α / β))⁻¹ * η⁻¹ * ((chi ((j : ℝ) / β))⁻¹ ^ α * (z⁻¹) ^ α)
          = ((chi (-(j : ℝ) * α / β))⁻¹ * (chi ((j : ℝ) / β))⁻¹ ^ α) *
              (η⁻¹ * (z⁻¹) ^ α) := by ring
      _ = η⁻¹ * (z⁻¹) ^ α := by rw [htwist_inv, one_mul]
  have hterm2 :
      (chi (-(j : ℝ) * α / β) * η) * (chi ((j : ℝ) / β) * z) ^ α = η * z ^ α := by
    rw [mul_pow]
    calc
      chi (-(j : ℝ) * α / β) * η * (chi ((j : ℝ) / β) ^ α * z ^ α)
          = (chi (-(j : ℝ) * α / β) * chi ((j : ℝ) / β) ^ α) * (η * z ^ α) := by ring
      _ = η * z ^ α := by rw [htwist, one_mul]
  have hzβ_inv : ((chi ((j : ℝ) / β) * z)⁻¹) ^ β = (z⁻¹) ^ β := by
    rw [inv_pow, hzβ, ← inv_pow]
  refine ⟨hzβ, hterm1, ?_⟩
  rw [hzβ, hzβ_inv, hterm2, hterm1]

/-- The multiplicative automorphism `ζ ↦ ζ ^ (-α : ℤ)` on `rootsOfUnity β ℂ`. -/
noncomputable def rootsOfUnityTwistEquiv (α β : ℕ) (hcop : Nat.Coprime α β) :
    rootsOfUnity β ℂ ≃* rootsOfUnity β ℂ where
  toFun ζ := ζ ^ (-(α : ℤ))
  invFun ζ := ζ ^ (-Nat.gcdA α β)
  left_inv ζ := by
    dsimp only
    have hbez : (1 : ℤ) = (α : ℤ) * Nat.gcdA α β + (β : ℤ) * Nat.gcdB α β := by
      simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab α β
    have hζβ : ζ ^ (β : ℤ) = 1 := by
      rw [zpow_natCast]
      apply Subtype.ext
      exact (mem_rootsOfUnity β (ζ : ℂˣ)).mp ζ.2
    rw [← zpow_mul]
    have hexp : -(α : ℤ) * -Nat.gcdA α β = 1 - (β : ℤ) * Nat.gcdB α β := by
      linear_combination -hbez
    rw [hexp, zpow_sub, zpow_one, zpow_mul, hζβ, one_zpow, inv_one, mul_one]
  right_inv ζ := by
    dsimp only
    have hbez : (1 : ℤ) = (α : ℤ) * Nat.gcdA α β + (β : ℤ) * Nat.gcdB α β := by
      simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.gcd_eq_gcd_ab α β
    have hζβ : ζ ^ (β : ℤ) = 1 := by
      rw [zpow_natCast]
      apply Subtype.ext
      exact (mem_rootsOfUnity β (ζ : ℂˣ)).mp ζ.2
    rw [← zpow_mul]
    have hexp : -Nat.gcdA α β * -(α : ℤ) = 1 - (β : ℤ) * Nat.gcdB α β := by
      linear_combination -hbez
    rw [hexp, zpow_sub, zpow_one, zpow_mul, hζβ, one_zpow, inv_one, mul_one]
  map_mul' ζ₁ ζ₂ := mul_zpow ζ₁ ζ₂ (-(α : ℤ))

/-- Applied formula for `rootsOfUnityTwistEquiv`. -/
@[simp]
theorem rootsOfUnityTwistEquiv_apply (α β : ℕ) (hcop : Nat.Coprime α β)
    (ζ : rootsOfUnity β ℂ) :
    rootsOfUnityTwistEquiv α β hcop ζ = ζ ^ (-(α : ℤ)) := by
  rfl

/-- Applied formula for the inverse of `rootsOfUnityTwistEquiv`. -/
@[simp]
theorem rootsOfUnityTwistEquiv_symm_apply (α β : ℕ) (hcop : Nat.Coprime α β)
    (ζ : rootsOfUnity β ℂ) :
    (rootsOfUnityTwistEquiv α β hcop).symm ζ = ζ ^ (-Nat.gcdA α β) := by
  rfl

/-- Coercion of the standard additive character on `ZMod β` to `ℂ` agrees with `chi (j / β)`. -/
theorem rootsOfUnityCircleEquiv_rootsOfUnityAddChar_coe (β : ℕ) [NeZero β] (j : ℤ) :
    ((rootsOfUnityCircleEquiv β (ZMod.rootsOfUnityAddChar β (j : ZMod β))).val : ℂ) =
      chi ((j : ℝ) / β) := by
  rw [rootsOfUnityCircleEquiv_apply, ZMod.rootsOfUnityAddChar_val, ZMod.toCircle_intCast,
    chi_apply]
  congr 1
  push_cast
  ring

/-- Action of `rootsOfUnityTwistEquiv` on the generator `χ(j / β)` yields `χ(-j * α / β)`. -/
theorem rootsOfUnityTwistEquiv_apply_rootsOfUnityAddChar (α β : ℕ) [NeZero β]
    (hcop : Nat.Coprime α β) (j : ℤ) :
    ((rootsOfUnityTwistEquiv α β hcop
      (rootsOfUnityCircleEquiv β (ZMod.rootsOfUnityAddChar β (j : ZMod β)))).val : ℂ) =
      chi (-(j : ℝ) * α / β) := by
  rw [rootsOfUnityTwistEquiv_apply, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val,
    rootsOfUnityCircleEquiv_rootsOfUnityAddChar_coe, chi_zpow]
  congr 1
  push_cast
  ring

end ShiftSymmetry

section BranchDecomposition

/-- The full solution set of `dispCond1` decomposes as the union over `ℓ : Fin δ` of the
branches `dispersionBranch α β δ μ ℓ.1`. -/
theorem dispCond1_set_eq_iUnion {α β δ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ : ℂ) :
    {p : ℂ × ℂ | dispCond1 α β δ μ p.1 p.2} = ⋃ ℓ : Fin δ, dispersionBranch α β δ μ ℓ.1 := by
  ext ⟨z₁, z₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_dispersionBranch]
  rw [dispCond1_iff_exists_dispCond2 hδ]
  refine exists_congr fun ℓ ↦ ?_
  exact dispCond2_iff_exists_dispCond3 hα hβ hcop hδ μ z₁ z₂

/-- Each Floquet branch `dispersionBranch α β δ μ ℓ` coincides with the solution set of
`dispCond2 α β δ ℓ μ`. -/
theorem dispersionBranch_eq_setOf_dispCond2 {α β δ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ : ℂ) (ℓ : ℕ) :
    dispersionBranch α β δ μ ℓ = {p : ℂ × ℂ | dispCond2 α β δ ℓ μ p.1 p.2} := by
  ext ⟨z₁, z₂⟩
  rw [mem_dispersionBranch, ← dispCond2_iff_exists_dispCond3 hα hβ hcop hδ]
  rfl

/-- Distinct branches `dispersionBranch α β δ μ ℓ.1` for `ℓ : Fin δ` are pairwise disjoint. -/
theorem dispersionBranch_pairwiseDisjoint {α β δ : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hcop : Nat.Coprime α β) (hδ : 0 < δ) (μ : ℂ) :
    Pairwise fun ℓ k : Fin δ ↦
      Disjoint (dispersionBranch α β δ μ ℓ.1) (dispersionBranch α β δ μ k.1) := by
  intro ℓ k hne
  rw [Set.disjoint_left]
  rintro ⟨z₁, z₂⟩ hpℓ hpk
  rw [mem_dispersionBranch] at hpℓ hpk
  have h2ℓ : dispCond2 α β δ ℓ.1 μ z₁ z₂ :=
    (dispCond2_iff_exists_dispCond3 hα hβ hcop hδ μ z₁ z₂).mpr hpℓ
  have h2k : dispCond2 α β δ k.1 μ z₁ z₂ :=
    (dispCond2_iff_exists_dispCond3 hα hβ hcop hδ μ z₁ z₂).mpr hpk
  rcases h2ℓ with ⟨_, _, _, heqℓ⟩
  rcases h2k with ⟨_, _, _, heqk⟩
  have hchi_eq : chi ((ℓ : ℝ) / δ) = chi ((k : ℝ) / δ) := heqℓ.symm.trans heqk
  have hchi1 : chi (((k : ℝ) - (ℓ : ℝ)) / δ) = 1 := by
    have hsub : ((k : ℝ) - (ℓ : ℝ)) / δ = (k : ℝ) / δ - (ℓ : ℝ) / δ := sub_div _ _ _
    rw [hsub, chi_sub, hchi_eq, div_self (chi_ne_zero _)]
  obtain ⟨m, hm⟩ := (chi_eq_one_iff _).mp hchi1
  have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr hδ
  have hk_lt : (k : ℝ) < δ := Nat.cast_lt.mpr k.2
  have hℓ_lt : (ℓ : ℝ) < δ := Nat.cast_lt.mpr ℓ.2
  have hm_bounds : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
    rw [← hm, lt_div_iff₀ hδpos, div_lt_one hδpos]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.1, Nat.cast_nonneg (α := ℝ) ℓ.1]
  have hm0 : m = 0 := by
    have hm_int : (-1 : ℤ) < m ∧ m < 1 :=
      ⟨by exact_mod_cast hm_bounds.1, by exact_mod_cast hm_bounds.2⟩
    omega
  rw [hm0, Int.cast_zero, div_eq_zero_iff] at hm
  have hklR : (k : ℝ) = (ℓ : ℝ) := sub_eq_zero.mp (hm.resolve_right hδpos.ne')
  have hkl : k.1 = ℓ.1 := Nat.cast_injective hklR
  exact hne (Fin.ext hkl.symm)

/-- Unconditional concrete non-vacuity witness for the Floquet dispersion system with coprime
positive parameters `α = 2, β = 3, δ = 2` and `(μ, z₁, z₂) = (0, 1, 1)`. -/
theorem dispCond1_nonvacuity :
    ∃ (α β δ : ℕ) (μ z₁ z₂ : ℂ),
      0 < α ∧ 0 < β ∧ Nat.Coprime α β ∧ 0 < δ ∧ dispCond1 α β δ μ z₁ z₂ := by
  refine ⟨2, 3, 2, 0, 1, 1, by omega, by omega, by decide, by omega, ?_⟩
  rw [dispCond1_iff]
  refine ⟨one_ne_zero, one_ne_zero, by norm_num, ?_⟩
  rw [Complex.cos_zero]
  norm_num

end BranchDecomposition

end Papers.arxiv_1601_05029
