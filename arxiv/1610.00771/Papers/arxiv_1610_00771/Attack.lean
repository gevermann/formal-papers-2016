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

public import Papers.arxiv_1610_00771.Protocol
import CslibFrontier.Probability.JohnsonLindenstrauss
import CslibFrontier.Foundations.Quantum.Clifford
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar

/-!
# Section 3.3: Low-Dimension Attack (Lemma 3.3)

Formalizes Section 3.3 of Chao–Reichardt–Sutherland–Vidick
(`arXiv:1610.00771`): the Johnson–Lindenstrauss and Clifford-algebra construction of `n`
overlapping qubits in dimension `2^{O(log n / ε²)}` (citing CRSV16 Theorem 3.1), Naimark
dilation of sequential two-reflection measurements into exact four-outcome projective
measurements, and **Lemma 3.3** (L670–672), proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1610_00771.seqProjMeas`: exact 4-outcome projective Naimark dilation of two
  sequential reflection measurements on `(Bool × Bool) × ι₀`.

## Main results

* `Papers.arxiv_1610_00771.exists_overlapping_qubits`: `n` pairs of anticommuting reflections
  `(X_i, Z_i)` on `k = O(log n / η²)` qubits with `‖[P_i, Q_j] v‖ ≤ 24 η ‖v‖` (CRSV16 Thm 3.1).
* `Papers.arxiv_1610_00771.attack_low_dimension_strategy`: **Lemma 3.3** (L670–672): for every
  `n ≥ 2` and `ε > 0`, there is a `k`-qubit strategy with `k ≤ 5000 log n / ε²` accepted with
  probability at least `ω_opt - ε`.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped BigOperators Kronecker

/-! ### Clifford observable anticommutation and Johnson–Lindenstrauss overlapping qubits -/

private theorem cliffordObservable_add {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    cliffordObservable (u + v) = cliffordObservable u + cliffordObservable v := by
  simp only [cliffordObservable, PiLp.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]

private theorem cliffordObservable_anticommute {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    anticommutator (cliffordObservable u) (cliffordObservable v) =
      ((2 * inner ℝ u v : ℝ) : ℂ) • 1 := by
  let I : Matrix (Fin ((m + 1) / 2) → Bool) (Fin ((m + 1) / 2) → Bool) ℂ := 1
  have h1 := cliffordObservable_mul_self_eq_norm_sq (u + v)
  have hu := cliffordObservable_mul_self_eq_norm_sq u
  have hv := cliffordObservable_mul_self_eq_norm_sq v
  rw [cliffordObservable_add, add_mul, mul_add, mul_add, hu, hv, norm_add_sq_real] at h1
  have hcast : (((‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 : ℝ) : ℂ) • I) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) • I + ((‖v‖ ^ 2 : ℝ) : ℂ) • I + ((2 * inner ℝ u v : ℝ) : ℂ) • I := by
    simp only [Complex.ofReal_add, add_smul]; abel
  change _ = (((‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 : ℝ) : ℂ) • I) at h1
  rw [hcast] at h1
  rw [anticommutator_eq]
  have h2 : (((‖u‖ ^ 2 : ℝ) : ℂ) • I +
      cliffordObservable u * cliffordObservable v) +
      (cliffordObservable v * cliffordObservable u + ((‖v‖ ^ 2 : ℝ) : ℂ) • I) =
      (((‖u‖ ^ 2 : ℝ) : ℂ) • I + ((‖v‖ ^ 2 : ℝ) : ℂ) • I) +
        (cliffordObservable u * cliffordObservable v +
          cliffordObservable v * cliffordObservable u) := by abel
  rw [h2] at h1
  exact add_left_cancel h1

private theorem cliffordObservable_mul_swap_of_inner_zero {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin m)} (h : inner ℝ u v = 0) :
    cliffordObservable v * cliffordObservable u =
      -(cliffordObservable u * cliffordObservable v) := by
  have ha := cliffordObservable_anticommute u v
  rw [h, mul_zero, Complex.ofReal_zero, zero_smul, anticommutator_eq] at ha
  exact eq_neg_of_add_eq_zero_right ha

private theorem cliffordObservable_isReflection {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) :
    IsReflection (cliffordObservable u) :=
  IsReflection.of_parts (isHermitian_cliffordObservable u) (cliffordObservable_mul_self hu)

private theorem exists_nearly_orthogonal_unit_vectors {n : ℕ} (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 < η) (hη_half : η ≤ 1 / 2) :
    ∃ (m : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin m)),
      (m : ℝ) ≤ 48 / η ^ 2 * Real.log (n : ℝ) + 2 ∧
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → |inner ℝ (u i) (u j)| ≤ 4 * η) := by
  let m : ℕ := Nat.ceil (24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) + 1
  have hm_ge : 24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    have h1 : 24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤
        (Nat.ceil (24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) : ℝ) ≤ (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    exact le_trans h1 h2
  have hm_le : (m : ℝ) ≤ 48 / η ^ 2 * Real.log (n : ℝ) + 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      apply Real.log_nonneg; norm_cast; omega
    have hceil : (Nat.ceil (24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) : ℝ) <
        24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn_sq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by push_cast; nlinarith
    have hlog2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hn_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hcoeff : 0 ≤ 24 / η ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2 hcoeff
    have h48 : 24 / η ^ 2 * (2 * Real.log (n : ℝ)) = 48 / η ^ 2 * Real.log (n : ℝ) := by ring
    change ((Nat.ceil (24 / η ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  let p : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k =>
    if h : k.1 < n then EuclideanSpace.single ⟨k.1, h⟩ (1 : ℝ) else 0
  obtain ⟨f, hf⟩ := exists_linearMap_forall_norm_sq_mem_Icc p (k := m) (ε := η)
    hη (by linarith) hm_ge
  let v (i : Fin n) : EuclideanSpace ℝ (Fin m) := f (p ⟨i.1, by omega⟩)
  have hp_last : p ⟨n, by omega⟩ = 0 := by simp [p]
  have hp_single (i : Fin n) : p ⟨i.1, by omega⟩ = EuclideanSpace.single i (1 : ℝ) := by
    simp [p, i.isLt]
  have hnorm_single (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hv_sq (i : Fin n) : 1 - η ≤ ‖v i‖ ^ 2 ∧ ‖v i‖ ^ 2 ≤ 1 + η := by
    have h := hf ⟨i.1, by omega⟩ ⟨n, by omega⟩
    rw [hp_last, map_zero, sub_zero, sub_zero, hp_single,
      hnorm_single, one_pow, mul_one, mul_one] at h
    simpa [v, hp_single, Set.mem_Icc] using h
  have hv_pos (i : Fin n) : 0 < ‖v i‖ := by
    have hsq : 1 / 2 ≤ ‖v i‖ ^ 2 := by linarith [(hv_sq i).1]
    have hne : ‖v i‖ ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hsq; linarith
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hv_diff_sq {i j : Fin n} (hij : i ≠ j) :
      2 * (1 - η) ≤ ‖v i - v j‖ ^ 2 ∧ ‖v i - v j‖ ^ 2 ≤ 2 * (1 + η) := by
    have h := hf ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    have hinner0 :
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [EuclideanSpace.single, hij]
      · simp [EuclideanSpace.single, hk]
    have hnorm2 : ‖p ⟨i.1, by omega⟩ - p ⟨j.1, by omega⟩‖ ^ 2 = 2 := by
      rw [hp_single, hp_single, norm_sub_sq_real, hnorm_single, hnorm_single, hinner0]
      norm_num
    rw [hnorm2] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let u (i : Fin n) : EuclideanSpace ℝ (Fin m) := (‖v i‖)⁻¹ • v i
  refine ⟨m, u, hm_le, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hv_pos i).ne']
  · intro i j hij
    have h2inner : 2 * inner ℝ (v i) (v j) = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - ‖v i - v j‖ ^ 2 := by
      linarith [norm_sub_sq_real (v i) (v j)]
    have habs_v : |inner ℝ (v i) (v j)| ≤ 2 * η := by
      rw [abs_le]
      constructor <;> linarith [(hv_sq i).1, (hv_sq i).2, (hv_sq j).1, (hv_sq j).2,
        (hv_diff_sq hij).1, (hv_diff_sq hij).2]
    have hinner_u : inner ℝ (u i) (u j) = (‖v i‖ * ‖v j‖)⁻¹ * inner ℝ (v i) (v j) := by
      simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hprod_ge : 1 / 2 ≤ ‖v i‖ * ‖v j‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (‖v i‖ * ‖v j‖) ^ 2 := by
        rw [mul_pow]
        nlinarith [(hv_sq i).1, (hv_sq j).1]
      exact le_of_sq_le_sq hsq (by positivity)
    rw [hinner_u, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc (‖v i‖ * ‖v j‖)⁻¹ * |inner ℝ (v i) (v j)|
        ≤ (1 / 2 : ℝ)⁻¹ * (2 * η) := by
          gcongr
      _ = 4 * η := by ring

private noncomputable def embBlock {m : ℕ} (t : Fin 3) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (3 * m)) :=
  WithLp.toLp 2 fun r =>
    if h : t.1 * m ≤ r.1 ∧ r.1 < (t.1 + 1) * m then
      x.ofLp ⟨r.1 - t.1 * m, by have : (t.1 + 1) * m = t.1 * m + m := (by ring); omega⟩
    else 0

private theorem inner_embBlock_same {m : ℕ} (t : Fin 3) (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (embBlock t x) (embBlock t y) = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp_rw [Pi.star_apply]
  let f : Fin m → Fin (3 * m) := fun k =>
    ⟨t.1 * m + k.1, by have := t.isLt; have := k.isLt; nlinarith⟩
  have hf_inj : Function.Injective f := fun a b h => by
    have hval : t.1 * m + a.1 = t.1 * m + b.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hsupp : ∀ r ∈ (Finset.univ : Finset (Fin (3 * m))), r ∉ Finset.univ.image f →
      (embBlock t y).ofLp r * star ((embBlock t x).ofLp r) = 0 := by
    intro r _ hr
    by_cases h : t.1 * m ≤ r.1 ∧ r.1 < (t.1 + 1) * m
    · exfalso; apply hr
      exact Finset.mem_image.mpr
        ⟨⟨r.1 - t.1 * m, by have : (t.1 + 1) * m = t.1 * m + m := (by ring); omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp only [f]; omega)⟩
    · simp [embBlock, h]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hsupp,
    Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt : t.1 * m ≤ (f k).1 ∧ (f k).1 < (t.1 + 1) * m := by
    dsimp only [f]; have := k.isLt; have : (t.1 + 1) * m = t.1 * m + m := (by ring); omega
  have hsub : (⟨(f k).1 - t.1 * m, by
      have : (t.1 + 1) * m = t.1 * m + m := (by ring); omega⟩ : Fin m) = k :=
    Fin.ext (by dsimp only [f]; omega)
  simp [embBlock, hlt, hsub]

private theorem inner_embBlock_ne {m : ℕ} {t s : Fin 3} (hts : t ≠ s)
    (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (embBlock t x) (embBlock s y) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : t.1 * m ≤ r.1 ∧ r.1 < (t.1 + 1) * m
  · have h2 : ¬ (s.1 * m ≤ r.1 ∧ r.1 < (s.1 + 1) * m) := by
      intro h2
      have hne : t.1 ≠ s.1 := fun heq => hts (Fin.ext heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (t.1 + 1) * m ≤ s.1 * m := Nat.mul_le_mul_right m hlt
        omega
      · have : (s.1 + 1) * m ≤ t.1 * m := Nat.mul_le_mul_right m hgt
        omega
    simp [embBlock, h2]
  · simp [embBlock, h1]

private theorem norm_embBlock {m : ℕ} (t : Fin 3) (x : EuclideanSpace ℝ (Fin m)) :
    ‖embBlock t x‖ = ‖x‖ := by
  have hsq : ‖embBlock t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embBlock_same]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **CRSV16 Theorem 3.1** (cited in Section 3.3, L675):
for `n ≥ 2` and `0 < η ≤ 1/8`, there exist `k₀ ≤ 72 / η² * log n + 4` qubits and `n` pairs of
anticommuting reflections `(X_i, Z_i)` on `ℂ^{2^{k₀}}` whose Hadamard combinations
`H_i^b = (1/√2)(Z_i + (-1)^b X_i)` and their transposes satisfy
`‖[H_i^b, H_j^c] v‖ ≤ 32 η ‖v‖` and `‖[(H_i^b)ᵀ, (H_j^c)ᵀ] v‖ ≤ 32 η ‖v‖` for all `i ≠ j`
and every vector `v`. -/
theorem exists_overlapping_qubits {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∃ (k₀ : ℕ) (Z X : Fin n → Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ),
      (k₀ : ℝ) ≤ 72 / η ^ 2 * Real.log (n : ℝ) + 4 ∧
      (∀ i, IsReflection (Z i) ∧ IsReflection (X i) ∧ anticommutator (X i) (Z i) = 0) ∧
      (∀ i j, i ≠ j → ∀ (v : EuclideanSpace ℂ (Fin k₀ → Bool)),
        ‖applyOp (commutator (Z i) (Z j)) v‖ ≤ 24 * η * ‖v‖ ∧
        ‖applyOp (commutator (X i) (X j)) v‖ ≤ 24 * η * ‖v‖ ∧
        ‖applyOp (commutator (Z i) (X j)) v‖ ≤ 8 * η * ‖v‖ ∧
        ‖applyOp (commutator (X i) (Z j)) v‖ ≤ 8 * η * ‖v‖ ∧
        ‖applyOp (commutator (Z i)ᵀ (Z j)ᵀ) v‖ ≤ 24 * η * ‖v‖ ∧
        ‖applyOp (commutator (X i)ᵀ (X j)ᵀ) v‖ ≤ 24 * η * ‖v‖ ∧
        ‖applyOp (commutator (Z i)ᵀ (X j)ᵀ) v‖ ≤ 8 * η * ‖v‖ ∧
        ‖applyOp (commutator (X i)ᵀ (Z j)ᵀ) v‖ ≤ 8 * η * ‖v‖) := by
  obtain ⟨m, u, hm_le, hu_norm, hu_inner⟩ :=
    exists_nearly_orthogonal_unit_vectors hn hη (by linarith)
  let k₀ : ℕ := (3 * m + 1) / 2
  have hk₀_le : (k₀ : ℝ) ≤ 72 / η ^ 2 * Real.log (n : ℝ) + 4 := by
    have hdiv : (k₀ : ℝ) ≤ (3 * (m : ℝ) + 1) / 2 := by
      have : 2 * k₀ ≤ 3 * m + 1 := Nat.mul_div_le (3 * m + 1) 2
      have hcast : (2 * k₀ : ℝ) ≤ (3 * m + 1 : ℝ) := by exact_mod_cast this
      linarith
    have h72 : (3 * (48 / η ^ 2 * Real.log (n : ℝ) + 2) + 1) / 2 =
        72 / η ^ 2 * Real.log (n : ℝ) + 7 / 2 := by ring
    linarith
  let a (i : Fin n) := embBlock 0 (u i)
  let b (i : Fin n) := embBlock 1 (u i)
  let c (i : Fin n) := embBlock 2 (u i)
  let A (i : Fin n) : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ := cliffordObservable (a i)
  let B (i : Fin n) : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ := cliffordObservable (b i)
  let C (i : Fin n) : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ := cliffordObservable (c i)
  have hA_refl (i : Fin n) : IsReflection (A i) :=
    cliffordObservable_isReflection (by rw [norm_embBlock, hu_norm i])
  have hB_refl (i : Fin n) : IsReflection (B i) :=
    cliffordObservable_isReflection (by rw [norm_embBlock, hu_norm i])
  have hC_refl (i : Fin n) : IsReflection (C i) :=
    cliffordObservable_isReflection (by rw [norm_embBlock, hu_norm i])
  have hBA (i j : Fin n) : B j * A i = -(A i * B j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  have hAB (i j : Fin n) : A j * B i = -(B i * A j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  have hCB (i j : Fin n) : C j * B i = -(B i * C j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  have hBC (i j : Fin n) : B j * C i = -(C i * B j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  have hCA (i j : Fin n) : C j * A i = -(A i * C j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  have hAC (i j : Fin n) : A j * C i = -(C i * A j) :=
    cliffordObservable_mul_swap_of_inner_zero (inner_embBlock_ne (by decide) _ _)
  let Z (i : Fin n) : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ := Complex.I • (A i * B i)
  let X (i : Fin n) : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ := Complex.I • (B i * C i)
  have hpair_refl {P Q : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ}
      (hP : IsReflection P) (hQ : IsReflection Q) (hQP : Q * P = -(P * Q)) :
      IsReflection (Complex.I • (P * Q)) := by
    refine IsReflection.of_parts ?_ ?_
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, hP.conjTranspose_eq,
        hQ.conjTranspose_eq, hQP, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      calc -(P * Q * (P * Q)) = -(P * (Q * P) * Q) := by simp only [Matrix.mul_assoc]
        _ = P * P * (Q * Q) := by
            rw [hQP, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hP.mul_self, hQ.mul_self, Matrix.mul_one]
  refine ⟨k₀, Z, X, hk₀_le, ?_, ?_⟩
  · intro i
    refine ⟨hpair_refl (hA_refl i) (hB_refl i) (hBA i i),
      hpair_refl (hB_refl i) (hC_refl i) (hCB i i), ?_⟩
    rw [anticommutator_eq]
    have hXZ : X i * Z i = A i * C i := by
      simp only [X, Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      calc -(B i * C i * (A i * B i))
          = -(B i * (C i * A i) * B i) := by simp only [Matrix.mul_assoc]
        _ = (B i * A i) * (C i * B i) := by
            rw [hCA, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
        _ = (A i * B i) * (B i * C i) := by
            rw [hBA, hCB, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = A i * (B i * B i) * C i := by simp only [Matrix.mul_assoc]
        _ = A i * C i := by rw [(hB_refl i).mul_self, Matrix.mul_one]
    have hZX : Z i * X i = -(A i * C i) := by
      simp only [X, Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      calc -(A i * B i * (B i * C i))
          = -(A i * (B i * B i) * C i) := by simp only [Matrix.mul_assoc]
        _ = -(A i * C i) := by rw [(hB_refl i).mul_self, Matrix.mul_one]
    rw [hXZ, hZX, add_neg_cancel]
  · intro i j hij v
    set α : ℝ := inner ℝ (u i) (u j)
    have hα : |α| ≤ 4 * η := hu_inner i j hij
    have hα_half : 2 * |α| ≤ 1 := by linarith
    have hAA_anti : A j * A i = ((2 * α : ℝ) : ℂ) • 1 - A i * A j := by
      have h := cliffordObservable_anticommute (a i) (a j)
      rw [inner_embBlock_same, anticommutator_eq] at h
      exact eq_sub_of_add_eq' h
    have hBB_anti : B j * B i = ((2 * α : ℝ) : ℂ) • 1 - B i * B j := by
      have h := cliffordObservable_anticommute (b i) (b j)
      rw [inner_embBlock_same, anticommutator_eq] at h
      exact eq_sub_of_add_eq' h
    have hCC_anti : C j * C i = ((2 * α : ℝ) : ℂ) • 1 - C i * C j := by
      have h := cliffordObservable_anticommute (c i) (c j)
      rw [inner_embBlock_same, anticommutator_eq] at h
      exact eq_sub_of_add_eq' h
    -- Explicit algebraic formulas for all 4 commutators
    have hcomm_ZZ : commutator (Z i) (Z j) =
        ((2 * α : ℝ) : ℂ) • (A i * A j + B i * B j - ((2 * α : ℝ) : ℂ) • 1) := by
      have hZiZj : Z i * Z j = A i * A j * (B i * B j) := by
        simp only [Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(A i * B i * (A j * B j))
            = -(A i * (B i * A j) * B j) := by simp only [Matrix.mul_assoc]
          _ = A i * A j * (B i * B j) := by
              rw [hBA, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
      have hZjZi : Z j * Z i = A j * A i * (B j * B i) := by
        simp only [Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(A j * B j * (A i * B i))
            = -(A j * (B j * A i) * B i) := by simp only [Matrix.mul_assoc]
          _ = A j * A i * (B j * B i) := by
              rw [hBA, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
      rw [commutator_eq, hZiZj, hZjZi, hAA_anti, hBB_anti]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_sub]
      abel
    have hcomm_XX : commutator (X i) (X j) =
        ((2 * α : ℝ) : ℂ) • (B i * B j + C i * C j - ((2 * α : ℝ) : ℂ) • 1) := by
      have hXiXj : X i * X j = B i * B j * (C i * C j) := by
        simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(B i * C i * (B j * C j))
            = -(B i * (C i * B j) * C j) := by simp only [Matrix.mul_assoc]
          _ = B i * B j * (C i * C j) := by
              rw [hCB, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
      have hXjXi : X j * X i = B j * B i * (C j * C i) := by
        simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(B j * C j * (B i * C i))
            = -(B j * (C j * B i) * C i) := by simp only [Matrix.mul_assoc]
          _ = B j * B i * (C j * C i) := by
              rw [hCB, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
      rw [commutator_eq, hXiXj, hXjXi, hBB_anti, hCC_anti]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_sub]
      abel
    have hcomm_ZX : commutator (Z i) (X j) = -(((2 * α : ℝ) : ℂ) • (A i * C j)) := by
      have hZiXj : Z i * X j = -(A i * (B i * B j) * C j) := by
        simp only [Z, X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
          Matrix.mul_assoc]
      have hXjZi : X j * Z i = A i * (B j * B i) * C j := by
        simp only [Z, X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(B j * C j * (A i * B i))
            = -(B j * (C j * A i) * B i) := by simp only [Matrix.mul_assoc]
          _ = (B j * A i) * (C j * B i) := by
              rw [hCA, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
          _ = (A i * B j) * (B i * C j) := by
              rw [hBA, hCB, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          _ = A i * (B j * B i) * C j := by simp only [Matrix.mul_assoc]
      rw [commutator_eq, hZiXj, hXjZi, hBB_anti, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
      abel
    have hcomm_XZ : commutator (X i) (Z j) = ((2 * α : ℝ) : ℂ) • (A j * C i) := by
      have hXiZj : X i * Z j = A j * (B i * B j) * C i := by
        simp only [Z, X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        calc -(B i * C i * (A j * B j))
            = -(B i * (C i * A j) * B j) := by simp only [Matrix.mul_assoc]
          _ = (B i * A j) * (C i * B j) := by
              rw [hCA, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]
          _ = (A j * B i) * (B j * C i) := by
              rw [hBA, hCB, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          _ = A j * (B i * B j) * C i := by simp only [Matrix.mul_assoc]
      have hZjXi : Z j * X i = -(A j * (B j * B i) * C i) := by
        simp only [Z, X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
          Matrix.mul_assoc]
      rw [commutator_eq, hXiZj, hZjXi, hBB_anti, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
      abel
    have hbound3 {P₁ P₂ Q₁ Q₂ : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ}
        (hP₁ : IsReflection P₁) (hP₂ : IsReflection P₂)
        (hQ₁ : IsReflection Q₁) (hQ₂ : IsReflection Q₂) :
        ‖applyOp (((2 * α : ℝ) : ℂ) • (P₁ * P₂ + Q₁ * Q₂ - ((2 * α : ℝ) : ℂ) • 1)) v‖ ≤
          24 * η * ‖v‖ := by
      rw [applyOp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg zero_le_two]
      have hinner : ‖applyOp (P₁ * P₂ + Q₁ * Q₂ - ((2 * α : ℝ) : ℂ) • 1) v‖ ≤ 3 * ‖v‖ := by
        rw [applyOp_sub, applyOp_add, applyOp_smul, applyOp_one, applyOp_mul, applyOp_mul]
        have h1 : ‖applyOp P₁ (applyOp P₂ v)‖ = ‖v‖ := by
          rw [norm_applyOp_reflection hP₁, norm_applyOp_reflection hP₂]
        have h2 : ‖applyOp Q₁ (applyOp Q₂ v)‖ = ‖v‖ := by
          rw [norm_applyOp_reflection hQ₁, norm_applyOp_reflection hQ₂]
        have h3 : ‖((2 * α : ℝ) : ℂ) • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
          nlinarith [norm_nonneg v]
        have htri := le_trans
          (norm_sub_le (applyOp P₁ (applyOp P₂ v) + applyOp Q₁ (applyOp Q₂ v))
            (((2 * α : ℝ) : ℂ) • v))
          (add_le_add (norm_add_le (applyOp P₁ (applyOp P₂ v)) (applyOp Q₁ (applyOp Q₂ v))) le_rfl)
        linarith
      nlinarith [norm_nonneg v, abs_nonneg α]
    have hbound1 {P Q : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ}
        (hP : IsReflection P) (hQ : IsReflection Q) :
        ‖applyOp (((2 * α : ℝ) : ℂ) • (P * Q)) v‖ ≤ 8 * η * ‖v‖ := by
      rw [applyOp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg zero_le_two, applyOp_mul, norm_applyOp_reflection hP,
        norm_applyOp_reflection hQ]
      nlinarith [norm_nonneg v]
    have hcomm_T (M N : Matrix (Fin k₀ → Bool) (Fin k₀ → Bool) ℂ) :
        commutator Mᵀ Nᵀ = -(commutator M N)ᵀ := by
      rw [commutator_eq, commutator_eq, transpose_sub, transpose_mul, transpose_mul, neg_sub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcomm_ZZ]; exact hbound3 (hA_refl i) (hA_refl j) (hB_refl i) (hB_refl j)
    · rw [hcomm_XX]; exact hbound3 (hB_refl i) (hB_refl j) (hC_refl i) (hC_refl j)
    · rw [hcomm_ZX, applyOp_neg, norm_neg]; exact hbound1 (hA_refl i) (hC_refl j)
    · rw [hcomm_XZ]; exact hbound1 (hA_refl j) (hC_refl i)
    · rw [hcomm_T, hcomm_ZZ, transpose_smul, transpose_sub, transpose_add, transpose_mul,
        transpose_mul, transpose_smul, transpose_one, applyOp_neg, norm_neg]
      exact hbound3 (hA_refl j).transpose (hA_refl i).transpose
        (hB_refl j).transpose (hB_refl i).transpose
    · rw [hcomm_T, hcomm_XX, transpose_smul, transpose_sub, transpose_add, transpose_mul,
        transpose_mul, transpose_smul, transpose_one, applyOp_neg, norm_neg]
      exact hbound3 (hB_refl j).transpose (hB_refl i).transpose
        (hC_refl j).transpose (hC_refl i).transpose
    · rw [hcomm_T, hcomm_ZX, transpose_neg, neg_neg, transpose_smul, transpose_mul]
      exact hbound1 (hC_refl j).transpose (hA_refl i).transpose
    · rw [hcomm_T, hcomm_XZ, transpose_smul, transpose_mul, applyOp_neg, norm_neg]
      exact hbound1 (hC_refl i).transpose (hA_refl j).transpose

/-! ### Naimark dilation of sequential two-reflection measurements -/

private theorem half_one_add_bitSign_sq {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {R : Matrix ι₀ ι₀ ℂ} (hR : IsReflection R) (b : Bool) :
    (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) * (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) =
      ((2 : ℂ)⁻¹) • (1 + bitSign b • R) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hR.mul_self, bitSign_mul_self, one_smul]
  have h2 : (1 + bitSign b • R) + (bitSign b • R + 1) = (2 : ℂ) • (1 + bitSign b • R) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [h2, smul_smul]; norm_num

private theorem sum_half_one_add_bitSign_eq_one {ι₀ : Type*} [DecidableEq ι₀]
    (R : Matrix ι₀ ι₀ ℂ) :
    ∑ b : Bool, ((2 : ℂ)⁻¹) • (1 + bitSign b • R) = 1 := by
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_smul, neg_one_smul, ← smul_add]
  have h2 : (1 + -R) + (1 + R) = (2 : ℂ) • (1 : Matrix ι₀ ι₀ ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [h2, smul_smul]; norm_num

private theorem sum_bitSign_half_eq {ι₀ : Type*} [DecidableEq ι₀] (R : Matrix ι₀ ι₀ ℂ) :
    ∑ b : Bool, bitSign b • (((2 : ℂ)⁻¹) • (1 + bitSign b • R)) = R := by
  rw [Fintype.sum_bool]
  simp only [bitSign_true, bitSign_false, one_smul, neg_one_smul, ← smul_neg, ← smul_add]
  have h2 : -(1 + -R) + (1 + R) = (2 : ℂ) • R := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [h2, smul_smul]; norm_num

private theorem seqIsometry_iso {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) :
    let P : Bool → Matrix ι₀ ι₀ ℂ := fun x => ((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)
    let Q : Bool → Matrix ι₀ ι₀ ℂ := fun y => ((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)
    let V : Matrix ((Bool × Bool) × ι₀) ι₀ ℂ := fun p b => (Q p.1.2 * P p.1.1) p.2 b
    Vᴴ * V = 1 := by
  intro P Q V
  have hP_herm (x : Bool) : (P x).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      star_bitSign, hR₁.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  have hQ_herm (y : Bool) : (Q y).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      star_bitSign, hR₂.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∑ q : Bool × Bool, ∑ c : ι₀, Vᴴ a (q, c) * V (q, c) b =
      (∑ x : Bool, ∑ y : Bool, P x * (Q y * Q y) * P x) a b := by
    rw [Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hterm : (P x * (Q y * Q y) * P x) a b = ((Q y * P x)ᴴ * (Q y * P x)) a b := by
      rw [conjTranspose_mul, (hP_herm x).eq, (hQ_herm y).eq]; simp only [Matrix.mul_assoc]
    rw [hterm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => by rw [conjTranspose_apply, conjTranspose_apply]
  have hsum_mat : ∑ x : Bool, ∑ y : Bool, P x * (Q y * Q y) * P x = 1 := by
    dsimp only [P, Q]
    simp_rw [half_one_add_bitSign_sq hR₂, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_half_one_add_bitSign_eq_one, Matrix.mul_one, half_one_add_bitSign_sq hR₁,
      sum_half_one_add_bitSign_eq_one]
  rw [h1, hsum_mat]

private noncomputable def seqNaimarkUnitary {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) :
    Matrix ((Bool × Bool) × ι₀) ((Bool × Bool) × ι₀) ℂ :=
  (Matrix.exists_unitary_extension
    (fun (p : (Bool × Bool) × ι₀) (b : ι₀) =>
      ((((2 : ℂ)⁻¹) • (1 + bitSign p.1.2 • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign p.1.1 • R₁))) p.2 b)
    (seqIsometry_iso R₁ R₂ hR₁ hR₂)
    (j := fun a => ((false, false), a))
    (fun _ _ h => congrArg Prod.snd h)).choose

private theorem seqNaimarkUnitary_unitary {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) :
    (seqNaimarkUnitary R₁ R₂ hR₁ hR₂)ᴴ * seqNaimarkUnitary R₁ R₂ hR₁ hR₂ = 1 ∧
      seqNaimarkUnitary R₁ R₂ hR₁ hR₂ * (seqNaimarkUnitary R₁ R₂ hR₁ hR₂)ᴴ = 1 := by
  have hmem := (Matrix.exists_unitary_extension
    (fun (p : (Bool × Bool) × ι₀) (b : ι₀) =>
      ((((2 : ℂ)⁻¹) • (1 + bitSign p.1.2 • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign p.1.1 • R₁))) p.2 b)
    (seqIsometry_iso R₁ R₂ hR₁ hR₂)
    (j := fun a => ((false, false), a))
    (fun _ _ h => congrArg Prod.snd h)).choose_spec.1
  exact ⟨by simpa [seqNaimarkUnitary, Matrix.star_eq_conjTranspose] using hmem.1,
    by simpa [seqNaimarkUnitary, Matrix.star_eq_conjTranspose] using hmem.2⟩

private theorem seqNaimarkUnitary_col {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂)
    (p : (Bool × Bool) × ι₀) (c : ι₀) :
    seqNaimarkUnitary R₁ R₂ hR₁ hR₂ p ((false, false), c) =
      ((((2 : ℂ)⁻¹) • (1 + bitSign p.1.2 • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign p.1.1 • R₁))) p.2 c :=
  (Matrix.exists_unitary_extension
    (fun (p : (Bool × Bool) × ι₀) (b : ι₀) =>
      ((((2 : ℂ)⁻¹) • (1 + bitSign p.1.2 • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign p.1.1 • R₁))) p.2 b)
    (seqIsometry_iso R₁ R₂ hR₁ hR₂)
    (j := fun a => ((false, false), a))
    (fun _ _ h => congrArg Prod.snd h)).choose_spec.2 p c

/-- Exact 4-outcome projective Naimark dilation on `(Bool × Bool) × ι₀` of sequentially measuring
reflection `R₁` and then reflection `R₂` (Section 3.3, L682). -/
noncomputable def seqProjMeas {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) :
    TwoBitProjMeas ((Bool × Bool) × ι₀) := by
  let U := seqNaimarkUnitary R₁ R₂ hR₁ hR₂
  have hU1 : Uᴴ * U = 1 := (seqNaimarkUnitary_unitary R₁ R₂ hR₁ hR₂).1
  have hU2 : U * Uᴴ = 1 := (seqNaimarkUnitary_unitary R₁ R₂ hR₁ hR₂).2
  let E (x y : Bool) : Matrix ((Bool × Bool) × ι₀) ((Bool × Bool) × ι₀) ℂ :=
    Matrix.single (x, y) (x, y) (1 : ℂ) ⊗ₖ (1 : Matrix ι₀ ι₀ ℂ)
  have hE_herm (x y : Bool) : (E x y).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one]
    congr 1
    ext p q
    simp only [conjTranspose_apply, Matrix.single_apply]
    by_cases hp : p = (x, y) <;> by_cases hq : q = (x, y) <;> simp [hp, hq, eq_comm]
  have hE_mul (x y x' y' : Bool) :
      E x y * E x' y' = if (x, y) = (x', y') then E x y else 0 := by
    rw [show E x y * E x' y' =
      (Matrix.single (x, y) (x, y) (1 : ℂ) * Matrix.single (x', y') (x', y') (1 : ℂ)) ⊗ₖ
        (1 : Matrix ι₀ ι₀ ℂ) by rw [← mul_kronecker_mul, Matrix.mul_one]]
    by_cases h : (x, y) = (x', y')
    · simp only [h, ↓reduceIte, Matrix.single_mul_single_same, mul_one, E]
    · simp only [h, ↓reduceIte, Matrix.single_mul_single_of_ne _ _ _ _ h, zero_kronecker]
  have hE_sum : ∑ x : Bool, ∑ y : Bool, E x y = 1 := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp only [Matrix.sum_apply, E, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · by_cases h1 : (a, b) = (a', b') <;> by_cases h2 : c = c' <;> simp_all
      · intro y _ hy; simp [hy]
      · intro hn; exact absurd (Finset.mem_univ b) hn
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro hn; exact absurd (Finset.mem_univ a) hn
  exact {
    proj := fun x y => Uᴴ * E x y * U
    isHermitian := fun x y => by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (hE_herm x y).eq, ← Matrix.mul_assoc]
    mul_self := fun x y => by
      calc Uᴴ * E x y * U * (Uᴴ * E x y * U)
          = Uᴴ * (E x y * (U * Uᴴ) * E x y) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * E x y * U := by rw [hU2, Matrix.mul_one, hE_mul]; simp
    orth := fun x y x' y' hne => by
      calc Uᴴ * E x y * U * (Uᴴ * E x' y' * U)
          = Uᴴ * (E x y * (U * Uᴴ) * E x' y') * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU2, Matrix.mul_one, hE_mul]; simp [hne]
    sum_eq_one := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hE_sum, Matrix.mul_one, hU1]
  }

private theorem seqProjMeas_proj_block {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂)
    (x y : Bool) (a b : ι₀) :
    (seqProjMeas R₁ R₂ hR₁ hR₂).proj x y ((false, false), a) ((false, false), b) =
      ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) a b := by
  let P : Bool → Matrix ι₀ ι₀ ℂ := fun u => ((2 : ℂ)⁻¹) • (1 + bitSign u • R₁)
  let Q : Bool → Matrix ι₀ ι₀ ℂ := fun v => ((2 : ℂ)⁻¹) • (1 + bitSign v • R₂)
  let U := seqNaimarkUnitary R₁ R₂ hR₁ hR₂
  let E : Matrix ((Bool × Bool) × ι₀) ((Bool × Bool) × ι₀) ℂ :=
    Matrix.single (x, y) (x, y) (1 : ℂ) ⊗ₖ (1 : Matrix ι₀ ι₀ ℂ)
  change (Uᴴ * E * U) ((false, false), a) ((false, false), b) = (P x * Q y * P x) a b
  have hP_herm : (P x).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      star_bitSign, hR₁.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  have hQ_herm : (Q y).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      star_bitSign, hR₂.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  have hU_col : ∀ p c, U p ((false, false), c) = (Q p.1.2 * P p.1.1) p.2 c :=
    seqNaimarkUnitary_col R₁ R₂ hR₁ hR₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ q : Bool × Bool, ∀ c : ι₀,
      (Uᴴ * E) ((false, false), a) (q, c) * U (q, c) ((false, false), b) =
      if q = (x, y) then star ((Q y * P x) c a) * (Q y * P x) c b else 0 := by
    intro q c
    rw [hU_col, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hq : q = (x, y)
    · subst hq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (x, y)]
      · rw [Finset.sum_eq_single c]
        · simp [E, conjTranspose_apply, hU_col, kroneckerMap_apply]
        · intro c' _ hc'; simp [E, kroneckerMap_apply, hc']
        · intro hn; exact absurd (Finset.mem_univ c) hn
      · intro q' _ hq'
        refine Finset.sum_eq_zero fun c' _ => by
          simp [E, kroneckerMap_apply, Ne.symm hq']
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · simp only [hq, ↓reduceIte]
      have h0 : ∑ q' : Bool × Bool, ∑ c' : ι₀,
          Uᴴ ((false, false), a) (q', c') * E (q', c') (q, c) = 0 :=
        Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun c' _ => by
          simp [E, kroneckerMap_apply, Ne.symm hq]
      rw [h0, zero_mul]
  simp_rw [h1]
  rw [Finset.sum_eq_single (x, y)]
  · simp only [↓reduceIte]
    have hprod : (P x * Q y * P x) a b = ((Q y * P x)ᴴ * (Q y * P x)) a b := by
      have hmat : P x * Q y * P x = (Q y * P x)ᴴ * (Q y * P x) := by
        calc P x * Q y * P x = P x * (Q y * Q y) * P x := by rw [half_one_add_bitSign_sq hR₂]
          _ = (Q y * P x)ᴴ * (Q y * P x) := by
                rw [conjTranspose_mul, hP_herm.eq, hQ_herm.eq]; simp only [Matrix.mul_assoc]
      rw [hmat]
    rw [hprod, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => by simp [conjTranspose_apply]
  · intro q _ hq; exact Finset.sum_eq_zero fun c _ => by simp [hq]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem seqProjMeas_margFirst_block {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) (a b : ι₀) :
    (seqProjMeas R₁ R₂ hR₁ hR₂).margFirst ((false, false), a) ((false, false), b) = R₁ a b := by
  have hmat : ∑ x : Bool, ∑ y : Bool, bitSign x •
      ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) = R₁ := by
    simp_rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_half_one_add_bitSign_eq_one, Matrix.mul_one, half_one_add_bitSign_sq hR₁,
      sum_bitSign_half_eq]
  calc (seqProjMeas R₁ R₂ hR₁ hR₂).margFirst ((false, false), a) ((false, false), b)
      = ∑ x : Bool, ∑ y : Bool, bitSign x *
          (seqProjMeas R₁ R₂ hR₁ hR₂).proj x y ((false, false), a) ((false, false), b) := by
        simp [TwoBitProjMeas.margFirst_eq, Matrix.sum_apply, Matrix.smul_apply]
    _ = ∑ x : Bool, ∑ y : Bool, bitSign x *
          ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
            (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) a b := by
        simp_rw [seqProjMeas_proj_block]
    _ = (∑ x : Bool, ∑ y : Bool, bitSign x •
          ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
            (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)))) a b := by
        simp [Matrix.sum_apply, Matrix.smul_apply]
    _ = R₁ a b := by rw [hmat]

theorem seqProjMeas_margSecond_block {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (R₁ R₂ : Matrix ι₀ ι₀ ℂ) (hR₁ : IsReflection R₁) (hR₂ : IsReflection R₂) (a b : ι₀) :
    (seqProjMeas R₁ R₂ hR₁ hR₂).margSecond ((false, false), a) ((false, false), b) =
      (R₂ + ((2 : ℂ)⁻¹) • (R₁ * commutator R₂ R₁)) a b := by
  have hmat : ∑ x : Bool, ∑ y : Bool, bitSign y •
      ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
        (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) =
      R₂ + ((2 : ℂ)⁻¹) • (R₁ * commutator R₂ R₁) := by
    have hinner (x : Bool) : ∑ y : Bool, bitSign y •
        ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
          (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) =
        (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * R₂ * (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) := by
      have hterm (y : Bool) : bitSign y • ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) *
            (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) * (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) =
          (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) *
            (bitSign y • (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂))) *
            (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_bitSign_half_eq]
    simp_rw [hinner, Fintype.sum_bool, bitSign_true, bitSign_false, one_smul, neg_one_smul]
    have hterm_neg : (((2 : ℂ)⁻¹) • (1 + -R₁)) * R₂ * (((2 : ℂ)⁻¹) • (1 + -R₁)) =
        ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (R₂ + -(R₂ * R₁) + (-(R₁ * R₂) + R₁ * R₂ * R₁)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, Matrix.mul_assoc]
      abel
    have hterm_pos : (((2 : ℂ)⁻¹) • (1 + R₁)) * R₂ * (((2 : ℂ)⁻¹) • (1 + R₁)) =
        ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (R₂ + R₂ * R₁ + (R₁ * R₂ + R₁ * R₂ * R₁)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hterm_neg, hterm_pos, ← smul_add]
    have hcomb : (R₂ + -(R₂ * R₁) + (-(R₁ * R₂) + R₁ * R₂ * R₁)) +
        (R₂ + R₂ * R₁ + (R₁ * R₂ + R₁ * R₂ * R₁)) = (2 : ℂ) • (R₂ + R₁ * R₂ * R₁) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [hcomb, smul_smul]
    have h24 : (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ := by norm_num
    rw [h24, commutator_eq, Matrix.mul_sub, ← Matrix.mul_assoc R₁ R₂ R₁,
      ← Matrix.mul_assoc R₁ R₁ R₂, hR₁.mul_self, Matrix.one_mul]
    have hsplit : R₂ + ((2 : ℂ)⁻¹) • (R₁ * R₂ * R₁ - R₂) =
        ((2 : ℂ)⁻¹) • (R₂ + R₁ * R₂ * R₁) := by
      rw [smul_sub, smul_add]
      have hhalf : ((2 : ℂ)⁻¹) • R₂ + ((2 : ℂ)⁻¹) • R₂ = R₂ := by
        rw [← add_smul]; norm_num
      calc R₂ + (((2 : ℂ)⁻¹) • (R₁ * R₂ * R₁) - ((2 : ℂ)⁻¹) • R₂)
          = (((2 : ℂ)⁻¹) • R₂ + ((2 : ℂ)⁻¹) • R₂) +
              (((2 : ℂ)⁻¹) • (R₁ * R₂ * R₁) - ((2 : ℂ)⁻¹) • R₂) := by rw [hhalf]
        _ = ((2 : ℂ)⁻¹) • R₂ + ((2 : ℂ)⁻¹) • (R₁ * R₂ * R₁) := by abel
    exact hsplit.symm
  calc (seqProjMeas R₁ R₂ hR₁ hR₂).margSecond ((false, false), a) ((false, false), b)
      = ∑ x : Bool, ∑ y : Bool, bitSign y *
          (seqProjMeas R₁ R₂ hR₁ hR₂).proj x y ((false, false), a) ((false, false), b) := by
        simp [TwoBitProjMeas.margSecond_eq, Matrix.sum_apply]
    _ = ∑ x : Bool, ∑ y : Bool, bitSign y *
          ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
            (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁))) a b := by
        simp_rw [seqProjMeas_proj_block]
    _ = (∑ x : Bool, ∑ y : Bool, bitSign y •
          ((((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)) * (((2 : ℂ)⁻¹) • (1 + bitSign y • R₂)) *
            (((2 : ℂ)⁻¹) • (1 + bitSign x • R₁)))) a b := by
        simp [Matrix.sum_apply]
    _ = (R₂ + ((2 : ℂ)⁻¹) • (R₁ * commutator R₂ R₁)) a b := by rw [hmat]

/-! ### Strategy reindexing and Lemma 3.3 (`attack_low_dimension_strategy`) -/

private noncomputable def reindexTwoBitProjMeas {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (M : TwoBitProjMeas ι) : TwoBitProjMeas ι' where
  proj x y := (M.proj x y).submatrix e.symm e.symm
  isHermitian x y := by
    rw [IsHermitian, conjTranspose_submatrix, (M.isHermitian x y).eq]
  mul_self x y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun k => M.proj x y (e.symm i) k * M.proj x y k (e.symm j))]
    have h := congrFun (congrFun (M.mul_self x y) (e.symm i)) (e.symm j)
    rwa [Matrix.mul_apply] at h
  orth x y x' y' hne := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.zero_apply]
    rw [Equiv.sum_comp e.symm (fun k => M.proj x y (e.symm i) k * M.proj x' y' k (e.symm j))]
    have h := congrFun (congrFun (M.orth x y x' y' hne) (e.symm i)) (e.symm j)
    rwa [Matrix.mul_apply] at h
  sum_eq_one := by
    ext i j
    have h := congrFun (congrFun M.sum_eq_one (e.symm i)) (e.symm j)
    simp only [Matrix.sum_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
    simpa [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply] using h

private theorem margFirst_reindexTwoBitProjMeas {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (M : TwoBitProjMeas ι) :
    (reindexTwoBitProjMeas e M).margFirst = M.margFirst.submatrix e.symm e.symm := by
  ext i j
  simp [TwoBitProjMeas.margFirst_eq, reindexTwoBitProjMeas, Matrix.sum_apply]

private theorem margSecond_reindexTwoBitProjMeas {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (M : TwoBitProjMeas ι) :
    (reindexTwoBitProjMeas e M).margSecond = M.margSecond.submatrix e.symm e.symm := by
  ext i j
  simp [TwoBitProjMeas.margSecond_eq, reindexTwoBitProjMeas, Matrix.sum_apply]

private noncomputable def reindexStrategy {n : ℕ} {ιA ιB ιA' ιB' : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (S : ProtocolStrategy n ιA ιB) :
    ProtocolStrategy n ιA' ιB' where
  state := reindexVec (Equiv.prodCongr eA eB) S.state
  norm_state := by rw [norm_reindexVec, S.norm_state]
  Z_A i := (S.Z_A i).submatrix eA.symm eA.symm
  X_A i := (S.X_A i).submatrix eA.symm eA.symm
  Z_B i := (S.Z_B i).submatrix eB.symm eB.symm
  X_B i := (S.X_B i).submatrix eB.symm eB.symm
  isReflection_Z_A i := (S.isReflection_Z_A i).submatrix_equiv eA.symm
  isReflection_X_A i := (S.isReflection_X_A i).submatrix_equiv eA.symm
  isReflection_Z_B i := (S.isReflection_Z_B i).submatrix_equiv eB.symm
  isReflection_X_B i := (S.isReflection_X_B i).submatrix_equiv eB.symm
  measA i j h b c := reindexTwoBitProjMeas eA (S.measA i j h b c)
  measB i j h b c := reindexTwoBitProjMeas eB (S.measB i j h b c)

private theorem subProtocol2Prob_reindexStrategy {n : ℕ} {ιA ιB ιA' ιB' : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (S : ProtocolStrategy n ιA ιB) :
    subProtocol2Prob (reindexStrategy eA eB S) = subProtocol2Prob S := by
  have hexp (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
      star (reindexVec (Equiv.prodCongr eA eB) S.state).ofLp ⬝ᵥ
          (applyOp (A.submatrix eA.symm eA.symm ⊗ₖ B.submatrix eB.symm eB.symm)
            (reindexVec (Equiv.prodCongr eA eB) S.state)).ofLp =
        star S.state.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) S.state).ofLp := by
    rw [dotProduct, dotProduct, ← Equiv.sum_comp (Equiv.prodCongr eA eB)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.star_apply, reindexVec_apply, Equiv.symm_apply_apply, applyOp_apply, mulVec,
      dotProduct]
    congr 1
    rw [← Equiv.sum_comp (Equiv.prodCongr eA eB)]
    refine Finset.sum_congr rfl fun ⟨q1, q2⟩ _ => by
      simp [kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.symm_apply_apply]
  have hmargB (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
      (reindexStrategy eA eB S).margObsB i j hij b c =
        (S.margObsB i j hij b c).submatrix eB.symm eB.symm := by
    rw [ProtocolStrategy.margObsB_eq, ProtocolStrategy.margObsB_eq]
    split_ifs
    · exact margFirst_reindexTwoBitProjMeas eB _
    · exact margSecond_reindexTwoBitProjMeas eB _
  rw [subProtocol2Prob_eq, subProtocol2Prob_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hmargB, hmargB, chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq, chshCorrelation_eq]
  congr 3
  simp only [reindexStrategy, applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add,
    dotProduct_sub, dotProduct_add, hexp]

private theorem acceptProb_reindexStrategy {n : ℕ} {ιA ιB ιA' ιB' : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (S : ProtocolStrategy n ιA ιB) :
    acceptProb (reindexStrategy eA eB S) = acceptProb S := by
  have hexp (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
      star (reindexVec (Equiv.prodCongr eA eB) S.state).ofLp ⬝ᵥ
          (applyOp (A.submatrix eA.symm eA.symm ⊗ₖ B.submatrix eB.symm eB.symm)
            (reindexVec (Equiv.prodCongr eA eB) S.state)).ofLp =
        star S.state.ofLp ⬝ᵥ (applyOp (A ⊗ₖ B) S.state).ofLp := by
    rw [dotProduct, dotProduct, ← Equiv.sum_comp (Equiv.prodCongr eA eB)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.star_apply, reindexVec_apply, Equiv.symm_apply_apply, applyOp_apply, mulVec,
      dotProduct]
    congr 1
    rw [← Equiv.sum_comp (Equiv.prodCongr eA eB)]
    refine Finset.sum_congr rfl fun ⟨q1, q2⟩ _ => by
      simp [kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.symm_apply_apply]
  have h1 : subProtocol1Prob (reindexStrategy eA eB S) = subProtocol1Prob S := by
    rw [subProtocol1Prob_eq, subProtocol1Prob_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [agreeProb_eq, reindexStrategy, hexp]
  have h2 := subProtocol2Prob_reindexStrategy eA eB S
  have hswap : (reindexStrategy eA eB S).swap = reindexStrategy eB eA S.swap := by
    refine ProtocolStrategy.ext ?_ (by simp [reindexStrategy]) (by simp [reindexStrategy])
      (by simp [reindexStrategy]) (by simp [reindexStrategy]) (by simp [reindexStrategy])
      (by simp [reindexStrategy])
    ext ⟨b, a⟩
    simp [reindexStrategy, reindexVec_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.prodCongr_apply]
  have h3 : subProtocol3Prob (reindexStrategy eA eB S) = subProtocol3Prob S := by
    rw [subProtocol3Prob_eq, subProtocol3Prob_eq, hswap]
    exact subProtocol2Prob_reindexStrategy eB eA S.swap
  rw [acceptProb_eq, acceptProb_eq, h1, h2, h3]

/-- **Lemma 3.3** (Section 3.3, L670–672):
For any `n ≥ 2` and `ε > 0`, there exists a `k`-qubit strategy for the `n`-qubit test with
`k ≤ 5000 (log n / ε²)` (hence Hilbert space dimension `2^k = 2^{O(log n / ε²)}`) that is
accepted with probability at least `ω_opt - ε`. -/
theorem attack_low_dimension_strategy {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (S : ProtocolStrategy n (Fin k → Bool) (Fin k → Bool)),
      (k : ℝ) ≤ 5000 * (Real.log (n : ℝ) / ε ^ 2) ∧
      omegaOpt - ε ≤ acceptProb S := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2e : Real.exp (69 / 100 : ℝ) ≤ 2 := by
      have h1 := Real.exp_bound (x := (69 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [abs_le] at h1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      linarith
    calc (69 / 100 : ℝ) = Real.log (Real.exp (69 / 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h2e hn2)
  -- Case 1: ε ≥ 1/10 — the trivial 0-qubit (1-dimensional) strategy suffices!
  by_cases hε_big : 1 / 10 ≤ ε
  · let e0 : EuclideanSpace ℂ ((Fin 0 → Bool) × (Fin 0 → Bool)) := WithLp.toLp 2 (fun _ => 1)
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e0]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let S0 : ProtocolStrategy n (Fin 0 → Bool) (Fin 0 → Bool) := {
      state := e0
      norm_state := he0
      Z_A := fun _ => 1
      X_A := fun _ => 1
      Z_B := fun _ => 1
      X_B := fun _ => 1
      isReflection_Z_A := fun _ => IsReflection.one
      isReflection_X_A := fun _ => IsReflection.one
      isReflection_Z_B := fun _ => IsReflection.one
      isReflection_X_B := fun _ => IsReflection.one
      measA := fun _ _ _ _ _ => TwoBitProjMeas.ofCommutingReflections 1 1
        IsReflection.one IsReflection.one (by rw [commutator_eq, sub_self])
      measB := fun _ _ _ _ _ => TwoBitProjMeas.ofCommutingReflections 1 1
        IsReflection.one IsReflection.one (by rw [commutator_eq, sub_self])
    }
    have hdot1 : star e0.ofLp ⬝ᵥ (applyOp ((1 : Matrix (Fin 0 → Bool) _ ℂ) ⊗ₖ
        (1 : Matrix (Fin 0 → Bool) _ ℂ)) e0).ofLp = 1 := by
      have h := inner_eq_star_dotProduct e0 e0
      rw [inner_self_eq_norm_sq_to_K, he0] at h
      rw [one_kronecker_one, applyOp_one]; simpa using h.symm
    have h1 : subProtocol1Prob S0 = 1 := by
      rw [subProtocol1Prob_eq]
      have ht (i : Fin n) : agreeProb S0.state (S0.Z_A i) (S0.Z_B i) +
          agreeProb S0.state (S0.X_A i) (S0.X_B i) = 2 := by
        simp only [S0, agreeProb_eq, hdot1, Complex.one_re]; norm_num
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn_ne]
    have hchsh1 : chshWinProb e0 (1 : Matrix (Fin 0 → Bool) _ ℂ) 1 1 1 = 3 / 4 := by
      rw [chshWinProb_eq, chshCorrelation_eq]
      simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
        dotProduct_add, hdot1, Complex.sub_re, Complex.add_re, Complex.one_re]
      norm_num
    have h2 : subProtocol2Prob S0 = 3 / 4 := by
      rw [subProtocol2Prob_eq]
      have hm (i j : Fin n) (hij : i ≠ j) (b c : Bool) : S0.margObsB i j hij b c = 1 := by
        rw [ProtocolStrategy.margObsB_eq]
        by_cases hlt : i < j
        · rw [dite_eq_left hlt]; dsimp only [S0]
          exact TwoBitProjMeas.margFirst_ofCommutingReflections _ _ _ _ _
        · rw [dite_eq_right hlt]; dsimp only [S0]
          exact TwoBitProjMeas.margSecond_ofCommutingReflections _ _ _ _ _
      have ht (p : {x // x ∈ (Finset.univ : Finset (Fin n)).offDiag}) (c : Bool) :
          chshWinProb S0.state (S0.Z_A p.1.1) (S0.X_A p.1.1)
            (S0.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
            (S0.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) = 3 / 4 := by
        rw [hm, hm]; exact hchsh1
      simp_rw [ht, Fintype.sum_bool, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
        card_offDiag_fin n]
      have hden : 2 * (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
      have hnum : (n : ℝ) * ((n : ℝ) - 1) * (3 / 4 + 3 / 4) =
          (2 * (n : ℝ) * ((n : ℝ) - 1)) * (3 / 4) := by ring
      rw [hnum, one_div, inv_mul_cancel_left₀ hden]
    have h3 : subProtocol3Prob S0 = 3 / 4 := by
      rw [subProtocol3Prob_eq]
      have hsw : S0.swap = S0 := by
        have hst : reindexVec (Equiv.prodComm (Fin 0 → Bool) (Fin 0 → Bool)) e0 = e0 := by
          ext ⟨x, y⟩; simp [reindexVec_apply, e0]
        exact ProtocolStrategy.ext (by rw [ProtocolStrategy.swap_state]; exact hst)
          (by simp [S0]) (by simp [S0]) (by simp [S0]) (by simp [S0]) (by simp [S0]) (by simp [S0])
      rw [hsw, h2]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    refine ⟨0, S0, by rw [Nat.cast_zero]; positivity, ?_⟩
    rw [acceptProb_eq, omegaOpt_eq, cos_sq_pi_div_eight, h1, h2, h3]
    have hs2 : Real.sqrt 2 ≤ 142 / 100 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  -- Case 2: 0 < ε < 1/10 — JL + Clifford + Naimark dilation
  push Not at hε_big
  set η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by dsimp only [η]; linarith
  obtain ⟨k₀, Z, X, hk₀_le, hrefl, hcomm⟩ := exists_overlapping_qubits hn hη hη8
  let ι₀ := Fin k₀ → Bool
  let H (i : Fin n) (b : Bool) : Matrix ι₀ ι₀ ℂ :=
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (Z i + bitSign b • X i)
  have hH_refl (i : Fin n) (b : Bool) : IsReflection (H i b) := by
    refine IsReflection.of_parts ?_ ?_
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
        (hrefl i).1.conjTranspose_eq, (hrefl i).2.1.conjTranspose_eq, star_bitSign,
        Complex.star_def, Complex.conj_ofReal]
    · dsimp only [H]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hrefl i).1.mul_self,
        (hrefl i).2.1.mul_self, bitSign_mul_self, one_smul]
      have ha : Z i * X i + X i * Z i = 0 := by
        rw [add_comm, ← anticommutator_eq]; exact (hrefl i).2.2
      have hmid : (1 + bitSign b • (Z i * X i)) + (bitSign b • (X i * Z i) + 1) = (2 : ℂ) • 1 := by
        calc _ = ((1 : Matrix _ _ ℂ) + 1) + bitSign b • (Z i * X i + X i * Z i) := by
              rw [smul_add]; abel
          _ = (2 : ℂ) • 1 := by
              rw [ha, smul_zero, add_zero, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [hmid, smul_smul]
      have hinv : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
      rw [hinv, one_smul]
  have hH_comm (i j : Fin n) (hij : i ≠ j) (b c : Bool) (v : EuclideanSpace ℂ ι₀) :
      ‖applyOp (commutator (H i b) (H j c)) v‖ ≤ 32 * η * ‖v‖ ∧
      ‖applyOp (commutator (H i b)ᵀ (H j c)ᵀ) v‖ ≤ 32 * η * ‖v‖ := by
    obtain ⟨hZZ, hXX, hZX, hXZ, hZZt, hXXt, hZXt, hXZt⟩ := hcomm i j hij v
    have hinv2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hnorm_sign (u : Bool) : ‖bitSign u‖ = 1 := by cases u <;> simp
    have haux {P₁ Q₁ P₂ Q₂ : Matrix ι₀ ι₀ ℂ}
        (h1 : ‖applyOp (commutator P₁ P₂) v‖ ≤ 24 * η * ‖v‖)
        (h2 : ‖applyOp (commutator Q₁ Q₂) v‖ ≤ 24 * η * ‖v‖)
        (h3 : ‖applyOp (commutator P₁ Q₂) v‖ ≤ 8 * η * ‖v‖)
        (h4 : ‖applyOp (commutator Q₁ P₂) v‖ ≤ 8 * η * ‖v‖) :
        ‖applyOp (commutator ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (P₁ + bitSign b • Q₁))
            ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (P₂ + bitSign c • Q₂))) v‖ ≤ 32 * η * ‖v‖ := by
      have hexp : commutator ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (P₁ + bitSign b • Q₁))
            ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (P₂ + bitSign c • Q₂)) =
          (1 / 2 : ℂ) • (commutator P₁ P₂ + bitSign c • commutator P₁ Q₂ +
            bitSign b • commutator Q₁ P₂ + (bitSign b * bitSign c) • commutator Q₁ Q₂) := by
        rw [commutator_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, hinv2, ← smul_sub]
        congr 1
        simp only [commutator_eq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_sub]
        rw [mul_comm (bitSign c) (bitSign b)]; abel
      rw [hexp, applyOp_smul, norm_smul, hnorm_half]
      simp only [applyOp_add, applyOp_smul]
      have htri : ‖applyOp (commutator P₁ P₂) v + bitSign c • applyOp (commutator P₁ Q₂) v +
            bitSign b • applyOp (commutator Q₁ P₂) v +
            (bitSign b * bitSign c) • applyOp (commutator Q₁ Q₂) v‖ ≤
          ‖applyOp (commutator P₁ P₂) v‖ + ‖bitSign c • applyOp (commutator P₁ Q₂) v‖ +
            ‖bitSign b • applyOp (commutator Q₁ P₂) v‖ +
            ‖(bitSign b * bitSign c) • applyOp (commutator Q₁ Q₂) v‖ :=
        le_trans (norm_add_le _ _)
          (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      simp only [norm_smul, norm_mul, hnorm_sign, one_mul] at htri
      linarith
    refine ⟨haux hZZ hXX hZX hXZ, ?_⟩
    have hHt (u : Fin n) (s : Bool) :
        (H u s)ᵀ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((Z u)ᵀ + bitSign s • (X u)ᵀ) := by
      simp only [H, transpose_smul, transpose_add]
    rw [hHt, hHt]
    exact haux hZZt hXXt hZXt hXZt
  -- Construct strategy on (Bool × Bool) × ι₀
  let ι := (Bool × Bool) × ι₀
  let ψ_emb : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p =>
    if p.1.1 = (false, false) ∧ p.2.1 = (false, false) then
      (maxEntangled ι₀).ofLp (p.1.2, p.2.2)
    else 0
  have hψ_norm : ‖ψ_emb‖ = 1 := by
    have hsq : ‖ψ_emb‖ ^ 2 = ‖maxEntangled ι₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hL : ∑ p : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀), ‖ψ_emb.ofLp p‖ ^ 2 =
          ∑ a : ι₀, ∑ b : ι₀, ‖(maxEntangled ι₀).ofLp (a, b)‖ ^ 2 := by
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [ψ_emb]
      rw [show (∑ p : ι × ι, ‖ψ_emb.ofLp p‖ ^ 2) =
          ∑ p : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀), ‖ψ_emb.ofLp p‖ ^ 2 from rfl,
        hL, Fintype.sum_prod_type]
    have hme : ‖maxEntangled ι₀‖ = 1 := by
      rw [← psiThetaTensorPower_pi_div_four]; exact norm_psiThetaTensorPower (Real.pi / 4) k₀
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, hme, one_pow])
  let S_ext : ProtocolStrategy n ι ι := {
    state := ψ_emb
    norm_state := hψ_norm
    Z_A := fun i => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ Z i
    X_A := fun i => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ X i
    Z_B := fun i => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (Z i)ᵀ
    X_B := fun i => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (X i)ᵀ
    isReflection_Z_A := fun i => (IsReflection.one (ι := Bool × Bool)).kronecker (hrefl i).1
    isReflection_X_A := fun i => (IsReflection.one (ι := Bool × Bool)).kronecker (hrefl i).2.1
    isReflection_Z_B := fun i =>
      (IsReflection.one (ι := Bool × Bool)).kronecker (hrefl i).1.transpose
    isReflection_X_B := fun i =>
      (IsReflection.one (ι := Bool × Bool)).kronecker (hrefl i).2.1.transpose
    measA := fun i j _ b c => seqProjMeas (H i b) (H j c) (hH_refl i b) (hH_refl j c)
    measB := fun i j _ b c => seqProjMeas (H i b)ᵀ (H j c)ᵀ
      (hH_refl i b).transpose (hH_refl j c).transpose
  }
  -- Helper: expectation of block-restricted operators on ψ_emb equals expectation on maxEntangled
  have hexp_emb (M N : Matrix ι ι ℂ) (M₀ N₀ : Matrix ι₀ ι₀ ℂ)
      (hM : ∀ a b, M ((false, false), a) ((false, false), b) = M₀ a b)
      (hN : ∀ a b, N ((false, false), a) ((false, false), b) = N₀ a b) :
      star ψ_emb.ofLp ⬝ᵥ (applyOp (M ⊗ₖ N) ψ_emb).ofLp =
        star (maxEntangled ι₀).ofLp ⬝ᵥ (applyOp (M₀ ⊗ₖ N₀) (maxEntangled ι₀)).ofLp := by
    rw [dotProduct, dotProduct]
    have hL : ∑ p : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀),
          star (ψ_emb.ofLp p) * (applyOp (M ⊗ₖ N) ψ_emb).ofLp p =
        ∑ a : ι₀, ∑ b : ι₀, star ((maxEntangled ι₀).ofLp (a, b)) *
          (applyOp (M ⊗ₖ N) ψ_emb).ofLp (((false, false), a), ((false, false), b)) := by
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [ψ_emb]
    rw [show (∑ p : ι × ι, star ψ_emb.ofLp p * (applyOp (M ⊗ₖ N) ψ_emb).ofLp p) =
        ∑ p : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀),
          star (ψ_emb.ofLp p) * (applyOp (M ⊗ₖ N) ψ_emb).ofLp p from rfl, hL,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply, applyOp_apply, mulVec, dotProduct]
    congr 1
    have hR : ∑ q : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀),
          (M (((false, false), a)) q.1 * N (((false, false), b)) q.2) * ψ_emb.ofLp q =
        ∑ a' : ι₀, ∑ b' : ι₀, (M₀ a a' * N₀ b b') * (maxEntangled ι₀).ofLp (a', b') := by
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [ψ_emb, hM, hN]
    rw [show (∑ q : ι × ι, (M ⊗ₖ N) (((false, false), a), ((false, false), b)) q * ψ_emb.ofLp q) =
        ∑ q : ((Bool × Bool) × ι₀) × ((Bool × Bool) × ι₀),
          (M (((false, false), a)) q.1 * N (((false, false), b)) q.2) * ψ_emb.ofLp q by
      refine Finset.sum_congr rfl fun q _ => by simp [kroneckerMap_apply],
      hR, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by
      simp [kroneckerMap_apply]
  have hme_trace (A₀ B₀ : Matrix ι₀ ι₀ ℂ) :
      star (maxEntangled ι₀).ofLp ⬝ᵥ (applyOp (A₀ ⊗ₖ B₀) (maxEntangled ι₀)).ofLp =
        (Fintype.card ι₀ : ℂ)⁻¹ * (A₀ᵀ * B₀).trace := by
    have hvec : (applyOp (A₀ ⊗ₖ B₀) (maxEntangled ι₀)).ofLp =
        (A₀ ⊗ₖ B₀) *ᵥ (maxEntangled ι₀).ofLp := by ext p; exact applyOp_apply _ _ p
    rw [hvec, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, div_eq_inv_mul]
  -- Sub-protocol 1 wins with probability 1
  have hsub1 : subProtocol1Prob S_ext = 1 := by
    rw [subProtocol1Prob_eq]
    have hsame (M : Matrix ι₀ ι₀ ℂ) (hM : IsReflection M) :
        agreeProb ψ_emb ((1 : Matrix (Bool × Bool) _ ℂ) ⊗ₖ M)
          ((1 : Matrix (Bool × Bool) _ ℂ) ⊗ₖ Mᵀ) = 1 := by
      rw [agreeProb_eq, hexp_emb _ _ M Mᵀ (fun a b => by simp [kroneckerMap_apply])
        (fun a b => by simp [kroneckerMap_apply]), hme_trace]
      have htr : (Mᵀ * Mᵀ).trace = (Fintype.card ι₀ : ℂ) := by
        rw [← transpose_mul, hM.mul_self, transpose_one, Matrix.trace_one]
      have hcard_ne : (Fintype.card ι₀ : ℂ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := ι₀)).ne'
      rw [htr, inv_mul_cancel₀ hcard_ne, Complex.one_re]
      norm_num
    have hterm (i : Fin n) :
        agreeProb S_ext.state (S_ext.Z_A i) (S_ext.Z_B i) +
        agreeProb S_ext.state (S_ext.X_A i) (S_ext.X_B i) = 2 := by
      change agreeProb ψ_emb _ _ + agreeProb ψ_emb _ _ = 2
      rw [hsame (Z i) (hrefl i).1, hsame (X i) (hrefl i).2.1]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp [hn_ne]
  -- Ideal CHSH value on (Z_i, X_i) vs ((H_i^0)ᵀ, (H_i^1)ᵀ) is cos²(π/8)
  have hchsh_ideal (i : Fin n) :
      chshWinProb (maxEntangled ι₀) (Z i) (X i) (H i false)ᵀ (H i true)ᵀ =
        Real.cos (Real.pi / 8) ^ 2 := by
    rw [chshWinProb_eq, chshCorrelation_eq, cos_sq_pi_div_eight]
    simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
      dotProduct_add, hme_trace]
    have htr_id (P : Matrix ι₀ ι₀ ℂ) (hP : IsReflection P) : (Pᵀ * Pᵀ).trace = Fintype.card ι₀ := by
      rw [← transpose_mul, hP.mul_self, transpose_one, Matrix.trace_one]
    have htr_anti : ((Z i)ᵀ * (X i)ᵀ).trace = 0 ∧ ((X i)ᵀ * (Z i)ᵀ).trace = 0 := by
      have ha : X i * Z i = -(Z i * X i) := anticommutator_eq_zero_iff.mp (hrefl i).2.2
      have h1 : (Z i * X i).trace = 0 := by
        have h := Matrix.trace_mul_comm (Z i) (X i)
        rw [ha, Matrix.trace_neg] at h
        have h2 : (2 : ℂ) * (Z i * X i).trace = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have h2 : (X i * Z i).trace = 0 := by rw [ha, Matrix.trace_neg, h1, neg_zero]
      exact ⟨by rw [← transpose_mul, Matrix.trace_transpose, h2],
        by rw [← transpose_mul, Matrix.trace_transpose, h1]⟩
    have hH_tr (P : Matrix ι₀ ι₀ ℂ) (b : Bool) :
        (Pᵀ * (H i b)ᵀ).trace = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Pᵀ * (Z i)ᵀ).trace + bitSign b * (Pᵀ * (X i)ᵀ).trace) := by
      simp only [H, transpose_smul, transpose_add, Matrix.mul_smul, Matrix.mul_add,
        Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    rw [hH_tr, hH_tr, hH_tr, hH_tr, htr_id (Z i) (hrefl i).1, htr_id (X i) (hrefl i).2.1,
      htr_anti.1, htr_anti.2]
    have hcard_ne : (Fintype.card ι₀ : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := ι₀)).ne'
    have hinv4 : (4 : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [Complex.ofReal_inv]; field_simp [hs2]; linear_combination -2 * hsq
    have hval :
        ((Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Fintype.card ι₀ : ℂ) + bitSign false * 0)) +
        (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((Fintype.card ι₀ : ℂ) + bitSign true * 0)) +
        (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (0 + bitSign false * (Fintype.card ι₀ : ℂ))) -
        (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (0 + bitSign true * (Fintype.card ι₀ : ℂ)))) = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [bitSign_false, bitSign_true, mul_zero, add_zero, zero_add, one_mul, neg_one_mul]
      rw [show (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card ι₀ : ℂ)) +
          (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card ι₀ : ℂ)) +
          (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card ι₀ : ℂ)) -
          (Fintype.card ι₀ : ℂ)⁻¹ * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * -(Fintype.card ι₀ : ℂ)) =
          (4 : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) by field_simp [hcard_ne]; ring, hinv4]
    rw [hval, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  -- Perturbation bound for a single CHSH game when Bob uses seqProjMeas
  have hpert {A₀ R₁ R₂ : Matrix ι₀ ι₀ ℂ} (hA₀ : IsReflection A₀) (hR₁ : IsReflection R₁)
      (hcommR : ∀ v, ‖applyOp (commutator R₂ R₁) v‖ ≤ 32 * η * ‖v‖) :
      |((star (maxEntangled ι₀).ofLp ⬝ᵥ
          (applyOp (A₀ ⊗ₖ (R₂ + ((2 : ℂ)⁻¹) • (R₁ * commutator R₂ R₁))) (maxEntangled ι₀)).ofLp) -
        (star (maxEntangled ι₀).ofLp ⬝ᵥ
          (applyOp (A₀ ⊗ₖ R₂) (maxEntangled ι₀)).ofLp)).re| ≤ 16 * η := by
    have hdiff :
        star (maxEntangled ι₀).ofLp ⬝ᵥ
          (applyOp (A₀ ⊗ₖ (R₂ + ((2 : ℂ)⁻¹) • (R₁ * commutator R₂ R₁))) (maxEntangled ι₀)).ofLp -
        star (maxEntangled ι₀).ofLp ⬝ᵥ
          (applyOp (A₀ ⊗ₖ R₂) (maxEntangled ι₀)).ofLp =
        (2 : ℂ)⁻¹ * (star (applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀)).ofLp ⬝ᵥ
          (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)).ofLp) := by
      rw [kronecker_add, kronecker_smul, applyOp_add, applyOp_smul, WithLp.ofLp_add,
        WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, add_sub_cancel_left]
      congr 1
      have hvec (M : Matrix (ι₀ × ι₀) (ι₀ × ι₀) ℂ) (v : EuclideanSpace ℂ (ι₀ × ι₀)) :
          (applyOp M v).ofLp = M *ᵥ v.ofLp := by ext p; exact applyOp_apply _ _ p
      rw [hvec, hvec, hvec,
        show A₀ ⊗ₖ (R₁ * commutator R₂ R₁) = (A₀ ⊗ₖ R₁) * ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁)
          by rw [← mul_kronecker_mul, Matrix.mul_one],
        ← mulVec_mulVec, dotProduct_mulVec]
      have hstar : star (maxEntangled ι₀).ofLp ᵥ* (A₀ ⊗ₖ R₁) =
          star ((A₀ ⊗ₖ R₁) *ᵥ (maxEntangled ι₀).ofLp) := by
        calc star (maxEntangled ι₀).ofLp ᵥ* (A₀ ⊗ₖ R₁)
            = star (maxEntangled ι₀).ofLp ᵥ* (A₀ ⊗ₖ R₁)ᴴ := by
                rw [(hA₀.kronecker hR₁).conjTranspose_eq]
          _ = star ((A₀ ⊗ₖ R₁) *ᵥ (maxEntangled ι₀).ofLp) := (Matrix.star_mulVec _ _).symm
      rw [hstar]
    rw [hdiff]
    have hcs : ‖(2 : ℂ)⁻¹ * (star (applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀)).ofLp ⬝ᵥ
        (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)).ofLp)‖ ≤ 16 * η := by
      rw [norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have hinner_eq : star (applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀)).ofLp ⬝ᵥ
          (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)).ofLp =
          inner ℂ (applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀))
            (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)) :=
        (inner_eq_star_dotProduct _ _).symm
      rw [hinner_eq]
      have hme : ‖maxEntangled ι₀‖ = 1 := by
        rw [← psiThetaTensorPower_pi_div_four]; exact norm_psiThetaTensorPower (Real.pi / 4) k₀
      have hnorm1 : ‖applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀)‖ = 1 := by
        rw [norm_applyOp_reflection (hA₀.kronecker hR₁), hme]
      have hnorm2 : ‖applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)‖ ≤
          32 * η := by
        have hsq : ‖applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)‖ ^ 2 ≤
            (32 * η) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          conv_lhs => rw [Fintype.sum_prod_type]
          have hslice (a : ι₀) :
              ∑ b : ι₀, ‖(applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁)
                (maxEntangled ι₀)).ofLp (a, b)‖ ^ 2 ≤
              (32 * η) ^ 2 * ∑ b : ι₀, ‖(maxEntangled ι₀).ofLp (a, b)‖ ^ 2 := by
            let v_a : EuclideanSpace ℂ ι₀ := WithLp.toLp 2 fun b => (maxEntangled ι₀).ofLp (a, b)
            have heq_a (b : ι₀) :
                (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀)).ofLp (a, b) =
                  (applyOp (commutator R₂ R₁) v_a).ofLp b := by
              simp only [applyOp_apply, mulVec, dotProduct, v_a]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
              · refine Finset.sum_congr rfl fun b' _ => by simp [kroneckerMap_apply]
              · intro a' _ ha'
                refine Finset.sum_eq_zero fun b' _ => by simp [kroneckerMap_apply, Ne.symm ha']
              · intro hn; exact absurd (Finset.mem_univ a) hn
            simp_rw [heq_a, ← EuclideanSpace.norm_sq_eq]
            have h := hcommR v_a
            have hsq' : ‖applyOp (commutator R₂ R₁) v_a‖ ^ 2 ≤ (32 * η * ‖v_a‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
            rw [mul_pow, EuclideanSpace.norm_sq_eq v_a] at hsq'
            simpa [v_a] using hsq'
          calc ∑ a : ι₀, ∑ b : ι₀, ‖(applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁)
                (maxEntangled ι₀)).ofLp (a, b)‖ ^ 2
              ≤ ∑ a : ι₀, (32 * η) ^ 2 * ∑ b : ι₀, ‖(maxEntangled ι₀).ofLp (a, b)‖ ^ 2 :=
                Finset.sum_le_sum fun a _ => hslice a
            _ = (32 * η) ^ 2 * ‖maxEntangled ι₀‖ ^ 2 := by
                rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            _ = (32 * η) ^ 2 := by rw [hme, one_pow, mul_one]
        exact le_of_sq_le_sq hsq (by positivity)
      have hcs0 := norm_inner_le_norm (𝕜 := ℂ) (applyOp (A₀ ⊗ₖ R₁) (maxEntangled ι₀))
        (applyOp ((1 : Matrix ι₀ ι₀ ℂ) ⊗ₖ commutator R₂ R₁) (maxEntangled ι₀))
      rw [hnorm1, one_mul] at hcs0
      nlinarith
    exact le_trans (Complex.abs_re_le_norm _) hcs
  -- Sub-protocol 2 wins with probability ≥ cos²(π/8) - ε
  have hsub2_game (i j : Fin n) (hij : i ≠ j) (c : Bool) :
      Real.cos (Real.pi / 8) ^ 2 - ε ≤
        chshWinProb S_ext.state (S_ext.Z_A i) (S_ext.X_A i)
          (S_ext.margObsB i j hij false c) (S_ext.margObsB i j hij true c) := by
    by_cases hlt : i < j
    · have hmb (b : Bool) (x y : ι₀) :
          (S_ext.margObsB i j hij b c) ((false, false), x) ((false, false), y) = (H i b)ᵀ x y := by
        rw [ProtocolStrategy.margObsB_eq, dite_eq_left hlt]
        exact seqProjMeas_margFirst_block _ _ _ _ x y
      have heq : chshWinProb S_ext.state (S_ext.Z_A i) (S_ext.X_A i)
            (S_ext.margObsB i j hij false c) (S_ext.margObsB i j hij true c) =
          chshWinProb (maxEntangled ι₀) (Z i) (X i) (H i false)ᵀ (H i true)ᵀ := by
        rw [chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq, chshCorrelation_eq]
        congr 3
        simp only [S_ext, applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add,
          dotProduct_sub, dotProduct_add]
        rw [hexp_emb _ _ (Z i) (H i false)ᵀ (fun _ _ => by simp [kroneckerMap_apply]) (hmb false),
          hexp_emb _ _ (Z i) (H i true)ᵀ (fun _ _ => by simp [kroneckerMap_apply]) (hmb true),
          hexp_emb _ _ (X i) (H i false)ᵀ (fun _ _ => by simp [kroneckerMap_apply]) (hmb false),
          hexp_emb _ _ (X i) (H i true)ᵀ (fun _ _ => by simp [kroneckerMap_apply]) (hmb true)]
      rw [heq, hchsh_ideal i]; linarith
    · have hmb (b : Bool) (x y : ι₀) :
          (S_ext.margObsB i j hij b c) ((false, false), x) ((false, false), y) =
            ((H i b)ᵀ + ((2 : ℂ)⁻¹) • ((H j c)ᵀ * commutator (H i b)ᵀ (H j c)ᵀ)) x y := by
        rw [ProtocolStrategy.margObsB_eq, dite_eq_right hlt]
        exact seqProjMeas_margSecond_block _ _ _ _ x y
      have hcomm0 : ∀ v, ‖applyOp (commutator (H i false)ᵀ (H j c)ᵀ) v‖ ≤ 32 * η * ‖v‖ :=
        fun v => (hH_comm i j hij false c v).2
      have hcomm1 : ∀ v, ‖applyOp (commutator (H i true)ᵀ (H j c)ᵀ) v‖ ≤ 32 * η * ‖v‖ :=
        fun v => (hH_comm i j hij true c v).2
      have hp00 := (abs_le.mp (hpert (hrefl i).1 (hH_refl j c).transpose hcomm0)).1
      have hp01 := (abs_le.mp (hpert (hrefl i).1 (hH_refl j c).transpose hcomm1)).1
      have hp10 := (abs_le.mp (hpert (hrefl i).2.1 (hH_refl j c).transpose hcomm0)).1
      have hp11 := (abs_le.mp (hpert (hrefl i).2.1 (hH_refl j c).transpose hcomm1)).2
      have hdiff_corr :
          chshCorrelation S_ext.state (S_ext.Z_A i) (S_ext.X_A i)
              (S_ext.margObsB i j hij false c) (S_ext.margObsB i j hij true c) -
            chshCorrelation (maxEntangled ι₀) (Z i) (X i) (H i false)ᵀ (H i true)ᵀ ≥
          -64 * η := by
        rw [chshCorrelation_eq, chshCorrelation_eq]
        simp only [S_ext, applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add,
          dotProduct_sub, dotProduct_add]
        rw [hexp_emb _ _ (Z i) _ (fun _ _ => by simp [kroneckerMap_apply]) (hmb false),
          hexp_emb _ _ (Z i) _ (fun _ _ => by simp [kroneckerMap_apply]) (hmb true),
          hexp_emb _ _ (X i) _ (fun _ _ => by simp [kroneckerMap_apply]) (hmb false),
          hexp_emb _ _ (X i) _ (fun _ _ => by simp [kroneckerMap_apply]) (hmb true)]
        simp only [Complex.sub_re, Complex.add_re] at hp00 hp01 hp10 hp11 ⊢
        linarith
      have hid := hchsh_ideal i
      rw [chshWinProb_eq] at hid ⊢
      have h8η : 8 * η = ε := by dsimp only [η]; ring
      linarith
  have hsub2 : Real.cos (Real.pi / 8) ^ 2 - ε ≤ subProtocol2Prob S_ext := by
    rw [subProtocol2Prob_eq]
    have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hsum :
        ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
          (2 * (Real.cos (Real.pi / 8) ^ 2 - ε)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
          ∑ c : Bool,
            chshWinProb S_ext.state (S_ext.Z_A p.1.1) (S_ext.X_A p.1.1)
              (S_ext.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
              (S_ext.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Fintype.sum_bool]
      linarith [hsub2_game p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false,
        hsub2_game p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true]
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, card_offDiag_fin n] at hsum
    rw [one_div, le_inv_mul_iff₀ hden]
    nlinarith
  -- Sub-protocol 3 wins with probability ≥ cos²(π/8) - ε by transpose symmetry!
  have hsub3 : Real.cos (Real.pi / 8) ^ 2 - ε ≤ subProtocol3Prob S_ext := by
    rw [subProtocol3Prob_eq, subProtocol2Prob_eq]
    have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hchsh_sym (i : Fin n) :
        chshWinProb (maxEntangled ι₀) (Z i)ᵀ (X i)ᵀ (H i false) (H i true) =
          Real.cos (Real.pi / 8) ^ 2 := by
      rw [← hchsh_ideal i, chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq, chshCorrelation_eq]
      congr 3
      simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
        dotProduct_add, hme_trace]
      have htr_eq (A₀ B₀ : Matrix ι₀ ι₀ ℂ) : (A₀ᵀᵀ * B₀).trace = (A₀ᵀ * B₀ᵀ).trace := by
        rw [transpose_transpose, ← Matrix.trace_transpose, transpose_mul, Matrix.trace_mul_comm]
      rw [htr_eq, htr_eq, htr_eq, htr_eq]
    have hgame3 (i j : Fin n) (hij : i ≠ j) (c : Bool) :
        Real.cos (Real.pi / 8) ^ 2 - ε ≤
          chshWinProb S_ext.swap.state (S_ext.swap.Z_A i) (S_ext.swap.X_A i)
            (S_ext.swap.margObsB i j hij false c) (S_ext.swap.margObsB i j hij true c) := by
      have hst_sw : S_ext.swap.state = ψ_emb := by
        ext ⟨⟨p1, a⟩, ⟨p2, b⟩⟩
        simp only [ProtocolStrategy.swap_state, S_ext, reindexVec_apply, Equiv.prodComm_symm,
          Equiv.prodComm_apply, Prod.swap, ψ_emb]
        by_cases h1 : p2 = (false, false) ∧ p1 = (false, false)
        · simp [h1, maxEntangled_apply, eq_comm]
        · have h2 : ¬ (p1 = (false, false) ∧ p2 = (false, false)) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2]
      rw [hst_sw]
      have hZ_blk (x y : ι₀) :
          S_ext.swap.Z_A i ((false, false), x) ((false, false), y) = (Z i)ᵀ x y := by
        simp [ProtocolStrategy.swap_Z_A, S_ext, kroneckerMap_apply]
      have hX_blk (x y : ι₀) :
          S_ext.swap.X_A i ((false, false), x) ((false, false), y) = (X i)ᵀ x y := by
        simp [ProtocolStrategy.swap_X_A, S_ext, kroneckerMap_apply]
      by_cases hlt : i < j
      · have hma (b : Bool) (x y : ι₀) :
            (S_ext.swap.margObsB i j hij b c) ((false, false), x) ((false, false), y) =
              H i b x y := by
          rw [ProtocolStrategy.margObsB_eq, dite_eq_left hlt, ProtocolStrategy.swap_measB]
          exact seqProjMeas_margFirst_block _ _ _ _ x y
        have heq : chshWinProb ψ_emb (S_ext.swap.Z_A i) (S_ext.swap.X_A i)
              (S_ext.swap.margObsB i j hij false c) (S_ext.swap.margObsB i j hij true c) =
            chshWinProb (maxEntangled ι₀) (Z i)ᵀ (X i)ᵀ (H i false) (H i true) := by
          rw [chshWinProb_eq, chshWinProb_eq, chshCorrelation_eq, chshCorrelation_eq]
          congr 3
          simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
            dotProduct_add]
          rw [hexp_emb _ _ (Z i)ᵀ (H i false) hZ_blk (hma false),
            hexp_emb _ _ (Z i)ᵀ (H i true) hZ_blk (hma true),
            hexp_emb _ _ (X i)ᵀ (H i false) hX_blk (hma false),
            hexp_emb _ _ (X i)ᵀ (H i true) hX_blk (hma true)]
        rw [heq, hchsh_sym i]; linarith
      · have hma (b : Bool) (x y : ι₀) :
            (S_ext.swap.margObsB i j hij b c) ((false, false), x) ((false, false), y) =
              (H i b + ((2 : ℂ)⁻¹) • (H j c * commutator (H i b) (H j c))) x y := by
          rw [ProtocolStrategy.margObsB_eq, dite_eq_right hlt, ProtocolStrategy.swap_measB]
          exact seqProjMeas_margSecond_block _ _ _ _ x y
        have hcomm0 : ∀ v, ‖applyOp (commutator (H i false) (H j c)) v‖ ≤ 32 * η * ‖v‖ :=
          fun v => (hH_comm i j hij false c v).1
        have hcomm1 : ∀ v, ‖applyOp (commutator (H i true) (H j c)) v‖ ≤ 32 * η * ‖v‖ :=
          fun v => (hH_comm i j hij true c v).1
        have hp00 := (abs_le.mp (hpert (hrefl i).1.transpose (hH_refl j c) hcomm0)).1
        have hp01 := (abs_le.mp (hpert (hrefl i).1.transpose (hH_refl j c) hcomm1)).1
        have hp10 := (abs_le.mp (hpert (hrefl i).2.1.transpose (hH_refl j c) hcomm0)).1
        have hp11 := (abs_le.mp (hpert (hrefl i).2.1.transpose (hH_refl j c) hcomm1)).2
        have hdiff_corr :
            chshCorrelation ψ_emb (S_ext.swap.Z_A i) (S_ext.swap.X_A i)
                (S_ext.swap.margObsB i j hij false c) (S_ext.swap.margObsB i j hij true c) -
              chshCorrelation (maxEntangled ι₀) (Z i)ᵀ (X i)ᵀ (H i false) (H i true) ≥
            -64 * η := by
          rw [chshCorrelation_eq, chshCorrelation_eq]
          simp only [applyOp_sub, applyOp_add, WithLp.ofLp_sub, WithLp.ofLp_add, dotProduct_sub,
            dotProduct_add]
          rw [hexp_emb _ _ (Z i)ᵀ _ hZ_blk (hma false),
            hexp_emb _ _ (Z i)ᵀ _ hZ_blk (hma true),
            hexp_emb _ _ (X i)ᵀ _ hX_blk (hma false),
            hexp_emb _ _ (X i)ᵀ _ hX_blk (hma true)]
          simp only [Complex.sub_re, Complex.add_re] at hp00 hp01 hp10 hp11 ⊢
          linarith
        have hid := hchsh_sym i
        rw [chshWinProb_eq] at hid ⊢
        have h8η : 8 * η = ε := by dsimp only [η]; ring
        linarith
    have hsum :
        ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
          (2 * (Real.cos (Real.pi / 8) ^ 2 - ε)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.attach,
          ∑ c : Bool,
            chshWinProb S_ext.swap.state (S_ext.swap.Z_A p.1.1) (S_ext.swap.X_A p.1.1)
              (S_ext.swap.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false c)
              (S_ext.swap.margObsB p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true c) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Fintype.sum_bool]
      linarith [hgame3 p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 false,
        hgame3 p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2 true]
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, card_offDiag_fin n] at hsum
    rw [one_div, le_inv_mul_iff₀ hden]
    nlinarith
  -- Transport S_ext from (Bool × Bool) × (Fin k₀ → Bool) to Fin (k₀ + 2) → Bool
  let e_idx : ((Bool × Bool) × (Fin k₀ → Bool)) ≃ (Fin (k₀ + 2) → Bool) :=
    { toFun := fun ⟨⟨b0, b1⟩, f⟩ r =>
        if h0 : r.1 = 0 then b0
        else if h1 : r.1 = 1 then b1
        else f ⟨r.1 - 2, by have := r.isLt; omega⟩
      invFun := fun g => ((g ⟨0, by omega⟩, g ⟨1, by omega⟩), fun j => g ⟨j.1 + 2, by omega⟩)
      left_inv := fun ⟨⟨b0, b1⟩, f⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) (funext fun j => ?_)
        have h0 : ¬ (j.1 + 2 = 0) := by omega
        have h1 : ¬ (j.1 + 2 = 1) := by omega
        dsimp only
        rw [dite_eq_right h0, dite_eq_right h1]
        exact congrArg f (Fin.ext (by dsimp only; omega))
      right_inv := fun g => funext fun r => by
        by_cases h0 : r.1 = 0
        · dsimp only; rw [dite_eq_left h0]; exact congrArg g (Fin.ext h0.symm)
        · by_cases h1 : r.1 = 1
          · dsimp only; rw [dite_eq_right h0, dite_eq_left h1]; exact congrArg g (Fin.ext h1.symm)
          · dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
            exact congrArg g (Fin.ext (by dsimp only; omega)) }
  refine ⟨k₀ + 2, reindexStrategy e_idx e_idx S_ext, ?_, ?_⟩
  · have hε_sq : ε ^ 2 ≤ 1 / 100 := by nlinarith
    have hlog_div : 69 ≤ Real.log (n : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hk_eq : 72 / η ^ 2 * Real.log (n : ℝ) = 4608 * (Real.log (n : ℝ) / ε ^ 2) := by
      dsimp only [η]; ring
    simp only [Nat.cast_add, Nat.cast_ofNat]
    linarith
  · rw [acceptProb_reindexStrategy, acceptProb_eq, omegaOpt_eq, hsub1]
    linarith

end Papers.arxiv_1610_00771
