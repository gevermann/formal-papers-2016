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

public import Papers.arxiv_1610_00771.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2 (Part 1): EPR and Product-State Stabilization Claims

Formalizes Claims 2.3 and 2.4 of Section 2 of
Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`), together with the general
`n`-pair extraction helper `many_psiTheta_stabilized` shared by Corollary 2.2 and Appendix A.

## Main definitions

* `Papers.arxiv_1610_00771.insertCoordVec`: embedding `|e₀⟩_j ⊗ |φ⟩_{-j}` into
  `(ℂ^d)^{⊗ n} ⊗ H`.
* `Papers.arxiv_1610_00771.pairRegsEquiv`, `Papers.arxiv_1610_00771.splitCoordPairEquiv`:
  register regrouping equivalences for `n` bipartite qubit pairs.

## Main results

* `Papers.arxiv_1610_00771.exists_unit_tensorVec_psiTheta_close`: projection bound onto
  `|ψ_θ⟩ ⊗ H`.
* `Papers.arxiv_1610_00771.epr_state_stabilized`: Claim 2.3.
* `Papers.arxiv_1610_00771.many_epr_states_stabilized`: Claim 2.4.
* `Papers.arxiv_1610_00771.many_psiTheta_stabilized`: `n`-pair extraction of `|ψ_θ⟩^{⊗ n}`.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder

/-! ### Projection helper and Claim 2.3 (`t:EPRstatestabilized`) -/

/-- Given a unit vector `φ` on `(Bool × Bool) × ι` whose projection onto `|ψ_θ⟩ ⊗ H` leaves
squared residual `≤ δ² / 2`, there exists a unit vector `φ' ∈ H` with `‖φ - |ψ_θ⟩ ⊗ φ'‖ ≤ δ`. -/
theorem exists_unit_tensorVec_psiTheta_close {ι : Type*} [Fintype ι]
    (θ : ℝ) {φ : EuclideanSpace ℂ ((Bool × Bool) × ι)} (hφ : ‖φ‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hres : ∑ h : ι,
      (‖(Real.sin θ : ℂ) * φ.ofLp ((false, false), h) -
          (Real.cos θ : ℂ) * φ.ofLp ((true, true), h)‖ ^ 2 +
        ‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) ≤ δ ^ 2 / 2) :
    ∃ φ' : EuclideanSpace ℂ ι, ‖φ'‖ = 1 ∧ ‖φ - tensorVec (psiTheta θ) φ'‖ ≤ δ := by
  classical
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun h =>
    (Real.cos θ : ℂ) * φ.ofLp ((false, false), h) + (Real.sin θ : ℂ) * φ.ofLp ((true, true), h)
  have hpyth_pt (h : ι) :
      ‖u.ofLp h‖ ^ 2 +
        (‖(Real.sin θ : ℂ) * φ.ofLp ((false, false), h) -
            (Real.cos θ : ℂ) * φ.ofLp ((true, true), h)‖ ^ 2 +
          ‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) =
        ∑ p : Bool × Bool, ‖φ.ofLp (p, h)‖ ^ 2 := by
    have hrot (z w : ℂ) :
        ‖(Real.cos θ : ℂ) * z + (Real.sin θ : ℂ) * w‖ ^ 2 +
          ‖(Real.sin θ : ℂ) * z - (Real.cos θ : ℂ) * w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.mul_im,
        add_zero]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have hsum4 : ∑ p : Bool × Bool, ‖φ.ofLp (p, h)‖ ^ 2 =
        (‖φ.ofLp ((false, false), h)‖ ^ 2 + ‖φ.ofLp ((true, true), h)‖ ^ 2) +
          ‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      ring
    rw [hsum4, ← hrot (φ.ofLp ((false, false), h)) (φ.ofLp ((true, true), h))]
    simp only [u]
    ring
  have hnorm_sum : ‖u‖ ^ 2 + ∑ h : ι,
      (‖(Real.sin θ : ℂ) * φ.ofLp ((false, false), h) -
          (Real.cos θ : ℂ) * φ.ofLp ((true, true), h)‖ ^ 2 +
        ‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    simp_rw [hpyth_pt]
    rw [Finset.sum_comm]
    have h1 : ‖φ‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
    exact h1
  have hinner_u (v : EuclideanSpace ℂ ι) :
      star (tensorVec (psiTheta θ) v).ofLp ⬝ᵥ φ.ofLp = star v.ofLp ⬝ᵥ u.ofLp := by
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Pi.star_apply, tensorVec_apply, psiTheta_apply, u,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, star_mul',
      Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero, zero_add]
    ring
  by_cases hu0 : ‖u‖ = 0
  · have hδ2 : 2 ≤ δ ^ 2 := by
      rw [hu0, zero_pow two_ne_zero, zero_add] at hnorm_sum
      linarith
    have hne : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 : ‖φ‖ = 0 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, EuclideanSpace.norm_sq_eq]
        simp
      linarith
    obtain ⟨h₀⟩ := hne
    refine ⟨ket h₀, norm_ket h₀, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    have htu : ‖tensorVec (psiTheta θ) (ket h₀)‖ = 1 := by
      rw [norm_tensorVec, norm_psiTheta, norm_ket, one_mul]
    rw [norm_sub_rev, norm_sub_sq_unit htu hφ, hinner_u]
    have hu_zero : u = 0 := norm_eq_zero.mp hu0
    rw [hu_zero]
    simp only [WithLp.ofLp_zero, dotProduct_zero, Complex.zero_re, mul_zero, sub_zero]
    exact hδ2
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hule : ‖u‖ ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ h : ι,
          (‖(Real.sin θ : ℂ) * φ.ofLp ((false, false), h) -
              (Real.cos θ : ℂ) * φ.ofLp ((true, true), h)‖ ^ 2 +
            ‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) :=
        Finset.sum_nonneg fun h _ => by positivity
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)
    let φ' : EuclideanSpace ℂ ι := (((‖u‖⁻¹ : ℝ) : ℂ)) • u
    have hφ' : ‖φ'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
        inv_mul_cancel₀ hupos.ne']
    refine ⟨φ', hφ', ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    have htu : ‖tensorVec (psiTheta θ) φ'‖ = 1 := by
      rw [norm_tensorVec, norm_psiTheta, hφ', one_mul]
    rw [norm_sub_rev, norm_sub_sq_unit htu hφ, hinner_u]
    have hdot : (star φ'.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ := by
      have hself : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hs : star φ'.ofLp ⬝ᵥ u.ofLp = ((‖u‖⁻¹ : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ u.ofLp) := by
        simp only [φ', WithLp.ofLp_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          smul_dotProduct, smul_eq_mul]
      rw [hs, hself, ← Complex.ofReal_mul, Complex.ofReal_re, sq, ← mul_assoc,
        inv_mul_cancel₀ hupos.ne', one_mul]
    rw [hdot]
    nlinarith [sq_nonneg (1 - ‖u‖)]

/-- **Claim 2.3**: if `|φ⟩ ∈ ℂ² ⊗ ℂ² ⊗ H` is a unit vector with
`‖(σ^x ⊗ σ^x) |φ⟩ - |φ⟩‖ ≤ δ` and `‖(σ^z ⊗ σ^z) |φ⟩ - |φ⟩‖ ≤ δ`, then there exists a unit vector
`|φ'⟩ ∈ H` with `‖|φ⟩ - |EPR⟩ ⊗ |φ'⟩‖ ≤ δ` (universal constant `c = 1`). -/
theorem epr_state_stabilized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℂ ((Bool × Bool) × ι)} (hφ : ‖φ‖ = 1) {δ : ℝ}
    (hX : ‖applyOp ((pauliX ⊗ₖ pauliX) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ≤ δ)
    (hZ : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ≤ δ) :
    ∃ φ' : EuclideanSpace ℂ ι, ‖φ'‖ = 1 ∧ ‖φ - tensorVec bell φ'‖ ≤ δ := by
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hX
  have hXX_entry (a b : Bool) (h : ι) :
      (applyOp ((pauliX ⊗ₖ pauliX) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ).ofLp ((a, b), h) =
        φ.ofLp ((!a, !b), h) - φ.ofLp ((a, b), h) := by
    simp only [PiLp.sub_apply, applyOp_apply, mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (!a, !b)]
    · rw [Finset.sum_eq_single h]
      · cases a <;> cases b <;> simp [kroneckerMap_apply]
      · intro h' _ hh'; simp [kroneckerMap_apply, Ne.symm hh']
      · intro hn; exact absurd (Finset.mem_univ h) hn
    · rintro ⟨a', b'⟩ _ hne
      refine Finset.sum_eq_zero fun h' _ => ?_
      have h0 : (pauliX ⊗ₖ pauliX) (a, b) (a', b') = 0 := by
        cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [kroneckerMap_apply]
      rw [kroneckerMap_apply, h0, zero_mul, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hZZ_entry (a b : Bool) (h : ι) :
      (applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ).ofLp ((a, b), h) =
        if a = b then 0 else (-2 : ℂ) * φ.ofLp ((a, b), h) := by
    simp only [PiLp.sub_apply, applyOp_apply, mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a, b)]
    · rw [Finset.sum_eq_single h]
      · cases a <;> cases b <;> simp [kroneckerMap_apply] <;> ring
      · intro h' _ hh'; simp [kroneckerMap_apply, Ne.symm hh']
      · intro hn; exact absurd (Finset.mem_univ h) hn
    · rintro ⟨a', b'⟩ _ hne
      refine Finset.sum_eq_zero fun h' _ => ?_
      have h0 : (pauliZ ⊗ₖ pauliZ) (a, b) (a', b') = 0 := by
        cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [kroneckerMap_apply]
      rw [kroneckerMap_apply, h0, zero_mul, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hXsq : 2 * ∑ h : ι, ‖φ.ofLp ((false, false), h) - φ.ofLp ((true, true), h)‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖applyOp ((pauliX ⊗ₖ pauliX) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ^ 2 ≤ δ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) hδ |>.mpr hX
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm] at h1
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hXX_entry, Bool.not_false, Bool.not_true]
    have hsym : ‖φ.ofLp ((true, true), h) - φ.ofLp ((false, false), h)‖ =
        ‖φ.ofLp ((false, false), h) - φ.ofLp ((true, true), h)‖ := norm_sub_rev _ _
    rw [hsym]
    nlinarith [sq_nonneg ‖φ.ofLp ((true, false), h) - φ.ofLp ((false, true), h)‖,
      sq_nonneg ‖φ.ofLp ((false, true), h) - φ.ofLp ((true, false), h)‖]
  have hZsq : 4 * ∑ h : ι,
      (‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) ≤ δ ^ 2 := by
    have h1 : ‖applyOp ((pauliZ ⊗ₖ pauliZ) ⊗ₖ (1 : Matrix ι ι ℂ)) φ - φ‖ ^ 2 ≤ δ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) hδ |>.mpr hZ
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hZZ_entry, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false, norm_zero, zero_pow two_ne_zero, add_zero, zero_add, norm_mul,
      norm_neg, Complex.norm_ofNat, mul_pow]
    ring
  rw [← psiTheta_pi_div_four]
  refine exists_unit_tensorVec_psiTheta_close (Real.pi / 4) hφ hδ ?_
  have hsc : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcos2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hrew : ∀ h : ι,
      ‖(Real.sin (Real.pi / 4) : ℂ) * φ.ofLp ((false, false), h) -
          (Real.cos (Real.pi / 4) : ℂ) * φ.ofLp ((true, true), h)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖φ.ofLp ((false, false), h) - φ.ofLp ((true, true), h)‖ ^ 2 := fun h => by
    rw [hsc, ← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hcos2]
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hZsplit : ∑ h : ι, ‖φ.ofLp ((false, true), h)‖ ^ 2 +
      ∑ h : ι, ‖φ.ofLp ((true, false), h)‖ ^ 2 =
      ∑ h : ι, (‖φ.ofLp ((false, true), h)‖ ^ 2 + ‖φ.ofLp ((true, false), h)‖ ^ 2) :=
    (Finset.sum_add_distrib).symm
  linarith

/-! ### Claim 2.4 (`t:manyEPRstatesstabilized`) and `n`-pair extraction -/

/-- Insert the basis state `|e₀⟩` at coordinate `j` of a vector `φ` on the remaining `n - 1`
registers and ancilla `ι`, modeling `|e₀⟩_j |φ⟩_{-j}`. -/
noncomputable def insertCoordVec {n : ℕ} {α ι : Type*} [DecidableEq α]
    (j : Fin n) (e₀ : α)
    (φ : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → α) × ι)) :
    EuclideanSpace ℂ ((Fin n → α) × ι) :=
  WithLp.toLp 2 fun p => if p.1 j = e₀ then φ.ofLp (fun k => p.1 k.1, p.2) else 0

@[simp]
theorem insertCoordVec_apply {n : ℕ} {α ι : Type*} [DecidableEq α]
    (j : Fin n) (e₀ : α)
    (φ : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → α) × ι)) (x : Fin n → α) (h : ι) :
    (insertCoordVec j e₀ φ).ofLp (x, h) =
      if x j = e₀ then φ.ofLp (fun k => x k.1, h) else 0 := by rfl

/-- **Claim 2.4**: if `|ψ⟩ ∈ (ℂ^d)^{⊗ n} ⊗ H` is a unit
vector such that for every `j ∈ [n]` there is a vector `|φ_j⟩` with
`‖|ψ⟩ - |e₀⟩_j |φ_j⟩_{-j}‖ ≤ δ`, then there exists a unit vector `|v⟩ ∈ H` with
`‖|ψ⟩ - |e₀⟩^{⊗ n} ⊗ |v⟩‖ ≤ √(2n) · δ`. -/
theorem many_epr_states_stabilized {n : ℕ} {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι]
    (e₀ : α) {ψ : EuclideanSpace ℂ ((Fin n → α) × ι)} (hψ : ‖ψ‖ = 1)
    (φ : (j : Fin n) → EuclideanSpace ℂ (({k : Fin n // k ≠ j} → α) × ι))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ j : Fin n, ‖ψ - insertCoordVec j e₀ (φ j)‖ ≤ δ) :
    ∃ v : EuclideanSpace ℂ ι, ‖v‖ = 1 ∧
      ‖ψ - tensorVec (ket (fun _ : Fin n => e₀)) v‖ ≤ Real.sqrt (2 * (n : ℝ)) * δ := by
  classical
  let x₀ : Fin n → α := fun _ => e₀
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun h => ψ.ofLp (x₀, h)
  let weight : (Fin n → α) → ℝ := fun x => ∑ h : ι, ‖ψ.ofLp (x, h)‖ ^ 2
  have hweight_nn (x : Fin n → α) : 0 ≤ weight x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbad_j (j : Fin n) :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x j ≠ e₀), weight x ≤ δ ^ 2 := by
    have h1 : ‖ψ - insertCoordVec j e₀ (φ j)‖ ^ 2 ≤ δ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hδ).mpr (hclose j)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
    refine le_trans ?_ h1
    refine le_trans (Finset.sum_le_sum fun x hx => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hne : x j ≠ e₀ := (Finset.mem_filter.mp hx).2
    refine le_of_eq (Finset.sum_congr rfl fun h _ => ?_)
    simp [hne]
  have hbad_all :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀), weight x ≤ (n : ℝ) * δ ^ 2 := by
    have hpt (x : Fin n → α) (hx : x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀)) :
        weight x ≤ ∑ j : Fin n, if x j ≠ e₀ then weight x else 0 := by
      have hne : x ≠ x₀ := (Finset.mem_filter.mp hx).2
      have hex : ∃ j : Fin n, x j ≠ e₀ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      calc weight x = if x j₀ ≠ e₀ then weight x else 0 := by simp [hj₀]
        _ ≤ ∑ j : Fin n, if x j ≠ e₀ then weight x else 0 :=
          Finset.single_le_sum (f := fun j : Fin n => if x j ≠ e₀ then weight x else 0)
            (fun j _ => by split_ifs <;> [exact hweight_nn x; exact le_rfl])
            (Finset.mem_univ j₀)
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀), weight x
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀),
            ∑ j : Fin n, if x j ≠ e₀ then weight x else 0 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ x : Fin n → α, ∑ j : Fin n, if x j ≠ e₀ then weight x else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => Finset.sum_nonneg fun j _ => by
              split_ifs <;> [exact hweight_nn x; exact le_rfl]
      _ = ∑ j : Fin n, ∑ x : Fin n → α, if x j ≠ e₀ then weight x else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x j ≠ e₀), weight x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _j : Fin n, δ ^ 2 := Finset.sum_le_sum fun j _ => hbad_j j
      _ = (n : ℝ) * δ ^ 2 := by simp
  have hsplit : ‖u‖ ^ 2 +
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀), weight x = 1 := by
    have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
    rw [← h1, EuclideanSpace.norm_sq_eq]
    have hcompl : Finset.univ.filter (fun x : Fin n → α => x ≠ x₀) = Finset.univ.erase x₀ := by
      ext x; simp [Finset.mem_erase]
    rw [hcompl]
    exact Finset.add_sum_erase Finset.univ weight (Finset.mem_univ x₀)
  have hinner_u (v : EuclideanSpace ℂ ι) :
      star (tensorVec (ket x₀) v).ofLp ⬝ᵥ ψ.ofLp = star v.ofLp ⬝ᵥ u.ofLp := by
    rw [dotProduct, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₀]
    · refine Finset.sum_congr rfl fun h _ => ?_
      simp [tensorVec_apply, ket_apply, u]
    · intro x _ hne
      refine Finset.sum_eq_zero fun h _ => ?_
      simp [tensorVec_apply, ket_apply, hne]
    · intro hn; exact absurd (Finset.mem_univ x₀) hn
  have hrhs_nn : 0 ≤ Real.sqrt (2 * (n : ℝ)) * δ := mul_nonneg (Real.sqrt_nonneg _) hδ
  have hrhs_sq : (Real.sqrt (2 * (n : ℝ)) * δ) ^ 2 = 2 * (n : ℝ) * δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  by_cases hu0 : ‖u‖ = 0
  · have hnd : 1 ≤ (n : ℝ) * δ ^ 2 := by
      rw [hu0, zero_pow two_ne_zero, zero_add] at hsplit
      linarith
    have hne : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 : ‖ψ‖ = 0 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, EuclideanSpace.norm_sq_eq]
        simp
      linarith
    obtain ⟨h₀⟩ := hne
    refine ⟨ket h₀, norm_ket h₀, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp
    have htu : ‖tensorVec (ket x₀) (ket h₀)‖ = 1 := by
      rw [norm_tensorVec, norm_ket, norm_ket, one_mul]
    rw [norm_sub_rev, norm_sub_sq_unit htu hψ, hinner_u, norm_eq_zero.mp hu0]
    simp only [WithLp.ofLp_zero, dotProduct_zero, Complex.zero_re, mul_zero, sub_zero, hrhs_sq]
    linarith
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hule : ‖u‖ ≤ 1 := by
      have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => x ≠ x₀), weight x :=
        Finset.sum_nonneg fun x _ => hweight_nn x
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)
    let v : EuclideanSpace ℂ ι := (((‖u‖⁻¹ : ℝ) : ℂ)) • u
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
        inv_mul_cancel₀ hupos.ne']
    refine ⟨v, hv, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp
    have htu : ‖tensorVec (ket x₀) v‖ = 1 := by
      rw [norm_tensorVec, norm_ket, hv, one_mul]
    rw [norm_sub_rev, norm_sub_sq_unit htu hψ, hinner_u, hrhs_sq]
    have hdot : (star v.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ := by
      have hself : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hs : star v.ofLp ⬝ᵥ u.ofLp = ((‖u‖⁻¹ : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ u.ofLp) := by
        simp only [v, WithLp.ofLp_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          smul_dotProduct, smul_eq_mul]
      rw [hs, hself, ← Complex.ofReal_mul, Complex.ofReal_re, sq, ← mul_assoc,
        inv_mul_cancel₀ hupos.ne', one_mul]
    rw [hdot]
    nlinarith [sq_nonneg (1 - ‖u‖)]

/-- Orthogonal reflection on `ℂ² ⊗ ℂ²` mapping `|00⟩` to `|ψ_θ⟩ = cos θ |00⟩ + sin θ |11⟩`. -/
private noncomputable def psiThetaBasisMatrix (θ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q =>
    match p, q with
    | (false, false), (false, false) => (Real.cos θ : ℂ)
    | (false, false), (true, true) => (Real.sin θ : ℂ)
    | (true, true), (false, false) => (Real.sin θ : ℂ)
    | (true, true), (true, true) => -(Real.cos θ : ℂ)
    | (false, true), (false, true) => 1
    | (true, false), (true, false) => 1
    | _, _ => 0

private theorem psiThetaBasisMatrix_isReflection (θ : ℝ) :
    IsReflection (psiThetaBasisMatrix θ) := by
  refine IsReflection.of_parts ?_ ?_
  · ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [psiThetaBasisMatrix, conjTranspose_apply, Complex.star_def,
        Complex.conj_ofReal, map_neg, map_one, map_zero]
  · have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, psiThetaBasisMatrix,
        Matrix.one_apply, Prod.mk.injEq, and_self, and_false, false_and, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        neg_mul, mul_neg, neg_neg]
    all_goals first
      | (rw [← sq, ← sq]; exact hsc)
      | (rw [← sq, ← sq, add_comm]; exact hsc)
      | ring

private theorem applyOp_psiThetaBasisMatrix_ket_zero (θ : ℝ) :
    applyOp (psiThetaBasisMatrix θ) (ket (false, false)) = psiTheta θ := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [applyOp_apply, mulVec, dotProduct, psiThetaBasisMatrix, ket_apply, psiTheta_apply]

/-- Tensor-power matrix `V_θ^{⊗ n}` acting on `Fin n → Bool × Bool`. -/
private noncomputable def psiThetaBasisTensorPow (θ : ℝ) (n : ℕ) :
    Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ :=
  fun x y => ∏ j : Fin n, psiThetaBasisMatrix θ (x j) (y j)

private theorem psiThetaBasisTensorPow_isReflection (θ : ℝ) (n : ℕ) :
    IsReflection (psiThetaBasisTensorPow θ n) := by
  have hR := psiThetaBasisMatrix_isReflection θ
  refine IsReflection.of_parts ?_ ?_
  · ext x y
    simp only [conjTranspose_apply, psiThetaBasisTensorPow, Complex.star_def, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa [conjTranspose_apply, Complex.star_def] using
      congrFun (congrFun hR.conjTranspose_eq (x j)) (y j)
  · ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [psiThetaBasisTensorPow, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun j a => psiThetaBasisMatrix θ (x j) a * psiThetaBasisMatrix θ a (y j))]
    have hmul (j : Fin n) :
        ∑ a : Bool × Bool, psiThetaBasisMatrix θ (x j) a * psiThetaBasisMatrix θ a (y j) =
          if x j = y j then 1 else 0 := by
      have := congrFun (congrFun hR.mul_self (x j)) (y j)
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hmul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ j : Fin n, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem applyOp_psiThetaBasisTensorPow_ket_zero (θ : ℝ) (n : ℕ) :
    applyOp (psiThetaBasisTensorPow θ n) (ket (fun _ : Fin n => (false, false))) =
      ancillaState n θ := by
  ext x
  rw [applyOp_apply, mulVec, dotProduct, ancillaState_apply]
  rw [Finset.sum_eq_single (fun _ : Fin n => (false, false))]
  · simp only [psiThetaBasisTensorPow, ket_apply, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) => v.ofLp (x j))
      (applyOp_psiThetaBasisMatrix_ket_zero θ)
    simpa [applyOp_apply, mulVec, dotProduct, ket_apply] using h
  · intro y _ hy; simp [ket_apply, hy]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Regrouping equivalence between `((Fin n → Bool) × L_A) × ((Fin n → Bool) × L_B)` and
`(Fin n → Bool × Bool) × (L_A × L_B)`. -/
def pairRegsEquiv (n : ℕ) (L_A L_B : Type*) :
    (((Fin n → Bool) × L_A) × ((Fin n → Bool) × L_B)) ≃
      ((Fin n → Bool × Bool) × (L_A × L_B)) where
  toFun p := (fun j => (p.1.1 j, p.2.1 j), (p.1.2, p.2.2))
  invFun q := ((fun j => (q.1 j).1, q.2.1), (fun j => (q.1 j).2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairRegsEquiv_apply (n : ℕ) (L_A L_B : Type*)
    (p : ((Fin n → Bool) × L_A) × ((Fin n → Bool) × L_B)) :
    pairRegsEquiv n L_A L_B p = (fun j => (p.1.1 j, p.2.1 j), (p.1.2, p.2.2)) := by rfl

theorem pairRegsEquiv_symm_apply (n : ℕ) (L_A L_B : Type*)
    (q : (Fin n → Bool × Bool) × (L_A × L_B)) :
    (pairRegsEquiv n L_A L_B).symm q =
      ((fun j => (q.1 j).1, q.2.1), (fun j => (q.1 j).2, q.2.2)) := by rfl

/-- Isolate qubit pair `j` at the front:
`(Fin n → Bool × Bool) × H ≃ (Bool × Bool) × (({k // k ≠ j} → Bool × Bool) × H)`. -/
def splitCoordPairEquiv {n : ℕ} (j : Fin n) (H : Type*) :
    ((Fin n → Bool × Bool) × H) ≃
      ((Bool × Bool) × (({k : Fin n // k ≠ j} → Bool × Bool) × H)) where
  toFun p := (p.1 j, (fun k => p.1 k.1, p.2))
  invFun q := (fun k => if h : k = j then q.1 else q.2.1 ⟨k, h⟩, q.2.2)
  left_inv p := by
    refine Prod.ext (funext fun k => ?_) rfl
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  right_inv q := by
    refine Prod.ext (by simp) (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk]) rfl)

theorem splitCoordPairEquiv_apply {n : ℕ} (j : Fin n) (H : Type*)
    (p : (Fin n → Bool × Bool) × H) :
    splitCoordPairEquiv j H p = (p.1 j, (fun k => p.1 k.1, p.2)) := by rfl

theorem splitCoordPairEquiv_symm_apply {n : ℕ} (j : Fin n) (H : Type*)
    (q : (Bool × Bool) × (({k : Fin n // k ≠ j} → Bool × Bool) × H)) :
    (splitCoordPairEquiv j H).symm q =
      (fun k => if h : k = j then q.1 else q.2.1 ⟨k, h⟩, q.2.2) := by rfl

/-- Combining per-qubit-pair closeness to `|ψ_θ⟩` into joint closeness to `|ψ_θ⟩^{⊗ n} ⊗ |extra⟩`,
using Claim 2.4 (`many_epr_states_stabilized`). -/
theorem many_psiTheta_stabilized {n : ℕ} {L_A L_B : Type*}
    [Fintype L_A] [Fintype L_B]
    (θ : ℝ)
    {ψ : EuclideanSpace ℂ (((Fin n → Bool) × L_A) × ((Fin n → Bool) × L_B))}
    (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ j : Fin n,
      ∃ φ_j : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)),
        ‖reindexVec (splitCoordPairEquiv j (L_A × L_B)) (reindexVec (pairRegsEquiv n L_A L_B) ψ) -
          tensorVec (psiTheta θ) φ_j‖ ≤ δ) :
    ∃ extra : EuclideanSpace ℂ (L_A × L_B), ‖extra‖ = 1 ∧
      ‖ψ - reindexVec (Equiv.prodProdProdComm (Fin n → Bool) L_A (Fin n → Bool) L_B).symm
        (tensorVec (psiThetaTensorPower θ n) extra)‖ ≤ Real.sqrt (2 * (n : ℝ)) * δ := by
  classical
  let V := psiThetaBasisTensorPow θ n
  have hV : IsReflection V := psiThetaBasisTensorPow_isReflection θ n
  let ψ_reg : EuclideanSpace ℂ ((Fin n → Bool × Bool) × (L_A × L_B)) :=
    reindexVec (pairRegsEquiv n L_A L_B) ψ
  let ψ_rot : EuclideanSpace ℂ ((Fin n → Bool × Bool) × (L_A × L_B)) :=
    applyOp (V ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) ψ_reg
  have hψ_rot : ‖ψ_rot‖ = 1 := by
    rw [norm_applyOp_reflection (hV.kronecker IsReflection.one), norm_reindexVec, hψ]
  have hcoord (j : Fin n) :
      ∃ φ'_j : EuclideanSpace ℂ (({k : Fin n // k ≠ j} → Bool × Bool) × (L_A × L_B)),
        ‖ψ_rot - insertCoordVec j (false, false) φ'_j‖ ≤ δ := by
    obtain ⟨φ_j, hφ_j⟩ := hpair j
    let V_rest :
        Matrix ({k : Fin n // k ≠ j} → Bool × Bool) ({k : Fin n // k ≠ j} → Bool × Bool) ℂ :=
      fun x y => ∏ k : {k : Fin n // k ≠ j}, psiThetaBasisMatrix θ (x k) (y k)
    refine ⟨applyOp (V_rest ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) φ_j, ?_⟩
    have htarget :
        insertCoordVec j (false, false)
            (applyOp (V_rest ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) φ_j) =
          applyOp (V ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ))
            (reindexVec (splitCoordPairEquiv j (L_A × L_B)).symm
              (tensorVec (psiTheta θ) φ_j)) := by
      ext ⟨x, h⟩
      rw [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type]
      have hfactor :
          ∑ y : Fin n → Bool × Bool, ∑ h' : L_A × L_B,
              (V ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) (x, h) (y, h') *
                (reindexVec (splitCoordPairEquiv j (L_A × L_B)).symm
                  (tensorVec (psiTheta θ) φ_j)).ofLp (y, h') =
            (∑ a : Bool × Bool, psiThetaBasisMatrix θ (x j) a * (psiTheta θ).ofLp a) *
              (∑ r : {k : Fin n // k ≠ j} → Bool × Bool,
                V_rest (fun k => x k.1) r * φ_j.ofLp (r, h)) := by
        have hsum_h (y : Fin n → Bool × Bool) :
            ∑ h' : L_A × L_B, (V ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ)) (x, h) (y, h') *
                (reindexVec (splitCoordPairEquiv j (L_A × L_B)).symm
                  (tensorVec (psiTheta θ) φ_j)).ofLp (y, h') =
              V x y * ((psiTheta θ).ofLp (y j) * φ_j.ofLp (fun k => y k.1, h)) := by
          rw [Finset.sum_eq_single h]
          · simp [kroneckerMap_apply, splitCoordPairEquiv]
          · intro h' _ hh'; simp [kroneckerMap_apply, Ne.symm hh']
          · intro hn; exact absurd (Finset.mem_univ h) hn
        simp_rw [hsum_h]
        let es : ((Bool × Bool) × ({k : Fin n // k ≠ j} → Bool × Bool)) ≃ (Fin n → Bool × Bool) :=
          { toFun := fun p k => if hk : k = j then p.1 else p.2 ⟨k, hk⟩
            invFun := fun y => (y j, fun k => y k.1)
            left_inv := fun p =>
              Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
            right_inv := fun y => by
              funext k; by_cases hk : k = j
              · subst hk; simp
              · simp [hk] }
        rw [← es.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hVsplit :
            V x (es (a, r)) = psiThetaBasisMatrix θ (x j) a * V_rest (fun k => x k.1) r := by
          simp only [V, psiThetaBasisTensorPow, V_rest,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          congr 1
          · simp [es]
          · refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.mk.inj h)
              (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
              (fun k hk => by simp [es, Finset.ne_of_mem_erase hk])
        have h1 : es (a, r) j = a := by simp [es]
        have h2 : (fun k : {k : Fin n // k ≠ j} => es (a, r) k.1) = r := by
          funext ⟨k, hk⟩; simp [es, hk]
        rw [hVsplit, h1, h2]
        ring
      rw [hfactor]
      have hfirst : ∑ a : Bool × Bool, psiThetaBasisMatrix θ (x j) a * (psiTheta θ).ofLp a =
          if x j = (false, false) then 1 else 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) => v.ofLp (x j))
          (show applyOp (psiThetaBasisMatrix θ) (psiTheta θ) = ket (false, false) by
            rw [← applyOp_psiThetaBasisMatrix_ket_zero θ, ← applyOp_mul,
              (psiThetaBasisMatrix_isReflection θ).mul_self, applyOp_one])
        simpa [applyOp_apply, mulVec, dotProduct, ket_apply, eq_comm] using h0
      rw [hfirst]
      by_cases hxj : x j = (false, false)
      · simp only [hxj, ↓reduceIte, one_mul, insertCoordVec_apply, applyOp_apply, mulVec,
          dotProduct]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single h]
        · simp [kroneckerMap_apply]
        · intro h' _ hh'; simp [kroneckerMap_apply, Ne.symm hh']
        · intro hn; exact absurd (Finset.mem_univ h) hn
      · simp [hxj]
    rw [htarget, ← applyOp_map_sub, norm_applyOp_reflection (hV.kronecker IsReflection.one)]
    have heq : ‖ψ_reg - reindexVec (splitCoordPairEquiv j (L_A × L_B)).symm
        (tensorVec (psiTheta θ) φ_j)‖ =
      ‖reindexVec (splitCoordPairEquiv j (L_A × L_B)) ψ_reg - tensorVec (psiTheta θ) φ_j‖ := by
      rw [← norm_reindexVec (splitCoordPairEquiv j (L_A × L_B)), reindexVec_sub]
      congr 2
      ext p; simp [reindexVec_apply]
    rw [heq]
    exact hφ_j
  choose φ' hφ' using hcoord
  obtain ⟨extra, hextra, hdist⟩ :=
    many_epr_states_stabilized (false, false) hψ_rot φ' hδ hφ'
  refine ⟨extra, hextra, ?_⟩
  have hback :
      applyOp (V ⊗ₖ (1 : Matrix (L_A × L_B) (L_A × L_B) ℂ))
          (tensorVec (ket (fun _ : Fin n => (false, false))) extra) =
        tensorVec (ancillaState n θ) extra := by
    rw [applyOp_kronecker_tensorVec, applyOp_psiThetaBasisTensorPow_ket_zero, applyOp_one]
  have hdist2 : ‖ψ_reg - tensorVec (ancillaState n θ) extra‖ ≤ Real.sqrt (2 * (n : ℝ)) * δ := by
    rw [← norm_applyOp_reflection (hV.kronecker IsReflection.one)
        (ψ_reg - tensorVec (ancillaState n θ) extra),
      applyOp_map_sub, ← hback, ← applyOp_mul, ← mul_kronecker_mul, hV.mul_self, Matrix.mul_one,
      one_kronecker_one, applyOp_one]
    exact hdist
  refine le_trans (le_of_eq ?_) hdist2
  rw [← norm_reindexVec (pairRegsEquiv n L_A L_B), reindexVec_sub]
  congr 2
  ext ⟨x, ⟨a, b⟩⟩
  simp only [reindexVec_apply, pairRegsEquiv, Equiv.coe_fn_symm_mk, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, tensorVec_apply, ancillaState_apply, psiThetaTensorPower_apply]

end Papers.arxiv_1610_00771
