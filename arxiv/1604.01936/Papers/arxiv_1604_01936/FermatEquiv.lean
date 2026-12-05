module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Papers.arxiv_1604_01936.Defs

import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
import PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Smooth Hermitian Hypersurfaces and Equivalence with Fermat Hypersurfaces (`arXiv:1604.01936`)

This module formalizes Proposition 1.1 (`Thesis.tex:35-43`, `645-654`) of
Thanh Hoai Hoang, *"Degeneration of Fermat hypersurfaces in positive characteristic"*
(`arXiv:1604.01936`), proved unconditionally under standard Lean axioms.

Over an algebraically closed field $k$ of characteristic $p > 0$, for $q = p^e$ ($e > 0$),
$n \ge 1$, and a nonzero $(n + 1) \times (n + 1)$ matrix $A$, the following four conditions are
equivalent (`shimadaProp_tfae`):
1. $\mathrm{rank}(A) = n + 1$ (equivalently $\det A \neq 0$);
2. the projective hypersurface scheme $X_A = \mathrm{Proj}(k[X_0,\dots,X_n]/(f_A))$ is smooth
   over $\mathrm{Spec}\,k$ (equivalently $f_A$ is a smooth hypersurface form);
3. $X_A$ is isomorphic as a scheme to the Fermat hypersurface $X_1$ of degree $q + 1$;
4. $A \sim I_{n+1}$, i.e. there exists $T \in \mathrm{GL}_{n+1}(k)$ with $T^{\mathsf T} A T^{(q)} =
   I_{n+1}$.

## Main declarations

- `Papers.arxiv_1604_01936.exists_hermitianEquiv_one_of_det_ne_zero`,
  `Papers.arxiv_1604_01936.isUnit_det_imp_hermitianEquiv_one`,
  `Papers.arxiv_1604_01936.hermitianEquiv_hermitianForm_of_rank_eq`:
  full-rank congruence `HermitianEquiv (p ^ e) A 1` for arbitrary `Fin m`.
- `Papers.arxiv_1604_01936.hermitianScheme_iso_fermat_of_hermitianEquiv_one`:
  scheme isomorphism `hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) 1` over `Spec (.of k)`
  from `HermitianEquiv (p ^ e) A 1`.
- `Papers.arxiv_1604_01936.isSmoothHypersurfaceForm_of_forall_isRegularLocalRing_stalk`:
  regularity of every local ring of a projective hypersurface implies smoothness of its form.
- `Papers.arxiv_1604_01936.isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq`,
  `Papers.arxiv_1604_01936.smooth_hermitianScheme_iff_rank_eq`:
  characterizations of smoothness of $f_A$ and $X_A$ by $\mathrm{rank}(A) = n + 1$.
- `Papers.arxiv_1604_01936.shimadaProp_tfae`,
  `Papers.arxiv_1604_01936.shimadaProp_i_iff_iv`,
  `Papers.arxiv_1604_01936.shimadaProp_i_iff_ii`,
  `Papers.arxiv_1604_01936.shimadaProp_ii_iff_iii`,
  `Papers.arxiv_1604_01936.shimadaProp_iii_iff_iv`,
  `Papers.arxiv_1604_01936.shimadaProp_i_iff_iii`:
  the four-way equivalence and all pairwise equivalences.
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

universe u

section MatrixRankHelpers

private lemma rank_eq_card_iff_det_ne_zero {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι k) : A.rank = Fintype.card ι ↔ A.det ≠ 0 := by
  constructor
  · intro hr hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hne : Nontrivial (LinearMap.ker A.mulVecLin) :=
      ⟨⟨⟨v, hv⟩, 0, by simpa [Subtype.ext_iff] using hv0⟩⟩
    have hker : 0 < Module.finrank k (LinearMap.ker A.mulVecLin) := Module.finrank_pos
    have hdim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    change A.rank + Module.finrank k (LinearMap.ker A.mulVecLin) = Fintype.card ι at hdim
    omega
  · exact Matrix.rank_of_det_ne_zero

private lemma rank_eq_iff_det_ne_zero {k : Type*} [Field k] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) k) : A.rank = m ↔ A.det ≠ 0 := by
  simpa using rank_eq_card_iff_det_ne_zero A

end MatrixRankHelpers

section HermitianCongruenceDiagonalization

private lemma hermitianPairing_pow_q {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {m : ℕ} {B : Matrix (Fin m) (Fin m) k}
    (hB : Bᵀ = frobMatrix (p ^ e) B) (x y : Fin m → k)
    (hy : ∀ j, y j ^ (p ^ (2 * e)) = y j) :
    (x ⬝ᵥ (B *ᵥ (fun j ↦ y j ^ (p ^ e)))) ^ (p ^ e) =
      y ⬝ᵥ (B *ᵥ (fun i ↦ x i ^ (p ^ e))) := by
  let q := p ^ e
  let φ := iterateFrobenius k p e
  have hq2 : ∀ j, (y j ^ q) ^ q = y j := fun j ↦ by
    rw [← pow_mul, ← pow_add, ← two_mul]
    exact hy j
  have hBji : ∀ i j, B i j ^ q = B j i := fun i j ↦ by
    have h := congrFun (congrFun hB.symm i) j
    simpa [frobMatrix_apply, Matrix.transpose_apply] using h
  have hdot : (x ⬝ᵥ (B *ᵥ (fun j ↦ y j ^ q))) =
      ∑ i : Fin m, ∑ j : Fin m, B i j * x i * y j ^ q := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdot' : (y ⬝ᵥ (B *ᵥ (fun i ↦ x i ^ q))) =
      ∑ j : Fin m, ∑ i : Fin m, B j i * y j * x i ^ q := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot, hdot']
  change φ (∑ i : Fin m, ∑ j : Fin m, B i j * x i * y j ^ q) = _
  rw [map_sum]
  simp only [map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [φ, iterateFrobenius_def]
  dsimp only [q]
  rw [hBji i j, hq2 j]
  ring

private lemma exists_hermitian_anisotropic_vec {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {r : ℕ}
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hBdet : B.det ≠ 0)
    (hB : Bᵀ = frobMatrix (p ^ e) B) :
    ∃ v : Fin (r + 1) → k, (∀ i, v i ^ (p ^ (2 * e)) = v i) ∧
      v ⬝ᵥ (B *ᵥ (fun i ↦ v i ^ (p ^ e))) ≠ 0 := by
  classical
  let q := p ^ e
  have hq : 1 < q := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by decide)
  have hpow2 : p ^ (2 * e) = q ^ 2 := by rw [two_mul, pow_add, sq]
  by_cases hdiag : ∃ i : Fin (r + 1), B i i ≠ 0
  · obtain ⟨i, hi⟩ := hdiag
    refine ⟨Pi.single i (1 : k), fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji, zero_pow (pow_pos (Fact.out : p.Prime).pos (2 * e)).ne']
    · have hq0 : q ≠ 0 := by dsimp only [q]; positivity
      have hpow : (fun j ↦ (Pi.single i (1 : k) j) ^ q) = Pi.single i (1 : k) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, zero_pow hq0]
      rw [hpow]
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hi
  · push Not at hdiag
    have hB0 : B ≠ 0 := fun h ↦ by
      rw [h, Matrix.det_zero] at hBdet
      exact hBdet rfl
    have hex : ∃ i j : Fin (r + 1), B i j ≠ 0 := by
      by_contra! h
      exact hB0 (Matrix.ext fun i j ↦ h i j)
    obtain ⟨i, j, hij⟩ := hex
    have hij_ne : i ≠ j := fun h ↦ by subst h; exact hij (hdiag i)
    let P : Polynomial k := Polynomial.X ^ (q ^ 2) - Polynomial.X
    let Q : Polynomial k :=
      Polynomial.C (B i j) * Polynomial.X ^ q + Polynomial.C (B i j ^ q) * Polynomial.X
    have hp_dvd : (p : k) = 0 := CharP.cast_eq_zero k p
    have hq2_cast : ((q ^ 2 : ℕ) : k) = 0 := by
      have hp_dvd_q2 : p ∣ q ^ 2 := dvd_pow (dvd_pow_self p he.ne') (by decide)
      obtain ⟨m, hm⟩ := hp_dvd_q2
      rw [hm, Nat.cast_mul, hp_dvd, zero_mul]
    have hderiv : Polynomial.derivative P = -1 := by
      simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, hq2_cast]
    have hsep : P.Separable := by
      rw [Polynomial.Separable, hderiv]
      exact ⟨0, -1, by simp⟩
    have hP0 : P ≠ 0 := by
      intro h0
      have := congrArg Polynomial.derivative h0
      rw [hderiv, Polynomial.derivative_zero] at this
      exact one_ne_zero (neg_eq_zero.mp this)
    have hPdeg : P.natDegree = q ^ 2 := by
      have hlt : (Polynomial.X : Polynomial k).natDegree <
          ((Polynomial.X : Polynomial k) ^ (q ^ 2)).natDegree := by
        simpa using hq2
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hPcard : P.roots.toFinset.card = q ^ 2 := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hPdeg]
    have hQcoeff : Q.coeff q = B i j := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
      simp [hq.ne']
    have hQ0 : Q ≠ 0 := fun h0 ↦ hij (by rw [← hQcoeff, h0, Polynomial.coeff_zero])
    have hQdeg : Q.natDegree ≤ q := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using hq.le)
    have hQcard : Q.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg)
    have hlt_card : Q.roots.toFinset.card < P.roots.toFinset.card := by
      rw [hPcard]
      calc Q.roots.toFinset.card ≤ q := hQcard
        _ = q * 1 := (mul_one q).symm
        _ < q * q := Nat.mul_lt_mul_of_pos_left hq (by omega)
        _ = q ^ 2 := (sq q).symm
    have hnot_sub : ¬ P.roots.toFinset ⊆ Q.roots.toFinset := fun hsub ↦
      Nat.not_le.mpr hlt_card (Finset.card_le_card hsub)
    obtain ⟨α, hαP, hαQ⟩ := Finset.not_subset.mp hnot_sub
    have hαP' : α ^ (p ^ (2 * e)) = α := by
      have hr := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hαP)
      simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero] at hr
      simpa [hpow2] using hr
    have hαQ' : B i j * α ^ q + B i j ^ q * α ≠ 0 := by
      have hr : ¬ Q.IsRoot α := fun hr ↦
        hαQ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr hr))
      simpa [Q, Polynomial.IsRoot] using hr
    let v : Fin (r + 1) → k := Pi.single i (1 : k) + α • Pi.single j (1 : k)
    refine ⟨v, fun l ↦ ?_, ?_⟩
    · by_cases hli : l = i
      · subst hli; simp [v, hij_ne]
      · by_cases hlj : l = j
        · subst hlj; simp [v, hij_ne.symm, hαP']
        · simp [v, hli, hlj, zero_pow (pow_pos (Fact.out : p.Prime).pos (2 * e)).ne']
    · have hdot : v ⬝ᵥ (B *ᵥ (fun l ↦ v l ^ q)) =
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), v a * B a b * v b ^ q := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have hq0 : q ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
      have hv_pow : ∀ b : Fin (r + 1), v b ^ q =
          Pi.single (M := fun _ ↦ k) i 1 b + α ^ q * Pi.single (M := fun _ ↦ k) j 1 b := fun b ↦ by
        by_cases hbi : b = i
        · subst hbi; simp [v, hij_ne]
        · by_cases hbj : b = j
          · subst hbj; simp [v, hij_ne.symm]
          · simp [v, hbi, hbj, zero_pow hq0]
      have hsum_b : ∀ a : Fin (r + 1),
          (∑ b : Fin (r + 1), v a * B a b * v b ^ q) =
            v a * B a i + v a * B a j * α ^ q := fun a ↦ by
        rw [Finset.sum_eq_add i j hij_ne]
        · simp [hv_pow, hij_ne, hij_ne.symm, mul_assoc]
        · intro b _ ⟨hbi, hbj⟩
          rw [hv_pow, Pi.single_eq_of_ne hbi, Pi.single_eq_of_ne hbj, mul_zero, add_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hBji : B j i = B i j ^ q := by
        have h := congrFun (congrFun hB.symm i) j
        simpa [q, frobMatrix_apply, Matrix.transpose_apply] using h.symm
      rw [hdot]
      simp_rw [hsum_b]
      rw [Finset.sum_eq_add i j hij_ne]
      · simp only [v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij_ne,
          Pi.single_eq_of_ne hij_ne.symm, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero,
          zero_add, hdiag i, hdiag j, zero_mul, mul_one, hBji]
        simpa [mul_assoc, mul_comm α (B i j ^ q)] using hαQ'
      · intro a _ ⟨hai, haj⟩
        simp [v, hai, haj]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def blockOneDiagGL {r : ℕ} {R : Type*} [CommRing R] (T : GL (Fin r) R) :
    GL (Fin (r + 1)) R := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ T.val i' j') j) i
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ T.inv i' j') j) i
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · simp [M, N]
    · simp [M, N, (Fin.succ_ne_zero j').symm]
    · simp [M, N, Fin.succ_ne_zero i']
    · simpa [M, N, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using
        Matrix.ext_iff.mpr T.val_inv i' j'
  have hNM : N * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · simp [M, N]
    · simp [M, N, (Fin.succ_ne_zero j').symm]
    · simp [M, N, Fin.succ_ne_zero i']
    · simpa [M, N, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using
        Matrix.ext_iff.mpr T.inv_val i' j'
  exact ⟨M, N, hMN, hNM⟩

private lemma hermitianEquiv_one_of_hermitian_aux {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) k), B.det ≠ 0 → Bᵀ = frobMatrix (p ^ e) B →
      HermitianEquiv (p ^ e) B 1
  | 0, _, _, _ => (hermitianEquiv_iff _ _ _).mpr ⟨1, by ext i; exact Fin.elim0 i⟩
  | r + 1, B, hBdet, hB => by
    let q := p ^ e
    have hq0 : q ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
    have hq2_B : ∀ i j, B i j ^ (p ^ (2 * e)) = B i j := fun i j ↦ by
      have h1 : frobMatrix q (frobMatrix q B) = B := by
        rw [← hB, ← frobMatrix_transpose, ← hB, Matrix.transpose_transpose]
      have h2 := congrFun (congrFun h1 i) j
      rw [frobMatrix_frobMatrix, ← pow_add, ← two_mul] at h2
      simpa [frobMatrix_apply] using h2
    obtain ⟨v₀, hv₀_fix, hc0⟩ := exists_hermitian_anisotropic_vec p he hBdet hB
    let c := v₀ ⬝ᵥ (B *ᵥ (fun i ↦ v₀ i ^ q))
    have hc_pow : c ^ q = c := hermitianPairing_pow_q p e hB v₀ v₀ hv₀_fix
    obtain ⟨γ, hγ⟩ := exists_pow_eq_of_isAlgClosed (k := k) (Nat.succ_pos q) c⁻¹
    have hγ0 : γ ≠ 0 := fun h ↦ by
      rw [h, zero_pow (Nat.succ_ne_zero q)] at hγ
      exact inv_ne_zero hc0 hγ.symm
    have hγ_fix : γ ^ (p ^ (2 * e)) = γ := by
      have hq1 : (γ ^ (q + 1)) ^ q = γ ^ (q + 1) := by
        rw [hγ, inv_pow, hc_pow]
      have hpow_mul : (γ ^ (q + 1)) ^ q = γ ^ (p ^ (2 * e)) * γ ^ q := by
        rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, two_mul, pow_add, ← sq]
      rw [hpow_mul, pow_succ'] at hq1
      exact mul_right_cancel₀ (pow_ne_zero q hγ0) hq1
    let v : Fin (r + 1) → k := γ • v₀
    have hv_fix : ∀ i, v i ^ (p ^ (2 * e)) = v i := fun i ↦ by
      simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, hγ_fix, hv₀_fix i]
    have hv_dot : v ⬝ᵥ (B *ᵥ (fun i ↦ v i ^ q)) = 1 := by
      have hdot : v ⬝ᵥ (B *ᵥ (fun i ↦ v i ^ q)) = γ ^ (q + 1) * c := by
        simp only [v, c, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hdot, hγ, inv_mul_cancel₀ hc0]
    let u : Fin (r + 1) → k := B *ᵥ (fun i ↦ v i ^ q)
    have hvu : v ⬝ᵥ u = 1 := hv_dot
    have hu_fix : ∀ i, u i ^ (p ^ (2 * e)) = u i := fun i ↦ by
      let φ := iterateFrobenius k p (2 * e)
      change φ (∑ j : Fin (r + 1), B i j * v j ^ q) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, hq2_B i j, ← pow_mul, mul_comm q,
        pow_mul, hv_fix j]
    have hex_u : ∃ i₀ : Fin (r + 1), u i₀ ≠ 0 := by
      by_contra! hu0
      have h0 : v ⬝ᵥ u = 0 := by simp [dotProduct, hu0]
      exact one_ne_zero (hvu.symm.trans h0)
    obtain ⟨i₀, hi₀⟩ := hex_u
    let w : Fin r → Fin (r + 1) → k := fun j ↦
      Pi.single (i₀.succAbove j) 1 - (u (i₀.succAbove j) / u i₀) • Pi.single i₀ 1
    have hw_fix : ∀ j i, w j i ^ (p ^ (2 * e)) = w j i := fun j i ↦ by
      let φ := iterateFrobenius k p (2 * e)
      have hratio : φ (u (i₀.succAbove j) / u i₀) = u (i₀.succAbove j) / u i₀ := by
        rw [map_div₀, iterateFrobenius_def, iterateFrobenius_def, hu_fix, hu_fix]
      change φ (w j i) = w j i
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hratio]
      congr 1 <;> by_cases h : i = i₀.succAbove j <;> by_cases h' : i = i₀ <;>
        simp [h, h', map_one, map_zero]
    have hw_dot : ∀ j : Fin r, w j ⬝ᵥ u = 0 := fun j ↦ by
      simp only [w, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_assoc]
      rw [← Finset.mul_sum, Finset.sum_ite_eq']
      simp [hi₀]
    let Pmat : Matrix (Fin (r + 1)) (Fin (r + 1)) k := Matrix.of fun i a ↦
      Fin.cases (v i) (fun j ↦ w j i) a
    have hP_fix : ∀ i a, Pmat i a ^ (p ^ (2 * e)) = Pmat i a := fun i a ↦
      Fin.cases (hv_fix i) (fun j ↦ hw_fix j i) a
    have hP_li : LinearIndependent k Pmat.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg a
      have hg_dot : (∑ x : Fin (r + 1), g x • Pmat.col x) ⬝ᵥ u = 0 := by
        rw [hg, zero_dotProduct]
      have hg0 : g 0 = 0 := by
        have hcol0 : Pmat.col 0 = v := by ext i; simp [Pmat]
        have hcols : ∀ j : Fin r, Pmat.col j.succ = w j := fun j ↦ by ext i; simp [Pmat]
        have hsum : (∑ x : Fin (r + 1), g x • Pmat.col x) ⬝ᵥ u =
            ∑ x : Fin (r + 1), g x * (Pmat.col x ⬝ᵥ u) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
            mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [hsum, Fin.sum_univ_succ] at hg_dot
        simp only [hcol0, hcols, hvu, hw_dot, mul_one, mul_zero, Finset.sum_const_zero,
          add_zero] at hg_dot
        exact hg_dot
      refine Fin.cases hg0 (fun j₀ ↦ ?_) a
      have hj₀ := congrFun hg (i₀.succAbove j₀)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_succ, hg0, zero_mul, zero_add] at hj₀
      rw [Finset.sum_eq_single j₀] at hj₀
      · have hne : i₀.succAbove j₀ ≠ i₀ := Fin.succAbove_ne i₀ j₀
        have hwj : Pmat.col j₀.succ (i₀.succAbove j₀) = 1 := by
          simp [Pmat, w, hne]
        rw [hwj, mul_one] at hj₀
        exact hj₀
      · intro j _ hjj₀
        have hne1 : i₀.succAbove j₀ ≠ i₀.succAbove j :=
          fun h ↦ hjj₀ (Fin.succAbove_right_injective h).symm
        have hne2 : i₀.succAbove j₀ ≠ i₀ := Fin.succAbove_ne i₀ j₀
        have hwj : Pmat.col j.succ (i₀.succAbove j₀) = 0 := by
          simp [Pmat, w, hne1, hne2]
        rw [hwj, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j₀)).elim
    have hP_det : Pmat.det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det Pmat |>.mp
        (Matrix.linearIndependent_col_iff_isUnit.mp hP_li)).ne_zero
    let P : GL (Fin (r + 1)) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hP_det
    let B' := (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k)ᵀ * B *
      frobMatrix q (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    have hBB' : HermitianEquiv q B B' := (hermitianEquiv_iff _ _ _).mpr ⟨P, rfl⟩
    have hB'det : B'.det ≠ 0 := (hBB'.det_ne_zero_iff p e).mp hBdet
    have hB'_herm : B'ᵀ = frobMatrix q B' := by
      have hPfrob : frobMatrix q (frobMatrix q (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k)) =
          (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k) := by
        ext i a
        rw [frobMatrix_frobMatrix, ← pow_add, ← two_mul, frobMatrix_apply]
        exact hP_fix i a
      rw [frobMatrix_mul p e, frobMatrix_mul p e, ← frobMatrix_transpose, hPfrob, ← hB]
      simp only [B', Matrix.transpose_mul, Matrix.transpose_transpose, frobMatrix_transpose,
        Matrix.mul_assoc]
      rfl
    have hB'_entry : ∀ a b, B' a b = Pmat.col a ⬝ᵥ (B *ᵥ (fun i ↦ Pmat.col b i ^ q)) := by
      intro a b
      have hP : (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k) = Pmat := rfl
      rw [show B' = Pmatᵀ * B * frobMatrix q Pmat from by simp only [B', hP]]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, dotProduct,
        Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Matrix.col_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hB'00 : B' 0 0 = 1 := by
      rw [hB'_entry 0 0]
      have hcol0 : Pmat.col 0 = v := by ext i; simp [Pmat]
      rw [hcol0, hv_dot]
    have hB'j0 : ∀ j : Fin r, B' j.succ 0 = 0 := fun j ↦ by
      rw [hB'_entry j.succ 0]
      have hcol0 : Pmat.col 0 = v := by ext i; simp [Pmat]
      have hcolj : Pmat.col j.succ = w j := by ext i; simp [Pmat]
      rw [hcol0, hcolj, hw_dot j]
    have hB'0j : ∀ j : Fin r, B' 0 j.succ = 0 := fun j ↦ by
      have hpow : B' 0 j.succ ^ q = 0 := by
        have h := congrFun (congrFun hB'_herm.symm 0) j.succ
        rw [frobMatrix_apply, Matrix.transpose_apply, hB'j0 j] at h
        exact h
      exact (pow_eq_zero_iff hq0).mp hpow
    let Bsub : Matrix (Fin r) (Fin r) k := Matrix.of fun i j ↦ B' i.succ j.succ
    have hBsub_det : Bsub.det ≠ 0 := by
      have hdet : B'.det = Bsub.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin r, (-1 : k) ^ (i.succ : ℕ) * B' i.succ 0 *
            (B'.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hB'j0 i, mul_zero, zero_mul]
        rw [hrest, add_zero]
        simp [hB'00, Bsub, Matrix.submatrix]
      rwa [← hdet]
    have hBsub_herm : Bsubᵀ = frobMatrix q Bsub := by
      ext i j
      have h := congrFun (congrFun hB'_herm i.succ) j.succ
      simpa [Bsub, frobMatrix_apply] using h
    obtain ⟨Tsub, hTsub⟩ := (hermitianEquiv_iff _ _ _).mp
      (hermitianEquiv_one_of_hermitian_aux p he r Bsub hBsub_det hBsub_herm)
    let Q := blockOneDiagGL Tsub
    have hB'1 : HermitianEquiv q B' 1 := by
      refine (hermitianEquiv_iff _ _ _).mpr ⟨Q, ?_⟩
      ext i j
      have h_mul : ((Q : Matrix (Fin (r + 1)) (Fin (r + 1)) k)ᵀ * B' *
          frobMatrix q (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) k)) i j =
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), Q.val a i * B' a b * Q.val b j ^ q := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h_mul]
      refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
        (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · rw [Fin.sum_univ_succ]
        simp [Q, blockOneDiagGL, Fin.sum_univ_succ, hB'00, zero_pow hq0]
      · rw [Fin.sum_univ_succ]
        have h0 : ∑ b : Fin (r + 1), Q.val 0 0 * B' 0 b * Q.val b j'.succ ^ q = 0 := by
          rw [Fin.sum_univ_succ]
          simp [Q, blockOneDiagGL, zero_pow hq0, hB'0j]
        have hr : ∑ a' : Fin r, ∑ b : Fin (r + 1),
            Q.val a'.succ 0 * B' a'.succ b * Q.val b j'.succ ^ q = 0 :=
          Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [Q, blockOneDiagGL]
        rw [h0, hr, add_zero]
        simp [(Fin.succ_ne_zero j').symm]
      · have hr : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            Q.val a i'.succ * B' a b * Q.val b 0 ^ q = 0 := by
          rw [Fin.sum_univ_succ]
          have h0 : ∑ b : Fin (r + 1), Q.val 0 i'.succ * B' 0 b * Q.val b 0 ^ q = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [Q, blockOneDiagGL]
          have h1 : ∑ a' : Fin r, ∑ b : Fin (r + 1),
              Q.val a'.succ i'.succ * B' a'.succ b * Q.val b 0 ^ q = 0 :=
            Finset.sum_eq_zero fun a' _ ↦ by
              rw [Fin.sum_univ_succ]
              simp [Q, blockOneDiagGL, zero_pow hq0, hB'j0 a']
          rw [h0, h1, zero_add]
        simpa using hr
      · rw [Fin.sum_univ_succ]
        have h0 : ∑ b : Fin (r + 1), Q.val 0 i'.succ * B' 0 b * Q.val b j'.succ ^ q = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [Q, blockOneDiagGL]
        rw [h0, zero_add]
        have hT := congrFun (congrFun hTsub i') j'
        have hT' : ∑ a' : Fin r, ∑ b' : Fin r,
            Tsub.val a' i' * Bsub a' b' * Tsub.val b' j' ^ q =
            (1 : Matrix (Fin r) (Fin r) k) i' j' := by
          rw [Finset.sum_comm]
          simpa [q, Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Finset.sum_mul,
            mul_assoc] using hT
        trans ∑ a' : Fin r, ∑ b' : Fin r, Tsub.val a' i' * Bsub a' b' * Tsub.val b' j' ^ q
        · refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Fin.sum_univ_succ]
          simp [Q, blockOneDiagGL, Bsub, zero_pow hq0]
        · simpa [Matrix.one_apply, Fin.succ_inj] using hT'
    exact hermitianEquiv_trans p e hBB' hB'1

/-- **Lang's theorem application**: any invertible square matrix `A` over an algebraically closed
field `k` of characteristic `p > 0` is Hermitian-congruent (`HermitianEquiv`) to the identity
matrix `1` with respect to `q = p ^ e` (`0 < e`). -/
theorem exists_hermitianEquiv_one_of_det_ne_zero {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    {A : Matrix (Fin m) (Fin m) k} (hA : A.det ≠ 0) :
    HermitianEquiv (p ^ e) A 1 := by
  let q := p ^ e
  let AGL : GL (Fin m) k := Matrix.GeneralLinearGroup.mkOfDetNeZero A hA
  let AGLT : GL (Fin m) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Aᵀ (by simpa using hA)
  let N : GL (Fin m) k := AGLT⁻¹ * frobGL p e AGL
  obtain ⟨B₀, hB₀⟩ := Matrix.GeneralLinearGroup.exists_inv_mul_frobeniusEnd_eq (Fin m) k p
    (by omega : 0 < 2 * e) N
  let C : GL (Fin m) k := B₀⁻¹
  have hC : N * Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) C = C := by
    calc N * Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) C
      _ = (B₀⁻¹ * Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) B₀) *
            (Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) B₀)⁻¹ := by
          rw [hB₀, map_inv]
      _ = C := mul_inv_cancel_right _ _
  have hC_mat : Aᵀ * (C : Matrix (Fin m) (Fin m) k) =
      frobMatrix q A * frobMatrix q (frobMatrix q (C : Matrix (Fin m) (Fin m) k)) := by
    have hmul : AGLT * N = frobGL p e AGL := by
      simp [N, ← mul_assoc]
    have hmul' : AGLT * C = frobGL p e AGL *
        Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) C := by
      conv_lhs => rw [← hC]
      rw [← mul_assoc, hmul]
    have hcoe := congrArg (fun g : GL (Fin m) k ↦ (g : Matrix (Fin m) (Fin m) k)) hmul'
    simp only [Matrix.GeneralLinearGroup.coe_mul, coe_frobGL] at hcoe
    have hAGLT : (AGLT : Matrix (Fin m) (Fin m) k) = Aᵀ := rfl
    have hAGL : (AGL : Matrix (Fin m) (Fin m) k) = A := rfl
    have hfrob2 : (Matrix.GeneralLinearGroup.frobeniusEnd (Fin m) k p (2 * e) C :
        Matrix (Fin m) (Fin m) k) = frobMatrix q (frobMatrix q (C : Matrix (Fin m) (Fin m) k)) := by
      ext i j
      rw [Matrix.GeneralLinearGroup.val_frobeniusEnd_apply, frobMatrix_frobMatrix, ← pow_add,
        ← two_mul, frobMatrix_apply]
    rwa [hAGLT, hAGL, hfrob2] at hcoe
  let B : Matrix (Fin m) (Fin m) k :=
    (C : Matrix (Fin m) (Fin m) k)ᵀ * A * frobMatrix q (C : Matrix (Fin m) (Fin m) k)
  have hAB : HermitianEquiv q A B := (hermitianEquiv_iff _ _ _).mpr ⟨C, rfl⟩
  have hBdet : B.det ≠ 0 := (hAB.det_ne_zero_iff p e).mp hA
  have hBherm : Bᵀ = frobMatrix q B := by
    simp only [B, q, Matrix.transpose_mul, Matrix.transpose_transpose, frobMatrix_transpose]
    rw [frobMatrix_mul p e, frobMatrix_mul p e, ← frobMatrix_transpose, Matrix.mul_assoc]
    dsimp only [q] at hC_mat
    rw [← hC_mat]
  exact hermitianEquiv_trans p e hAB
    (hermitianEquiv_one_of_hermitian_aux p he m B hBdet hBherm)

/-- If `A.det` is a unit, then `HermitianEquiv (p ^ e) A 1`. -/
theorem isUnit_det_imp_hermitianEquiv_one {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    {A : Matrix (Fin m) (Fin m) k} (hA : IsUnit A.det) :
    HermitianEquiv (p ^ e) A 1 :=
  exists_hermitianEquiv_one_of_det_ne_zero p he hA.ne_zero

/-- Full rank `A.rank = m` implies `HermitianEquiv (p ^ e) A 1`. -/
theorem hermitianEquiv_hermitianForm_of_rank_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    {A : Matrix (Fin m) (Fin m) k} (hr : A.rank = m) :
    HermitianEquiv (p ^ e) A 1 :=
  exists_hermitianEquiv_one_of_det_ne_zero p he ((rank_eq_iff_det_ne_zero A).mp hr)

/-- Over an algebraically closed field `k` of characteristic `p > 0`, an `m × m` matrix `A` is
Hermitian-congruent (`HermitianEquiv`) to `1` iff `A.rank = m`. -/
theorem hermitianEquiv_one_iff_rank_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) k) :
    HermitianEquiv (p ^ e) A 1 ↔ A.rank = m := by
  refine ⟨fun h ↦ ?_, hermitianEquiv_hermitianForm_of_rank_eq p he⟩
  refine (rank_eq_iff_det_ne_zero A).mpr ((h.det_ne_zero_iff p e).mpr ?_)
  simp

end HermitianCongruenceDiagonalization

section SchemeAndHypersurfaceSmoothness

/-- From `HermitianEquiv (p ^ e) A 1`, construct a scheme isomorphism
`hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) 1` over `Spec (.of k)`. -/
noncomputable def hermitianScheme_iso_fermat_of_hermitianEquiv_one {k : Type u} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h : HermitianEquiv (p ^ e) A 1) :
    hermitianScheme (p ^ e) A ≅
      hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :=
  (hermitianEquiv_symm p e h).schemeIso p e

/-- The isomorphism `hermitianScheme_iso_fermat_of_hermitianEquiv_one` is a morphism over
`Spec (.of k)`. -/
theorem hermitianScheme_iso_fermat_of_hermitianEquiv_one_isOver {k : Type u} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h : HermitianEquiv (p ^ e) A 1) :
    Scheme.Hom.IsOver (hermitianScheme_iso_fermat_of_hermitianEquiv_one p e h).hom
      (Spec (.of k)) :=
  (hermitianEquiv_symm p e h).schemeIso_isOver p e

/-- From `HermitianEquiv (p ^ e) A 1`, the projective Fermat locus `hermitianLocus (p ^ e) 1`
maps onto `hermitianLocus (p ^ e) A` under an element of `Matrix.ProjGenLinGroup`. -/
theorem exists_pgl_smul_fermat_hermitianLocus_of_hermitianEquiv_one {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h : HermitianEquiv (p ^ e) A 1) :
    ∃ g : Matrix.ProjGenLinGroup (Fin (n + 1)) k,
      (fun x ↦ g • x) '' hermitianLocus (p ^ e) 1 = hermitianLocus (p ^ e) A :=
  h.exists_pgl_smul_image_hermitianLocus p e

/-- The Fermat hypersurface `hermitianScheme (p ^ e) 1` is smooth over `Spec (.of k)` whenever
`0 < e` and `1 ≤ n`. -/
theorem smooth_hermitianScheme_fermat {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n) :
    Smooth (hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ↘ Spec (.of k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcast : ((p ^ e + 1 : ℕ) : k) ≠ 0 := by
    have hp : (p : k) = 0 := CharP.cast_eq_zero k p
    have hpe : ((p ^ e : ℕ) : k) = 0 := by
      obtain ⟨r, hr⟩ := dvd_pow_self p he.ne'
      rw [hr, Nat.cast_mul, hp, zero_mul]
    rw [Nat.cast_add, Nat.cast_one, hpe, zero_add]
    exact one_ne_zero
  have hform : MvPolynomial.IsSmoothHypersurfaceForm (p ^ e + 1)
      (hermitianPoly (p ^ e) (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) k)) := by
    rw [hermitianPoly_one]
    exact MvPolynomial.isSmoothHypersurfaceForm_fermatPoly hcast
  exact (TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_isSmoothForm
    hform).smooth

private noncomputable def translateAlgEquiv {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → k) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ X j + C (a j))
    (aeval fun j ↦ X j - C (a j))
    (by ext j; simp)
    (by ext j; simp)

private lemma pderiv_translateAlgEquiv {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → k)
    (j : Fin n) (p : MvPolynomial (Fin n) k) :
    pderiv j (translateAlgEquiv a p) = translateAlgEquiv a (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [translateAlgEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l h =>
    have hX : pderiv j (translateAlgEquiv a (X l)) = translateAlgEquiv a (pderiv j (X l)) := by
      by_cases hjl : j = l
      · subst hjl; simp [translateAlgEquiv]
      · simp [translateAlgEquiv, hjl]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h, hX]
    rw [map_add, map_mul, map_mul]

private lemma mem_ker_aeval_sq_of_eval_and_pderiv_eq_zero {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → k) {g : MvPolynomial (Fin n) k} (hg : eval a g = 0)
    (hgrad : ∀ j : Fin n, eval a (pderiv j g) = 0) :
    g ∈ (RingHom.ker (aeval a : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom) ^ 2 := by
  classical
  let τ := translateAlgEquiv a
  let h := τ g
  have heval0 : ∀ p : MvPolynomial (Fin n) k, eval 0 (τ p) = eval a p := fun p ↦ by
    have hcomp : (eval (0 : Fin n → k)).comp τ.toRingHom =
        (aeval a : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [τ, translateAlgEquiv]
      · intro j; simp [τ, translateAlgEquiv]
    simpa using RingHom.congr_fun hcomp p
  have hh0 : h.coeff 0 = 0 := by
    have h0 : eval 0 h = 0 := by rw [heval0, hg]
    rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h0
  have hh1 : ∀ j : Fin n, h.coeff (Finsupp.single j 1) = 0 := fun j ↦ by
    have hdj : eval 0 (pderiv j h) = 0 := by
      rw [pderiv_translateAlgEquiv, heval0, hgrad j]
    have hcoeff : (pderiv j h).coeff 0 = h.coeff (Finsupp.single j 1) := by
      rw [coeff_pderiv, zero_add]
      simp
    rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoeff] at hdj
  let 𝔭₀ := RingHom.ker (aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom
  have hmem0 : h ∈ 𝔭₀ ^ 2 := by
    rw [h.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h0 ↦ by
      rw [h0] at hs
      exact absurd hh0 (mem_support_iff.mp hs)
    have hdeg_pos : 0 < s.degree := by
      rw [Finsupp.degree_eq_sum]
      by_contra! hle
      have hsum0 : ∑ j : Fin n, s j = 0 := Nat.eq_zero_of_le_zero hle
      have hsj : ∀ j : Fin n, s j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))
      exact hs0 (Finsupp.ext hsj)
    have hdeg_ne1 : s.degree ≠ 1 := fun hdeg1 ↦ by
      obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff s).1 (by rwa [Finsupp.sum, ← Finsupp.degree_apply])
      rw [hj] at hs
      exact absurd (hh1 j) (mem_support_iff.mp hs)
    have hdeg_ge2 : 2 ≤ s.degree := by omega
    have hex1 : ∃ j₁ : Fin n, 0 < s j₁ := by
      by_contra! hno
      have hs0' : s = 0 := Finsupp.ext fun j ↦ Nat.eq_zero_of_le_zero (hno j)
      exact hs0 hs0'
    obtain ⟨j₁, hj₁⟩ := hex1
    let s₁ := s - Finsupp.single j₁ 1
    have hs₁_deg : 1 ≤ s₁.degree := by
      rw [Finsupp.degree_eq_sum]
      have hsum : s.degree = 1 + ∑ j : Fin n, s₁ j := by
        rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase _ s₁ (Finset.mem_univ j₁)]
        have hj1 : s₁ j₁ = s j₁ - 1 := by simp [s₁]
        have hrest : ∑ x ∈ Finset.univ.erase j₁, s x =
            ∑ x ∈ Finset.univ.erase j₁, s₁ x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x ≠ j₁ := (Finset.mem_erase.mp hx).1
          simp [s₁, Finsupp.single_eq_of_ne hne]
        rw [hj1, ← hrest]
        omega
      omega
    have hex2 : ∃ j₂ : Fin n, 0 < s₁ j₂ := by
      by_contra! hno
      have hs10 : s₁ = 0 := Finsupp.ext fun j ↦ Nat.eq_zero_of_le_zero (hno j)
      have hdeg0 : s₁.degree = 0 := by rw [hs10, Finsupp.degree_eq_sum]; simp
      omega
    obtain ⟨j₂, hj₂⟩ := hex2
    let s₂ := s₁ - Finsupp.single j₂ 1
    have hs_eq : s = Finsupp.single j₁ 1 + Finsupp.single j₂ 1 + s₂ := by
      ext j
      have hj2_pos : 0 < s₁ j₂ := hj₂
      simp only [s₁, Finsupp.tsub_apply, Finsupp.single_apply] at hj2_pos
      simp only [Finsupp.add_apply, s₂, s₁, Finsupp.tsub_apply]
      by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂
      · subst h1 h2
        simp only [↓reduceIte, Finsupp.single_eq_same] at hj2_pos ⊢
        omega
      · subst h1
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2]
        omega
      · subst h2
        have hsj₂ : 0 < s j := by simpa [Ne.symm h1] using hj2_pos
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1]
        omega
      · simp only [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
        omega
    have hX : ∀ i : Fin n,
        (X i : MvPolynomial (Fin n) k) = monomial (Finsupp.single i 1) 1 := fun i ↦ by
      rw [← pow_one (X i), X_pow_eq_monomial]
    have hmon : monomial s (h.coeff s) = X j₁ * X j₂ * monomial s₂ (h.coeff s) := by
      rw [hs_eq, hX j₁, hX j₂, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    rw [hmon, sq]
    have hX1 : (X j₁ : MvPolynomial (Fin n) k) ∈ 𝔭₀ := by simp [𝔭₀]
    have hX2 : (X j₂ : MvPolynomial (Fin n) k) ∈ 𝔭₀ := by simp [𝔭₀]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hX1 hX2)
  have hmap : 𝔭₀.map τ.symm.toRingHom =
      RingHom.ker (aeval a : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom := by
    ext p
    rw [Ideal.mem_map_iff_of_surjective τ.symm.toRingHom τ.symm.surjective]
    constructor
    · rintro ⟨q, hq, rfl⟩
      change (aeval a : MvPolynomial (Fin n) k →ₐ[k] k) (τ.symm q) = 0
      rw [show (aeval a : MvPolynomial (Fin n) k →ₐ[k] k) (τ.symm q) = eval a (τ.symm q) from rfl,
        ← heval0, τ.apply_symm_apply]
      simpa [𝔭₀, RingHom.mem_ker] using hq
    · intro hp
      refine ⟨τ p, ?_, τ.symm_apply_apply p⟩
      change (aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k) (τ p) = 0
      rw [show (aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k) (τ p) =
        eval 0 (τ p) from rfl, heval0]
      simpa [RingHom.mem_ker] using hp
  have hg_mem : τ.symm h ∈ (𝔭₀ ^ 2).map τ.symm.toRingHom := Ideal.mem_map_of_mem _ hmem0
  rw [Ideal.map_pow, hmap, AlgEquiv.symm_apply_apply] at hg_mem
  exact hg_mem

/-- **Scheme-theoretic smoothness implies smooth defining form**: if `F` is a nonzero homogeneous
polynomial over a field `k` such that every stalk of `projectiveHypersurface hF` is a regular
local ring, then `F` satisfies `MvPolynomial.IsSmoothHypersurfaceForm d F`. -/
theorem isSmoothHypersurfaceForm_of_forall_isRegularLocalRing_stalk {k : Type u} [Field k]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hreg : ∀ x : TauCeti.AlgebraicGeometry.projectiveHypersurface hF,
      IsRegularLocalRing
        ((TauCeti.AlgebraicGeometry.projectiveHypersurface hF).presheaf.stalk x)) :
    MvPolynomial.IsSmoothHypersurfaceForm d F := by
  refine MvPolynomial.isSmoothHypersurfaceForm_iff.mpr ⟨hF, fun v hv hvF ↦ ?_⟩
  by_contra! hgrad
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  let a : Fin n → k := fun j ↦ v (i.succAbove j) / v i
  let g : MvPolynomial (Fin n) k := TauCeti.dehomogenize i F
  have hg0 : g ≠ 0 := fun h ↦ by
    have h0 : TauCeti.dehomogenize i (0 : MvPolynomial (Fin (n + 1)) k) = 0 := map_zero _
    exact hF0 (TauCeti.dehomogenize_injOn i d hF (isHomogeneous_zero _ _ d) (h.trans h0.symm))
  have hga : eval a g = 0 := by
    rw [TauCeti.eval_dehomogenize_div i hF v hvi, hvF, mul_zero]
  have hg_grad : ∀ j : Fin n, eval a (pderiv j g) = 0 :=
    (TauCeti.forall_eval_pderiv_eq_zero_iff_dehomogenize_div i hF v hvi hvF).mp hgrad
  let A_ring := MvPolynomial (Fin n) k
  let R_aff := A_ring ⧸ Ideal.span {g}
  let q : Ideal A_ring := RingHom.ker (aeval a : A_ring →ₐ[k] k).toRingHom
  have hq_max : q.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨algebraMap k A_ring c, AlgHom.commutes (aeval a) c⟩
  have hq_prime : q.IsPrime := hq_max.isPrime
  have hgq : g ∈ q := by simpa [q, RingHom.mem_ker, coe_aeval_eq_eval] using hga
  have hspan_le : Ideal.span {g} ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr hgq
  let P : Ideal R_aff := q.map (Ideal.Quotient.mk (Ideal.span {g}))
  have hP_prime : P.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker])
  have hP_comap : P.comap (Ideal.Quotient.mk (Ideal.span {g})) = q := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hspan_le]
  let y₀ : PrimeSpectrum R_aff := ⟨P, hP_prime⟩
  let e := TauCeti.AlgebraicGeometry.projectiveHypersurface.chartAwayAlgEquiv hF i
  let f : Spec (.of R_aff) ⟶ TauCeti.AlgebraicGeometry.projectiveHypersurface hF :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Proj.awayι _ _
        ((TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hF).mk_X_mem_quotientGrading i)
        one_pos
  have hf_iso : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), ?_, ?_⟩⟩
    · rw [← Spec.map_comp]
      have hid : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
        ext1
        exact RingHom.ext fun x ↦ e.apply_symm_apply x
      rw [hid, Spec.map_id]
    · rw [← Spec.map_comp]
      have hid : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
        ext1
        exact RingHom.ext fun x ↦ e.symm_apply_apply x
      rw [hid, Spec.map_id]
  have hf_open : IsOpenImmersion f := inferInstance
  have hreg_aff : IsRegularLocalRing (Localization.AtPrime P) := by
    have hst := hreg (f y₀)
    have hspec :=
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f y₀).mp hst
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff (.of R_aff) y₀).mp hspec
  let B := Localization.AtPrime q
  have hB_reg : IsRegularLocalRing B :=
    (isRegularRing_iff (R := A_ring)).mp inferInstance q
  have hspan : (Ideal.span {g}).map (algebraMap A_ring B) =
      Ideal.span {algebraMap A_ring B g} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmem_iff : ∀ x : A_ring, Ideal.Quotient.mk (Ideal.span {g}) x ∈ P ↔ x ∈ q := fun x ↦ by
    rw [← hP_comap]
    rfl
  have hsub : Algebra.algebraMapSubmonoid R_aff q.primeCompl = P.primeCompl := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (∃ b ∈ q.primeCompl, Ideal.Quotient.mk (Ideal.span {g}) b =
        Ideal.Quotient.mk (Ideal.span {g}) x) ↔
      Ideal.Quotient.mk (Ideal.span {g}) x ∉ P
    rw [hmem_iff]
    constructor
    · rintro ⟨b, hb, hba⟩ hxq
      apply hb
      have hsub_mem : b - x ∈ Ideal.span {g} := Ideal.Quotient.eq.mp hba
      have hsub_q : b - x ∈ q := hspan_le hsub_mem
      simpa using q.add_mem hsub_q hxq
    · intro hxq
      exact ⟨x, hxq, rfl⟩
  have hloc : IsLocalization P.primeCompl (B ⧸ (Ideal.span {g}).map (algebraMap A_ring B)) :=
    hsub ▸ inferInstance
  have hB_quot : IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A_ring B g}) :=
    .of_ringEquiv
      ((IsLocalization.algEquiv P.primeCompl
        (B ⧸ (Ideal.span {g}).map (algebraMap A_ring B))
        (Localization.AtPrime P)).toRingEquiv.symm.trans
        (Ideal.quotientEquivAlgOfEq A_ring hspan).toRingEquiv)
  have hgm : algebraMap A_ring B g ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ q]
    exact hgq
  have hgB0 : algebraMap A_ring B g ≠ 0 := by
    have hinj : Function.Injective (algebraMap A_ring B) :=
      IsLocalization.injective B q.primeCompl_le_nonZeroDivisors
    exact fun h0 ↦ hg0 (hinj (h0.trans (map_zero _).symm))
  have hgsq : algebraMap A_ring B g ∈ IsLocalRing.maximalIdeal B ^ 2 := by
    have hmem := mem_ker_aeval_sq_of_eval_and_pderiv_eq_zero a hga hg_grad
    have hmap_sq : (q ^ 2).map (algebraMap A_ring B) = IsLocalRing.maximalIdeal B ^ 2 := by
      rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]
    rw [← hmap_sq]
    exact Ideal.mem_map_of_mem _ hmem
  exact (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hgm hgB0).mp hB_quot hgsq

/-- `hermitianPoly (p ^ e) A` is a smooth hypersurface form of degree `p ^ e + 1` if and only if
`A.rank = m`. -/
theorem isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) k) :
    MvPolynomial.IsSmoothHypersurfaceForm (p ^ e + 1) (hermitianPoly (p ^ e) A) ↔
      A.rank = m := by
  have hp_dvd : p ∣ p ^ e := dvd_pow_self p he.ne'
  constructor
  · intro hform
    by_contra hr
    have hdet0 : A.det = 0 := by
      by_contra hdet
      exact hr ((rank_eq_iff_det_ne_zero A).mpr hdet)
    obtain ⟨w, hw0, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨v, hv⟩ := exists_vec_pow_eq (pow_pos (Fact.out : p.Prime).pos e) w
    have hv0 : v ≠ 0 := fun h ↦ hw0 (by
      ext j
      have := congrFun hv j
      simp [h, zero_pow (pow_pos (Fact.out : p.Prime).pos e).ne'] at this
      exact this.symm)
    have hvF : eval v (hermitianPoly (p ^ e) A) = 0 := by
      rw [eval_hermitianPoly]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun hAw i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      have hterm : (∑ j : Fin m, A i j * v i * v j ^ (p ^ e)) =
          v i * ∑ j : Fin m, A i j * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← congrFun hv j]
        ring
      rw [hterm, hi, mul_zero]
    obtain ⟨j, hj⟩ := hform.exists_pderiv_ne_zero hv0 hvF
    rw [eval_pderiv_hermitianPoly hp_dvd, hv] at hj
    exact hj (congrFun hAw j)
  · intro hr
    have hdet : A.det ≠ 0 := (rank_eq_iff_det_ne_zero A).mp hr
    refine MvPolynomial.isSmoothHypersurfaceForm_iff.mpr
      ⟨isHomogeneous_hermitianPoly (p ^ e) A, fun v hv _ ↦ ?_⟩
    let w : Fin m → k := fun j ↦ v j ^ (p ^ e)
    have hw0 : w ≠ 0 := fun h ↦ hv (funext fun j ↦ by
      have := congrFun h j
      exact (pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero)).mp this)
    have hAw : A *ᵥ w ≠ 0 := fun h ↦ by
      have hex := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, h⟩
      exact hdet hex
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hAw
    exact ⟨j, by simpa [eval_pderiv_hermitianPoly hp_dvd, w] using hj⟩

/-- Over an algebraically closed field `k` of characteristic `p > 0`, for `e > 0`, `n ≥ 1`, and
`A ≠ 0`, `hermitianScheme (p ^ e) A ↘ Spec (.of k)` is smooth if and only if
`MvPolynomial.IsSmoothHypersurfaceForm (p ^ e + 1) (hermitianPoly (p ^ e) A)`. -/
theorem smooth_hermitianScheme_iff_isSmoothHypersurfaceForm {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) ↔
      MvPolynomial.IsSmoothHypersurfaceForm (p ^ e + 1) (hermitianPoly (p ^ e) A) := by
  have hq : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  constructor
  · intro _
    have hreg : ∀ x : hermitianScheme (p ^ e) A,
        IsRegularLocalRing ((hermitianScheme (p ^ e) A).presheaf.stalk x) := fun x ↦
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
        (hermitianScheme (p ^ e) A ↘ Spec (.of k)) x
    have hF0 : hermitianPoly (p ^ e) A ≠ 0 :=
      (hermitianPoly_eq_zero_iff hq A).not.mpr hA
    exact isSmoothHypersurfaceForm_of_forall_isRegularLocalRing_stalk
      (isHomogeneous_hermitianPoly (p ^ e) A) hF0 hreg
  · intro hform
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsm :=
      TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_isSmoothForm
        hform
    exact hsm.smooth

/-- **Equivalence of scheme smoothness and full rank**: `hermitianScheme (p ^ e) A ↘ Spec (.of k)`
is smooth iff `A.rank = n + 1`. -/
theorem smooth_hermitianScheme_iff_rank_eq {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) ↔ A.rank = n + 1 :=
  (smooth_hermitianScheme_iff_isSmoothHypersurfaceForm p he hn hA).trans
    (isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq p he A)

end SchemeAndHypersurfaceSmoothness

section ShimadaProposition

/-- **Shimada's equivalence**: for a nonzero matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) k`
with `1 ≤ n` and `q = p ^ e` (`0 < e`) over an algebraically closed field `k` of characteristic
`p > 0`, the following four conditions are pairwise equivalent:
1. `A.rank = n + 1`;
2. `hermitianScheme (p ^ e) A ↘ Spec (.of k)` is smooth;
3. `hermitianScheme (p ^ e) A` is isomorphic as a scheme to the Fermat hypersurface
   `hermitianScheme (p ^ e) 1`;
4. `HermitianEquiv (p ^ e) A 1`. -/
theorem shimadaProp_tfae {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    List.TFAE
      [ A.rank = n + 1
      , Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k))
      , Nonempty (hermitianScheme (p ^ e) A ≅
          hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k))
      , HermitianEquiv (p ^ e) A 1
      ] := by
  have h14 : A.rank = n + 1 → HermitianEquiv (p ^ e) A 1 :=
    hermitianEquiv_hermitianForm_of_rank_eq p he
  have h43 : HermitianEquiv (p ^ e) A 1 →
      Nonempty (hermitianScheme (p ^ e) A ≅
        hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) :=
    fun h ↦ ⟨hermitianScheme_iso_fermat_of_hermitianEquiv_one p e h⟩
  have h32 : Nonempty (hermitianScheme (p ^ e) A ≅
      hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) →
      Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) := by
    rintro ⟨φ⟩
    let F1 := hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    have _ : Smooth (F1 ↘ Spec (.of k)) := smooth_hermitianScheme_fermat p he hn
    have hreg1 : ∀ y : F1, IsRegularLocalRing (F1.presheaf.stalk y) := fun y ↦
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (F1 ↘ Spec (.of k)) y
    have hregA : ∀ x : hermitianScheme (p ^ e) A,
        IsRegularLocalRing ((hermitianScheme (p ^ e) A).presheaf.stalk x) := fun x ↦
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion φ.hom x).mp
        (hreg1 (φ.hom x))
    have hq : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
    have hF0 : hermitianPoly (p ^ e) A ≠ 0 :=
      (hermitianPoly_eq_zero_iff hq A).not.mpr hA
    have hform := isSmoothHypersurfaceForm_of_forall_isRegularLocalRing_stalk
      (isHomogeneous_hermitianPoly (p ^ e) A) hF0 hregA
    exact (smooth_hermitianScheme_iff_isSmoothHypersurfaceForm p he hn hA).mpr hform
  have h21 : Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) → A.rank = n + 1 :=
    (smooth_hermitianScheme_iff_rank_eq p he hn hA).mp
  tfae_have 1 → 4 := h14
  tfae_have 4 → 3 := h43
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

/-- Full rank is equivalent to Hermitian congruence to the identity matrix:
`A.rank = n + 1 ↔ HermitianEquiv (p ^ e) A 1`. -/
theorem shimadaProp_i_iff_iv {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    A.rank = n + 1 ↔ HermitianEquiv (p ^ e) A 1 :=
  (shimadaProp_tfae p he hn hA).out 1 4

/-- Full rank is equivalent to smoothness of the Hermitian hypersurface:
`A.rank = n + 1 ↔ Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k))`. -/
theorem shimadaProp_i_iff_ii {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    A.rank = n + 1 ↔ Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) :=
  (shimadaProp_tfae p he hn hA).out 1 2

/-- Smoothness of the Hermitian hypersurface is equivalent to scheme isomorphism with the Fermat
hypersurface: `Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) ↔ Nonempty
(hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) 1)`. -/
theorem shimadaProp_ii_iff_iii {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    Smooth (hermitianScheme (p ^ e) A ↘ Spec (.of k)) ↔
      Nonempty (hermitianScheme (p ^ e) A ≅
        hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) :=
  (shimadaProp_tfae p he hn hA).out 2 3

/-- Scheme isomorphism with the Fermat hypersurface is equivalent to Hermitian congruence to the
identity matrix: `Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) 1) ↔
HermitianEquiv (p ^ e) A 1`. -/
theorem shimadaProp_iii_iff_iv {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    Nonempty (hermitianScheme (p ^ e) A ≅
        hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) ↔
      HermitianEquiv (p ^ e) A 1 :=
  (shimadaProp_tfae p he hn hA).out 3 4

/-- Full rank is equivalent to scheme isomorphism with the Fermat hypersurface:
`A.rank = n + 1 ↔ Nonempty (hermitianScheme (p ^ e) A ≅ hermitianScheme (p ^ e) 1)`. -/
theorem shimadaProp_i_iff_iii {k : Type u} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : A ≠ 0) :
    A.rank = n + 1 ↔
      Nonempty (hermitianScheme (p ^ e) A ≅
        hermitianScheme (p ^ e) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) :=
  (shimadaProp_tfae p he hn hA).out 1 3

end ShimadaProposition

end Papers.arxiv_1604_01936
