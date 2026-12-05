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

public import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
public import Papers.arxiv_1604_01936.ProjectionGeometry

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.LangWeilBound
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Irreducibility, Squarefreeness, and Low-Dimensional Components (`arXiv:1604.01936`)

This module proves irreducibility (`2 ≤ n`, `s < n`, `(n, s) ≠ (2, 0)`) and squarefreeness
(`2 ≤ n`, `s ≤ n`) of the normal-form polynomials `hermitianPoly q (normalFormMatrix k n s)`,
together with the explicit `n = 1` point counts and `n = 2` irreducible-component decompositions
(`Thesis.tex:610-611, 616`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.irreducible_hermitianPoly_normalFormMatrix`,
  `Papers.arxiv_1604_01936.squarefree_hermitianPoly_normalFormMatrix`:
  irreducibility and squarefreeness of `f_{W_s}`.
- `Papers.arxiv_1604_01936.hermitianLocus_normalFormMatrix_one_zero`,
  `Papers.arxiv_1604_01936.natCard_hermitianLocus_normalFormMatrix_one_zero`,
  `Papers.arxiv_1604_01936.hermitianLocus_normalFormMatrix_one_one`,
  `Papers.arxiv_1604_01936.natCard_hermitianLocus_normalFormMatrix_one_one`:
  `n = 1` point counts (`|X_0^1| = 2`, `|X_1^1| = 1`).
- `Papers.arxiv_1604_01936.hermitianLocus_normalFormMatrix_two_zero`,
  `Papers.arxiv_1604_01936.isIrreducibleHypersurface_hermitianLocus_two_one`,
  `Papers.arxiv_1604_01936.exists_finset_hermitianPoly_normalFormMatrix_two_two`:
  `n = 2` component decompositions (`2` components, irreducible, and `q + 1` lines).
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

section IrreducibilityAndSquarefree

private def finLastOptionEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun := Option.elim' (Fin.last n) Fin.castSucc
  invFun i := if h : (i : ℕ) < n then some ⟨i, h⟩ else none
  left_inv x := by cases x <;> simp
  right_inv i := by
    by_cases h : (i : ℕ) < n
    · simp [h]
    · have := i.isLt
      have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi; simp

private noncomputable def finLastPolyEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (finLastOptionEquiv n).symm).trans (optionEquivLeft R (Fin n))

private lemma finLastPolyEquiv_X_last (R : Type*) [CommSemiring R] (n : ℕ) :
    finLastPolyEquiv R n (X (Fin.last n)) = Polynomial.X := by
  simp [finLastPolyEquiv, finLastOptionEquiv]

private lemma finLastPolyEquiv_rename_castSucc (R : Type*) [CommSemiring R] (n : ℕ)
    (g : MvPolynomial (Fin n) R) :
    finLastPolyEquiv R n (rename Fin.castSucc g) = Polynomial.C g := by
  have hcomp : (finLastPolyEquiv R n).toAlgHom.comp (rename (R := R) Fin.castSucc) =
      (Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin n) R)).comp (AlgHom.id R _) := by
    ext j
    simp [finLastPolyEquiv, finLastOptionEquiv]
  simpa using AlgHom.congr_fun hcomp g

private lemma irreducible_polynomial_C_mul_X_add_C {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : a ≠ 0) (hrel : ∀ d : R, d ∣ a → d ∣ b → IsUnit d) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  set P : Polynomial R := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : P.natDegree = 1 := by
    have hcoeff1 : P.coeff 1 = a := by simp [P]
    have hle : P.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff1]; exact ha))
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  refine ⟨fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ hP0 (by simp [hfg, h0])
  have hg0 : g ≠ 0 := fun h0 ↦ hP0 (by simp [hfg, h0])
  have hsum : f.natDegree + g.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  have hun : ∀ u v : Polynomial R, P = u * v → u.natDegree = 0 → IsUnit u := by
    intro u v huv hu0
    obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hu0
    have h1 := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
    have h0 := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
    simp only [P, ← hr, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_X_zero,
      mul_zero, zero_add] at h1 h0
    rw [← hr]
    exact (hrel r ⟨v.coeff 1, h1⟩ ⟨v.coeff 0, h0⟩).map Polynomial.C
  rcases Nat.eq_zero_or_pos f.natDegree with hf_deg | hf_pos
  · exact Or.inl (hun f g hfg hf_deg)
  · have hg_deg : g.natDegree = 0 := by omega
    exact Or.inr (hun g f (mul_comm f g ▸ hfg) hg_deg)

private lemma irreducible_polynomial_C {R : Type*} [CommRing R] [IsDomain R] {g : R}
    (hg : Irreducible g) : Irreducible (Polynomial.C g) := by
  refine ⟨fun hu ↦ hg.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa using hu.map (Polynomial.evalRingHom (0 : R))
  · have h0 : Polynomial.C g ≠ 0 := Polynomial.C_ne_zero.mpr hg.ne_zero
    have ha0 : a ≠ 0 := fun h ↦ h0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ h0 (by simp [hab, h])
    have hdeg : a.natDegree + b.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Polynomial.natDegree_C]
    have ha_deg : a.natDegree = 0 := by omega
    have hb_deg : b.natDegree = 0 := by omega
    obtain ⟨r₁, hr₁⟩ := Polynomial.natDegree_eq_zero.mp ha_deg
    obtain ⟨r₂, hr₂⟩ := Polynomial.natDegree_eq_zero.mp hb_deg
    have hmul : g = r₁ * r₂ := Polynomial.C_injective (by rw [map_mul, hr₁, hr₂, hab])
    exact (hg.isUnit_or_isUnit hmul).elim
      (fun h ↦ Or.inl (hr₁ ▸ h.map Polynomial.C))
      (fun h ↦ Or.inr (hr₂ ▸ h.map Polynomial.C))

private lemma squarefree_polynomial_C {R : Type*} [CommRing R] [IsDomain R] {g : R}
    (hg : Squarefree g) : Squarefree (Polynomial.C g) := by
  intro d hdvd
  obtain ⟨r, hr⟩ := hdvd
  have hg0 : g ≠ 0 := hg.ne_zero
  have hc0 : Polynomial.C g ≠ 0 := Polynomial.C_ne_zero.mpr hg0
  have hd0 : d ≠ 0 := fun h ↦ hc0 (by simp [hr, h])
  have hr0 : r ≠ 0 := fun h ↦ hc0 (by simp [hr, h])
  have hdeg : d.natDegree + d.natDegree + r.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hd0 hd0,
      ← Polynomial.natDegree_mul (mul_ne_zero hd0 hd0) hr0, ← hr, Polynomial.natDegree_C]
  have hd_deg : d.natDegree = 0 := by omega
  have hr_deg : r.natDegree = 0 := by omega
  obtain ⟨d₀, hd₀⟩ := Polynomial.natDegree_eq_zero.mp hd_deg
  obtain ⟨r₀, hr₀⟩ := Polynomial.natDegree_eq_zero.mp hr_deg
  have hg_eq : g = d₀ * d₀ * r₀ := Polynomial.C_injective (by
    rw [map_mul, map_mul, hd₀, hr₀, hr])
  exact hd₀ ▸ (hg d₀ ⟨r₀, hg_eq⟩).map Polynomial.C

private lemma ringEquiv_irreducible {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R}
    (hx : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu ↦ hx.not_isUnit (hu.map e), fun a b hab ↦ ?_⟩
  have he : e x = e a * e b := by rw [← map_mul, hab]
  exact (hx.isUnit_or_isUnit he).elim
    (fun h ↦ Or.inl (by simpa using h.map e.symm))
    (fun h ↦ Or.inr (by simpa using h.map e.symm))

private lemma algEquiv_irreducible {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) {x : R} (hx : Irreducible (e x)) :
    Irreducible x :=
  ringEquiv_irreducible e.toRingEquiv hx

private lemma ringEquiv_squarefree {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R}
    (hx : Squarefree (e x)) : Squarefree x := by
  intro d ⟨r, hr⟩
  have he : e x = e d * e d * e r := by rw [← map_mul, ← map_mul, hr]
  simpa using (hx (e d) ⟨e r, he⟩).map e.symm

private lemma algEquiv_squarefree {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) {x : R} (hx : Squarefree (e x)) :
    Squarefree x :=
  ringEquiv_squarefree e.toRingEquiv hx

private lemma prime_dvd_of_dvd_prime_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {π d : R} {q : ℕ} (hπ : Prime π) (hd : ¬ IsUnit d)
    (hdvd : d ∣ π ^ q) : π ∣ d := by
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (pow_ne_zero q hπ.ne_zero)
  obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_dvd : p ∣ π ^ q := hpd.trans hdvd
  have hpπ : p ∣ π := hp_prime.dvd_of_dvd_pow hp_dvd
  obtain ⟨u, hu⟩ := hp_irr.associated_of_dvd hπ.irreducible hpπ
  obtain ⟨m, hm⟩ := hpd
  exact ⟨(u⁻¹ : Rˣ).1 * m, by
    rw [hm, ← hu, mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]⟩

/-- For `0 < q`, `2 ≤ n`, `s < n`, and `(n, s) ≠ (2, 0)`, `hermitianPoly q (normalFormMatrix k n s)`
is irreducible over any field `k` (`Thesis.tex:610, 616`). -/
theorem irreducible_hermitianPoly_normalFormMatrix {k : Type*} [Field k] {q : ℕ} (hq : 0 < q)
    {n s : ℕ} (hn : 2 ≤ n) (hs : s < n) (hns : (n, s) ≠ (2, 0)) :
    Irreducible (hermitianPoly q (normalFormMatrix k n s)) := by
  let e := finLastPolyEquiv k n
  refine algEquiv_irreducible e ?_
  rw [hermitianPoly_normalFormMatrix_eq k q hs.le, map_add, map_mul,
    finLastPolyEquiv_X_last, normalFormTailPoly_def, finLastPolyEquiv_rename_castSucc,
    normalFormBasePoly_def, finLastPolyEquiv_rename_castSucc]
  refine irreducible_polynomial_C_mul_X_add_C ?_ ?_
  · rw [normalFormTailRestricted_of_lt k q hs]
    exact pow_ne_zero q (X_ne_zero _)
  · intro d hda hdb
    by_contra hd
    rw [normalFormTailRestricted_of_lt k q hs] at hda
    have hx_dvd_d : (X ⟨n - 1, by omega⟩ : MvPolynomial (Fin n) k) ∣ d :=
      prime_dvd_of_dvd_prime_pow MvPolynomial.prime_X hd hda
    obtain ⟨r, hr⟩ := hx_dvd_d.trans hdb
    by_cases hs0 : s = 0
    · subst hs0
      have hn3 : 3 ≤ n := by
        by_contra hlt
        exact hns (Prod.ext (by omega) rfl)
      let v : Fin n → k := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
      have hv_last : v ⟨n - 1, by omega⟩ = 0 := by
        have h0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
          ne_of_apply_ne Fin.val (by simp; omega)
        have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          ne_of_apply_ne Fin.val (by simp; omega)
        simp [v, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
      have hlhs := congrArg (eval v) hr
      rw [map_mul, eval_X, hv_last, zero_mul, eval_normalFormBaseRestricted,
        ite_eq_right_iff.mpr (fun h ↦ by omega)] at hlhs
      have hv0 : v ⟨0, by omega⟩ = 1 := by simp [v]
      have hv1 : v ⟨1, by omega⟩ = 1 := by simp [v]
      have hterm0 :
          (∑ i : Fin n,
            if (i : ℕ) < 0 then v i ^ (q + 1)
            else if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ * v i ^ q
            else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have h0lt : ((⟨0, by omega⟩ : Fin n) : ℕ) + 1 < n := by simp; omega
          have h01 : (⟨((⟨0, by omega⟩ : Fin n) : ℕ) + 1, h0lt⟩ : Fin n) = ⟨1, by omega⟩ := rfl
          rw [ite_eq_right (by simp), dite_eq_left h0lt, h01, hv1, hv0, one_pow, mul_one]
        · intro i _ hi0
          have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          split_ifs with h1 h2
          · omega
          · have h21 : (⟨(i : ℕ) + 1, h2⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
              ne_of_apply_ne Fin.val (by simp; omega)
            simp [v, Pi.single_eq_of_ne h21]
          · rfl
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hterm0] at hlhs
      exact one_ne_zero hlhs
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      let v : Fin n → k := Pi.single ⟨0, by omega⟩ 1
      have hv_last : v ⟨n - 1, by omega⟩ = 0 := by
        have h0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
          ne_of_apply_ne Fin.val (by simp; omega)
        simp [v, Pi.single_eq_of_ne h0]
      have hlhs := congrArg (eval v) hr
      rw [map_mul, eval_X, hv_last, zero_mul, eval_normalFormBaseRestricted,
        ite_eq_right_iff.mpr (fun h ↦ by omega)] at hlhs
      have hterm0 :
          (∑ i : Fin n,
            if (i : ℕ) < s then v i ^ (q + 1)
            else if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ * v i ^ q
            else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [v, hs_pos]
        · intro i _ hi0
          have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          have hvi : v i = 0 := by simp [v, Pi.single_eq_of_ne hi0]
          split_ifs with h1 h2
          · simp [hvi]
          · simp [hvi, zero_pow hq.ne']
          · rfl
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hterm0] at hlhs
      exact one_ne_zero hlhs

private lemma squarefree_mul_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R] {p f : R}
    (hp : Prime p) (hf : Squarefree f) (hndvd : ¬ p ∣ f) : Squarefree (p * f) := by
  intro d ⟨r, hr⟩
  have hpdvd : p ∣ d * d * r := ⟨f, hr.symm⟩
  by_cases hpd : p ∣ d
  · obtain ⟨d', rfl⟩ := hpd
    exfalso
    apply hndvd
    refine ⟨d' * d' * r, mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination hr
  · have hpr : p ∣ r := by
      rcases hp.dvd_or_dvd hpdvd with hdd | hr'
      · rcases hp.dvd_or_dvd hdd with h | h <;> exact absurd h hpd
      · exact hr'
    obtain ⟨r', rfl⟩ := hpr
    apply hf d
    refine ⟨r', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination hr

private lemma hermitianPoly_normalFormMatrix_two_zero_eq {k : Type*} [Field k] {q : ℕ}
    (hq : 0 < q) :
    hermitianPoly q (normalFormMatrix k 2 0) =
      X 1 * (X 0 ^ q + X 1 ^ (q - 1) * X 2) := by
  rw [hermitianPoly_normalFormMatrix_eq k q (by omega : 0 ≤ 2)]
  rw [normalFormTailPoly_of_lt k q (by omega : 0 < 2), normalFormBasePoly_def,
    normalFormBaseRestricted_of_ne k q (by omega : 0 ≠ 2), map_sum]
  have hsum : (∑ i : Fin 2, (rename Fin.castSucc)
      (if (i : ℕ) < 0 then (X i : MvPolynomial (Fin 2) k) ^ (q + 1)
      else if h : (i : ℕ) + 1 < 2 then X ⟨(i : ℕ) + 1, h⟩ * X i ^ q else 0)) =
      X 1 * X 0 ^ q := by
    rw [Fin.sum_univ_two]
    simp
  rw [hsum]
  have hpow : (X 1 : MvPolynomial (Fin 3) k) ^ q = X 1 * X 1 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  change (X 1 : MvPolynomial (Fin 3) k) ^ q * X 2 + X 1 * X 0 ^ q = _
  rw [hpow]
  ring

private lemma irreducible_two_zero_factor {k : Type*} [Field k] {q : ℕ} (hq : 0 < q) :
    Irreducible (X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k) := by
  let e := finLastPolyEquiv k 2
  refine algEquiv_irreducible e ?_
  have h0 : e (X 0 : MvPolynomial (Fin 3) k) = Polynomial.C (X 0) := by
    simp [e, finLastPolyEquiv, finLastOptionEquiv]
  have h1 : e (X 1 : MvPolynomial (Fin 3) k) = Polynomial.C (X 1) := by
    simp [e, finLastPolyEquiv, finLastOptionEquiv]
  have h2 : e (X 2 : MvPolynomial (Fin 3) k) = Polynomial.X := by
    exact finLastPolyEquiv_X_last k 2
  rw [map_add, map_pow, map_mul, map_pow, h0, h1, h2, ← Polynomial.C_pow, ← Polynomial.C_pow,
    add_comm]
  refine irreducible_polynomial_C_mul_X_add_C (pow_ne_zero _ (X_ne_zero _)) ?_
  intro d hda hdb
  by_contra hd
  by_cases hq1 : q = 1
  · subst hq1
    simp only [Nat.sub_self, pow_zero] at hda
    exact hd (isUnit_of_dvd_one hda)
  · have hq2 : 2 ≤ q := by omega
    have hx1 : (X 1 : MvPolynomial (Fin 2) k) ∣ d :=
      prime_dvd_of_dvd_prime_pow MvPolynomial.prime_X hd hda
    obtain ⟨r, hr⟩ := hx1.trans hdb
    have hev := congrArg (eval ![1, 0]) hr
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_one, zero_mul,
      Matrix.cons_val_zero, one_pow] at hev
    exact one_ne_zero hev

private lemma squarefree_fermatTwo {k : Type*} [Field k] (p : ℕ) [CharP k p]
    {e : ℕ} (he : 0 < e) :
    Squarefree (X 0 ^ (p ^ e + 1) + X 1 ^ (p ^ e + 1) : MvPolynomial (Fin 2) k) := by
  let q := p ^ e
  let ev := MvPolynomial.finSuccEquiv k 1
  refine algEquiv_squarefree ev ?_
  have h0 : ev (X 0 : MvPolynomial (Fin 2) k) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have h1 : ev (X 1 : MvPolynomial (Fin 2) k) = Polynomial.C (X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  rw [map_add, map_pow, map_pow, h0, h1, ← Polynomial.C_pow]
  set P : Polynomial (MvPolynomial (Fin 1) k) :=
    Polynomial.X ^ (q + 1) + Polynomial.C (X 0 ^ (q + 1))
  have hP_monic : P.Monic := by
    apply Polynomial.monic_X_pow_add_C
    exact Nat.succ_ne_zero q
  have hq0_char : (q : MvPolynomial (Fin 1) k) = 0 := by
    have hp0 : (p : MvPolynomial (Fin 1) k) = 0 :=
      (CharP.cast_eq_zero_iff (MvPolynomial (Fin 1) k) p p).mpr dvd_rfl
    obtain ⟨m, hm⟩ := exists_eq_mul_left_of_dvd (dvd_pow_self p he.ne')
    change ((p ^ e : ℕ) : MvPolynomial (Fin 1) k) = 0
    rw [hm, Nat.cast_mul, hp0, mul_zero]
  have hderiv : Polynomial.derivative P = Polynomial.X ^ q := by
    simp only [P, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, add_zero, Nat.add_sub_cancel]
    rw [Nat.cast_add, Nat.cast_one, hq0_char, zero_add, Polynomial.C_1, one_mul]
  intro d ⟨r, hr⟩
  have hlc : IsUnit d.leadingCoeff := by
    have h1 := congrArg Polynomial.leadingCoeff hr
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at h1
    exact isUnit_iff_exists_inv.mpr ⟨d.leadingCoeff * r.leadingCoeff, by linear_combination h1.symm⟩
  have hd_deriv : d ∣ Polynomial.derivative P := by
    have hder := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hder
    refine ⟨2 * Polynomial.derivative d * r + d * Polynomial.derivative r, ?_⟩
    rw [hder]; ring
  rw [hderiv] at hd_deriv
  obtain ⟨v, hv⟩ := hd_deriv
  have hd_const : d ∣ Polynomial.C ((X 0 : MvPolynomial (Fin 1) k) ^ (q + 1)) := by
    refine ⟨d * r - Polynomial.X * v, ?_⟩
    have hC : Polynomial.C ((X 0 : MvPolynomial (Fin 1) k) ^ (q + 1)) =
        P - Polynomial.X * Polynomial.X ^ q := by
      simp [P, ← pow_succ']
    rw [hC, hr, hv]; ring
  have hC0 : Polynomial.C ((X 0 : MvPolynomial (Fin 1) k) ^ (q + 1)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (X_ne_zero _))
  have hdeg : d.natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hd_const hC0
  have hd_deg : d.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
  obtain ⟨d₀, hd₀⟩ := Polynomial.natDegree_eq_zero.mp hd_deg
  rw [← hd₀, Polynomial.leadingCoeff_C] at hlc
  exact hd₀ ▸ hlc.map Polynomial.C

/-- `hermitianPoly (p ^ e) (normalFormMatrix k n s)` is squarefree for all `2 ≤ n` and `s ≤ n`
over any field `k` of characteristic `p` (`Thesis.tex:610`). -/
theorem squarefree_hermitianPoly_normalFormMatrix {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n) :
    Squarefree (hermitianPoly (p ^ e) (normalFormMatrix k n s)) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  by_cases hsn : s = n
  · subst hsn
    rw [hermitianPoly_normalFormMatrix_eq k (p ^ e) (le_refl s), normalFormTailPoly_self,
      zero_mul, zero_add, normalFormBasePoly_def, normalFormBaseRestricted_self]
    let eLast := finLastPolyEquiv k s
    refine algEquiv_squarefree eLast ?_
    rw [finLastPolyEquiv_rename_castSucc]
    by_cases hs2 : s = 2
    · subst hs2
      have hferm : fermatPoly (p ^ e + 1) 2 =
          (X 0 ^ (p ^ e + 1) + X 1 ^ (p ^ e + 1) : MvPolynomial (Fin 2) k) := by
        simp [fermatPoly_def, Fin.sum_univ_two]
      rw [hferm]
      exact squarefree_polynomial_C (squarefree_fermatTwo p he)
    · have hs3 : 3 ≤ s := by omega
      obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      let fPerm : Fin (m + 1) ≃ Fin s := finCongr hm.symm
      have hferm_eq : fermatPoly (R := k) (p ^ e + 1) s =
          rename fPerm (fermatPoly (p ^ e + 1) (m + 1)) := by
        simp only [fermatPoly_def, map_sum, map_pow, rename_X]
        exact (Fintype.sum_equiv fPerm _ _ fun _ ↦ rfl).symm
      have hirr_m : Irreducible (fermatPoly (R := k) (p ^ e + 1) (m + 1)) := by
        refine TauCeti.irreducible_of_isHomogeneous (K := AlgebraicClosure k) hm2
          (isHomogeneous_fermatPoly (p ^ e + 1) (m + 1)) (Nat.succ_ne_zero _) ?_
        intro b hb _
        obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
        refine ⟨l, ?_⟩
        rw [pderiv_fermatPoly, map_mul, map_natCast, map_pow, aeval_X]
        have hchar : ((p ^ e + 1 : ℕ) : AlgebraicClosure k) = 1 := by
          have hp0 : (p : AlgebraicClosure k) = 0 := by
            rw [← map_natCast (algebraMap k (AlgebraicClosure k)),
              CharP.cast_eq_zero_iff k p p |>.mpr dvd_rfl, map_zero]
          obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (dvd_pow_self p he.ne')
          rw [Nat.cast_add, Nat.cast_one, show ((p ^ e : ℕ) : AlgebraicClosure k) = 0 by
            rw [ht, Nat.cast_mul, hp0, mul_zero], zero_add]
        rw [hchar, one_mul]
        exact pow_ne_zero _ hl
      have hirr_s : Irreducible (fermatPoly (R := k) (p ^ e + 1) s) := by
        rw [hferm_eq]
        exact algEquiv_irreducible (renameEquiv k fPerm.symm) (by simpa using hirr_m)
      exact (irreducible_polynomial_C hirr_s).squarefree
  · have hlt : s < n := lt_of_le_of_ne hs hsn
    by_cases hns : (n, s) = (2, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hns
      rw [hermitianPoly_normalFormMatrix_two_zero_eq hq]
      refine squarefree_mul_of_prime_not_dvd MvPolynomial.prime_X
        (irreducible_two_zero_factor hq).squarefree ?_
      rintro ⟨r, hr⟩
      have hev := congrArg (eval ![1, 0, 0]) hr
      simp only [map_add, map_mul, map_pow, eval_X, Matrix.cons_val_zero, one_pow,
        Matrix.cons_val_one, zero_mul] at hev
      have h2 : (![1, 0, 0] : Fin 3 → k) 2 = 0 := rfl
      rw [h2, mul_zero, add_zero] at hev
      exact one_ne_zero hev
    · exact (irreducible_hermitianPoly_normalFormMatrix hq hn hlt hns).squarefree

/-- For `n = 1`, `X_0^1` consists of the two points `[1 : 0]` and `[0 : 1]` (`Thesis.tex:610`). -/
theorem hermitianLocus_normalFormMatrix_one_zero {k : Type*} [Field k] {q : ℕ} (hq : 0 < q) :
    hermitianLocus q (normalFormMatrix k 1 0) =
      {Projectivization.mk k ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0)), basePoint k 1} := by
  ext P
  induction P using Projectivization.ind with | h v hv =>
  rw [mk_mem_hermitianLocus_iff]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, normalFormMatrix k 1 0 i j * v i * v j ^ q) =
      v 1 * v 0 ^ q := by
    simp [Fin.sum_univ_two, normalFormMatrix_apply]
  rw [hsum, mul_eq_zero, pow_eq_zero_iff hq.ne']
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mk_eq_basePoint_iff hv]
  constructor
  · rintro (hv1 | hv0)
    · left
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp
      · simp [hv1]
    · right
      intro j hj
      fin_cases j
      · exact hv0
      · simp at hj
  · rintro (h0 | h1)
    · left
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k v ![1, 0] hv _).mp h0
      simpa using (congrFun hc 1).symm
    · right
      exact h1 0 (by decide)

/-- For `n = 1`, `|X_0^1| = 2` (`Thesis.tex:610`). -/
theorem natCard_hermitianLocus_normalFormMatrix_one_zero {k : Type*} [Field k] {q : ℕ}
    (hq : 0 < q) :
    Nat.card (hermitianLocus q (normalFormMatrix k 1 0)) = 2 := by
  classical
  let p₀ : ℙ k (Fin 2 → k) :=
    Projectivization.mk k ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hne : p₀ ≠ basePoint k 1 := by
    intro h
    rw [mk_eq_basePoint_iff] at h
    exact one_ne_zero (h 0 (by decide))
  rw [hermitianLocus_normalFormMatrix_one_zero hq]
  have heq : ({p₀, basePoint k 1} : Set (ℙ k (Fin 2 → k))) ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = p₀)
      invFun := fun b ↦ if b then ⟨p₀, by simp⟩ else ⟨basePoint k 1, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr heq]
  simp

/-- For `n = 1`, `X_1^1 = {P_0}` (`Thesis.tex:610`). -/
theorem hermitianLocus_normalFormMatrix_one_one {k : Type*} [Field k] {q : ℕ} (_hq : 0 < q) :
    hermitianLocus q (normalFormMatrix k 1 1) = {basePoint k 1} := by
  ext P
  induction P using Projectivization.ind with | h v hv =>
  rw [mk_mem_hermitianLocus_iff]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, normalFormMatrix k 1 1 i j * v i * v j ^ q) =
      v 0 ^ (q + 1) := by
    simp [Fin.sum_univ_two, normalFormMatrix_apply, ← pow_succ']
  rw [hsum, pow_eq_zero_iff (Nat.succ_ne_zero q)]
  simp only [Set.mem_singleton_iff, mk_eq_basePoint_iff hv]
  exact ⟨fun h0 j hj ↦ by fin_cases j <;> [exact h0; simp at hj], fun h ↦ h 0 (by decide)⟩

/-- For `n = 1`, `|X_1^1| = 1` (`Thesis.tex:610`). -/
theorem natCard_hermitianLocus_normalFormMatrix_one_one {k : Type*} [Field k] {q : ℕ}
    (hq : 0 < q) :
    Nat.card (hermitianLocus q (normalFormMatrix k 1 1)) = 1 := by
  rw [hermitianLocus_normalFormMatrix_one_one hq, Nat.card_unique]

/-- For `n = 2`, `X_0^2` decomposes into two distinct irreducible components
`{x_1 = 0}` and `{x_0^q + x_1^{q-1} x_2 = 0}` (`Thesis.tex:610`). -/
theorem hermitianLocus_normalFormMatrix_two_zero {k : Type*} [Field k] {q : ℕ}
    (hq : 0 < q) :
    hermitianLocus q (normalFormMatrix k 2 0) =
        (X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus ∪
          (X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k).hypersurfaceLocus ∧
      Projectivization.IsIrreducibleHypersurface
        ((X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus) ∧
      Projectivization.IsIrreducibleHypersurface
        ((X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k).hypersurfaceLocus) ∧
      (X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus ≠
        (X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k).hypersurfaceLocus := by
  have h1 : Projectivization.IsIrreducibleHypersurface
      ((X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus) :=
    ⟨1, X 1, le_rfl, isHomogeneous_X k 1, MvPolynomial.prime_X.irreducible, rfl⟩
  have hf2_hom : (X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous q := by
    refine (isHomogeneous_X_pow 0 q).add ?_
    have hmul := (isHomogeneous_X_pow (R := k) (1 : Fin 3) (q - 1)).mul (isHomogeneous_X k 2)
    rwa [show q - 1 + 1 = q by omega] at hmul
  have h2 : Projectivization.IsIrreducibleHypersurface
      ((X 0 ^ q + X 1 ^ (q - 1) * X 2 : MvPolynomial (Fin 3) k).hypersurfaceLocus) :=
    ⟨q, _, hq, hf2_hom, irreducible_two_zero_factor hq, rfl⟩
  refine ⟨?_, h1, h2, ?_⟩
  · ext P
    induction P using Projectivization.ind with | h v hv =>
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _),
      hermitianPoly_normalFormMatrix_two_zero_eq hq, map_mul, mul_eq_zero, Set.mem_union,
      mk_mem_hypersurfaceLocus_iff (isHomogeneous_X k 1),
      mk_mem_hypersurfaceLocus_iff hf2_hom]
  · intro heq
    let P₀ : ℙ k (Fin 3 → k) :=
      Projectivization.mk k ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    have hp1 : P₀ ∈ (X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus := by
      rw [mk_mem_hypersurfaceLocus_iff (isHomogeneous_X k 1)]; simp
    rw [heq, mk_mem_hypersurfaceLocus_iff hf2_hom] at hp1
    simp at hp1

/-- For `n = 2`, `X_1^2` is an irreducible hypersurface (`Thesis.tex:610`). -/
theorem isIrreducibleHypersurface_hermitianLocus_two_one {k : Type*} [Field k] {q : ℕ}
    (hq : 0 < q) :
    Projectivization.IsIrreducibleHypersurface (hermitianLocus q (normalFormMatrix k 2 1)) :=
  ⟨q + 1, hermitianPoly q (normalFormMatrix k 2 1), by omega, isHomogeneous_hermitianPoly q _,
    irreducible_hermitianPoly_normalFormMatrix hq (by omega) (by omega) (by decide),
    hermitianLocus_def q _⟩

/-- For `n = 2` over an algebraically closed field of characteristic `p`, `X_2^2` splits into
`q + 1` distinct lines `x_0 - ζ x_1 = 0` (`Thesis.tex:610`). -/
theorem exists_finset_hermitianPoly_normalFormMatrix_two_two {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [CharP k p] {e : ℕ} (he : 0 < e) :
    ∃ S : Finset k, S.card = p ^ e + 1 ∧
      (∀ ζ ∈ S, ζ ^ (p ^ e + 1) = -1) ∧
      hermitianPoly (p ^ e) (normalFormMatrix k 2 2) =
        ∏ ζ ∈ S, (X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k) ∧
      hermitianLocus (p ^ e) (normalFormMatrix k 2 2) =
        ⋃ ζ ∈ S, (X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus ∧
      (∀ ζ ∈ S, Projectivization.IsIrreducibleHypersurface
        ((X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus)) ∧
      Set.Pairwise (S : Set k) (fun ζ₁ ζ₂ ↦
        (X 0 - C ζ₁ * X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus ≠
          (X 0 - C ζ₂ * X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus) := by
  classical
  let q := p ^ e
  let P : Polynomial k := Polynomial.X ^ (q + 1) + 1
  have hchar : ((q + 1 : ℕ) : k) = 1 := by
    have hp0 : (p : k) = 0 := (CharP.cast_eq_zero_iff k p p).mpr dvd_rfl
    obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (dvd_pow_self p he.ne')
    have hq0 : ((p ^ e : ℕ) : k) = 0 := by rw [ht, Nat.cast_mul, hp0, mul_zero]
    rw [Nat.cast_add, Nat.cast_one, show (q : k) = 0 from hq0, zero_add]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨1, -Polynomial.X, ?_⟩
    have hder : Polynomial.derivative P = Polynomial.X ^ q := by
      dsimp only [P]
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        add_zero, Nat.add_sub_cancel, hchar, Polynomial.C_1, one_mul]
    rw [hder]
    simp only [P, one_mul, neg_mul, ← pow_succ']
    ring
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (Nat.succ_ne_zero q)
  have hdeg : P.natDegree = q + 1 := by
    dsimp only [P]
    exact Polynomial.natDegree_X_pow_add_C
  let S : Finset k := P.roots.toFinset
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : S.card = q + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hprod : P = ∏ ζ ∈ S, (Polynomial.X - Polynomial.C ζ) := by
    have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    rw [hP_monic.leadingCoeff, map_one, one_mul] at hsplit
    have hSval : S.val = P.roots := Multiset.Nodup.dedup hnodup
    have hprod_eq : (∏ ζ ∈ S, (Polynomial.X - Polynomial.C ζ)) =
        (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) P.roots).prod := by
      rw [Finset.prod_eq_multiset_prod, hSval]
    rw [hprod_eq]
    exact hsplit.symm
  have hroots : ∀ ζ ∈ S, ζ ^ (q + 1) = -1 := fun ζ hζ ↦ by
    have hmem : ζ ∈ P.roots := Multiset.mem_toFinset.mp hζ
    have hrt : Polynomial.IsRoot P ζ := (Polynomial.mem_roots hP_monic.ne_zero).mp hmem
    simpa [P, add_eq_zero_iff_eq_neg] using hrt
  have hpoly : hermitianPoly q (normalFormMatrix k 2 2) =
      ∏ ζ ∈ S, (X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k) := by
    have hnorm : hermitianPoly q (normalFormMatrix k 2 2) =
        (X 0 ^ (q + 1) + X 1 ^ (q + 1) : MvPolynomial (Fin 3) k) := by
      rw [hermitianPoly_normalFormMatrix_eq k q (le_refl 2), normalFormTailPoly_self, zero_mul,
        zero_add, normalFormBasePoly_self, Fin.sum_univ_two]
      rfl
    rw [hnorm]
    let L := FractionRing (MvPolynomial (Fin 3) k)
    let ι : MvPolynomial (Fin 3) k →+* L := algebraMap (MvPolynomial (Fin 3) k) L
    have hinj : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin 3) k) L
    apply hinj
    let x₀ : L := ι (X 0)
    let x₁ : L := ι (X 1)
    have hx₁ : x₁ ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 3) (hinj (by simpa [x₁] using h0))
    have heval := congrArg (Polynomial.aeval (x₀ / x₁)) hprod
    have hlhs : Polynomial.aeval (x₀ / x₁) P = (x₀ / x₁) ^ (q + 1) + 1 := by
      simp [P]
    have hrhs : Polynomial.aeval (x₀ / x₁) (∏ ζ ∈ S, (Polynomial.X - Polynomial.C ζ)) =
        ∏ ζ ∈ S, (x₀ / x₁ - ι (C ζ)) := by
      simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 3) k) L,
        ← MvPolynomial.algebraMap_eq, ι]
    rw [hlhs, hrhs] at heval
    have hmul := congrArg (fun z : L ↦ x₁ ^ (q + 1) * z) heval
    have hmul_lhs : x₁ ^ (q + 1) * ((x₀ / x₁) ^ (q + 1) + 1) = x₀ ^ (q + 1) + x₁ ^ (q + 1) := by
      rw [div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hx₁), mul_one]
    have hmul_rhs : x₁ ^ (q + 1) * (∏ ζ ∈ S, (x₀ / x₁ - ι (C ζ))) =
        ∏ ζ ∈ S, (x₀ - ι (C ζ) * x₁) := by
      conv_lhs => rw [← hcard, ← Finset.prod_const (b := x₁), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ζ _ ↦ ?_
      rw [mul_sub, mul_div_cancel₀ _ hx₁, mul_comm x₁ (ι (C ζ))]
    rw [hmul_lhs, hmul_rhs] at hmul
    simpa [x₀, x₁, map_add, map_pow, map_prod, map_sub, map_mul] using hmul
  have hhom : ∀ ζ : k, (X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := fun ζ ↦ by
    simpa [zero_add] using (isHomogeneous_X k 0).sub ((isHomogeneous_C (Fin 3) ζ).mul
      (isHomogeneous_X k 1))
  refine ⟨S, hcard, hroots, hpoly, ?_, ?_, ?_⟩
  · ext x
    induction x using Projectivization.ind with | h v hv =>
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _),
      hpoly, map_prod, Finset.prod_eq_zero_iff, Set.mem_iUnion₂]
    refine ⟨fun ⟨ζ, hζ, hvζ⟩ ↦ ⟨ζ, hζ, ?_⟩, fun ⟨ζ, hζ, hvζ⟩ ↦ ⟨ζ, hζ, ?_⟩⟩
    · rwa [mk_mem_hypersurfaceLocus_iff (hhom ζ)]
    · exact (mk_mem_hypersurfaceLocus_iff (hhom ζ) v hv).mp hvζ
  · intro ζ _
    have hirr : Irreducible (X 0 - C ζ * X 1 : MvPolynomial (Fin 3) k) := by
      let ev := MvPolynomial.finSuccEquiv k 2
      refine algEquiv_irreducible ev ?_
      have h0 : ev (X 0 : MvPolynomial (Fin 3) k) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
      have h1 : ev (X 1 : MvPolynomial (Fin 3) k) = Polynomial.C (X 0) :=
        MvPolynomial.finSuccEquiv_X_succ (j := 0)
      rw [map_sub, map_mul, h0, h1]
      have hC : ev (C ζ : MvPolynomial (Fin 3) k) = Polynomial.C (C ζ) := by
        rw [← MvPolynomial.algebraMap_eq, ev.commutes]; rfl
      rw [hC, ← Polynomial.C_mul, show Polynomial.X - Polynomial.C (C ζ * X 0) =
          Polynomial.C (1 : MvPolynomial (Fin 2) k) * Polynomial.X + Polynomial.C (-(C ζ * X 0))
        by simp [sub_eq_add_neg]]
      exact irreducible_polynomial_C_mul_X_add_C one_ne_zero (fun d hd _ ↦ isUnit_of_dvd_one hd)
    exact ⟨1, _, le_rfl, hhom ζ, hirr, rfl⟩
  · intro ζ₁ _ ζ₂ _ hne heq
    let P₁ : ℙ k (Fin 3 → k) :=
      Projectivization.mk k ![ζ₁, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))
    have hp1 : P₁ ∈ (X 0 - C ζ₁ * X 1 : MvPolynomial (Fin 3) k).hypersurfaceLocus := by
      rw [mk_mem_hypersurfaceLocus_iff (hhom ζ₁)]
      simp
    rw [heq, mk_mem_hypersurfaceLocus_iff (hhom ζ₂)] at hp1
    simp only [map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, sub_eq_zero] at hp1
    exact hne hp1

end IrreducibilityAndSquarefree

end Papers.arxiv_1604_01936
