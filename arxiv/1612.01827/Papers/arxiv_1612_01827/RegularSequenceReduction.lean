module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.IsPrimary
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_1612_01827.ElkikIdeal
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.Regular.Transformation
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.Depth.Basic

/-!
# Regular-Sequence Reduction and Adic Jet Approximation

Formalizes the regular-sequence selection, power and primarity properties of length-`2` regular
sequences in `2`-dimensional local rings, `𝔪`-adic jet approximation across completions, and the
linear-pair polynomial extension reducing `v(H_{B/A})A'`-elements in `A` into `H_{B_0/A}` from
Sections 2 and 3 of Gerhard Pfister and Dorin Popescu, *Construction of Neron Desingularization
for Two Dimensional Rings* (`arXiv:1612.01827v1`), under standard Lean axioms.

## Main declarations

- `isLocalHom_of_maximalIdeal_map_le`, `isLocalHom_of_maximalIdeal_map_eq`,
  `maximalIdeal_le_comap_of_map_eq`: local homomorphism criteria from maximal-ideal extension.
- `exists_isRegular_pair_of_maximalIdeal_le_radical_map_elkikIdeal`,
  `exists_isRegular_pair_of_isPrimary_map_elkikIdeal`: existence of a length-`2` regular sequence
  `γ, γ' ∈ v(H_{B/A})A' ∩ A` over a `2`-dimensional Cohen–Macaulay local ring `A`.
- `isRegular_pair_pow`, `mem_maximalIdeal_of_isRegular_pair`, `isSMulRegular_fst_of_isRegular_pair`,
  `isSMulRegular_quotient_span_of_isRegular_pair`, `forall_mem_span_of_mul_mem_span`: preservation
  of length-`2` regular sequences under positive powers and quotient regularity.
- `radical_span_pair_eq_maximalIdeal_of_isRegular`, `isPrimary_span_pair_of_isRegular`,
  `exists_maximalIdeal_pow_le_span_pair_of_isRegular`: `𝔪_A`-primarity of `(δ₁, δ₂)` for any
  length-`2` regular sequence in a `2`-dimensional Noetherian local ring `A`.
- `exists_approx_of_surjective_adicCompletion_map`, `exists_approx_of_bijective_adicCompletion_map`,
  `exists_approx_mod_span_pair_of_isRegular`, `exists_approx_mod_span_cubes`: `𝔪`-adic jet
  approximation of `A'`-tuples by `A`-tuples modulo `𝔪_A^N A'` and modulo `(d^3, d'^3)A'`.
- `adjoinLinearPairIdeal`, `adjoinLinearPairIncl`, `adjoinLinearPairLift`,
  `elkikIdeal_adjoinLinearPair`, `exists_adjoinLinearPair_reduction`,
  `exists_adjoinLinearPair_of_mod_pow`, `exists_adjoinLinearPair_of_approx_mod_pow`: the linear-pair
  algebra `B_0 = B[Z, Z'] / (-γ + ∑ b_i Z_i, -γ' + ∑ b_i Z'_i)` placing `γ, γ' ∈ H_{B_0/A}` and its
  modular Nakayama lift.

## Source correspondence

- `main.tex` (Section 2, lines 250–255, Footnote 1 line 251, line 305, and Section 3 Steps 2–5
  & 7, `arXiv:1612.01827v1`):
  - Regular-sequence selection in `v(H_{B/A})A' ∩ A`:
    `exists_isRegular_pair_of_isPrimary_map_elkikIdeal`.
  - Powers, `𝔪_A`-primarity, and jet approximation modulo `(d^3, d'^3)A'`:
    `isRegular_pair_pow`, `radical_span_pair_eq_maximalIdeal_of_isRegular`,
    `exists_maximalIdeal_pow_le_span_pair_of_isRegular`,
    `exists_approx_of_surjective_adicCompletion_map`, `exists_approx_mod_span_cubes`.
  - Linear-pair extension `B_0` and Footnote 1 / Steps 3–5 modular lift:
    `adjoinLinearPairIdeal`, `adjoinLinearPairIncl`, `adjoinLinearPairLift`,
    `elkikIdeal_adjoinLinearPair`, `exists_adjoinLinearPair_reduction`,
    `exists_adjoinLinearPair_of_mod_pow`, `exists_adjoinLinearPair_of_approx_mod_pow`.
-/

public section

namespace Papers.arxiv_1612_01827

section RegularSequenceSelection

/-- If a ring homomorphism `f : A →+* A'` between local rings maps `maximalIdeal A` into
`maximalIdeal A'`, then `f` is a local ring homomorphism. -/
theorem isLocalHom_of_maximalIdeal_map_le {A A' : Type*} [CommSemiring A] [IsLocalRing A]
    [CommSemiring A'] [IsLocalRing A'] {f : A →+* A'}
    (h : (IsLocalRing.maximalIdeal A).map f ≤ IsLocalRing.maximalIdeal A') :
    IsLocalHom f :=
  ⟨fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp fun hx' ↦
    IsLocalRing.notMem_maximalIdeal.mpr hx (h (Ideal.mem_map_of_mem f hx'))⟩

/-- If a ring homomorphism `f : A →+* A'` between local rings satisfies
`(maximalIdeal A).map f = maximalIdeal A'`, then `f` is a local ring homomorphism. -/
theorem isLocalHom_of_maximalIdeal_map_eq {A A' : Type*} [CommSemiring A] [IsLocalRing A]
    [CommSemiring A'] [IsLocalRing A'] {f : A →+* A'}
    (h : (IsLocalRing.maximalIdeal A).map f = IsLocalRing.maximalIdeal A') :
    IsLocalHom f :=
  isLocalHom_of_maximalIdeal_map_le h.le

/-- If `(maximalIdeal A).map (algebraMap A A') = maximalIdeal A'`, then `maximalIdeal A` is
contained in the preimage of `maximalIdeal A'` along `Algebra.ofId A A'`. -/
theorem maximalIdeal_le_comap_of_map_eq {A A' : Type*} [CommSemiring A] [IsLocalRing A]
    [CommSemiring A'] [IsLocalRing A'] [Algebra A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A') :
    IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal A').comap (Algebra.ofId A A') :=
  Ideal.map_le_iff_le_comap.mp hmax.le

/-- Over a `2`-dimensional Cohen–Macaulay local ring `A`, if `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'`
is an `A`-algebra morphism to a local `A`-algebra `A'` with local structure map such that
`maximalIdeal A'` is contained in the radical of `(elkikIdeal I).map v.toRingHom`, then
`v(H_{B/A})A' ∩ A` contains a regular sequence `γ, γ'` of length `2` in `A`. -/
theorem exists_isRegular_pair_of_maximalIdeal_le_radical_map_elkikIdeal
    {A A' : Type*} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] (hdim : ringKrullDim A = 2)
    [CommRing A'] [IsLocalRing A']
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hrad : IsLocalRing.maximalIdeal A' ≤ ((elkikIdeal I).map v.toRingHom).radical) :
    ∃ γ γ' : A, RingTheory.Sequence.IsRegular A [γ, γ'] ∧
      algebraMap A A' γ ∈ (elkikIdeal I).map v.toRingHom ∧
      algebraMap A A' γ' ∈ (elkikIdeal I).map v.toRingHom := by
  let H' := (elkikIdeal I).map v.toRingHom
  let J : Ideal A := H'.comap (algebraMap A A')
  have hJrad : IsLocalRing.maximalIdeal A ≤ J.radical := by
    rw [← Ideal.comap_radical]
    exact (IsLocalRing.maximalIdeal_comap (algebraMap A A')).symm.trans_le (Ideal.comap_mono hrad)
  let K : Ideal A := J ⊓ IsLocalRing.maximalIdeal A
  have hKne : K ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top inf_le_right
  have hKrad : K.radical = IsLocalRing.maximalIdeal A := by
    rw [Ideal.radical_inf, (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical,
      inf_eq_right.mpr hJrad]
  have hnt : Nontrivial A := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    rw [ringKrullDim_eq_bot_of_subsingleton] at hdim
    cases hdim
  have hcm : Module.IsCohenMacaulay A A :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hdepthM : IsLocalRing.depth (ModuleCat.of A A) = 2 := by
    have hd := hcm.depth_eq
    rw [Module.supportDim_self_eq_ringKrullDim, hdim] at hd
    exact WithBot.coe_inj.mp hd
  have hdepthK : K.depth (ModuleCat.of A A) = 2 := by
    have hsmulK : K • (⊤ : Submodule A A) < ⊤ :=
      (Submodule.smul_mono inf_le_right le_rfl).trans_lt
        (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
          (IsLocalRing.maximalIdeal_le_jacobson _)).lt_top'
    have hsmulM : IsLocalRing.maximalIdeal A • (⊤ : Submodule A A) < ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (IsLocalRing.maximalIdeal_le_jacobson _)).lt_top'
    have heqK := ModuleCat.depth_eq_depth_of_support_eq K
      (ModuleCat.of A (A ⧸ IsLocalRing.maximalIdeal A)) (ModuleCat.of A A) hsmulK
      (by rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, ← hKrad,
        PrimeSpectrum.zeroLocus_radical])
    have heqM := ModuleCat.depth_eq_depth_of_support_eq (IsLocalRing.maximalIdeal A)
      (ModuleCat.of A (A ⧸ IsLocalRing.maximalIdeal A)) (ModuleCat.of A A) hsmulM
      (by rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient])
    rw [← heqK, heqM]
    exact hdepthM
  rw [IsLocalRing.ideal_depth_eq_sSup_length_isRegular K hKne (ModuleCat.of A A)] at hdepthK
  have hlt : (1 : ℕ∞) <
      sSup {(List.length rs : ℕ∞) | (rs : List A)
        (_ : RingTheory.Sequence.IsRegular A rs) (_ : ∀ r ∈ rs, r ∈ K)} := by
    rw [hdepthK]; decide
  obtain ⟨_, ⟨rs, hreg, hrsK, rfl⟩, hrs1⟩ := lt_sSup_iff.mp hlt
  have hrs2 : 2 ≤ rs.length := by
    have : 1 < rs.length := Nat.cast_lt.mp hrs1
    omega
  match rs, hrs2 with
  | γ :: γ' :: rest, _ =>
    have hγK : γ ∈ K := hrsK γ List.mem_cons_self
    have hγ'K : γ' ∈ K := hrsK γ' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hweak : RingTheory.Sequence.IsWeaklyRegular A [γ, γ'] :=
      ((RingTheory.Sequence.isWeaklyRegular_append_iff A [γ, γ'] rest).mp
        hreg.toIsWeaklyRegular).1
    have hmem_max : ∀ r ∈ ([γ, γ'] : List A), r ∈ IsLocalRing.maximalIdeal A := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hγK.2
      · exact hγ'K.2
    refine ⟨γ, γ', ?_, hγK.1, hγ'K.1⟩
    exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_max).mpr hweak

/-- **Existence of a length-`2` regular sequence in `v(H_{B/A})A' ∩ A`**: over a `2`-dimensional
Cohen–Macaulay local ring `A`, if `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'` maps `elkikIdeal I` to the
unit ideal or an `𝔪_{A'}`-primary ideal, then `v(H_{B/A})A' ∩ A` contains a regular sequence
`γ, γ'` of length `2` in `A`. -/
theorem exists_isRegular_pair_of_isPrimary_map_elkikIdeal
    {A A' : Type*} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] (hdim : ringKrullDim A = 2)
    [CommRing A'] [IsLocalRing A']
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hprim : (elkikIdeal I).map v.toRingHom = ⊤ ∨
      ((elkikIdeal I).map v.toRingHom).IsPrimary ∧
        ((elkikIdeal I).map v.toRingHom).radical = IsLocalRing.maximalIdeal A') :
    ∃ γ γ' : A, RingTheory.Sequence.IsRegular A [γ, γ'] ∧
      algebraMap A A' γ ∈ (elkikIdeal I).map v.toRingHom ∧
      algebraMap A A' γ' ∈ (elkikIdeal I).map v.toRingHom := by
  refine exists_isRegular_pair_of_maximalIdeal_le_radical_map_elkikIdeal hdim v ?_
  rcases hprim with htop | ⟨_, hrad⟩
  · rw [htop, Ideal.radical_top]; exact le_top
  · exact hrad.symm.le

end RegularSequenceSelection

section PowersAndPrimarity

/-- Positive powers `[γ ^ k, γ' ^ k']` (`1 ≤ k`, `1 ≤ k'`) of a length-`2` regular sequence
`[γ, γ']` in a commutative ring `A` form a regular sequence in `A`. -/
theorem isRegular_pair_pow {A : Type*} [CommRing A] {γ γ' : A}
    (hreg : RingTheory.Sequence.IsRegular A [γ, γ']) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    RingTheory.Sequence.IsRegular A [γ ^ k, γ' ^ k'] := by
  let e : Fin ([γ, γ'] : List A).length → ℕ := ![k, k']
  have he : ∀ i, e i ≠ 0 := by
    intro i
    fin_cases i <;> simp [e] <;> omega
  have hpow : RingTheory.Sequence.powList ([γ, γ'] : List A) e = [γ ^ k, γ' ^ k'] := by
    simp [RingTheory.Sequence.powList_def, e]
  rw [← hpow]
  exact (RingTheory.Sequence.isRegular_powList_iff A [γ, γ'] he).mpr hreg

/-- Both terms of a length-`2` regular sequence `[γ, γ']` in a local ring `A` belong to
`IsLocalRing.maximalIdeal A`. -/
theorem mem_maximalIdeal_of_isRegular_pair {A : Type*} [CommRing A] [IsLocalRing A]
    {γ γ' : A} (hreg : RingTheory.Sequence.IsRegular A [γ, γ']) :
    γ ∈ IsLocalRing.maximalIdeal A ∧ γ' ∈ IsLocalRing.maximalIdeal A :=
  ⟨hreg.mem_maximalIdeal List.mem_cons_self,
    hreg.mem_maximalIdeal (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The first element of a length-`2` regular sequence `[δ₁, δ₂]` in `A` is `A`-regular
(`IsSMulRegular A δ₁`). -/
theorem isSMulRegular_fst_of_isRegular_pair {A : Type*} [CommRing A] {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    IsSMulRegular A δ₁ :=
  ((RingTheory.Sequence.isRegular_cons_iff A δ₁ [δ₂]).mp hreg).1

/-- The second element of a length-`2` regular sequence `[δ₁, δ₂]` in `A` is `A`-regular on
`A ⧸ Ideal.span {δ₁}`. -/
theorem isSMulRegular_quotient_span_of_isRegular_pair {A : Type*} [CommRing A] {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    IsSMulRegular (A ⧸ Ideal.span {δ₁}) δ₂ := by
  open scoped Pointwise in
  have hreg2 : RingTheory.Sequence.IsRegular (QuotSMulTop δ₁ A) [δ₂] :=
    ((RingTheory.Sequence.isRegular_cons_iff A δ₁ [δ₂]).mp hreg).2
  have hsmul : IsSMulRegular (QuotSMulTop δ₁ A) δ₂ :=
    ((RingTheory.Sequence.isRegular_cons_iff (QuotSMulTop δ₁ A) δ₂ []).mp hreg2).1
  open scoped Pointwise in
  have heq : (δ₁ • (⊤ : Submodule A A)) = Ideal.span {δ₁} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  exact (LinearEquiv.isSMulRegular_congr (Submodule.quotEquivOfEq _ _ heq) δ₂).mp hsmul

/-- Division modulo `Ideal.span {δ₁}` for a length-`2` regular sequence `[δ₁, δ₂]`: if
`δ₂ * x ∈ Ideal.span {δ₁}`, then `x ∈ Ideal.span {δ₁}`. -/
theorem forall_mem_span_of_mul_mem_span {A : Type*} [CommRing A] {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    ∀ x : A, δ₂ * x ∈ Ideal.span {δ₁} → x ∈ Ideal.span {δ₁} := fun _ hx ↦
  mem_of_isSMulRegular_quotient_of_smul_mem
    (isSMulRegular_quotient_span_of_isRegular_pair hreg) hx

private lemma ofList_pair_eq_span {A : Type*} [CommSemiring A] (δ₁ δ₂ : A) :
    Ideal.ofList [δ₁, δ₂] = Ideal.span {δ₁, δ₂} := by
  rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_union, Set.singleton_union]

/-- **Radical of a length-`2` regular-sequence ideal in dimension `2`**: for any length-`2`
regular sequence `[δ₁, δ₂]` in a `2`-dimensional Noetherian local ring `A`, the radical of
`Ideal.span {δ₁, δ₂}` is `IsLocalRing.maximalIdeal A`. -/
theorem radical_span_pair_eq_maximalIdeal_of_isRegular
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2) {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    (Ideal.span {δ₁, δ₂}).radical = IsLocalRing.maximalIdeal A := by
  set J : Ideal A := Ideal.span {δ₁, δ₂}
  have hmem := mem_maximalIdeal_of_isRegular_pair hreg
  have hJle : J ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hmem.1
    · exact hmem.2
  have hntQ : Nontrivial (A ⧸ J) :=
    ⟨⟨0, 1, fun h01 ↦
      (hJle.trans_lt (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
        ((Ideal.eq_top_iff_one J).mpr (by simpa using Ideal.Quotient.eq.mp h01.symm))⟩⟩
  have hadd : ringKrullDim (A ⧸ J) + 2 = 2 := by
    have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [δ₁, δ₂] hreg
    rwa [ofList_pair_eq_span, hdim] at h
  have hdimQ : ringKrullDim (A ⧸ J) = 0 := by
    generalize ringKrullDim (A ⧸ J) = d at hadd
    rcases d with _ | _ | m
    · cases hadd
    · cases hadd
    · have hm : ((m + 2 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := hadd
      have hm0 : m = 0 := by
        have := Nat.cast_inj (R := ℕ∞).mp (WithBot.coe_inj.mp hm)
        omega
      subst hm0
      rfl
  have hkrull0 : Ring.KrullDimLE 0 (A ⧸ J) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdimQ
  have hmin_max : ∀ Q ∈ J.minimalPrimes, Q.IsMaximal :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mp hkrull0
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le ⟨hJle, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
  · rintro P ⟨hJP, _⟩
    obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
    have hQeq : Q = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal (hmin_max Q hQmin)
    rwa [hQeq] at hQP

/-- In a `2`-dimensional Noetherian local ring `A`, the ideal generated by any length-`2` regular
sequence `[δ₁, δ₂]` is `𝔪_A`-primary. -/
theorem isPrimary_span_pair_of_isRegular
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2) {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    (Ideal.span {δ₁, δ₂}).IsPrimary := by
  refine Ideal.isPrimary_of_isMaximal_radical ?_
  rw [radical_span_pair_eq_maximalIdeal_of_isRegular hdim hreg]
  exact IsLocalRing.maximalIdeal.isMaximal A

/-- For any length-`2` regular sequence `[δ₁, δ₂]` in a `2`-dimensional Noetherian local ring `A`,
some power `(IsLocalRing.maximalIdeal A) ^ N` is contained in `Ideal.span {δ₁, δ₂}`. -/
theorem exists_maximalIdeal_pow_le_span_pair_of_isRegular
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2) {δ₁ δ₂ : A}
    (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂]) :
    ∃ N : ℕ, (IsLocalRing.maximalIdeal A) ^ N ≤ Ideal.span {δ₁, δ₂} :=
  Ideal.exists_pow_le_of_le_radical_of_fg
    (radical_span_pair_eq_maximalIdeal_of_isRegular hdim hreg).symm.le
    (IsNoetherian.noetherian _)

end PowersAndPrimarity

section AdicApproximation

/-- **`𝔪`-adic jet approximation across completions**: if `(maximalIdeal A).map (algebraMap A A') =
maximalIdeal A'` and the induced map on maximal-ideal adic completions is surjective, then every
tuple `y : Fin n → A'` can be approximated modulo `((maximalIdeal A) ^ N).map (algebraMap A A')` by
a tuple `y' : Fin n → A`. -/
theorem exists_approx_of_surjective_adicCompletion_map
    {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    {hle : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal A').comap (Algebra.ofId A A')}
    (hsurj : Function.Surjective (AdicCompletion.mapₐ (Algebra.ofId A A') hle))
    {n : ℕ} (N : ℕ) (y : Fin n → A') :
    ∃ y' : Fin n → A, ∀ j : Fin n,
      y j - algebraMap A A' (y' j) ∈
        ((IsLocalRing.maximalIdeal A) ^ N).map (algebraMap A A') := by
  let m := IsLocalRing.maximalIdeal A
  let m' := IsLocalRing.maximalIdeal A'
  have hex : ∀ j : Fin n, ∃ a : A,
      y j - algebraMap A A' a ∈ (m ^ N).map (algebraMap A A') := by
    intro j
    obtain ⟨xhat, hxhat⟩ := hsurj (AdicCompletion.of m' A' (y j))
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m N xhat)
    refine ⟨a, ?_⟩
    have heval := congrArg (AdicCompletion.evalₐ m' N) hxhat
    rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_of, ← ha, Ideal.quotientMap_mk] at heval
    have hsub : y j - algebraMap A A' a ∈ m' ^ N := by
      have hsub' : algebraMap A A' a - y j ∈ m' ^ N := Ideal.Quotient.eq.mp heval
      simpa only [neg_sub] using (m' ^ N).neg_mem hsub'
    have hmpow : m' ^ N = (m ^ N).map (algebraMap A A') := by
      dsimp only [m, m']
      rw [← hmax, Ideal.map_pow]
    rwa [← hmpow]
  choose y' hy' using hex
  exact ⟨y', hy'⟩

/-- Wrapper of `exists_approx_of_surjective_adicCompletion_map` when the induced map on
maximal-ideal adic completions is bijective. -/
theorem exists_approx_of_bijective_adicCompletion_map
    {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    {hle : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal A').comap (Algebra.ofId A A')}
    (hbij : Function.Bijective (AdicCompletion.mapₐ (Algebra.ofId A A') hle))
    {n : ℕ} (N : ℕ) (y : Fin n → A') :
    ∃ y' : Fin n → A, ∀ j : Fin n,
      y j - algebraMap A A' (y' j) ∈
        ((IsLocalRing.maximalIdeal A) ^ N).map (algebraMap A A') :=
  exists_approx_of_surjective_adicCompletion_map hmax hbij.2 N y

/-- Jet approximation modulo `(δ₁, δ₂) A'` for any length-`2` regular sequence `[δ₁, δ₂]` in a
`2`-dimensional Noetherian local ring `A`. -/
theorem exists_approx_mod_span_pair_of_isRegular
    {A A' : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2)
    [CommRing A'] [IsLocalRing A'] [Algebra A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    {hle : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal A').comap (Algebra.ofId A A')}
    (hsurj : Function.Surjective (AdicCompletion.mapₐ (Algebra.ofId A A') hle))
    {δ₁ δ₂ : A} (hreg : RingTheory.Sequence.IsRegular A [δ₁, δ₂])
    {n : ℕ} (y : Fin n → A') :
    ∃ y' : Fin n → A, ∀ j : Fin n,
      y j - algebraMap A A' (y' j) ∈
        (Ideal.span {δ₁, δ₂} : Ideal A).map (algebraMap A A') := by
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_le_span_pair_of_isRegular hdim hreg
  obtain ⟨y', hy'⟩ := exists_approx_of_surjective_adicCompletion_map hmax hsurj N y
  exact ⟨y', fun j ↦ Ideal.map_mono hN (hy' j)⟩

/-- **Jet approximation modulo `(d ^ 3, d' ^ 3) A'`**: for a length-`2` regular sequence `[γ, γ']`
in a `2`-dimensional Noetherian local ring `A` and positive powers `d = γ ^ k`, `d' = γ' ^ k'`
(`1 ≤ k`, `1 ≤ k'`), every tuple `y : Fin n → A'` can be approximated modulo `(d ^ 3, d' ^ 3) A'`
by a tuple `y' : Fin n → A`. -/
theorem exists_approx_mod_span_cubes
    {A A' : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2)
    [CommRing A'] [IsLocalRing A'] [Algebra A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    {hle : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal A').comap (Algebra.ofId A A')}
    (hsurj : Function.Surjective (AdicCompletion.mapₐ (Algebra.ofId A A') hle))
    {γ γ' : A} (hreg : RingTheory.Sequence.IsRegular A [γ, γ'])
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {n : ℕ} (y : Fin n → A') :
    ∃ y' : Fin n → A, ∀ j : Fin n,
      y j - algebraMap A A' (y' j) ∈
        (Ideal.span {(γ ^ k) ^ 3, (γ' ^ k') ^ 3} : Ideal A).map (algebraMap A A') := by
  have hreg_pow : RingTheory.Sequence.IsRegular A [(γ ^ k) ^ 3, (γ' ^ k') ^ 3] :=
    isRegular_pair_pow (isRegular_pair_pow hreg hk hk') (by decide) (by decide)
  exact exists_approx_mod_span_pair_of_isRegular hdim hmax hsurj hreg_pow y

end AdicApproximation

section AdjoinLinearPair

variable {A : Type*} [CommRing A] {n q : ℕ}

/-- Embedding of the `n` original variables `Y_1, ..., Y_n` into `Fin (n + 2 * q)`. -/
def firstVarEmb (n q : ℕ) : Fin n ↪ Fin (n + 2 * q) where
  toFun i := ⟨i.1, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)

/-- Defining equation for `firstVarEmb`. -/
theorem firstVarEmb_def (n q : ℕ) :
    firstVarEmb n q = ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  rfl

/-- Applying `firstVarEmb` preserves the underlying natural-number index. -/
@[simp]
theorem coe_firstVarEmb (n q : ℕ) (i : Fin n) :
    (firstVarEmb n q i : ℕ) = i := by
  rfl

/-- Embedding of the first `q` auxiliary variables `Z_1, ..., Z_q` into `Fin (n + 2 * q)`. -/
def zVarEmb (n q : ℕ) : Fin q ↪ Fin (n + 2 * q) where
  toFun i := ⟨n + i.1, by omega⟩
  inj' i j h := Fin.ext (by have := Fin.mk.inj h; omega)

/-- Defining equation for `zVarEmb`. -/
theorem zVarEmb_def (n q : ℕ) :
    zVarEmb n q =
      ⟨fun i ↦ ⟨n + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩ := by
  rfl

/-- Applying `zVarEmb` shifts the index by `n`. -/
@[simp]
theorem coe_zVarEmb (n q : ℕ) (i : Fin q) :
    (zVarEmb n q i : ℕ) = n + i := by
  rfl

/-- Embedding of the second `q` auxiliary variables `Z'_1, ..., Z'_q` into `Fin (n + 2 * q)`. -/
def zPrimeVarEmb (n q : ℕ) : Fin q ↪ Fin (n + 2 * q) where
  toFun i := ⟨n + q + i.1, by omega⟩
  inj' i j h := Fin.ext (by have := Fin.mk.inj h; omega)

/-- Defining equation for `zPrimeVarEmb`. -/
theorem zPrimeVarEmb_def (n q : ℕ) :
    zPrimeVarEmb n q =
      ⟨fun i ↦ ⟨n + q + i.1, by omega⟩,
        fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩ := by
  rfl

/-- Applying `zPrimeVarEmb` shifts the index by `n + q`. -/
@[simp]
theorem coe_zPrimeVarEmb (n q : ℕ) (i : Fin q) :
    (zPrimeVarEmb n q i : ℕ) = n + q + i := by
  rfl

/-- The first linear relation `-γ + ∑_{i=1}^q b_i(Y) Z_i` in
`A[Y_1, ..., Y_n, Z_1, ..., Z_q, Z'_1, ..., Z'_q]`. -/
noncomputable def linearPairFst (γ : A) (b : Fin q → MvPolynomial (Fin n) A) :
    MvPolynomial (Fin (n + 2 * q)) A :=
  -MvPolynomial.C γ + ∑ i : Fin q,
    MvPolynomial.rename (firstVarEmb n q) (b i) * MvPolynomial.X (zVarEmb n q i)

/-- Defining equation for `linearPairFst`. -/
theorem linearPairFst_def (γ : A) (b : Fin q → MvPolynomial (Fin n) A) :
    linearPairFst γ b =
      -MvPolynomial.C γ + ∑ i : Fin q,
        MvPolynomial.rename (firstVarEmb n q) (b i) * MvPolynomial.X (zVarEmb n q i) := by
  rfl

/-- The second linear relation `-γ' + ∑_{i=1}^q b_i(Y) Z'_i` in
`A[Y_1, ..., Y_n, Z_1, ..., Z_q, Z'_1, ..., Z'_q]`. -/
noncomputable def linearPairSnd (γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    MvPolynomial (Fin (n + 2 * q)) A :=
  -MvPolynomial.C γ' + ∑ i : Fin q,
    MvPolynomial.rename (firstVarEmb n q) (b i) * MvPolynomial.X (zPrimeVarEmb n q i)

/-- Defining equation for `linearPairSnd`. -/
theorem linearPairSnd_def (γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    linearPairSnd γ' b =
      -MvPolynomial.C γ' + ∑ i : Fin q,
        MvPolynomial.rename (firstVarEmb n q) (b i) * MvPolynomial.X (zPrimeVarEmb n q i) := by
  rfl

/-- The ideal `I₀ ⊆ A[Y_1, ..., Y_n, Z_1, ..., Z_q, Z'_1, ..., Z'_q]` generated by the image of
`I` along the first `n` variables together with `linearPairFst γ b` and `linearPairSnd γ' b`. -/
noncomputable def adjoinLinearPairIdeal (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    Ideal (MvPolynomial (Fin (n + 2 * q)) A) :=
  I.map (MvPolynomial.rename (firstVarEmb n q)) ⊔
    Ideal.span {linearPairFst γ b, linearPairSnd γ' b}

/-- Defining equation for `adjoinLinearPairIdeal`. -/
theorem adjoinLinearPairIdeal_def (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    adjoinLinearPairIdeal I γ γ' b =
      I.map (MvPolynomial.rename (firstVarEmb n q)) ⊔
        Ideal.span {linearPairFst γ b, linearPairSnd γ' b} := by
  rfl

/-- Canonical `A`-algebra morphism `B = A[Y] / I →ₐ[A] B_0 = A[Y, Z, Z'] / I_0` induced by
embedding the `Y`-variables via `firstVarEmb n q`. -/
noncomputable def adjoinLinearPairIncl (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    (MvPolynomial (Fin n) A ⧸ I) →ₐ[A]
      (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) :=
  Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ A (adjoinLinearPairIdeal I γ γ' b)).comp
      (MvPolynomial.rename (firstVarEmb n q)))
    fun p hp ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left
        (Ideal.mem_map_of_mem (MvPolynomial.rename (firstVarEmb n q)).toRingHom hp)

/-- Defining equation for `adjoinLinearPairIncl`. -/
theorem adjoinLinearPairIncl_def (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A) :
    adjoinLinearPairIncl I γ γ' b =
      Ideal.Quotient.liftₐ I
        ((Ideal.Quotient.mkₐ A (adjoinLinearPairIdeal I γ γ' b)).comp
          (MvPolynomial.rename (firstVarEmb n q)))
        (fun p hp ↦ by
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_sup_left
            (Ideal.mem_map_of_mem (MvPolynomial.rename (firstVarEmb n q)).toRingHom hp)) := by
  rfl

/-- Action of `adjoinLinearPairIncl` on residue classes modulo `I`. -/
@[simp]
theorem adjoinLinearPairIncl_mk (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A) (p : MvPolynomial (Fin n) A) :
    adjoinLinearPairIncl I γ γ' b (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (adjoinLinearPairIdeal I γ γ' b)
        (MvPolynomial.rename (firstVarEmb n q) p) := by
  rfl

/-- Variable assignment `Fin (n + 2 * q) → A'` sending `Y_j ↦ v(Y_j)`, `Z_i ↦ z_i`, and
`Z'_i ↦ z'_i`. -/
noncomputable def adjoinLinearPairVal {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') (k : Fin (n + 2 * q)) : A' :=
  if hk1 : k.1 < n then
    v (Ideal.Quotient.mk I (MvPolynomial.X ⟨k.1, hk1⟩))
  else if hk2 : k.1 < n + q then
    z ⟨k.1 - n, by omega⟩
  else
    z' ⟨k.1 - (n + q), by omega⟩

/-- Defining equation for `adjoinLinearPairVal`. -/
theorem adjoinLinearPairVal_def {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') :
    adjoinLinearPairVal v z z' = fun k ↦
      if hk1 : k.1 < n then
        v (Ideal.Quotient.mk I (MvPolynomial.X ⟨k.1, hk1⟩))
      else if hk2 : k.1 < n + q then
        z ⟨k.1 - n, by omega⟩
      else
        z' ⟨k.1 - (n + q), by omega⟩ := by
  rfl

/-- `adjoinLinearPairVal` sends `firstVarEmb n q j` to `v (Y_j)`. -/
@[simp]
theorem adjoinLinearPairVal_firstVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') (j : Fin n) :
    adjoinLinearPairVal v z z' (firstVarEmb n q j) =
      v (Ideal.Quotient.mk I (MvPolynomial.X j)) := by
  change (if hk1 : (firstVarEmb n q j : ℕ) < n then _ else _) = _
  split_ifs with hk1
  · rfl
  · exact absurd j.2 hk1
  · exact absurd j.2 hk1

/-- `adjoinLinearPairVal` sends `zVarEmb n q i` to `z i`. -/
@[simp]
theorem adjoinLinearPairVal_zVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') (i : Fin q) :
    adjoinLinearPairVal v z z' (zVarEmb n q i) = z i := by
  change (if hk1 : (zVarEmb n q i : ℕ) < n then _
    else if hk2 : (zVarEmb n q i : ℕ) < n + q then _ else _) = _
  split_ifs with hk1 hk2
  · simp only [coe_zVarEmb] at hk1; omega
  · congr 1; ext; simp
  · simp only [coe_zVarEmb] at hk2; omega

/-- `adjoinLinearPairVal` sends `zPrimeVarEmb n q i` to `z' i`. -/
@[simp]
theorem adjoinLinearPairVal_zPrimeVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') (i : Fin q) :
    adjoinLinearPairVal v z z' (zPrimeVarEmb n q i) = z' i := by
  change (if hk1 : (zPrimeVarEmb n q i : ℕ) < n then _
    else if hk2 : (zPrimeVarEmb n q i : ℕ) < n + q then _ else _) = _
  split_ifs with hk1 hk2
  · simp only [coe_zPrimeVarEmb] at hk1; omega
  · simp only [coe_zPrimeVarEmb] at hk2; omega
  · congr 1; ext; simp

private lemma aeval_adjoinLinearPairVal_rename_firstVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (z z' : Fin q → A') (p : MvPolynomial (Fin n) A) :
    MvPolynomial.aeval (adjoinLinearPairVal v z z') (MvPolynomial.rename (firstVarEmb n q) p) =
      v (Ideal.Quotient.mk I p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq]
    change algebraMap A A' a =
      v (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ I)
        (algebraMap A (MvPolynomial (Fin n) A) a))
    rw [← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ I),
      v.commutes]
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p j h => simp [h]

/-- Every polynomial in `adjoinLinearPairIdeal I γ γ' b` vanishes under
`MvPolynomial.aeval (adjoinLinearPairVal v z z')` when `γ = ∑_i v(b_i) z_i` and
`γ' = ∑_i v(b_i) z'_i`. -/
theorem aeval_adjoinLinearPairVal_eq_zero_of_mem {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} {γ γ' : A} {b : Fin q → MvPolynomial (Fin n) A}
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i)
    {p : MvPolynomial (Fin (n + 2 * q)) A} (hp : p ∈ adjoinLinearPairIdeal I γ γ' b) :
    MvPolynomial.aeval (adjoinLinearPairVal v z z') p = 0 := by
  have hker : adjoinLinearPairIdeal I γ γ' b ≤
      RingHom.ker (MvPolynomial.aeval (adjoinLinearPairVal v z z')).toRingHom := by
    rw [adjoinLinearPairIdeal_def]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change MvPolynomial.aeval (adjoinLinearPairVal v z z')
        (MvPolynomial.rename (firstVarEmb n q) g) = 0
      rw [aeval_adjoinLinearPairVal_rename_firstVarEmb,
        Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
    · rw [Ideal.span_le]
      intro g hg
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change MvPolynomial.aeval (adjoinLinearPairVal v z z') g = 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · simp [linearPairFst_def, aeval_adjoinLinearPairVal_rename_firstVarEmb, hz]
      · simp [linearPairSnd_def, aeval_adjoinLinearPairVal_rename_firstVarEmb, hz']
  exact hker hp

/-- The `A`-algebra lift `v_0 : B_0 →ₐ[A] A'` extending `v : B →ₐ[A] A'` by sending `Z_i ↦ z_i`
and `Z'_i ↦ z'_i` whenever `γ = ∑_i v(b_i) z_i` and `γ' = ∑_i v(b_i) z'_i` in `A'`. -/
noncomputable def adjoinLinearPairLift {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i) :
    (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) →ₐ[A] A' :=
  Ideal.Quotient.liftₐ (adjoinLinearPairIdeal I γ γ' b)
    (MvPolynomial.aeval (adjoinLinearPairVal v z z'))
    fun _ hp ↦ aeval_adjoinLinearPairVal_eq_zero_of_mem v z z' hz hz' hp

/-- Defining equation for `adjoinLinearPairLift`. -/
theorem adjoinLinearPairLift_def {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i) :
    adjoinLinearPairLift I γ γ' b v z z' hz hz' =
      Ideal.Quotient.liftₐ (adjoinLinearPairIdeal I γ γ' b)
        (MvPolynomial.aeval (adjoinLinearPairVal v z z'))
        (fun _ hp ↦ aeval_adjoinLinearPairVal_eq_zero_of_mem v z z' hz hz' hp) := by
  rfl

/-- Evaluation of `adjoinLinearPairLift` on residue classes modulo `adjoinLinearPairIdeal`. -/
@[simp]
theorem adjoinLinearPairLift_mk {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i)
    (p : MvPolynomial (Fin (n + 2 * q)) A) :
    adjoinLinearPairLift I γ γ' b v z z' hz hz'
      (Ideal.Quotient.mk (adjoinLinearPairIdeal I γ γ' b) p) =
      MvPolynomial.aeval (adjoinLinearPairVal v z z') p := by
  rfl

/-- `adjoinLinearPairLift` extends `v` along `adjoinLinearPairIncl`. -/
@[simp]
theorem adjoinLinearPairLift_comp_incl {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i) :
    (adjoinLinearPairLift I γ γ' b v z z' hz hz').comp (adjoinLinearPairIncl I γ γ' b) = v := by
  apply Ideal.Quotient.algHom_ext
  ext j
  simp

/-- Pointwise evaluation of `adjoinLinearPairLift` on `adjoinLinearPairIncl x`. -/
@[simp]
theorem adjoinLinearPairLift_incl_apply {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i)
    (x : MvPolynomial (Fin n) A ⧸ I) :
    adjoinLinearPairLift I γ γ' b v z z' hz hz' (adjoinLinearPairIncl I γ γ' b x) = v x :=
  AlgHom.congr_fun (adjoinLinearPairLift_comp_incl I γ γ' b v z z' hz hz') x

/-- `adjoinLinearPairLift` sends the auxiliary variable `Z_i` to `z i`. -/
theorem adjoinLinearPairLift_mk_X_zVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i)
    (i : Fin q) :
    adjoinLinearPairLift I γ γ' b v z z' hz hz'
      (Ideal.Quotient.mk (adjoinLinearPairIdeal I γ γ' b) (MvPolynomial.X (zVarEmb n q i))) =
      z i := by
  simp

/-- `adjoinLinearPairLift` sends the auxiliary variable `Z'_i` to `z' i`. -/
theorem adjoinLinearPairLift_mk_X_zPrimeVarEmb {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') (z z' : Fin q → A')
    (hz : algebraMap A A' γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (hz' : algebraMap A A' γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i)
    (i : Fin q) :
    adjoinLinearPairLift I γ γ' b v z z' hz hz'
      (Ideal.Quotient.mk (adjoinLinearPairIdeal I γ γ' b) (MvPolynomial.X (zPrimeVarEmb n q i))) =
      z' i := by
  simp

private lemma pderiv_rename_of_notMem_range {σ τ R : Type*} [CommSemiring R]
    {g : σ → τ} {y : τ} (hy : y ∉ Set.range g) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv y (MvPolynomial.rename g p) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ hy ?_
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename g p hmem) with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private lemma zVarEmb_notMem_range_firstVarEmb (i : Fin q) :
    zVarEmb n q i ∉ Set.range (firstVarEmb n q) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  simp only [coe_firstVarEmb, coe_zVarEmb] at this
  omega

private lemma zPrimeVarEmb_notMem_range_firstVarEmb (j : Fin q) :
    zPrimeVarEmb n q j ∉ Set.range (firstVarEmb n q) := by
  rintro ⟨k, hk⟩
  have := congrArg Fin.val hk
  simp only [coe_firstVarEmb, coe_zPrimeVarEmb] at this
  omega

private lemma zVarEmb_ne_zPrimeVarEmb (i j : Fin q) :
    zVarEmb n q i ≠ zPrimeVarEmb n q j := by
  intro h
  have := congrArg Fin.val h
  simp only [coe_zVarEmb, coe_zPrimeVarEmb] at this
  omega

private lemma pderiv_zVarEmb_linearPairFst (γ : A) (b : Fin q → MvPolynomial (Fin n) A)
    (i : Fin q) :
    MvPolynomial.pderiv (zVarEmb n q i) (linearPairFst γ b) =
      MvPolynomial.rename (firstVarEmb n q) (b i) := by
  classical
  simp only [linearPairFst_def, map_add, map_neg, MvPolynomial.pderiv_C, neg_zero, zero_add,
    map_sum, MvPolynomial.pderiv_mul,
    pderiv_rename_of_notMem_range (zVarEmb_notMem_range_firstVarEmb i), zero_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, (zVarEmb n q).injective.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pderiv_zPrimeVarEmb_linearPairFst (γ : A) (b : Fin q → MvPolynomial (Fin n) A)
    (j : Fin q) :
    MvPolynomial.pderiv (zPrimeVarEmb n q j) (linearPairFst γ b) = 0 := by
  simp only [linearPairFst_def, map_add, map_neg, MvPolynomial.pderiv_C, neg_zero, map_sum,
    MvPolynomial.pderiv_mul,
    pderiv_rename_of_notMem_range (zPrimeVarEmb_notMem_range_firstVarEmb j), zero_mul,
    MvPolynomial.pderiv_X_of_ne (zVarEmb_ne_zPrimeVarEmb _ j), mul_zero, add_zero,
    Finset.sum_const_zero]

private lemma pderiv_zVarEmb_linearPairSnd (γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (i : Fin q) :
    MvPolynomial.pderiv (zVarEmb n q i) (linearPairSnd γ' b) = 0 := by
  simp only [linearPairSnd_def, map_add, map_neg, MvPolynomial.pderiv_C, neg_zero, map_sum,
    MvPolynomial.pderiv_mul, pderiv_rename_of_notMem_range (zVarEmb_notMem_range_firstVarEmb i),
    zero_mul, MvPolynomial.pderiv_X_of_ne (zVarEmb_ne_zPrimeVarEmb i _).symm, mul_zero, add_zero,
    Finset.sum_const_zero]

private lemma pderiv_zPrimeVarEmb_linearPairSnd (γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (j : Fin q) :
    MvPolynomial.pderiv (zPrimeVarEmb n q j) (linearPairSnd γ' b) =
      MvPolynomial.rename (firstVarEmb n q) (b j) := by
  classical
  simp only [linearPairSnd_def, map_add, map_neg, MvPolynomial.pderiv_C, neg_zero, zero_add,
    map_sum, MvPolynomial.pderiv_mul,
    pderiv_rename_of_notMem_range (zPrimeVarEmb_notMem_range_firstVarEmb j), zero_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, (zPrimeVarEmb n q).injective.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mem_rawElkikIdeal_adjoinLinearPair_of_mem_colon
    (I : Ideal (MvPolynomial (Fin n) A)) (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    {r : ℕ} (hr : r ≤ n) (f : Fin r → I) {L : MvPolynomial (Fin n) A}
    (hL : L ∈ (Ideal.span (Set.range (fun i ↦ (f i : MvPolynomial (Fin n) A))) :
      Submodule _ _).colon I) (μ : Fin r ↪ Fin n) (i j : Fin q) :
    let I₀ := adjoinLinearPairIdeal I γ γ' b
    let M := ((jacobianMatrix (fun i ↦ (f i : MvPolynomial (Fin n) A))).submatrix id μ).det
    Ideal.Quotient.mk I₀ (MvPolynomial.rename (firstVarEmb n q) (L * M * b i * b j)) ∈
      rawElkikIdeal I₀ := by
  intro I₀ M
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hr2 : r + 2 ≤ n + 2 * q := by omega
  let gSum : Fin r ⊕ Fin 2 → I₀ :=
    Sum.elim
      (fun a ↦ ⟨MvPolynomial.rename (firstVarEmb n q) (f a : MvPolynomial (Fin n) A),
        Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (f a).2)⟩)
      (fun u ↦ match u with
        | ⟨0, _⟩ => ⟨linearPairFst γ b, Ideal.mem_sup_right (Ideal.subset_span (by simp))⟩
        | ⟨1, _⟩ => ⟨linearPairSnd γ' b, Ideal.mem_sup_right (Ideal.subset_span (by simp))⟩)
  let g : Fin (r + 2) → I₀ := gSum ∘ finSumFinEquiv.symm
  let g' : Fin (r + 2) → MvPolynomial (Fin (n + 2 * q)) A :=
    fun t ↦ (g t : MvPolynomial (Fin (n + 2 * q)) A)
  let L₀ : MvPolynomial (Fin (n + 2 * q)) A := MvPolynomial.rename (firstVarEmb n q) L
  have hL₀ : L₀ ∈ (Ideal.span (Set.range g') : Submodule _ _).colon I₀ := by
    rw [Submodule.mem_colon]
    intro h hh
    have hle : I₀ ≤ Ideal.span {x | L₀ * x ∈ Ideal.span (Set.range g')} := by
      dsimp only [I₀]
      rw [adjoinLinearPairIdeal_def]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro p hp
        rw [Ideal.mem_comap]
        refine Ideal.subset_span ?_
        change L₀ * MvPolynomial.rename (firstVarEmb n q) p ∈ Ideal.span (Set.range g')
        rw [← map_mul]
        have hsub :
            (Ideal.span (Set.range (fun a ↦ (f a : MvPolynomial (Fin n) A)))).map
              (MvPolynomial.rename (firstVarEmb n q)) ≤ Ideal.span (Set.range g') := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨finSumFinEquiv (Sum.inl a), ?_⟩
          simp [g, g', gSum]
        exact hsub (Ideal.mem_map_of_mem (MvPolynomial.rename (firstVarEmb n q)).toRingHom
          (Submodule.mem_colon.mp hL p hp))
      · rw [Ideal.span_le]
        intro x hx
        refine Ideal.subset_span ?_
        change L₀ * x ∈ Ideal.span (Set.range g')
        refine (Ideal.span (Set.range g')).mul_mem_left L₀ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · refine Ideal.subset_span ⟨finSumFinEquiv (Sum.inr 0), ?_⟩; simp [g, g', gSum]
        · refine Ideal.subset_span ⟨finSumFinEquiv (Sum.inr 1), ?_⟩; simp [g, g', gSum]
    refine Submodule.span_induction (fun _ hx ↦ hx) (by simp)
      (fun x y _ _ hx hy ↦ by
        simp only [smul_eq_mul] at hx hy ⊢
        rw [mul_add]
        exact (Ideal.span (Set.range g')).add_mem hx hy)
      (fun c x _ hx ↦ by
        simp only [smul_eq_mul] at hx ⊢
        have hcomm : L₀ * (c * x) = c * (L₀ * x) := by ring
        rw [hcomm]
        exact (Ideal.span (Set.range g')).mul_mem_left c hx) (hle hh)
  let νSum : Fin r ⊕ Fin 2 → Fin (n + 2 * q) :=
    Sum.elim (fun a ↦ firstVarEmb n q (μ a))
      (fun u ↦ match u with
        | ⟨0, _⟩ => zVarEmb n q i
        | ⟨1, _⟩ => zPrimeVarEmb n q j)
  have hν_inj : Function.Injective νSum := by
    intro u₁ u₂ hu
    cases u₁ with
    | inl a₁ =>
      cases u₂ with
      | inl a₂ => exact congrArg Sum.inl (μ.injective ((firstVarEmb n q).injective hu))
      | inr v₂ =>
        fin_cases v₂
        · exact absurd ⟨μ a₁, hu⟩ (zVarEmb_notMem_range_firstVarEmb i)
        · exact absurd ⟨μ a₁, hu⟩ (zPrimeVarEmb_notMem_range_firstVarEmb j)
    | inr v₁ =>
      cases u₂ with
      | inl a₂ =>
        fin_cases v₁
        · exact absurd ⟨μ a₂, hu.symm⟩ (zVarEmb_notMem_range_firstVarEmb i)
        · exact absurd ⟨μ a₂, hu.symm⟩ (zPrimeVarEmb_notMem_range_firstVarEmb j)
      | inr v₂ =>
        fin_cases v₁ <;> fin_cases v₂
        · rfl
        · exact absurd hu (zVarEmb_ne_zPrimeVarEmb i j)
        · exact absurd hu.symm (zVarEmb_ne_zPrimeVarEmb i j)
        · rfl
  let ν : Fin (r + 2) ↪ Fin (n + 2 * q) :=
    ⟨νSum ∘ finSumFinEquiv.symm, hν_inj.comp finSumFinEquiv.symm.injective⟩
  have hminor :
      ((jacobianMatrix g').submatrix id ν).det =
        MvPolynomial.rename (firstVarEmb n q) (M * b i * b j) := by
    let J := (jacobianMatrix g').submatrix id ν
    have hreidx :
        J.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
          Matrix.fromBlocks
            ((MvPolynomial.rename (firstVarEmb n q)).mapMatrix
              ((jacobianMatrix (fun a ↦ (f a : MvPolynomial (Fin n) A))).submatrix id μ)) 0
            (Matrix.of fun (u : Fin 2) (c : Fin r) ↦
              MvPolynomial.pderiv (firstVarEmb n q (μ c))
                (g' (finSumFinEquiv (Sum.inr u))))
            (Matrix.of fun (u v : Fin 2) ↦
              match u, v with
              | ⟨0, _⟩, ⟨0, _⟩ => MvPolynomial.rename (firstVarEmb n q) (b i)
              | ⟨0, _⟩, ⟨1, _⟩ => 0
              | ⟨1, _⟩, ⟨0, _⟩ => 0
              | ⟨1, _⟩, ⟨1, _⟩ => MvPolynomial.rename (firstVarEmb n q) (b j)) := by
      ext u v
      cases u with
      | inl a =>
        cases v with
        | inl c =>
          simp [J, g, g', gSum, ν, νSum, MvPolynomial.pderiv_rename (firstVarEmb n q).injective]
        | inr w =>
          fin_cases w
          · simp [J, g, g', gSum, ν, νSum,
              pderiv_rename_of_notMem_range (zVarEmb_notMem_range_firstVarEmb i)]
          · simp [J, g, g', gSum, ν, νSum,
              pderiv_rename_of_notMem_range (zPrimeVarEmb_notMem_range_firstVarEmb j)]
      | inr u =>
        cases v with
        | inl c => simp [J, ν, νSum]
        | inr w =>
          fin_cases u <;> fin_cases w
          · simp [J, g, g', gSum, ν, νSum, pderiv_zVarEmb_linearPairFst]
          · simp [J, g, g', gSum, ν, νSum, pderiv_zPrimeVarEmb_linearPairFst]
          · simp [J, g, g', gSum, ν, νSum, pderiv_zVarEmb_linearPairSnd]
          · simp [J, g, g', gSum, ν, νSum, pderiv_zPrimeVarEmb_linearPairSnd]
    have hdet2 :
        (Matrix.of fun (u v : Fin 2) ↦
          match u, v with
          | ⟨0, _⟩, ⟨0, _⟩ => MvPolynomial.rename (firstVarEmb n q) (b i)
          | ⟨0, _⟩, ⟨1, _⟩ => 0
          | ⟨1, _⟩, ⟨0, _⟩ => 0
          | ⟨1, _⟩, ⟨1, _⟩ => MvPolynomial.rename (firstVarEmb n q) (b j)).det =
        MvPolynomial.rename (firstVarEmb n q) (b i) *
          MvPolynomial.rename (firstVarEmb n q) (b j) := by
      rw [Matrix.det_fin_two]; simp
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm J, hreidx, Matrix.det_fromBlocks_zero₁₂,
      ← AlgHom.map_det, hdet2, map_mul, map_mul]
    dsimp [M]; ring
  have hprod :
      MvPolynomial.rename (firstVarEmb n q) (L * M * b i * b j) =
        L₀ * ((jacobianMatrix g').submatrix id ν).det := by
    rw [hminor]
    simp only [L₀, map_mul]
    ring
  rw [hprod]
  exact mk_mul_submatrix_det_mem_rawElkikIdeal hr2 g hL₀ ν

/-- **Linear-pair Elkik-ideal reduction (`γ, γ' ∈ H_{B_0/A}`)**: if `b_1, ..., b_q ∈
MvPolynomial (Fin n) A` map into `elkikIdeal I`, then in
`B_0 = A[Y_1, ..., Y_n, Z_1, ..., Z_q, Z'_1, ..., Z'_q] / I_0`, the images of `γ` and `γ'` both
lie in `elkikIdeal I_0`. -/
theorem elkikIdeal_adjoinLinearPair (I : Ideal (MvPolynomial (Fin n) A))
    (γ γ' : A) (b : Fin q → MvPolynomial (Fin n) A)
    (hb : ∀ i : Fin q, Ideal.Quotient.mk I (b i) ∈ elkikIdeal I) :
    let I₀ := adjoinLinearPairIdeal I γ γ' b
    algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) γ ∈ elkikIdeal I₀ ∧
      algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) γ' ∈ elkikIdeal I₀ := by
  intro I₀
  let ι₀ := adjoinLinearPairIncl I γ γ' b
  have hbk (k : Fin q) :
      Ideal.Quotient.mk I₀ (MvPolynomial.rename (firstVarEmb n q) (b k)) ∈ elkikIdeal I₀ := by
    rcases mem_elkikIdeal_iff.mp (hb k) with ⟨m, hm⟩
    let xk : MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀ :=
      Ideal.Quotient.mk I₀ (MvPolynomial.rename (firstVarEmb n q) (b k))
    let Jk : Ideal (MvPolynomial (Fin n) A ⧸ I) :=
      { carrier := { u | ι₀ u * xk ^ 2 ∈ rawElkikIdeal I₀ }
        add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
          change ι₀ (u₁ + u₂) * xk ^ 2 ∈ rawElkikIdeal I₀
          rw [map_add, add_mul]
          exact (rawElkikIdeal I₀).add_mem h₁ h₂
        zero_mem' := by simp
        smul_mem' := fun c {u} hu ↦ by
          change ι₀ (c • u) * xk ^ 2 ∈ rawElkikIdeal I₀
          rw [smul_eq_mul, map_mul, mul_assoc]
          exact (rawElkikIdeal I₀).mul_mem_left (ι₀ c) hu }
    have hle_Jk : rawElkikIdeal I ≤ Jk := by
      rw [rawElkikIdeal_le_iff]
      intro r hr f
      rw [Ideal.map_le_iff_le_comap, multiplierMinorIdeal_le_iff]
      intro L hL μ
      rw [Ideal.mem_comap]
      change ι₀ (Ideal.Quotient.mk I
        (L * ((jacobianMatrix fun i ↦ (f i : MvPolynomial (Fin n) A)).submatrix id μ).det)) *
          xk ^ 2 ∈ rawElkikIdeal I₀
      rw [adjoinLinearPairIncl_mk]
      have hsq := mem_rawElkikIdeal_adjoinLinearPair_of_mem_colon I γ γ' b hr f hL μ k k
      let f' : Fin r → MvPolynomial (Fin n) A := fun i ↦ (f i : MvPolynomial (Fin n) A)
      have heq :
          Ideal.Quotient.mk I₀
              (MvPolynomial.rename (firstVarEmb n q)
                (L * ((jacobianMatrix f').submatrix id μ).det)) * xk ^ 2 =
            Ideal.Quotient.mk I₀
              (MvPolynomial.rename (firstVarEmb n q)
                (L * ((jacobianMatrix f').submatrix id μ).det * b k * b k)) := by
        dsimp only [xk, I₀]
        simp only [← map_pow, ← map_mul]
        congr 2
        ring
      rw [heq]
      exact hsq
    have hpow_raw : xk ^ (m + 2) ∈ rawElkikIdeal I₀ := by
      have hm_Jk : ι₀ (Ideal.Quotient.mk I (b k) ^ m) * xk ^ 2 ∈ rawElkikIdeal I₀ := hle_Jk hm
      have heq : xk ^ (m + 2) = ι₀ (Ideal.Quotient.mk I (b k) ^ m) * xk ^ 2 := by
        rw [pow_add, map_pow]
        rfl
      rwa [heq]
    exact isRadical_elkikIdeal I₀ ⟨m + 2, rawElkikIdeal_le_elkikIdeal I₀ hpow_raw⟩
  have halg_eq (a : A) :
      algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) a =
        Ideal.Quotient.mk I₀ (MvPolynomial.C a) :=
    IsScalarTower.algebraMap_apply A (MvPolynomial (Fin (n + 2 * q)) A)
      (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) a
  have hfst0 :
      -algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) γ +
        ∑ i : Fin q,
          Ideal.Quotient.mk I₀ (MvPolynomial.rename (firstVarEmb n q) (b i)) *
            Ideal.Quotient.mk I₀ (MvPolynomial.X (zVarEmb n q i)) = 0 := by
    have hmem : linearPairFst γ b ∈ I₀ :=
      Ideal.mem_sup_right (Ideal.subset_span (by simp))
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
    simpa [linearPairFst_def, halg_eq] using hmem
  have hsnd0 :
      -algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ I₀) γ' +
        ∑ i : Fin q,
          Ideal.Quotient.mk I₀ (MvPolynomial.rename (firstVarEmb n q) (b i)) *
            Ideal.Quotient.mk I₀ (MvPolynomial.X (zPrimeVarEmb n q i)) = 0 := by
    have hmem : linearPairSnd γ' b ∈ I₀ :=
      Ideal.mem_sup_right (Ideal.subset_span (by simp))
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
    simpa [linearPairSnd_def, halg_eq] using hmem
  refine ⟨?_, ?_⟩
  · rw [neg_add_eq_zero.mp hfst0]
    exact (elkikIdeal I₀).sum_mem fun i _ ↦ (elkikIdeal I₀).mul_mem_right _ (hbk i)
  · rw [neg_add_eq_zero.mp hsnd0]
    exact (elkikIdeal I₀).sum_mem fun i _ ↦ (elkikIdeal I₀).mul_mem_right _ (hbk i)

private lemma exists_fin_sum_of_mem_map_elkikIdeal {A' : Type*} [CommRing A'] [Algebra A A']
    {I : Ideal (MvPolynomial (Fin n) A)} (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    {x : A'} (hx : x ∈ (elkikIdeal I).map v.toRingHom) :
    ∃ (q : ℕ) (b : Fin q → MvPolynomial (Fin n) A) (z : Fin q → A'),
      (∀ i : Fin q, Ideal.Quotient.mk I (b i) ∈ elkikIdeal I) ∧
      x = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i := by
  refine Submodule.span_induction
    (p := fun x _ ↦ ∃ (q : ℕ) (b : Fin q → MvPolynomial (Fin n) A) (z : Fin q → A'),
      (∀ i : Fin q, Ideal.Quotient.mk I (b i) ∈ elkikIdeal I) ∧
      x = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i)
    (fun y hy ↦ ?_) ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    (fun x₁ x₂ _ _ ⟨q₁, b₁, z₁, hb₁, hx₁⟩ ⟨q₂, b₂, z₂, hb₂, hx₂⟩ ↦ ?_)
    (fun c x₁ _ ⟨q₁, b₁, z₁, hb₁, hx₁⟩ ↦ ?_) hx
  · rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨1, fun _ ↦ p, fun _ ↦ 1, fun _ ↦ hu, by simp⟩
  · refine ⟨q₁ + q₂, Fin.addCases b₁ b₂, Fin.addCases z₁ z₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases
        (motive := fun i ↦ Ideal.Quotient.mk I (Fin.addCases b₁ b₂ i) ∈ elkikIdeal I)
        (fun i₁ ↦ by simpa only [Fin.addCases_left] using hb₁ i₁)
        (fun i₂ ↦ by simpa only [Fin.addCases_right] using hb₂ i₂) i
    · rw [Fin.sum_univ_add, hx₁, hx₂]
      simp [Fin.addCases_left, Fin.addCases_right]
  · refine ⟨q₁, b₁, fun i ↦ c * z₁ i, hb₁, ?_⟩
    simp only [smul_eq_mul, hx₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- **Packaged linear-pair reduction**: if `γ, γ' ∈ A` map into `(elkikIdeal I).map v.toRingHom`
under `v : A[Y] / I →ₐ[A] A'`, then there exist `q`, polynomials `b : Fin q → MvPolynomial (Fin n)
A` mapping into `elkikIdeal I`, and an `A`-algebra lift `v_0 : B_0 →ₐ[A] A'` extending `v` along
`adjoinLinearPairIncl I γ γ' b` such that `γ` and `γ'` map into `elkikIdeal I_0`. -/
theorem exists_adjoinLinearPair_reduction {A' : Type*} [CommRing A'] [Algebra A A']
    (I : Ideal (MvPolynomial (Fin n) A)) {γ γ' : A}
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hγ : algebraMap A A' γ ∈ (elkikIdeal I).map v.toRingHom)
    (hγ' : algebraMap A A' γ' ∈ (elkikIdeal I).map v.toRingHom) :
    ∃ (q : ℕ) (b : Fin q → MvPolynomial (Fin n) A)
      (v₀ : (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) →ₐ[A] A'),
      (∀ i : Fin q, Ideal.Quotient.mk I (b i) ∈ elkikIdeal I) ∧
      v₀.comp (adjoinLinearPairIncl I γ γ' b) = v ∧
      algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) γ ∈
        elkikIdeal (adjoinLinearPairIdeal I γ γ' b) ∧
      algebraMap A (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) γ' ∈
        elkikIdeal (adjoinLinearPairIdeal I γ γ' b) := by
  obtain ⟨q₁, b₁, z₁, hb₁, hsum₁⟩ := exists_fin_sum_of_mem_map_elkikIdeal v hγ
  obtain ⟨q₂, b₂, z₂, hb₂, hsum₂⟩ := exists_fin_sum_of_mem_map_elkikIdeal v hγ'
  let b : Fin (q₁ + q₂) → MvPolynomial (Fin n) A := Fin.addCases b₁ b₂
  let z : Fin (q₁ + q₂) → A' := Fin.addCases z₁ (fun _ ↦ 0)
  let z' : Fin (q₁ + q₂) → A' := Fin.addCases (fun _ ↦ 0) z₂
  have hb : ∀ i : Fin (q₁ + q₂), Ideal.Quotient.mk I (b i) ∈ elkikIdeal I := fun i ↦
    Fin.addCases
      (motive := fun i ↦ Ideal.Quotient.mk I (b i) ∈ elkikIdeal I)
      (fun i₁ ↦ by simpa only [b, Fin.addCases_left] using hb₁ i₁)
      (fun i₂ ↦ by simpa only [b, Fin.addCases_right] using hb₂ i₂) i
  have hz : algebraMap A A' γ = ∑ i : Fin (q₁ + q₂), v (Ideal.Quotient.mk I (b i)) * z i := by
    rw [Fin.sum_univ_add, hsum₁]
    simp [b, z, Fin.addCases_left, Fin.addCases_right]
  have hz' : algebraMap A A' γ' = ∑ i : Fin (q₁ + q₂), v (Ideal.Quotient.mk I (b i)) * z' i := by
    rw [Fin.sum_univ_add, hsum₂]
    simp [b, z', Fin.addCases_left, Fin.addCases_right]
  have helk := elkikIdeal_adjoinLinearPair I γ γ' b hb
  exact ⟨q₁ + q₂, b, adjoinLinearPairLift I γ γ' b v z z' hz hz', hb,
    adjoinLinearPairLift_comp_incl I γ γ' b v z z' hz hz', helk.1, helk.2⟩

/-- **Modular Nakayama linear-pair lift in `A'`**: if `2 ≤ t`, `γ, γ' ∈ maximalIdeal A`, and
`γ, γ'` are congruent modulo `(γ ^ t, γ' ^ t) A'` to `A'`-linear combinations of `v (b_i)` under a
local `A`-algebra `A'`, then `algebraMap A A' γ` and `algebraMap A A' γ'` lie in the ideal of `A'`
generated by `v (b_1), ..., v (b_q)`, yielding an `A`-algebra lift `v_0 : B_0 →ₐ[A] A'` extending
`v` along `adjoinLinearPairIncl I γ γ' b`. -/
theorem exists_adjoinLinearPair_of_mod_pow
    [IsLocalRing A] {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (I : Ideal (MvPolynomial (Fin n) A))
    {γ γ' : A} (hγ_max : γ ∈ IsLocalRing.maximalIdeal A)
    (hγ'_max : γ' ∈ IsLocalRing.maximalIdeal A)
    (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    {t : ℕ} (ht : 2 ≤ t) (z₀ z₀' : Fin q → A')
    (hγ_mod :
      algebraMap A A' γ - ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀ i ∈
        (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map (algebraMap A A'))
    (hγ'_mod :
      algebraMap A A' γ' - ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀' i ∈
        (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map (algebraMap A A')) :
    ∃ v₀ : (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) →ₐ[A] A',
      v₀.comp (adjoinLinearPairIncl I γ γ' b) = v := by
  let u := algebraMap A A'
  let Jb : Ideal A' := Ideal.span (Set.range fun i : Fin q ↦ v (Ideal.Quotient.mk I (b i)))
  let K' : Ideal A' := (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map u
  let S : Ideal A' := Ideal.span {u γ, u γ'}
  have hsum_mem (w : Fin q → A') :
      ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * w i ∈ Jb :=
    Jb.sum_mem fun i _ ↦ Jb.mul_mem_right (w i) (Ideal.subset_span ⟨i, rfl⟩)
  have huγ_sup : u γ ∈ Jb ⊔ K' := by
    have h1 : u γ - ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀ i ∈ Jb ⊔ K' :=
      Ideal.mem_sup_right hγ_mod
    have h2 : ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀ i ∈ Jb ⊔ K' :=
      Ideal.mem_sup_left (hsum_mem z₀)
    simpa using (Jb ⊔ K').add_mem h1 h2
  have huγ'_sup : u γ' ∈ Jb ⊔ K' := by
    have h1 : u γ' - ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀' i ∈ Jb ⊔ K' :=
      Ideal.mem_sup_right hγ'_mod
    have h2 : ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z₀' i ∈ Jb ⊔ K' :=
      Ideal.mem_sup_left (hsum_mem z₀')
    simpa using (Jb ⊔ K').add_mem h1 h2
  have hK'_smul : K' ≤ IsLocalRing.maximalIdeal A' • S := by
    dsimp only [K']
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have ht_eq : t = (t - 2) + 1 + 1 := by omega
    rcases hx with rfl | rfl
    · rw [map_pow, ht_eq, pow_succ, pow_succ]
      have hmax1 : u γ ^ (t - 2) * u γ ∈ IsLocalRing.maximalIdeal A' :=
        (IsLocalRing.maximalIdeal A').mul_mem_left _ (map_nonunit u γ hγ_max)
      exact Submodule.smul_mem_smul hmax1 (Ideal.subset_span (by simp))
    · rw [map_pow, ht_eq, pow_succ, pow_succ]
      have hmax2 : u γ' ^ (t - 2) * u γ' ∈ IsLocalRing.maximalIdeal A' :=
        (IsLocalRing.maximalIdeal A').mul_mem_left _ (map_nonunit u γ' hγ'_max)
      exact Submodule.smul_mem_smul hmax2 (Ideal.subset_span (by simp))
  have hS_le : S ≤ Jb ⊔ IsLocalRing.maximalIdeal A' • S := by
    refine (Ideal.span_le.mpr ?_).trans (sup_le_sup_left hK'_smul Jb)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact huγ_sup
    · exact huγ'_sup
  have hS_fg : S.FG := Submodule.fg_span ((Set.finite_singleton (u γ')).insert (u γ))
  have hS_Jb : S ≤ Jb :=
    Submodule.le_of_le_smul_of_le_jacobson hS_fg
      (IsLocalRing.ringJacobson_eq_maximalIdeal A').symm.le hS_le
  have huγ_Jb : u γ ∈ Jb := hS_Jb (Ideal.subset_span (by simp))
  have huγ'_Jb : u γ' ∈ Jb := hS_Jb (Ideal.subset_span (by simp))
  obtain ⟨z, hz_raw⟩ := Ideal.mem_span_range_iff_exists_fun.mp huγ_Jb
  obtain ⟨z', hz'_raw⟩ := Ideal.mem_span_range_iff_exists_fun.mp huγ'_Jb
  have hz : u γ = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z i := by
    rw [← hz_raw]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hz' : u γ' = ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * z' i := by
    rw [← hz'_raw]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact ⟨adjoinLinearPairLift I γ γ' b v z z' hz hz',
    adjoinLinearPairLift_comp_incl I γ γ' b v z z' hz hz'⟩

/-- **Algorithmic modular linear-pair lift from `A`-approximations**: if `2 ≤ t`,
`γ, γ' ∈ maximalIdeal A`, `y' : Fin n → A` approximates `v(Y_j)` modulo `(γ ^ t, γ' ^ t) A'`, and
`z₀, z₀' : Fin q → A` satisfy `γ ≡ ∑_i b_i(y') z₀_i` and `γ' ≡ ∑_i b_i(y') z₀'_i` modulo
`(γ ^ t, γ' ^ t)` in `A`, then there exists an `A`-algebra lift `v_0 : B_0 →ₐ[A] A'` extending
`v : B →ₐ[A] A'` along `adjoinLinearPairIncl I γ γ' b`. -/
theorem exists_adjoinLinearPair_of_approx_mod_pow
    [IsLocalRing A] {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (I : Ideal (MvPolynomial (Fin n) A))
    {γ γ' : A} (hγ_max : γ ∈ IsLocalRing.maximalIdeal A)
    (hγ'_max : γ' ∈ IsLocalRing.maximalIdeal A)
    (b : Fin q → MvPolynomial (Fin n) A)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    {t : ℕ} (ht : 2 ≤ t) (y' : Fin n → A) (z₀ z₀' : Fin q → A)
    (hγ_mod :
      γ - ∑ i : Fin q, MvPolynomial.eval y' (b i) * z₀ i ∈ Ideal.span {γ ^ t, γ' ^ t})
    (hγ'_mod :
      γ' - ∑ i : Fin q, MvPolynomial.eval y' (b i) * z₀' i ∈ Ideal.span {γ ^ t, γ' ^ t})
    (hy : ∀ j : Fin n,
      v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
        (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map (algebraMap A A')) :
    ∃ v₀ : (MvPolynomial (Fin (n + 2 * q)) A ⧸ adjoinLinearPairIdeal I γ γ' b) →ₐ[A] A',
      v₀.comp (adjoinLinearPairIncl I γ γ' b) = v := by
  let u := algebraMap A A'
  let K' : Ideal A' := (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map u
  have haeval_eq (p : MvPolynomial (Fin n) A) :
      MvPolynomial.aeval y' p = MvPolynomial.eval y' p := by
    simp
  have heval_mod (p : MvPolynomial (Fin n) A) :
      v (Ideal.Quotient.mk I p) - u (MvPolynomial.eval y' p) ∈ K' := by
    let φ₁ : MvPolynomial (Fin n) A →ₐ[A] A' ⧸ K' :=
      (Ideal.Quotient.mkₐ A K').comp (v.comp (Ideal.Quotient.mkₐ A I))
    let φ₂ : MvPolynomial (Fin n) A →ₐ[A] A' ⧸ K' :=
      (Ideal.Quotient.mkₐ A K').comp ((Algebra.ofId A A').comp (MvPolynomial.aeval y'))
    have hφ : φ₁ = φ₂ := by
      ext j
      simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
        MvPolynomial.aeval_X]
      exact Ideal.Quotient.eq.mpr (hy j)
    have hp := AlgHom.congr_fun hφ p
    simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
      haeval_eq] at hp
    exact Ideal.Quotient.eq.mp hp
  have htrans (w : Fin q → A) {c : A}
      (hc : c - ∑ i : Fin q, MvPolynomial.eval y' (b i) * w i ∈ Ideal.span {γ ^ t, γ' ^ t}) :
      u c - ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * u (w i) ∈ K' := by
    have hc' : u c - ∑ i : Fin q, u (MvPolynomial.eval y' (b i)) * u (w i) ∈ K' := by
      simpa only [u, map_sub, map_sum, map_mul] using Ideal.mem_map_of_mem u hc
    have hdiff :
        (∑ i : Fin q, u (MvPolynomial.eval y' (b i)) * u (w i)) -
          ∑ i : Fin q, v (Ideal.Quotient.mk I (b i)) * u (w i) ∈ K' := by
      rw [← Finset.sum_sub_distrib]
      refine K'.sum_mem fun i _ ↦ ?_
      have hi := K'.neg_mem (heval_mod (b i))
      rw [neg_sub] at hi
      have heq :
          u (MvPolynomial.eval y' (b i)) * u (w i) -
              v (Ideal.Quotient.mk I (b i)) * u (w i) =
            (u (MvPolynomial.eval y' (b i)) - v (Ideal.Quotient.mk I (b i))) * u (w i) := by
        ring
      rw [heq]
      exact K'.mul_mem_right _ hi
    have hsum := K'.add_mem hc' hdiff
    rwa [sub_add_sub_cancel] at hsum
  exact exists_adjoinLinearPair_of_mod_pow I hγ_max hγ'_max b v ht
    (fun i ↦ u (z₀ i)) (fun i ↦ u (z₀' i))
    (htrans z₀ hγ_mod) (htrans z₀' hγ'_mod)

end AdjoinLinearPair

end Papers.arxiv_1612_01827
