module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import Papers.arxiv_1604_03063.SymmetricPowerSums

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Logic.Equiv.Set

/-!
# Bridge Between Power-Series Symmetric Functions and Stable Symmetric Functions

This module constructs the canonical $k$-algebra isomorphism between `TauCeti.SymmetricFunction k`
(the graded direct sum of inverse-limit stable symmetric polynomial modules) and the bounded-degree
symmetric formal power series subalgebra `Papers.arxiv_1604_03063.symmetricFunctions k` inside
`MvPowerSeries ℕ+ k`, and identifies the power-sum generators `TauCeti.stablePsum` and partition
power sums `TauCeti.stablePsumPartBases` with `powerSum` and `powerSumSeq` from Darij Grinberg,
*Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.finToPNat`, `Papers.arxiv_1604_03063.restrictMonomial`:
  order-preserving embedding `Fin d → ℕ+` (`i ↦ i + 1`) and monomial restriction
  `(ℕ+ →₀ ℕ) → (Fin d →₀ ℕ)` with stability under `Fin.castSucc`.
- `Papers.arxiv_1604_03063.seriesOfSymmetricFunction`,
  `Papers.arxiv_1604_03063.coeff_seriesOfSymmetricFunction_of_le`,
  `Papers.arxiv_1604_03063.seriesOfSymmetricFunction_mem_symmetricFunctions`:
  formal power series attached to a stable symmetric function via finite-variable specializations,
  coefficient stability for sufficiently large variable counts, and membership in
  `symmetricFunctions k`.
- `Papers.arxiv_1604_03063.toSymmetricFunctions`,
  `Papers.arxiv_1604_03063.symmetricFunctionsAlgEquiv`,
  `Papers.arxiv_1604_03063.coe_symmetricFunctionsAlgEquiv_of_le`:
  the $k$-algebra homomorphism and canonical $k$-algebra isomorphism
  `TauCeti.SymmetricFunction k ≃ₐ[k] symmetricFunctions k`.
- `Papers.arxiv_1604_03063.symmetricFunctionsAlgEquiv_of_stablePsum`,
  `Papers.arxiv_1604_03063.symmetricFunctionsAlgEquiv_of_stablePsumPart`,
  `Papers.arxiv_1604_03063.symmetricFunctionsAlgEquiv_of_stablePsumPart_seqPartition`,
  `Papers.arxiv_1604_03063.symmetricFunctionsAlgEquiv_symm_powerSumSeq`:
  identification of `TauCeti.stablePsum` and `TauCeti.stablePsumPartBases` with `powerSum` and
  `powerSumSeq`.

## Source correspondence

In `chromatic.tex` (Section 1.2):

- Section 1.2 ($\Lambda \subseteq \mathbf{k}[[x_1, x_2, \ldots]]$, `chromatic.tex:330–351`):
  `seriesOfSymmetricFunction`, `coeff_seriesOfSymmetricFunction_of_le`,
  `seriesOfSymmetricFunction_mem_symmetricFunctions`, `toSymmetricFunctions`,
  `symmetricFunctionsAlgEquiv`.
- Definition 1.3 (`def.powersum`, `chromatic.tex:353–366`):
  `symmetricFunctionsAlgEquiv_of_stablePsum`, `coe_symmetricFunctionsAlgEquiv_of_stablePsum`,
  `symmetricFunctionsAlgEquiv_symm_powerSum`.
- Definition 1.4 (`def.powersum2`, `chromatic.tex:368–388`):
  `symmetricFunctionsAlgEquiv_of_stablePsumPart`,
  `symmetricFunctionsAlgEquiv_of_stablePsumPart_seqPartition`,
  `symmetricFunctionsAlgEquiv_symm_powerSumSeq`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Finite-Variable Indexing and Monomial Restriction -/

/-- Order-preserving embedding sending `i : Fin d` to `(i.1 + 1 : ℕ+)`. -/
def finToPNat (d : ℕ) (i : Fin d) : ℕ+ :=
  i.1.succPNat

/-- Unfolding lemma for `finToPNat`. -/
theorem finToPNat_def (d : ℕ) :
    finToPNat d = fun i : Fin d ↦ i.1.succPNat := by
  rfl

@[simp, grind =]
theorem coe_finToPNat (d : ℕ) (i : Fin d) :
    (finToPNat d i : ℕ) = i.1 + 1 := by
  exact Nat.succPNat_coe i.1

/-- Every image `finToPNat d i` has underlying natural value at most `d`. -/
theorem finToPNat_le (d : ℕ) (i : Fin d) :
    (finToPNat d i).1 ≤ d := by
  have hi := i.2
  change (finToPNat d i : ℕ) ≤ d
  rw [coe_finToPNat]
  omega

/-- For every `d : ℕ`, the embedding `finToPNat d : Fin d → ℕ+` is injective. -/
theorem finToPNat_injective (d : ℕ) : Function.Injective (finToPNat d) := by
  intro i j hij
  ext
  have hval : (finToPNat d i : ℕ) = (finToPNat d j : ℕ) := congrArg PNat.val hij
  rw [coe_finToPNat, coe_finToPNat] at hval
  omega

@[simp, grind =]
theorem finToPNat_succ_castSucc {d : ℕ} (i : Fin d) :
    finToPNat (d + 1) (Fin.castSucc i) = finToPNat d i := by
  rfl

private def pnatToFin {d : ℕ} (j : ℕ+) (hj : j.1 ≤ d) : Fin d :=
  ⟨j.1 - 1, by
    have hjpos : 0 < j.1 := j.2
    omega⟩

private theorem finToPNat_pnatToFin {d : ℕ} (j : ℕ+) (hj : j.1 ≤ d) :
    finToPNat d (pnatToFin j hj) = j := by
  apply PNat.eq
  have hjpos : 0 < j.1 := j.2
  change j.1 - 1 + 1 = j.1
  omega

private theorem pnatToFin_finToPNat {d : ℕ} (i : Fin d) (hi : (finToPNat d i).1 ≤ d) :
    pnatToFin (finToPNat d i) hi = i := by
  ext
  change (i.1 + 1) - 1 = i.1
  omega

/-- Restriction of an exponent function `m : ℕ+ →₀ ℕ` to the first `d` positive variables
`Fin d` along `finToPNat d`. -/
noncomputable def restrictMonomial (d : ℕ) (m : ℕ+ →₀ ℕ) : Fin d →₀ ℕ :=
  m.comapDomain (finToPNat d) (finToPNat_injective d).injOn

/-- Unfolding lemma for `restrictMonomial`. -/
theorem restrictMonomial_def (d : ℕ) (m : ℕ+ →₀ ℕ) :
    restrictMonomial d m = m.comapDomain (finToPNat d) (finToPNat_injective d).injOn := by
  rfl

@[simp, grind =]
theorem restrictMonomial_apply (d : ℕ) (m : ℕ+ →₀ ℕ) (i : Fin d) :
    restrictMonomial d m i = m (finToPNat d i) := by
  exact Finsupp.comapDomain_apply _ _ _ _

@[simp]
theorem restrictMonomial_zero (d : ℕ) :
    restrictMonomial d 0 = 0 := by
  ext i
  simp

theorem restrictMonomial_add (d : ℕ) (m₁ m₂ : ℕ+ →₀ ℕ) :
    restrictMonomial d (m₁ + m₂) = restrictMonomial d m₁ + restrictMonomial d m₂ := by
  ext i
  simp

private theorem le_sup_support_pnatVal (m : ℕ+ →₀ ℕ) {j : ℕ+} (hj : j ∈ m.support) :
    j.1 ≤ m.support.sup PNat.val :=
  Finset.le_sup (f := PNat.val) hj

/-- When `m` is supported on variables `≤ d`, pushing `restrictMonomial d m` forward along
`finToPNat d` recovers `m`. -/
theorem mapDomain_finToPNat_restrictMonomial {d : ℕ} {m : ℕ+ →₀ ℕ}
    (hm : ∀ j ∈ m.support, j.1 ≤ d) :
    Finsupp.mapDomain (finToPNat d) (restrictMonomial d m) = m := by
  rw [restrictMonomial_def]
  refine Finsupp.mapDomain_comapDomain (finToPNat d) (finToPNat_injective d) m ?_
  intro j hj
  exact ⟨pnatToFin j (hm j hj), finToPNat_pnatToFin j (hm j hj)⟩

private theorem degree_mapDomain {α β : Type*} (f : α → β) (u : α →₀ ℕ) :
    (u.mapDomain f).degree = u.degree := by
  change (u.mapDomain f).sum (fun _ k ↦ k) = u.sum (fun _ k ↦ k)
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem weight_one_eq_degree {α : Type*} (u : α →₀ ℕ) :
    (Finsupp.weight (1 : α → ℕ)) u = u.degree := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  rfl

/-- When `m` is supported on variables `≤ d`, `restrictMonomial d m` has the same total degree as
`m`. -/
theorem degree_restrictMonomial {d : ℕ} {m : ℕ+ →₀ ℕ} (hm : ∀ j ∈ m.support, j.1 ≤ d) :
    (restrictMonomial d m).degree = m.degree := by
  rw [← degree_mapDomain (finToPNat d) (restrictMonomial d m),
    mapDomain_finToPNat_restrictMonomial hm]

/-- When `m` is supported on variables `≤ d`, restricting to `Fin (d + 1)` equals pushing
`restrictMonomial d m` forward along `Fin.castSucc`. -/
theorem restrictMonomial_succ_eq_mapDomain_castSucc {d : ℕ} {m : ℕ+ →₀ ℕ}
    (hm : ∀ j ∈ m.support, j.1 ≤ d) :
    restrictMonomial (d + 1) m = Finsupp.mapDomain Fin.castSucc (restrictMonomial d m) := by
  apply Finsupp.mapDomain_injective (finToPNat_injective (d + 1))
  have hm' : ∀ j ∈ m.support, j.1 ≤ d + 1 := fun j hj ↦ Nat.le_succ_of_le (hm j hj)
  rw [mapDomain_finToPNat_restrictMonomial hm', ← Finsupp.mapDomain_comp]
  have hcomp : finToPNat (d + 1) ∘ Fin.castSucc = finToPNat d :=
    funext finToPNat_succ_castSucc
  rw [hcomp, mapDomain_finToPNat_restrictMonomial hm]

/-- Restricting `u.mapDomain (finToPNat d)` back to `Fin d` recovers `u`. -/
@[simp]
theorem restrictMonomial_mapDomain_finToPNat (d : ℕ) (u : Fin d →₀ ℕ) :
    restrictMonomial d (u.mapDomain (finToPNat d)) = u := by
  ext i
  rw [restrictMonomial_apply, Finsupp.mapDomain_apply_of_injective (finToPNat_injective d)]

/-- Every variable in the support of `u.mapDomain (finToPNat d)` has value at most `d`. -/
theorem val_le_of_mem_support_mapDomain_finToPNat (d : ℕ) (u : Fin d →₀ ℕ) {j : ℕ+}
    (hj : j ∈ (u.mapDomain (finToPNat d)).support) :
    j.1 ≤ d := by
  by_contra hgt
  have hnotMem : j ∉ Set.range (finToPNat d) := by
    rintro ⟨i, rfl⟩
    exact hgt (finToPNat_le d i)
  exact Finsupp.mem_support_iff.mp hj (Finsupp.mapDomain_of_notMem_range u _ hnotMem)

/-! ### 2. Formal Power Series of a Stable Symmetric Function -/

private theorem coeff_aeval_snoc_zero {k : Type*} [CommRing k] (d : ℕ)
    (p : MvPolynomial (Fin (d + 1)) k) (u : Fin d →₀ ℕ) :
    (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) 0) p).coeff u =
      p.coeff (Finsupp.mapDomain Fin.castSucc u) := by
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
    have hmap (w : Fin d →₀ ℕ) (i : Fin (d + 1)) :
        Finsupp.mapDomain Fin.castSucc w i = Fin.lastCases 0 (fun j ↦ w j) i :=
      Fin.lastCases
        (by
          rw [Fin.lastCases_last, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩
          exact (Fin.castSucc_lt_last j).ne hj)
        (fun j ↦ by
          rw [Fin.lastCases_castSucc,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d)]) i
    by_cases hv : v (Fin.last d) = 0
    · have hv_eq : v = Finsupp.mapDomain Fin.castSucc
          (v.comapDomain Fin.castSucc (Fin.castSucc_injective d).injOn) := by
        ext i
        rw [hmap]
        induction i using Fin.lastCases with
        | last => rw [Fin.lastCases_last, hv]
        | cast j => rw [Fin.lastCases_castSucc]; rfl
      rw [hv_eq, ← MvPolynomial.rename_monomial, MvPolynomial.aeval_rename,
        show Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) 0 ∘ Fin.castSucc =
            MvPolynomial.X from funext fun j ↦ Fin.snoc_castSucc _ _ j,
        MvPolynomial.aeval_X_left_apply,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective d)]
    · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by rw [Fin.snoc_last, zero_pow hv]),
        mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
        eq_comm, ite_eq_right_iff]
      intro heq
      simpa [hmap, hv] using DFunLike.congr_fun heq (Fin.last d)
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]

/-- Formal power series in `MvPowerSeries ℕ+ k` attached to `x : TauCeti.SymmetricFunction k` by
reading each monomial `m` in `m.support.sup PNat.val` variables via
`TauCeti.SymmetricFunction.specialization`. -/
noncomputable def seriesOfSymmetricFunction (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) : MvPowerSeries ℕ+ k :=
  fun m ↦
    (TauCeti.SymmetricFunction.specialization k (m.support.sup PNat.val) x).coeff
      (restrictMonomial (m.support.sup PNat.val) m)

/-- Unfolding lemma for `seriesOfSymmetricFunction`. -/
theorem seriesOfSymmetricFunction_def (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) :
    seriesOfSymmetricFunction k x =
      fun m ↦
        (TauCeti.SymmetricFunction.specialization k (m.support.sup PNat.val) x).coeff
          (restrictMonomial (m.support.sup PNat.val) m) := by
  rfl

/-- Evaluating the `m`-th coefficient of `seriesOfSymmetricFunction k x` agrees with the restricted
monomial coefficient of `specialization k d x` for any `d` bounding the support of `m`. -/
theorem coeff_seriesOfSymmetricFunction_of_le (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) {d : ℕ} {m : ℕ+ →₀ ℕ} (hm : ∀ j ∈ m.support, j.1 ≤ d) :
    MvPowerSeries.coeff m (seriesOfSymmetricFunction k x) =
      (TauCeti.SymmetricFunction.specialization k d x).coeff (restrictMonomial d m) := by
  have hd₀ : m.support.sup PNat.val ≤ d := Finset.sup_le hm
  rw [MvPowerSeries.coeff_apply, seriesOfSymmetricFunction_def]
  refine Nat.le_induction rfl (fun e he ih ↦ ?_) d hd₀
  have hm_e : ∀ j ∈ m.support, j.1 ≤ e :=
    fun j hj ↦ (le_sup_support_pnatVal m hj).trans he
  rw [ih, ← TauCeti.SymmetricFunction.aeval_snoc_zero_specialization e x,
    coeff_aeval_snoc_zero, ← restrictMonomial_succ_eq_mapDomain_castSucc hm_e]

@[simp]
theorem coeff_seriesOfSymmetricFunction_mapDomain_finToPNat (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) (d : ℕ) (u : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (u.mapDomain (finToPNat d)) (seriesOfSymmetricFunction k x) =
      (TauCeti.SymmetricFunction.specialization k d x).coeff u := by
  rw [coeff_seriesOfSymmetricFunction_of_le k x
    (fun _ hj ↦ val_le_of_mem_support_mapDomain_finToPNat d u hj),
    restrictMonomial_mapDomain_finToPNat]

/-- $k$-algebra homomorphism `TauCeti.SymmetricFunction k →ₐ[k] MvPowerSeries ℕ+ k` underlying
`seriesOfSymmetricFunction`. -/
noncomputable def seriesOfSymmetricFunctionAlgHom (k : Type*) [CommRing k] :
    TauCeti.SymmetricFunction k →ₐ[k] MvPowerSeries ℕ+ k where
  toFun := seriesOfSymmetricFunction k
  map_one' := by
    classical
    ext m
    let d := m.support.sup PNat.val
    have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
    rw [coeff_seriesOfSymmetricFunction_of_le k 1 hm,
      map_one (TauCeti.SymmetricFunction.specialization k d), MvPolynomial.coeff_one,
      MvPowerSeries.coeff_one]
    have hzero : 0 = restrictMonomial d m ↔ m = 0 :=
      ⟨fun h ↦ by rw [← mapDomain_finToPNat_restrictMonomial hm, ← h, Finsupp.mapDomain_zero],
        fun h ↦ by rw [h, restrictMonomial_zero]⟩
    simp [hzero]
  map_mul' x y := by
    classical
    ext m
    let d := m.support.sup PNat.val
    have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
    rw [coeff_seriesOfSymmetricFunction_of_le k (x * y) hm,
      map_mul (TauCeti.SymmetricFunction.specialization k d),
      MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_nbij
      (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦
        (p.1.mapDomain (finToPNat d), p.2.mapDomain (finToPNat d)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hp ⊢
      rw [← Finsupp.mapDomain_add, hp, mapDomain_finToPNat_restrictMonomial hm]
    · apply Prod.ext
      · exact Finsupp.mapDomain_injective (finToPNat_injective d) (congrArg Prod.fst heq)
      · exact Finsupp.mapDomain_injective (finToPNat_injective d) (congrArg Prod.snd heq)
    · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hq
      have hq₁ : ∀ j ∈ q.1.support, j.1 ≤ d := fun j hj ↦ hm j (by
        rw [Finsupp.mem_support_iff] at hj ⊢
        have hadd : q.1 j + q.2 j = m j := by rw [← Finsupp.add_apply, hq]
        omega)
      have hq₂ : ∀ j ∈ q.2.support, j.1 ≤ d := fun j hj ↦ hm j (by
        rw [Finsupp.mem_support_iff] at hj ⊢
        have hadd : q.1 j + q.2 j = m j := by rw [← Finsupp.add_apply, hq]
        omega)
      refine ⟨(restrictMonomial d q.1, restrictMonomial d q.2), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_antidiagonal, ← restrictMonomial_add, hq]
      · exact Prod.ext (mapDomain_finToPNat_restrictMonomial hq₁)
          (mapDomain_finToPNat_restrictMonomial hq₂)
    · rw [coeff_seriesOfSymmetricFunction_mapDomain_finToPNat,
        coeff_seriesOfSymmetricFunction_mapDomain_finToPNat]
  map_zero' := by
    ext m
    rw [coeff_seriesOfSymmetricFunction_of_le k 0 (fun _ hj ↦ le_sup_support_pnatVal m hj),
      map_zero (TauCeti.SymmetricFunction.specialization k _), AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, map_zero (MvPowerSeries.coeff m)]
  map_add' x y := by
    ext m
    rw [coeff_seriesOfSymmetricFunction_of_le k (x + y) (fun _ hj ↦ le_sup_support_pnatVal m hj),
      map_add (TauCeti.SymmetricFunction.specialization k _), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add (MvPowerSeries.coeff m),
      coeff_seriesOfSymmetricFunction_of_le k x (fun _ hj ↦ le_sup_support_pnatVal m hj),
      coeff_seriesOfSymmetricFunction_of_le k y (fun _ hj ↦ le_sup_support_pnatVal m hj)]
  commutes' r := by
    classical
    ext m
    let d := m.support.sup PNat.val
    have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
    change MvPowerSeries.coeff m (seriesOfSymmetricFunction k (algebraMap k _ r)) =
      MvPowerSeries.coeff m (MvPowerSeries.C r)
    rw [coeff_seriesOfSymmetricFunction_of_le k (algebraMap k _ r) hm, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
    have hzero : 0 = restrictMonomial d m ↔ m = 0 :=
      ⟨fun h ↦ by rw [← mapDomain_finToPNat_restrictMonomial hm, ← h, Finsupp.mapDomain_zero],
        fun h ↦ by rw [h, restrictMonomial_zero]⟩
    simp [hzero]

/-- Unfolding lemma for `seriesOfSymmetricFunctionAlgHom`. -/
theorem seriesOfSymmetricFunctionAlgHom_def (k : Type*) [CommRing k] :
    (seriesOfSymmetricFunctionAlgHom k : TauCeti.SymmetricFunction k → MvPowerSeries ℕ+ k) =
      seriesOfSymmetricFunction k := by
  rfl

@[simp]
theorem seriesOfSymmetricFunctionAlgHom_apply (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) :
    seriesOfSymmetricFunctionAlgHom k x = seriesOfSymmetricFunction k x := by
  rfl

/-! ### 3. Symmetry, Bounded Degree, and the Algebra Isomorphism -/

private theorem coeff_rename_perm {k : Type*} [CommSemiring k] (σ : Equiv.Perm ℕ+)
    (P : MvPowerSeries ℕ+ k) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.rename σ P) =
      MvPowerSeries.coeff (m.mapDomain σ.symm) P := by
  rw [MvPowerSeries.coeff_rename]
  have hfin :
      (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain (σ : ℕ+ → ℕ+))
        m).toFinset = {m.mapDomain σ.symm} := by
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton]
    constructor
    · intro hy
      rw [← hy, ← Finsupp.mapDomain_comp]
      have hcomp : (σ.symm : ℕ+ → ℕ+) ∘ (σ : ℕ+ → ℕ+) = id := funext σ.symm_apply_apply
      rw [hcomp, Finsupp.mapDomain_id]
    · rintro rfl
      rw [← Finsupp.mapDomain_comp]
      have hcomp : (σ : ℕ+ → ℕ+) ∘ (σ.symm : ℕ+ → ℕ+) = id := funext σ.apply_symm_apply
      rw [hcomp, Finsupp.mapDomain_id]
  rw [hfin, Finset.sum_singleton]

private theorem exists_fin_perm_restrictMonomial (σ : Equiv.Perm ℕ+) (m : ℕ+ →₀ ℕ) :
    ∃ M : ℕ, (∀ j ∈ m.support, j.1 ≤ M) ∧
      (∀ j ∈ (m.mapDomain σ.symm).support, j.1 ≤ M) ∧
      ∃ τ : Equiv.Perm (Fin M),
        (restrictMonomial M m).mapDomain τ = restrictMonomial M (m.mapDomain σ.symm) := by
  classical
  let M : ℕ := m.support.sup fun j ↦ max j.1 (σ.symm j).1
  have hm : ∀ j ∈ m.support, j.1 ≤ M := fun j hj ↦
    (le_max_left j.1 (σ.symm j).1).trans (Finset.le_sup (f := fun j ↦ max j.1 (σ.symm j).1) hj)
  have hmσ_mem : ∀ j ∈ m.support, (σ.symm j).1 ≤ M := fun j hj ↦
    (le_max_right j.1 (σ.symm j).1).trans (Finset.le_sup (f := fun j ↦ max j.1 (σ.symm j).1) hj)
  have hm' : ∀ k₀ ∈ (m.mapDomain σ.symm).support, k₀.1 ≤ M := by
    intro k₀ hk₀
    have hk₀_ne : (m.mapDomain σ.symm) k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
    have hmap : (m.mapDomain σ.symm) k₀ = m (σ k₀) := by
      conv_lhs => rw [← σ.symm_apply_apply k₀]
      exact Finsupp.mapDomain_apply_of_injective σ.symm.injective m (σ k₀)
    have hmem : σ k₀ ∈ m.support := Finsupp.mem_support_iff.mpr (hmap ▸ hk₀_ne)
    simpa only [σ.symm_apply_apply] using hmσ_mem (σ k₀) hmem
  let S : Finset (Fin M) := (restrictMonomial M m).support
  have hS_bound : ∀ i : S, (σ.symm (finToPNat M i.1)).1 ≤ M := by
    intro i
    have hi : m (finToPNat M i.1) ≠ 0 := by
      have hi' := Finsupp.mem_support_iff.mp i.2
      rwa [restrictMonomial_apply] at hi'
    exact hmσ_mem (finToPNat M i.1) (Finsupp.mem_support_iff.mpr hi)
  let g : S → Fin M := fun i ↦ pnatToFin (σ.symm (finToPNat M i.1)) (hS_bound i)
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    apply Subtype.ext
    apply finToPNat_injective M
    apply σ.symm.injective
    have h₁ := finToPNat_pnatToFin (σ.symm (finToPNat M i₁.1)) (hS_bound i₁)
    have h₂ := finToPNat_pnatToFin (σ.symm (finToPNat M i₂.1)) (hS_bound i₂)
    rw [← h₁, ← h₂]
    exact congrArg (finToPNat M) h
  let T : Finset (Fin M) := Finset.univ.map ⟨g, hg_inj⟩
  have hcard_ST : S.card = T.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  let e₀ : { x : Fin M // x ∈ S } ≃ { y : Fin M // y ∈ T } :=
    { toFun := fun i ↦ ⟨g i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun y ↦
        let hy : ∃ i : S, g i = y.1 := by
          rcases Finset.mem_map.mp y.2 with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        hy.choose
      left_inv := fun i ↦ hg_inj (by
        have hy : ∃ i' : S, g i' = g i := ⟨i, rfl⟩
        exact hy.choose_spec)
      right_inv := fun y ↦ Subtype.ext (by
        have hy : ∃ i : S, g i = y.1 := by
          rcases Finset.mem_map.mp y.2 with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        exact hy.choose_spec) }
  have hcard_compl : (Sᶜ : Finset (Fin M)).card = (Tᶜ : Finset (Fin M)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_ST]
  let e₁ : { x : Fin M // x ∉ S } ≃ { y : Fin M // y ∉ T } :=
    (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)).trans
      ((Finset.equivOfCardEq hcard_compl).trans
        (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl)))
  let τ : Equiv.Perm (Fin M) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₀ e₁).trans (Equiv.sumCompl (· ∈ T)))
  have hτ_on_S : ∀ (i : Fin M) (hi : i ∈ S),
      τ i = pnatToFin (σ.symm (finToPNat M i)) (hS_bound ⟨i, hi⟩) := by
    intro i hi
    have hsymm : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.sumCompl (· ∈ S)).symm_apply_eq.mpr rfl
    simp [τ, hsymm, e₀, g]
  refine ⟨M, hm, hm', τ, ?_⟩
  ext k₀
  have lhs_eq :
      ((restrictMonomial M m).mapDomain τ) k₀ = (restrictMonomial M m) (τ.symm k₀) := by
    conv_lhs => rw [← τ.apply_symm_apply k₀]
    exact Finsupp.mapDomain_apply_of_injective τ.injective (restrictMonomial M m) (τ.symm k₀)
  rw [lhs_eq]
  by_cases hk₀ : τ.symm k₀ ∈ S
  · have hτk : k₀ = pnatToFin (σ.symm (finToPNat M (τ.symm k₀))) (hS_bound ⟨τ.symm k₀, hk₀⟩) := by
      have := hτ_on_S (τ.symm k₀) hk₀
      rwa [τ.apply_symm_apply] at this
    have hfin : finToPNat M k₀ = σ.symm (finToPNat M (τ.symm k₀)) := by
      conv_lhs => rw [hτk]
      exact finToPNat_pnatToFin _ _
    rw [restrictMonomial_apply, restrictMonomial_apply, hfin,
      Finsupp.mapDomain_apply_of_injective σ.symm.injective]
  · have hzero_lhs : restrictMonomial M m (τ.symm k₀) = 0 :=
      Finsupp.notMem_support_iff.mp hk₀
    rw [hzero_lhs, eq_comm]
    by_contra hne
    rw [restrictMonomial_apply] at hne
    have hne' : m (σ (finToPNat M k₀)) ≠ 0 := by
      have hmap : (m.mapDomain σ.symm) (finToPNat M k₀) = m (σ (finToPNat M k₀)) := by
        conv_lhs => rw [← σ.symm_apply_apply (finToPNat M k₀)]
        exact Finsupp.mapDomain_apply_of_injective σ.symm.injective m (σ (finToPNat M k₀))
      rwa [hmap] at hne
    let j : ℕ+ := σ (finToPNat M k₀)
    have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hne'
    let i : Fin M := pnatToFin j (hm j hj_mem)
    have hfin_i : finToPNat M i = j := finToPNat_pnatToFin j (hm j hj_mem)
    have hi_S : i ∈ S := by
      rw [Finsupp.mem_support_iff, restrictMonomial_apply, hfin_i]
      exact hne'
    have hτi : τ i = k₀ := by
      rw [hτ_on_S i hi_S]
      have hσj : σ.symm (finToPNat M i) = finToPNat M k₀ := by
        rw [hfin_i]
        exact σ.symm_apply_apply (finToPNat M k₀)
      ext
      simp only [pnatToFin, hσj]
      exact pnatToFin_finToPNat k₀ (finToPNat_le M k₀) |> congrArg Fin.val
    have hik₀ : τ.symm k₀ = i := by
      rw [← hτi, τ.symm_apply_apply]
    exact hk₀ (hik₀ ▸ hi_S)

/-- Every stable symmetric function `x : TauCeti.SymmetricFunction k` maps into the bounded-degree
symmetric formal power series subalgebra `symmetricFunctions k`. -/
theorem seriesOfSymmetricFunction_mem_symmetricFunctions (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) :
    seriesOfSymmetricFunction k x ∈ symmetricFunctions k := by
  rw [← seriesOfSymmetricFunctionAlgHom_apply]
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact (symmetricFunctions k).zero_mem
  | add x y hx hy =>
    rw [map_add]
    exact (symmetricFunctions k).add_mem hx hy
  | of n f =>
    rw [seriesOfSymmetricFunctionAlgHom_apply, mem_symmetricFunctions_iff]
    constructor
    · rw [isSymmetricSeries_iff]
      intro σ
      ext m
      rw [coeff_rename_perm]
      rcases exists_fin_perm_restrictMonomial σ m with ⟨M, hm, hm', τ, hτ⟩
      rw [coeff_seriesOfSymmetricFunction_of_le k _ hm',
        coeff_seriesOfSymmetricFunction_of_le k _ hm,
        TauCeti.SymmetricFunction.specialization_of, ← hτ]
      have hsymm :
          (TauCeti.stableSymmetricProj k n M f : MvPolynomial (Fin M) k).IsSymmetric :=
        (TauCeti.mem_symmetricHomogeneousSubmodule.mp
          (TauCeti.stableSymmetricProj k n M f).2).1
      conv_rhs => rw [← MvPolynomial.coeff_rename_mapDomain τ τ.injective, hsymm τ]
    · rw [isBoundedDegree_iff]
      refine ⟨n, fun m hm_deg ↦ ?_⟩
      let d := m.support.sup PNat.val
      have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
      rw [coeff_seriesOfSymmetricFunction_of_le k _ hm,
        TauCeti.SymmetricFunction.specialization_of]
      have hhom :
          (TauCeti.stableSymmetricProj k n d f : MvPolynomial (Fin d) k).IsHomogeneous n :=
        (TauCeti.mem_symmetricHomogeneousSubmodule.mp
          (TauCeti.stableSymmetricProj k n d f).2).2
      by_contra hne
      have hdeg := hhom hne
      rw [weight_one_eq_degree, degree_restrictMonomial hm] at hdeg
      omega

/-- $k$-algebra homomorphism sending a stable symmetric function `TauCeti.SymmetricFunction k` to
its bounded-degree symmetric formal power series in `symmetricFunctions k`. -/
noncomputable def toSymmetricFunctions (k : Type*) [CommRing k] :
    TauCeti.SymmetricFunction k →ₐ[k] symmetricFunctions k :=
  (seriesOfSymmetricFunctionAlgHom k).codRestrict (symmetricFunctions k) fun x ↦ by
    rw [seriesOfSymmetricFunctionAlgHom_apply]
    exact seriesOfSymmetricFunction_mem_symmetricFunctions k x

/-- Unfolding lemma for `toSymmetricFunctions`. -/
theorem toSymmetricFunctions_def (k : Type*) [CommRing k] :
    toSymmetricFunctions k =
      (seriesOfSymmetricFunctionAlgHom k).codRestrict (symmetricFunctions k) fun x ↦ by
        rw [seriesOfSymmetricFunctionAlgHom_apply]
        exact seriesOfSymmetricFunction_mem_symmetricFunctions k x := by
  rfl

@[simp, grind =]
theorem coe_toSymmetricFunctions (k : Type*) [CommRing k] (x : TauCeti.SymmetricFunction k) :
    (toSymmetricFunctions k x : MvPowerSeries ℕ+ k) = seriesOfSymmetricFunction k x := by
  rfl

private noncomputable def homogFinset (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  let S : Finset (Fin d →₀ ℕ) :=
    (Finset.univ : Finset (Fin d → Fin (n + 1))).image fun g ↦
      Finsupp.equivFunOnFinite.symm fun i ↦ (g i : ℕ)
  S.filter fun u ↦ u.degree = n

private theorem mem_homogFinset_iff (d n : ℕ) (u : Fin d →₀ ℕ) :
    u ∈ homogFinset d n ↔ u.degree = n := by
  simp only [homogFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨⟨fun i ↦ ⟨u i, ?_⟩, ?_⟩, hdeg⟩⟩
  · have hle : u i ≤ u.degree := by
      rw [Finsupp.degree]
      by_cases hi : i ∈ u.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    omega
  · ext i
    simp

private noncomputable def polyHomog {k : Type*} [CommRing k] (P : MvPowerSeries ℕ+ k)
    (n d : ℕ) : MvPolynomial (Fin d) k :=
  ∑ u ∈ homogFinset d n,
    MvPolynomial.monomial u (MvPowerSeries.coeff (u.mapDomain (finToPNat d)) P)

private theorem coeff_polyHomog {k : Type*} [CommRing k] (P : MvPowerSeries ℕ+ k)
    (n d : ℕ) (u : Fin d →₀ ℕ) :
    (polyHomog P n d).coeff u =
      if u.degree = n then MvPowerSeries.coeff (u.mapDomain (finToPNat d)) P else 0 := by
  classical
  rw [polyHomog, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hu : u.degree = n
  · have hmem : u ∈ homogFinset d n := (mem_homogFinset_iff d n u).mpr hu
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ ite_eq_right_iff.mpr fun h ↦ (hvu h).elim)
      (fun hnot ↦ (hnot hmem).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    subst h
    exact (hu ((mem_homogFinset_iff d n v).mp hv)).elim

private def extendFinPerm (d : ℕ) (τ : Equiv.Perm (Fin d)) : Equiv.Perm ℕ+ where
  toFun j := if hj : j.1 ≤ d then finToPNat d (τ (pnatToFin j hj)) else j
  invFun j := if hj : j.1 ≤ d then finToPNat d (τ.symm (pnatToFin j hj)) else j
  left_inv j := by
    by_cases hj : j.1 ≤ d
    · have hj' : (finToPNat d (τ (pnatToFin j hj))).1 ≤ d := finToPNat_le d _
      simp only [hj, ↓reduceDIte, hj', pnatToFin_finToPNat, τ.symm_apply_apply,
        finToPNat_pnatToFin]
    · simp [hj]
  right_inv j := by
    by_cases hj : j.1 ≤ d
    · have hj' : (finToPNat d (τ.symm (pnatToFin j hj))).1 ≤ d := finToPNat_le d _
      simp only [hj, ↓reduceDIte, hj', pnatToFin_finToPNat, τ.apply_symm_apply,
        finToPNat_pnatToFin]
    · simp [hj]

private theorem extendFinPerm_symm_finToPNat (d : ℕ) (τ : Equiv.Perm (Fin d)) (i : Fin d) :
    (extendFinPerm d τ).symm (finToPNat d i) = finToPNat d (τ.symm i) := by
  have hi : (finToPNat d i).1 ≤ d := finToPNat_le d i
  change (if hj : (finToPNat d i).1 ≤ d then finToPNat d (τ.symm (pnatToFin _ hj)) else _) = _
  simp only [hi, ↓reduceDIte, pnatToFin_finToPNat]

private theorem polyHomog_mem_symmetricHomogeneousSubmodule {k : Type*} [CommRing k]
    {P : MvPowerSeries ℕ+ k} (hSym : IsSymmetricSeries P) (n d : ℕ) :
    polyHomog P n d ∈ TauCeti.symmetricHomogeneousSubmodule (Fin d) k n := by
  rw [TauCeti.mem_symmetricHomogeneousSubmodule]
  constructor
  · intro τ
    ext u
    have hu_eq : u = (u.mapDomain τ.symm).mapDomain τ := by
      rw [← Finsupp.mapDomain_comp,
        show (τ : Fin d → Fin d) ∘ (τ.symm : Fin d → Fin d) = id from
          funext τ.apply_symm_apply,
        Finsupp.mapDomain_id]
    conv_lhs => rw [hu_eq, MvPolynomial.coeff_rename_mapDomain τ τ.injective]
    rw [coeff_polyHomog, coeff_polyHomog, degree_mapDomain]
    by_cases hu : u.degree = n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, ite_eq_left_iff.mpr fun h ↦ (h hu).elim,
        ← Finsupp.mapDomain_comp]
      have hcomp : finToPNat d ∘ (τ.symm : Fin d → Fin d) =
          ((extendFinPerm d τ).symm : ℕ+ → ℕ+) ∘ finToPNat d :=
        funext (fun i ↦ (extendFinPerm_symm_finToPNat d τ i).symm)
      rw [hcomp, Finsupp.mapDomain_comp, ← coeff_rename_perm (extendFinPerm d τ),
        isSymmetricSeries_iff.mp hSym (extendFinPerm d τ)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
  · intro u hu
    rw [coeff_polyHomog] at hu
    have hdeg : u.degree = n := by
      by_contra h
      exact hu (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
    rw [weight_one_eq_degree, hdeg]

private theorem aeval_snoc_zero_polyHomog {k : Type*} [CommRing k] (P : MvPowerSeries ℕ+ k)
    (n d : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) 0)
        (polyHomog P n (d + 1)) =
      polyHomog P n d := by
  ext u
  rw [coeff_aeval_snoc_zero, coeff_polyHomog, coeff_polyHomog, degree_mapDomain,
    ← Finsupp.mapDomain_comp]
  have hcomp : finToPNat (d + 1) ∘ Fin.castSucc = finToPNat d :=
    funext finToPNat_succ_castSucc
  rw [hcomp]

private noncomputable def stablePiece {k : Type*} [CommRing k] (P : MvPowerSeries ℕ+ k)
    (hSym : IsSymmetricSeries P) (n : ℕ) : TauCeti.stableSymmetricSubmodule k n :=
  ⟨fun d ↦ ⟨polyHomog P n d, polyHomog_mem_symmetricHomogeneousSubmodule hSym n d⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_polyHomog P n d⟩

/-- The algebra homomorphism `toSymmetricFunctions k` is bijective for every commutative ring `k`.
-/
theorem toSymmetricFunctions_bijective (k : Type*) [CommRing k] :
    Function.Bijective (toSymmetricFunctions k) := by
  constructor
  · intro x y hxy
    have hser : seriesOfSymmetricFunction k x = seriesOfSymmetricFunction k y :=
      congrArg Subtype.val hxy
    refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
    ext u
    rw [← coeff_seriesOfSymmetricFunction_mapDomain_finToPNat,
      ← coeff_seriesOfSymmetricFunction_mapDomain_finToPNat, hser]
  · rintro ⟨P, hmem⟩
    rcases mem_symmetricFunctions_iff.mp hmem with ⟨hSym, hBdd⟩
    rcases isBoundedDegree_iff.mp hBdd with ⟨N, hN⟩
    let x : TauCeti.SymmetricFunction k :=
      ∑ n ∈ Finset.range (N + 1),
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n (stablePiece P hSym n)
    refine ⟨x, Subtype.ext ?_⟩
    rw [coe_toSymmetricFunctions, ← seriesOfSymmetricFunctionAlgHom_apply, map_sum]
    ext m
    rw [map_sum (MvPowerSeries.coeff m)]
    let d := m.support.sup PNat.val
    have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
    have hterm : ∀ n : ℕ,
        MvPowerSeries.coeff m
            (seriesOfSymmetricFunctionAlgHom k
              (DirectSum.of (fun r ↦ TauCeti.stableSymmetricSubmodule k r) n
                (stablePiece P hSym n))) =
          if m.degree = n then MvPowerSeries.coeff m P else 0 := by
      intro n
      rw [seriesOfSymmetricFunctionAlgHom_apply,
        coeff_seriesOfSymmetricFunction_of_le k _ hm,
        TauCeti.SymmetricFunction.specialization_of, stablePiece,
        TauCeti.stableSymmetricProj_mk, coeff_polyHomog, degree_restrictMonomial hm,
        mapDomain_finToPNat_restrictMonomial hm]
    simp_rw [hterm]
    by_cases hle : m.degree ≤ N
    · have hmem_range : m.degree ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single m.degree
        (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim)
        (fun hnot ↦ (hnot hmem_range).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [hN m (by omega), Finset.sum_eq_zero]
      intro b hb
      rw [Finset.mem_range] at hb
      exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Canonical $k$-algebra isomorphism between `TauCeti.SymmetricFunction k` and the bounded-degree
symmetric formal power series subalgebra `symmetricFunctions k` of `MvPowerSeries ℕ+ k`. -/
noncomputable def symmetricFunctionsAlgEquiv (k : Type*) [CommRing k] :
    TauCeti.SymmetricFunction k ≃ₐ[k] symmetricFunctions k :=
  AlgEquiv.ofBijective (toSymmetricFunctions k) (toSymmetricFunctions_bijective k)

/-- Unfolding lemma for `symmetricFunctionsAlgEquiv`. -/
theorem symmetricFunctionsAlgEquiv_def (k : Type*) [CommRing k] :
    symmetricFunctionsAlgEquiv k =
      AlgEquiv.ofBijective (toSymmetricFunctions k) (toSymmetricFunctions_bijective k) := by
  rfl

theorem coe_symmetricFunctionsAlgEquiv (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) :
    (symmetricFunctionsAlgEquiv k x : MvPowerSeries ℕ+ k) = seriesOfSymmetricFunction k x := by
  rfl

/-- Coefficient evaluation of `symmetricFunctionsAlgEquiv k x` via `specialization k d x` whenever
the monomial `m` is supported on variables `≤ d`. -/
theorem coe_symmetricFunctionsAlgEquiv_of_le (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) {d : ℕ} {m : ℕ+ →₀ ℕ} (hm : ∀ j ∈ m.support, j.1 ≤ d) :
    MvPowerSeries.coeff m (symmetricFunctionsAlgEquiv k x : MvPowerSeries ℕ+ k) =
      (TauCeti.SymmetricFunction.specialization k d x).coeff (restrictMonomial d m) :=
  coeff_seriesOfSymmetricFunction_of_le k x hm

@[simp]
theorem coeff_coe_symmetricFunctionsAlgEquiv_mapDomain_finToPNat (k : Type*) [CommRing k]
    (x : TauCeti.SymmetricFunction k) (d : ℕ) (u : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (u.mapDomain (finToPNat d))
        (symmetricFunctionsAlgEquiv k x : MvPowerSeries ℕ+ k) =
      (TauCeti.SymmetricFunction.specialization k d x).coeff u :=
  coeff_seriesOfSymmetricFunction_mapDomain_finToPNat k x d u

/-! ### 4. Identification of Power-Sum Generators and Partition Power Sums -/

/-- Under `symmetricFunctionsAlgEquiv k`, the degree-`n` stable power-sum generator
`DirectSum.of _ n (TauCeti.stablePsum k hn)` (`n ≠ 0`) corresponds to `powerSum k n`. -/
@[simp]
theorem symmetricFunctionsAlgEquiv_of_stablePsum (k : Type*) [CommRing k] {n : ℕ} (hn : n ≠ 0) :
    symmetricFunctionsAlgEquiv k
        (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n (TauCeti.stablePsum k hn)) =
      ⟨powerSum k n, powerSum_mem_symmetricFunctions k n⟩ := by
  classical
  apply Subtype.ext
  change (symmetricFunctionsAlgEquiv k
      (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n
        (TauCeti.stablePsum k hn)) : MvPowerSeries ℕ+ k) = powerSum k n
  rw [coe_symmetricFunctionsAlgEquiv]
  ext m
  let d := m.support.sup PNat.val
  have hm : ∀ j ∈ m.support, j.1 ≤ d := fun _ hj ↦ le_sup_support_pnatVal m hj
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [coeff_seriesOfSymmetricFunction_of_le k _ hm,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stablePsum,
    coeff_powerSum_of_pos hpos m]
  change (∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ n).coeff
      (restrictMonomial d m) = _
  rw [MvPolynomial.coeff_sum]
  have hpow : ∀ i : Fin d,
      ((MvPolynomial.X i : MvPolynomial (Fin d) k) ^ n).coeff (restrictMonomial d m) =
        if Finsupp.single i n = restrictMonomial d m then 1 else 0 := by
    intro i
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  simp_rw [hpow]
  by_cases hex : ∃ j : ℕ+, m = Finsupp.single j n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
    rcases hex with ⟨j, rfl⟩
    have hj_mem : j ∈ (Finsupp.single j n).support := by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact hn
    let i₀ : Fin d := pnatToFin j (hm j hj_mem)
    have hi₀ : finToPNat d i₀ = j := finToPNat_pnatToFin j (hm j hj_mem)
    have hsingle : Finsupp.single i₀ n = restrictMonomial d (Finsupp.single j n) := by
      rw [← hi₀, ← Finsupp.mapDomain_single (f := finToPNat d),
        restrictMonomial_mapDomain_finToPNat]
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦
        (hi (Finsupp.single_left_injective hn (h.trans hsingle.symm))).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim),
      ite_eq_left_iff.mpr fun h ↦ (h hsingle).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨finToPNat d i, ?_⟩).elim
    rw [← mapDomain_finToPNat_restrictMonomial hm, ← h, Finsupp.mapDomain_single]

/-- Coerced power-series form of `symmetricFunctionsAlgEquiv_of_stablePsum`. -/
theorem coe_symmetricFunctionsAlgEquiv_of_stablePsum (k : Type*) [CommRing k] {n : ℕ}
    (hn : n ≠ 0) :
    (symmetricFunctionsAlgEquiv k
        (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n
          (TauCeti.stablePsum k hn)) : MvPowerSeries ℕ+ k) =
      powerSum k n :=
  congrArg Subtype.val (symmetricFunctionsAlgEquiv_of_stablePsum k hn)

/-- Inverse of `symmetricFunctionsAlgEquiv_of_stablePsum` sending `powerSum k n` (`n ≠ 0`) to
`DirectSum.of _ n (TauCeti.stablePsum k hn)`. -/
@[simp]
theorem symmetricFunctionsAlgEquiv_symm_powerSum (k : Type*) [CommRing k] {n : ℕ} (hn : n ≠ 0) :
    (symmetricFunctionsAlgEquiv k).symm ⟨powerSum k n, powerSum_mem_symmetricFunctions k n⟩ =
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n (TauCeti.stablePsum k hn) :=
  (symmetricFunctionsAlgEquiv k).symm_apply_eq.mpr
    (symmetricFunctionsAlgEquiv_of_stablePsum k hn).symm

/-- Under `symmetricFunctionsAlgEquiv k`, the partition power-sum basis element
`DirectSum.of _ n (TauCeti.stablePsumPartBases k μ)` corresponds to
`powerSumSeq k (seqPartitionEquivSigmaNatPartition.symm ⟨n, μ⟩)`. -/
@[simp]
theorem symmetricFunctionsAlgEquiv_of_stablePsumPart (k : Type*) [CommRing k] {n : ℕ}
    (μ : n.Partition) :
    symmetricFunctionsAlgEquiv k
        (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n
          (TauCeti.stablePsumPartBases k μ)) =
      ⟨powerSumSeq k (seqPartitionEquivSigmaNatPartition.symm ⟨n, μ⟩),
        powerSumSeq_mem_symmetricFunctions k _⟩ := by
  apply Subtype.ext
  change seriesOfSymmetricFunctionAlgHom k
      (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n
        (TauCeti.stablePsumPartBases k μ)) =
    powerSumSeq k (seqPartitionEquivSigmaNatPartition.symm ⟨n, μ⟩)
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases, map_multiset_prod, Multiset.map_pmap]
  have hpmap :
      Multiset.pmap
          (fun r (hr : 0 < r) ↦
            seriesOfSymmetricFunctionAlgHom k
              (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) r
                (TauCeti.stablePsum k (Nat.pos_iff_ne_zero.mp hr))))
          μ.parts (fun _ hr ↦ μ.parts_pos hr) =
        μ.parts.map (powerSum k) := by
    refine (Multiset.pmap_congr μ.parts fun r _ hr _ ↦ ?_).trans
      (Multiset.pmap_eq_map (fun r : ℕ ↦ 0 < r) (powerSum k) μ.parts fun _ hr ↦ μ.parts_pos hr)
    rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv]
    exact coe_symmetricFunctionsAlgEquiv_of_stablePsum k (Nat.pos_iff_ne_zero.mp hr)
  rw [hpmap, seqPartitionEquivSigmaNatPartition_symm_apply, powerSumSeq_ofDescList,
    ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- Coerced power-series form of `symmetricFunctionsAlgEquiv_of_stablePsumPart`. -/
theorem coe_symmetricFunctionsAlgEquiv_of_stablePsumPart (k : Type*) [CommRing k] {n : ℕ}
    (μ : n.Partition) :
    (symmetricFunctionsAlgEquiv k
        (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n
          (TauCeti.stablePsumPartBases k μ)) : MvPowerSeries ℕ+ k) =
      powerSumSeq k (seqPartitionEquivSigmaNatPartition.symm ⟨n, μ⟩) :=
  congrArg Subtype.val (symmetricFunctionsAlgEquiv_of_stablePsumPart k μ)

/-- Round-trip identification sending `TauCeti.stablePsumPartBases` of
`seqPartitionEquivSigmaNatPartition μ` to `powerSumSeq k μ`. -/
theorem symmetricFunctionsAlgEquiv_of_stablePsumPart_seqPartition (k : Type*) [CommRing k]
    (μ : SeqPartition) :
    symmetricFunctionsAlgEquiv k
        (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m)
          (seqPartitionEquivSigmaNatPartition μ).1
          (TauCeti.stablePsumPartBases k (seqPartitionEquivSigmaNatPartition μ).2)) =
      ⟨powerSumSeq k μ, powerSumSeq_mem_symmetricFunctions k μ⟩ := by
  rw [symmetricFunctionsAlgEquiv_of_stablePsumPart, Sigma.eta, Equiv.symm_apply_apply]

/-- Inverse round-trip identification sending `powerSumSeq k μ` to
`DirectSum.of _ _ (TauCeti.stablePsumPartBases k (seqPartitionEquivSigmaNatPartition μ).2)`. -/
@[simp]
theorem symmetricFunctionsAlgEquiv_symm_powerSumSeq (k : Type*) [CommRing k] (μ : SeqPartition) :
    (symmetricFunctionsAlgEquiv k).symm
        ⟨powerSumSeq k μ, powerSumSeq_mem_symmetricFunctions k μ⟩ =
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m)
        (seqPartitionEquivSigmaNatPartition μ).1
        (TauCeti.stablePsumPartBases k (seqPartitionEquivSigmaNatPartition μ).2) :=
  (symmetricFunctionsAlgEquiv k).symm_apply_eq.mpr
    (symmetricFunctionsAlgEquiv_of_stablePsumPart_seqPartition k μ).symm

end Papers.arxiv_1604_03063
