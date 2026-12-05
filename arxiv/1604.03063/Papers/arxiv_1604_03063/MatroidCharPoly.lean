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

public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Papers.arxiv_1604_03063.GraphBrokenCircuits
public import Papers.arxiv_1604_03063.MatroidFlatsMobius

import Mathlib.Data.Finset.Max

/-!
# Broken Circuits, Generalized Whitney Formulas, and Alternating Sums for Matroids

This module formalizes broken circuits of a matroid with respect to an arbitrary labeling function,
the flat alternating-sum cancellation identity (holding unconditionally on all finite matroids,
with or without loops), the generalized broken-circuit formulas for the characteristic polynomial
of a finite matroid, and the Dahlberg–van Willigenburg vanishing alternating sum for matroids
from Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

All main theorems are stated on canonical `Matroid α` (`[M.Finite]`) and connected both to the
loop-guarded flat-lattice characteristic polynomial `tildeFlatCharPoly M` and to the
Tutte-specialized characteristic polynomial `Matroid.charPoly M` (as well as
`Matroid.IsBrokenCircuit`, `Matroid.IsNBC`, and matroid deletion `M ＼ F`).

## Main declarations

- `Papers.arxiv_1604_03063.IsMatroidBrokenCircuit`,
  `Papers.arxiv_1604_03063.isMatroidBrokenCircuit_iff_lt`,
  `Papers.arxiv_1604_03063.IsMatroidBrokenCircuit.nonempty_of_loopless`,
  `Papers.arxiv_1604_03063.IsMatroidBrokenCircuit.nonempty_of_isFlat_empty`,
  `Papers.arxiv_1604_03063.isMatroidBrokenCircuit_toDual_iff`,
  `Papers.arxiv_1604_03063.isKFree_isMatroidBrokenCircuit_toDual_iff_isNBC`: matroid broken
  circuits for an arbitrary ground-set labeling `ℓ : M.E → L`, nonemptiness criteria, and the
  order-dual bridge to `Matroid.IsBrokenCircuit` and `Matroid.IsNBC`.
- `Papers.arxiv_1604_03063.lem_matroid_nbc_moeb_powerset`,
  `Papers.arxiv_1604_03063.lem_matroid_nbc_moeb`: weighted broken-circuit alternating-sum
  cancellation over subsets of any flat `F` of a finite matroid `M` (with or without loops).
- `Papers.arxiv_1604_03063.thm_matroid_charpol_varis`,
  `Papers.arxiv_1604_03063.thm_matroid_charpol_varis_int`,
  `Papers.arxiv_1604_03063.thm_matroid_charpol_varis_charPoly`,
  `Papers.arxiv_1604_03063.thm_matroid_charpol_varis_charPoly_int`: weighted broken-circuit
  expansion of `tildeFlatCharPoly M` and `M.charPoly` over any commutative ring `k` and over `ℤ`,
  proved via Möbius inversion on the lattice of flats `M.Flat`.
- `Papers.arxiv_1604_03063.thm_matroid_charpol_empty`,
  `Papers.arxiv_1604_03063.thm_matroid_charpol_empty_charPoly`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_kFree`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_kFree_charPoly`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_nbc`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_nbc_charPoly`: subset-rank expansions over all
  subsets, `𝔉`-free subsets, and no-broken-circuit subsets for arbitrary labelings.
- `Papers.arxiv_1604_03063.indep_of_isKFree_isMatroidBrokenCircuit`,
  `Papers.arxiv_1604_03063.rk_eq_ncard_of_isKFree_isMatroidBrokenCircuit`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_nbc_forest`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_nbc_forest_charPoly`,
  `Papers.arxiv_1604_03063.cor_matroid_charpol_isNBC`: independence of broken-circuit-free
  subsets under an injective labeling and the generalized Whitney no-broken-circuit formula.
- `Papers.arxiv_1604_03063.thm_dahwil_matroid`,
  `Papers.arxiv_1604_03063.thm_dahwil_matroid_charPoly`: Dahlberg–van Willigenburg vanishing
  alternating sum over subsets `F ⊆ C \ {e}` for any circuit `C` and element `e ∈ C`.
- `Papers.arxiv_1604_03063.unif23_brokenCircuit_charPoly_witness`,
  `Papers.arxiv_1604_03063.loopMatroid_emptyBrokenCircuit_moeb_witness`: concrete non-vacuity
  witnesses on the uniform matroid $U_{2,3}$ and on a rank-$1$ matroid containing a loop (where
  $\varnothing \in \mathfrak{K}$).

## Source correspondence

In `chromatic.tex` (Sections 8.3 and 8.4):

- Definition 8.19 (`def.matroid.BC`, `chromatic.tex:13166–13182`):
  `IsMatroidBrokenCircuit`, `isMatroidBrokenCircuit_def`, `isMatroidBrokenCircuit_iff`,
  `IsMatroidBrokenCircuit.subset_ground`, `isMatroidBrokenCircuit_iff_lt`,
  `IsMatroidBrokenCircuit.nonempty_of_loopless`, `isMatroidBrokenCircuit_toDual_iff`,
  `isKFree_isMatroidBrokenCircuit_toDual_iff_isNBC`.
- Theorem 8.20 (`thm.matroid.charpol.varis`, `chromatic.tex:13187–13202`):
  `thm_matroid_charpol_varis`, `thm_matroid_charpol_varis_int`,
  `thm_matroid_charpol_varis_charPoly`, `thm_matroid_charpol_varis_charPoly_int`.
- Theorem 8.21 (`thm.matroid.charpol.empty`, `chromatic.tex:13204–13212`):
  `thm_matroid_charpol_empty`, `thm_matroid_charpol_empty_charPoly`.
- Corollary 8.22 (`cor.matroid.charpol.K-free`, `chromatic.tex:13214–13225`):
  `cor_matroid_charpol_kFree`, `cor_matroid_charpol_kFree_charPoly`.
- Corollary 8.23 (`cor.matroid.charpol.NBC`, `chromatic.tex:13227–13237`):
  `cor_matroid_charpol_nbc`, `cor_matroid_charpol_nbc_charPoly`.
- Corollary 8.24 (`cor.matroid.charpol.NBCfor`, `chromatic.tex:13239–13250`):
  `indep_of_isKFree_isMatroidBrokenCircuit`, `rk_eq_ncard_of_isKFree_isMatroidBrokenCircuit`,
  `ncard_le_rk_ground_of_isKFree_isMatroidBrokenCircuit`, `cor_matroid_charpol_nbc_forest`,
  `cor_matroid_charpol_nbc_forest_charPoly`, `cor_matroid_charpol_isNBC`.
- Lemma 8.25 (`lem.matroid.NBCm.moeb`, `chromatic.tex:13257–13273`):
  `IsMatroidBrokenCircuit.nonempty_of_isFlat_empty`,
  `lem_matroid_nbc_moeb_powerset`, `lem_matroid_nbc_moeb`.
- Theorem 8.27 (`thm.dahwil.matroid`, `chromatic.tex:14650–14664`):
  `thm_dahwil_matroid`, `thm_dahwil_matroid_charPoly`.
-/

public section

open Set Polynomial
open scoped Matroid

namespace Papers.arxiv_1604_03063

/-! ### 1. Broken Circuits of a Matroid with Respect to a Labeling Function -/

/-- A broken circuit of a matroid `M` with respect to a ground-set labeling `ℓ : M.E → L` into a
linearly ordered type `L`: a subset `C \ {e}` obtained by deleting from a circuit `C` of `M` the
unique element `e ∈ C` maximizing `ℓ`. -/
def IsMatroidBrokenCircuit {α L : Type*} [LinearOrder L] (M : Matroid α) (ℓ : M.E → L)
    (K : Set α) : Prop :=
  ∃ C : Set α, M.IsCircuit C ∧ ∃ e : M.E, (e : α) ∈ C ∧
    (∀ e' : M.E, (e' : α) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
    K = C \ {(e : α)}

/-- Unfolding equation for `IsMatroidBrokenCircuit`. -/
theorem isMatroidBrokenCircuit_def {α L : Type*} [LinearOrder L] (M : Matroid α) (ℓ : M.E → L)
    (K : Set α) :
    IsMatroidBrokenCircuit M ℓ K =
      (∃ C : Set α, M.IsCircuit C ∧ ∃ e : M.E, (e : α) ∈ C ∧
        (∀ e' : M.E, (e' : α) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
        K = C \ {(e : α)}) := by
  rfl

@[simp, grind =]
theorem isMatroidBrokenCircuit_iff {α L : Type*} [LinearOrder L] {M : Matroid α} {ℓ : M.E → L}
    {K : Set α} :
    IsMatroidBrokenCircuit M ℓ K ↔
      ∃ C : Set α, M.IsCircuit C ∧ ∃ e : M.E, (e : α) ∈ C ∧
        (∀ e' : M.E, (e' : α) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
        K = C \ {(e : α)} := by
  rfl

/-- Every broken circuit of `M` is contained in the ground set `M.E`. -/
theorem IsMatroidBrokenCircuit.subset_ground {α L : Type*} [LinearOrder L] {M : Matroid α}
    {ℓ : M.E → L} {K : Set α} (hK : IsMatroidBrokenCircuit M ℓ K) : K ⊆ M.E := by
  obtain ⟨C, hC, _, _, _, rfl⟩ := hK
  exact sdiff_subset.trans hC.subset_ground

/-- Strict-inequality characterization of `IsMatroidBrokenCircuit`: `e ∈ C` is the unique
`ℓ`-maximum in `C` if and only if `ℓ e' < ℓ e` for every `e' ∈ C` with `e' ≠ e`. -/
theorem isMatroidBrokenCircuit_iff_lt {α L : Type*} [LinearOrder L] {M : Matroid α} {ℓ : M.E → L}
    {K : Set α} :
    IsMatroidBrokenCircuit M ℓ K ↔
      ∃ C : Set α, M.IsCircuit C ∧ ∃ e : M.E, (e : α) ∈ C ∧
        (∀ e' : M.E, (e' : α) ∈ C → e' ≠ e → ℓ e' < ℓ e) ∧
        K = C \ {(e : α)} := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun e ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun e' ↦
      imp_congr_right fun _ ↦ ?_
  constructor
  · intro h hne
    exact lt_of_not_ge fun hle ↦ hne (h hle)
  · intro h hle
    by_contra hne
    exact not_lt_of_ge hle (h hne)

/-- In a loopless matroid `M`, every broken circuit is nonempty (since no singleton `{e}` is a
circuit). -/
theorem IsMatroidBrokenCircuit.nonempty_of_loopless {α L : Type*} [LinearOrder L] {M : Matroid α}
    [M.Loopless] {ℓ : M.E → L} {K : Set α} (hK : IsMatroidBrokenCircuit M ℓ K) : K.Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hempty
  obtain ⟨C, hC, e, heC, _, hK_eq⟩ := hK
  have hC_sub : C ⊆ {(e : α)} := sdiff_eq_empty.mp (hK_eq.symm.trans hempty)
  have hC_eq : C = {(e : α)} := Subset.antisymm hC_sub (singleton_subset_iff.mpr heC)
  have he_indep : M.Indep {(e : α)} :=
    loopless_iff_forall_mem_ground_indep_singleton.mp ‹M.Loopless› (e : α) e.2
  exact hC.not_indep (hC_eq ▸ he_indep)

/-- In a loopless matroid `M`, no broken circuit is empty. -/
theorem IsMatroidBrokenCircuit.ne_empty_of_loopless {α L : Type*} [LinearOrder L] {M : Matroid α}
    [M.Loopless] {ℓ : M.E → L} {K : Set α} (hK : IsMatroidBrokenCircuit M ℓ K) : K ≠ ∅ :=
  hK.nonempty_of_loopless.ne_empty

/-- Order-dual bridge to `Matroid.IsBrokenCircuit`: when `α` carries a linear order, broken
circuits with respect to the order-reversing ground-set embedding `e ↦ OrderDual.toDual (e : α)`
coincide with circuits minus their minimum element (`Matroid.IsBrokenCircuit`). -/
theorem isMatroidBrokenCircuit_toDual_iff {α : Type*} [LinearOrder α] (M : Matroid α)
    (K : Set α) :
    IsMatroidBrokenCircuit M (fun e : M.E ↦ OrderDual.toDual (e : α)) K ↔
      M.IsBrokenCircuit K := by
  rw [isMatroidBrokenCircuit_iff, Matroid.isBrokenCircuit_def]
  constructor
  · rintro ⟨C, hC, e, heC, he_max, rfl⟩
    refine ⟨C, (e : α), hC, ⟨heC, fun x hxC ↦ ?_⟩, rfl⟩
    by_contra hlt
    push Not at hlt
    have hxE : x ∈ M.E := hC.subset_ground hxC
    have hEq := he_max ⟨x, hxE⟩ hxC (OrderDual.toDual_le_toDual.mpr hlt.le)
    exact hlt.ne (congrArg Subtype.val hEq)
  · rintro ⟨C, m, hC, hm, rfl⟩
    have hmE : m ∈ M.E := hC.subset_ground hm.1
    refine ⟨C, hC, ⟨m, hmE⟩, hm.1, fun e' he'C hle ↦ Subtype.ext ?_, rfl⟩
    exact le_antisymm (OrderDual.toDual_le_toDual.mp hle) (hm.2 he'C)

/-- Order-dual bridge between `IsKFree` for `IsMatroidBrokenCircuit` and `Matroid.IsNBC`. -/
theorem isKFree_isMatroidBrokenCircuit_toDual_iff_isNBC {α : Type*} [LinearOrder α]
    (M : Matroid α) (F : Set α) :
    (F ⊆ M.E ∧
        IsKFree { K | IsMatroidBrokenCircuit M (fun e : M.E ↦ OrderDual.toDual (e : α)) K } F) ↔
      M.IsNBC F := by
  rw [Matroid.isNBC_def, isKFree_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun K ↦
    imp_congr_left (isMatroidBrokenCircuit_toDual_iff M K)

/-! ### 2. Weighted Broken-Circuit Alternating-Sum Cancellation on Flats -/

/-- If `∅` is a flat of a finite matroid `M`, then every broken circuit `K` of `M` is nonempty
(since a singleton circuit `{e}` would satisfy `{e} \ {e} = ∅`, forcing `{e} ⊆ ∅` by the circuit
criterion for flats). -/
theorem IsMatroidBrokenCircuit.nonempty_of_isFlat_empty {α L : Type*} [LinearOrder L]
    {M : Matroid α} [M.Finite] {ℓ : M.E → L} {K : Set α}
    (hK : IsMatroidBrokenCircuit M ℓ K) (hFlat0 : M.IsFlat (∅ : Set α)) : K.Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hempty
  obtain ⟨C, hC, e, heC, _, hK_eq⟩ := hK
  have hsdiff : C \ {(e : α)} ⊆ (∅ : Set α) := by
    rw [← hK_eq, hempty]
  have hC0 : C ⊆ (∅ : Set α) :=
    (isFlat_iff_forall_isCircuit_sdiff_singleton (empty_subset M.E)).mp hFlat0 hC heC hsdiff
  exact hC0 heC

/-- Powerset form of the weighted broken-circuit alternating-sum cancellation identity on any flat
`F` of a finite matroid `M` (holding unconditionally whether or not `M` contains loops). -/
theorem lem_matroid_nbc_moeb_powerset {α L k : Type*} [LinearOrder L] [CommRing k]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) {F : Set α} (hF : M.IsFlat F) :
    (∑ᶠ B ∈ 𝒫 F, (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) =
      (iverson (F = ∅) : k) := by
  by_cases hFeq : F = ∅
  · subst hFeq
    rw [powerset_empty, finsum_mem_singleton, ncard_empty, pow_zero, one_mul,
      iverson_of_true rfl, Int.cast_one]
    have hempty : IsEmpty { K : 𝔉 // (K : Set α) ⊆ (∅ : Set α) } :=
      ⟨fun ⟨⟨K, hK⟩, hK0⟩ ↦
        ((h𝔉 K hK).nonempty_of_isFlat_empty hF).ne_empty (subset_empty_iff.mp hK0)⟩
    exact finprod_of_isEmpty _
  · classical
    have hFfin : F.Finite := M.set_finite F hF.subset_ground
    have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hFeq
    have : Finite M.E := M.ground_finite
    let S' : Set M.E := { x : M.E | (x : α) ∈ F }
    have hS'fin : S'.Finite := Set.toFinite S'
    obtain ⟨x₀, hx₀⟩ := hFne
    have hS'ne : hS'fin.toFinset.Nonempty :=
      ⟨⟨x₀, hF.subset_ground hx₀⟩, hS'fin.mem_toFinset.mpr hx₀⟩
    obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image hS'fin.toFinset ℓ hS'ne
    have hdF : (d : α) ∈ F := hS'fin.mem_toFinset.mp hd_mem
    rw [finsum_mem_powerset_sdiff_elem hFfin hdF, iverson_of_false hFeq, Int.cast_zero]
    have hcongr :
        (∑ᶠ B ∈ 𝒫 (F \ {(d : α)}),
          (-1 : k) ^ (insert (d : α) B).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ insert (d : α) B }, a K.1) =
        ∑ᶠ B ∈ 𝒫 (F \ {(d : α)}),
          -((-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) := by
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      have hB_sub : B ⊆ F \ {(d : α)} := hB
      have hdB : (d : α) ∉ B := fun hd_in ↦ (hB_sub hd_in).2 rfl
      have hB_fin : B.Finite := hFfin.subset (hB_sub.trans sdiff_subset)
      rw [ncard_insert_of_notMem hdB hB_fin, pow_succ, mul_neg_one, neg_mul]
      congr 2
      have hiff : ∀ K : 𝔉, (K : Set α) ⊆ insert (d : α) B ↔ (K : Set α) ⊆ B := by
        intro K
        refine ⟨fun hKB_ins ↦ ?_, fun hKB ↦ hKB.trans (subset_insert (d : α) B)⟩
        by_contra hnot_sub
        have hdK : (d : α) ∈ (K : Set α) := by
          by_contra hd_notK
          apply hnot_sub
          intro x hxK
          rcases hKB_ins hxK with rfl | hxB
          · exact absurd hxK hd_notK
          · exact hxB
        obtain ⟨C, hC, e, heC, he_max, hK_eq⟩ := h𝔉 K.1 K.2
        have hd_sdiff : (d : α) ∈ C \ {(e : α)} := hK_eq ▸ hdK
        have hdC : (d : α) ∈ C := hd_sdiff.1
        have hd_ne_e : d ≠ e := fun h ↦ hd_sdiff.2 (congrArg Subtype.val h)
        have hCsdiff_F : C \ {(e : α)} ⊆ F :=
          (hK_eq ▸ hKB_ins).trans (insert_subset hdF (hB_sub.trans sdiff_subset))
        have hCF : C ⊆ F :=
          (isFlat_iff_forall_isCircuit_sdiff_singleton hF.subset_ground).mp hF hC heC hCsdiff_F
        have heF : (e : α) ∈ F := hCF heC
        have hle : ℓ e ≤ ℓ d := hd_max e (hS'fin.mem_toFinset.mpr heF)
        exact hd_ne_e (he_max d hdC hle)
      let eSub : { K : 𝔉 // (K : Set α) ⊆ insert (d : α) B } ≃ { K : 𝔉 // (K : Set α) ⊆ B } :=
        Equiv.subtypeEquivRight hiff
      exact (finprod_comp_equiv eSub.symm
        (f := fun K : { K : 𝔉 // (K : Set α) ⊆ insert (d : α) B } ↦ a K.1)).symm
    rw [hcongr]
    have hpow_fin : (𝒫 (F \ {(d : α)})).Finite := (hFfin.subset sdiff_subset).powerset
    rw [finsum_mem_eq_finite_toFinset_sum _ hpow_fin,
      finsum_mem_eq_finite_toFinset_sum _ hpow_fin, Finset.sum_neg_distrib, add_neg_cancel]

/-- Subtype form of the weighted broken-circuit alternating-sum cancellation identity on any flat
`F` of a finite matroid `M` (holding unconditionally whether or not `M` contains loops). -/
theorem lem_matroid_nbc_moeb {α L k : Type*} [LinearOrder L] [CommRing k]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) {F : Set α} (hF : M.IsFlat F) :
    (∑ᶠ B : { B : Set α // B ⊆ F },
      (-1 : k) ^ (B : Set α).ncard *
        ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (B : Set α) }, a K.1) =
      (iverson (F = ∅) : k) := by
  have hcoe := finsum_set_coe_eq_finsum_mem (𝒫 F)
    (f := fun B : Set α ↦ (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1)
  exact hcoe.trans (lem_matroid_nbc_moeb_powerset M ℓ h𝔉 a hF)

/-! ### 3. Weighted Broken-Circuit Formula for the Characteristic Polynomial -/

private lemma finsum_mem_fiberwise {γ δ R : Type*} [AddCommMonoid R] {S : Set γ} (hS : S.Finite)
    {T : Set δ} (hT : T.Finite) (π : γ → δ) (hπ : ∀ x ∈ S, π x ∈ T) (f : γ → R) :
    (∑ᶠ y ∈ T, ∑ᶠ x ∈ { x : γ | x ∈ S ∧ π x = y }, f x) = ∑ᶠ x ∈ S, f x := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, finsum_mem_eq_finite_toFinset_sum _ hS]
  have hinner : ∀ y ∈ hT.toFinset,
      (∑ᶠ x ∈ { x : γ | x ∈ S ∧ π x = y }, f x) =
        ∑ x ∈ hS.toFinset with π x = y, f x := by
    intro y _
    have hfib : { x : γ | x ∈ S ∧ π x = y }.Finite := hS.subset fun _ hx ↦ hx.1
    have htf : hfib.toFinset = hS.toFinset.filter (fun x ↦ π x = y) := by
      ext x
      simp
    rw [finsum_mem_eq_finite_toFinset_sum _ hfib, htf]
  rw [Finset.sum_congr rfl hinner]
  exact Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ hT.mem_toFinset.mpr (hπ x (hS.mem_toFinset.mp hx))) f

private lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma map_finsum_of_finite {γ R S F : Type*} [Finite γ] [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) (f : γ → R) :
    g (∑ᶠ x : γ, f x) = ∑ᶠ x : γ, g (f x) := by
  simpa only [finsum_mem_univ] using
    map_finsum_mem_of_finite g (Set.toFinite (Set.univ : Set γ)) f

private noncomputable def flatClosureWeightSum {α k : Type*} [CommRing k] (M : Matroid α)
    (𝔉 : Set (Set α)) (a : 𝔉 → k) (F : M.Flat) : k :=
  ∑ᶠ B ∈ { B : Set α | B ⊆ M.E ∧ M.closure B = (F : Set α) },
    (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1

private lemma flatClosureWeightSum_downset_eq_iverson {α L k : Type*} [LinearOrder L] [CommRing k]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) (F : M.Flat) :
    (∑ᶠ G ∈ { G : M.Flat | G ≤ F }, flatClosureWeightSum M 𝔉 a G) =
      (iverson ((F : Set α) = ∅) : k) := by
  let S : Set (Set α) := { B : Set α | B ⊆ M.E ∧ M.closure B ⊆ (F : Set α) }
  have hSfin : S.Finite := M.ground_finite.powerset.subset fun _ hB ↦ hB.1
  have hTfin : { G : M.Flat | G ≤ F }.Finite := Set.toFinite _
  have hmaps : ∀ B ∈ S, Matroid.Flat.ofClosure M B ∈ { G : M.Flat | G ≤ F } := by
    intro B hB
    rw [mem_ofPred_eq, ← SetLike.coe_subset_coe, Matroid.Flat.coe_ofClosure]
    exact hB.2
  have hfib_congr :
      (∑ᶠ G ∈ { G : M.Flat | G ≤ F }, flatClosureWeightSum M 𝔉 a G) =
        ∑ᶠ G ∈ { G : M.Flat | G ≤ F },
          ∑ᶠ B ∈ { B : Set α | B ∈ S ∧ Matroid.Flat.ofClosure M B = G },
            (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1 := by
    refine finsum_mem_congr rfl fun G hG ↦ finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext B
    simp only [S, mem_ofPred_eq, ← SetLike.coe_set_eq, Matroid.Flat.coe_ofClosure]
    exact ⟨fun ⟨hBE, hclEq⟩ ↦ ⟨⟨hBE, hclEq.symm ▸ SetLike.coe_subset_coe.mpr hG⟩, hclEq⟩,
      fun ⟨⟨hBE, _⟩, hclEq⟩ ↦ ⟨hBE, hclEq⟩⟩
  have hS_eq : S = 𝒫 (F : Set α) := by
    ext B
    simp only [S, mem_ofPred_eq, mem_powerset_iff]
    exact ⟨fun ⟨hBE, hcl⟩ ↦
        (closure_subset_iff_subset_of_isFlat hBE F.coe_isFlat).mp hcl,
      fun hBF ↦
        ⟨hBF.trans F.subset_ground,
          (closure_subset_iff_subset_of_isFlat (hBF.trans F.subset_ground) F.coe_isFlat).mpr hBF⟩⟩
  rw [hfib_congr, finsum_mem_fiberwise hSfin hTfin (Matroid.Flat.ofClosure M) hmaps, hS_eq]
  exact lem_matroid_nbc_moeb_powerset M ℓ h𝔉 a F.coe_isFlat

private lemma flatClosureWeightSum_eq_iverson_mul_posetMobius {α L k : Type*} [LinearOrder L]
    [CommRing k] (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) (F : M.Flat) :
    flatClosureWeightSum M 𝔉 a F =
      (iverson (M.closure ∅ = ∅) : k) *
        (posetMobius (Matroid.Flat.ofClosure M ∅) F : k) := by
  rw [moebius_inversion_zmodule (flatClosureWeightSum M 𝔉 a) F]
  have hcongr :
      (∑ᶠ H ∈ { H : M.Flat | H ≤ F },
        posetMobius H F • ∑ᶠ G ∈ { G : M.Flat | G ≤ H }, flatClosureWeightSum M 𝔉 a G) =
      ∑ᶠ H ∈ { H : M.Flat | H ≤ F },
        posetMobius H F • (iverson ((H : Set α) = ∅) : k) :=
    finsum_mem_congr rfl fun H _ ↦ by
      rw [flatClosureWeightSum_downset_eq_iverson M ℓ h𝔉 a H]
  rw [hcongr]
  by_cases hcl0 : M.closure ∅ = ∅
  · let H₀ : M.Flat := Matroid.Flat.ofClosure M ∅
    have hH₀_le : H₀ ≤ F := (flat_isLeast_ofClosure_empty M).2 (mem_univ F)
    have hH₀_coe : (H₀ : Set α) = ∅ := by
      rw [Matroid.Flat.coe_ofClosure, hcl0]
    have split_singleton :
        { H : M.Flat | H ≤ F } = {H₀} ∪ ({ H : M.Flat | H ≤ F } \ {H₀}) := by
      ext H
      simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, mem_sdiff]
      exact ⟨fun h ↦ by by_cases hEq : H = H₀ <;> simp [h, hEq],
        fun h ↦ h.elim (fun hEq ↦ hEq ▸ hH₀_le) And.left⟩
    have hdisj : Disjoint ({H₀} : Set M.Flat) ({ H : M.Flat | H ≤ F } \ {H₀}) :=
      disjoint_sdiff_self_right
    rw [split_singleton,
      finsum_mem_union hdisj (finite_singleton H₀) (Set.toFinite _),
      finsum_mem_singleton, hH₀_coe, iverson_of_true rfl, Int.cast_one, zsmul_one,
      finsum_mem_eq_zero_of_forall_eq_zero fun H hH ↦ by
        have hne : (H : Set α) ≠ ∅ := fun hEq ↦
          hH.2 (SetLike.coe_injective (hEq.trans hH₀_coe.symm))
        rw [iverson_of_false hne, Int.cast_zero, smul_zero],
      add_zero, iverson_of_true hcl0, Int.cast_one, one_mul]
  · rw [iverson_of_false hcl0, Int.cast_zero, zero_mul]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun H _ ↦ ?_
    have hne : (H : Set α) ≠ ∅ := fun hEq ↦
      hcl0 (closure_eq_self_of_isFlat (hEq ▸ H.coe_isFlat))
    rw [iverson_of_false hne, Int.cast_zero, smul_zero]

/-- Weighted broken-circuit expansion of `tildeFlatCharPoly M` over any commutative ring `k`:
for every finite matroid `M` (with or without loops), labeling `ℓ : M.E → L` into a linearly
ordered set `L`, family `𝔉` of broken circuits of `M`, and weights `a : 𝔉 → k`, mapping
`tildeFlatCharPoly M` to `Polynomial k` yields the weighted subset-corank generating sum over
`F ⊆ M.E`. -/
theorem thm_matroid_charpol_varis {α L k : Type*} [LinearOrder L] [CommRing k]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) :
    (tildeFlatCharPoly M).map (Int.castRingHom k) =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial k) ^ (F : Set α).ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (F : Set α) }, a K.1) *
          X ^ (M.rk M.E - M.rk (F : Set α)) := by
  have hcoe := finsum_set_coe_eq_finsum_mem (𝒫 M.E)
    (f := fun F : Set α ↦
      (-1 : Polynomial k) ^ F.ncard *
        C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ F }, a K.1) *
        X ^ (M.rk M.E - M.rk F))
  refine Eq.trans ?_ hcoe.symm
  have hfib := finsum_mem_fiberwise M.ground_finite.powerset (Set.toFinite (univ : Set M.Flat))
    (Matroid.Flat.ofClosure M) (fun _ _ ↦ mem_univ _)
    (fun B : Set α ↦
      (-1 : Polynomial k) ^ B.ncard *
        C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) *
        X ^ (M.rk M.E - M.rk B))
  rw [← hfib, finsum_mem_univ]
  have hflat_term : ∀ F : M.Flat,
      (∑ᶠ B ∈ { B : Set α | B ∈ 𝒫 M.E ∧ Matroid.Flat.ofClosure M B = F },
        (-1 : Polynomial k) ^ B.ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) *
          X ^ (M.rk M.E - M.rk B)) =
      C (flatClosureWeightSum M 𝔉 a F) * X ^ (M.rk M.E - M.rk (F : Set α)) := by
    intro F
    have hset :
        { B : Set α | B ∈ 𝒫 M.E ∧ Matroid.Flat.ofClosure M B = F } =
          { B : Set α | B ⊆ M.E ∧ M.closure B = (F : Set α) } := by
      ext B
      simp [← SetLike.coe_set_eq]
    have hset_fin : { B : Set α | B ⊆ M.E ∧ M.closure B = (F : Set α) }.Finite :=
      M.ground_finite.powerset.subset fun _ hB ↦ hB.1
    rw [hset]
    have hinner :
        (∑ᶠ B ∈ { B : Set α | B ⊆ M.E ∧ M.closure B = (F : Set α) },
          (-1 : Polynomial k) ^ B.ncard *
            C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) *
            X ^ (M.rk M.E - M.rk B)) =
        ∑ᶠ B ∈ { B : Set α | B ⊆ M.E ∧ M.closure B = (F : Set α) },
          C ((-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) *
            X ^ (M.rk M.E - M.rk (F : Set α)) := by
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      rw [rk_eq_rk_closure hB.1, hB.2, map_mul, map_pow, map_neg, map_one]
    rw [hinner, finsum_mem_eq_finite_toFinset_sum _ hset_fin, ← Finset.sum_mul,
      ← finsum_mem_eq_finite_toFinset_sum _ hset_fin, ← map_finsum_mem_of_finite C hset_fin]
    rfl
  rw [finsum_congr hflat_term]
  have hmob : ∀ F : M.Flat,
      C (flatClosureWeightSum M 𝔉 a F) * X ^ (M.rk M.E - M.rk (F : Set α)) =
      C ((iverson (M.closure ∅ = ∅) : k) *
          (posetMobius (Matroid.Flat.ofClosure M ∅) F : k)) *
        X ^ (M.rk M.E - M.rk (F : Set α)) := fun F ↦ by
    rw [flatClosureWeightSum_eq_iverson_mul_posetMobius M ℓ h𝔉 a F]
  rw [finsum_congr hmob]
  by_cases hcl0 : M.closure ∅ = ∅
  · rw [tildeFlatCharPoly_of_closure_empty_eq_empty M hcl0, flatCharPoly_def]
    refine (map_finsum_of_finite (Polynomial.mapRingHom (Int.castRingHom k)) _).trans ?_
    refine finsum_congr fun F ↦ ?_
    rw [iverson_of_true hcl0, Int.cast_one, one_mul]
    simp
  · rw [tildeFlatCharPoly_of_closure_empty_ne_empty M hcl0, Polynomial.map_zero]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun F ↦ ?_
    rw [iverson_of_false hcl0, Int.cast_zero, zero_mul, map_zero, zero_mul]

/-- Integer-coefficient specialization of `thm_matroid_charpol_varis` directly on
`tildeFlatCharPoly M : Polynomial ℤ`. -/
theorem thm_matroid_charpol_varis_int {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → ℤ) :
    tildeFlatCharPoly M =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (F : Set α) }, a K.1) *
          X ^ (M.rk M.E - M.rk (F : Set α)) := by
  have h := thm_matroid_charpol_varis (k := ℤ) M ℓ h𝔉 a
  rwa [Int.castRingHom_int, Polynomial.map_id] at h

/-- Weighted broken-circuit expansion of `Matroid.charPoly M` over any commutative ring `k`. -/
theorem thm_matroid_charpol_varis_charPoly {α L k : Type*} [LinearOrder L] [CommRing k]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → k) :
    (M.charPoly).map (Int.castRingHom k) =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial k) ^ (F : Set α).ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (F : Set α) }, a K.1) *
          X ^ (M.rank - M.rk (F : Set α)) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact thm_matroid_charpol_varis M ℓ h𝔉 a

/-- Integer-coefficient weighted broken-circuit expansion of `Matroid.charPoly M`. -/
theorem thm_matroid_charpol_varis_charPoly_int {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) (a : 𝔉 → ℤ) :
    M.charPoly =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard *
          C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (F : Set α) }, a K.1) *
          X ^ (M.rank - M.rk (F : Set α)) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact thm_matroid_charpol_varis_int M ℓ h𝔉 a

/-! ### 4. Subset-Corank, `𝔉`-Free, and Generalized Whitney NBC Formulas -/

/-- Unweighted subset-corank expansion of `tildeFlatCharPoly M` over all subsets `F ⊆ M.E`,
derived by specializing `thm_matroid_charpol_varis_int` to `𝔉 = ∅`. -/
theorem thm_matroid_charpol_empty {α : Type*} (M : Matroid α) [M.Finite] :
    tildeFlatCharPoly M =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rk M.E - M.rk (F : Set α)) := by
  rw [thm_matroid_charpol_varis_int (L := Unit) M (fun _ ↦ ()) (𝔉 := ∅)
    (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set α)) // (K : Set α) ⊆ (F : Set α) } :=
    ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, map_one, mul_one]

/-- Unweighted subset-corank expansion of `Matroid.charPoly M` over all subsets `F ⊆ M.E`. -/
theorem thm_matroid_charpol_empty_charPoly {α : Type*} (M : Matroid α) [M.Finite] :
    M.charPoly =
      ∑ᶠ F : { F : Set α // F ⊆ M.E },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - M.rk (F : Set α)) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact thm_matroid_charpol_empty M

/-- `𝔉`-free subset expansion of `tildeFlatCharPoly M`: for any family `𝔉` of broken circuits of
a finite matroid `M`, `tildeFlatCharPoly M` equals the alternating subset-corank sum restricted to
`𝔉`-free subsets `F ⊆ M.E`. -/
theorem cor_matroid_charpol_kFree {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) :
    tildeFlatCharPoly M =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rk M.E - M.rk (F : Set α)) := by
  classical
  rw [thm_matroid_charpol_varis_int M ℓ h𝔉 (fun _ ↦ (0 : ℤ))]
  have hcoe1 := finsum_set_coe_eq_finsum_mem (𝒫 M.E)
    (f := fun F : Set α ↦
      (-1 : Polynomial ℤ) ^ F.ncard *
        C (∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ F }, (0 : ℤ)) *
        X ^ (M.rk M.E - M.rk F))
  have hcoe2 := finsum_set_coe_eq_finsum_mem { F : Set α | F ⊆ M.E ∧ IsKFree 𝔉 F }
    (f := fun F : Set α ↦ (-1 : Polynomial ℤ) ^ F.ncard * X ^ (M.rk M.E - M.rk F))
  refine hcoe1.trans (Eq.trans ?_ hcoe2.symm)
  have hsub : { F : Set α | F ⊆ M.E ∧ IsKFree 𝔉 F } ⊆ 𝒫 M.E := fun _ hF ↦ hF.1
  rw [← finsum_mem_add_sdiff hsub M.ground_finite.powerset]
  have hleft :
      (∑ᶠ F ∈ { F : Set α | F ⊆ M.E ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ F.ncard *
          C (∏ᶠ _ : { K : 𝔉 // (K : Set α) ⊆ F }, (0 : ℤ)) *
          X ^ (M.rk M.E - M.rk F)) =
      ∑ᶠ F ∈ { F : Set α | F ⊆ M.E ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ F.ncard * X ^ (M.rk M.E - M.rk F) := by
    refine finsum_mem_congr rfl fun F hF ↦ ?_
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (M.set_finite F hF.1), ite_eq_left hF.2,
      map_one, mul_one]
  have hright :
      (∑ᶠ F ∈ 𝒫 M.E \ { F : Set α | F ⊆ M.E ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ F.ncard *
          C (∏ᶠ _ : { K : 𝔉 // (K : Set α) ⊆ F }, (0 : ℤ)) *
          X ^ (M.rk M.E - M.rk F)) = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun F hF ↦ ?_
    have hnot : ¬ IsKFree 𝔉 F := fun hfree ↦ hF.2 ⟨hF.1, hfree⟩
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (M.set_finite F hF.1), ite_eq_right hnot,
      map_zero, mul_zero, zero_mul]
  rw [hleft, hright, add_zero]

/-- `𝔉`-free subset expansion of `Matroid.charPoly M` for any family `𝔉` of broken circuits. -/
theorem cor_matroid_charpol_kFree_charPoly {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) {𝔉 : Set (Set α)}
    (h𝔉 : ∀ K ∈ 𝔉, IsMatroidBrokenCircuit M ℓ K) :
    M.charPoly =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree 𝔉 F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - M.rk (F : Set α)) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact cor_matroid_charpol_kFree M ℓ h𝔉

/-- Full broken-circuit-free expansion of `tildeFlatCharPoly M` for an arbitrary (not necessarily
injective) labeling `ℓ : M.E → L`. -/
theorem cor_matroid_charpol_nbc {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) :
    tildeFlatCharPoly M =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rk M.E - M.rk (F : Set α)) :=
  cor_matroid_charpol_kFree M ℓ fun _ hK ↦ hK

/-- Full broken-circuit-free expansion of `Matroid.charPoly M` for an arbitrary labeling
`ℓ : M.E → L`. -/
theorem cor_matroid_charpol_nbc_charPoly {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] (ℓ : M.E → L) :
    M.charPoly =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - M.rk (F : Set α)) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact cor_matroid_charpol_nbc M ℓ

/-- Under an injective labeling `ℓ : M.E → L`, every subset `F ⊆ M.E` of a finite matroid `M`
containing no broken circuit of `M` is independent in `M`. -/
theorem indep_of_isKFree_isMatroidBrokenCircuit {α L : Type*} [LinearOrder L]
    {M : Matroid α} [M.Finite] {ℓ : M.E → L} (hℓ : Function.Injective ℓ) {F : Set α}
    (hFE : F ⊆ M.E) (hFree : IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F) : M.Indep F := by
  by_contra hnotInd
  obtain ⟨C, hC, hCF⟩ := exists_isCircuit_subset_of_not_indep hFE hnotInd
  have hCne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hC0
    exact hC.not_indep (hC0 ▸ empty_mem_indep M)
  classical
  have : Finite M.E := M.ground_finite
  let S' : Set M.E := { x : M.E | (x : α) ∈ C }
  have hS'fin : S'.Finite := Set.toFinite S'
  obtain ⟨c₀, hc₀⟩ := hCne
  have hS'ne : hS'fin.toFinset.Nonempty :=
    ⟨⟨c₀, hC.subset_ground hc₀⟩, hS'fin.mem_toFinset.mpr hc₀⟩
  obtain ⟨e, he_mem, he_max⟩ := Finset.exists_max_image hS'fin.toFinset ℓ hS'ne
  have heC : (e : α) ∈ C := hS'fin.mem_toFinset.mp he_mem
  have hBC : IsMatroidBrokenCircuit M ℓ (C \ {(e : α)}) := by
    refine ⟨C, hC, e, heC, fun e' he'C hle ↦ ?_, rfl⟩
    exact hℓ (le_antisymm (he_max e' (hS'fin.mem_toFinset.mpr he'C)) hle)
  exact isKFree_iff.mp hFree (C \ {(e : α)}) hBC (sdiff_subset.trans hCF)

/-- Under an injective labeling `ℓ : M.E → L`, every subset `F ⊆ M.E` of a finite matroid `M`
containing no broken circuit satisfies `M.rk F = F.ncard`. -/
theorem rk_eq_ncard_of_isKFree_isMatroidBrokenCircuit {α L : Type*} [LinearOrder L]
    {M : Matroid α} [M.Finite] {ℓ : M.E → L} (hℓ : Function.Injective ℓ) {F : Set α}
    (hFE : F ⊆ M.E) (hFree : IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F) :
    M.rk F = F.ncard :=
  rk_eq_ncard_of_indep (indep_of_isKFree_isMatroidBrokenCircuit hℓ hFE hFree)

/-- Under an injective labeling `ℓ : M.E → L`, every broken-circuit-free subset `F ⊆ M.E` of a
finite matroid `M` has cardinality at most `M.rk M.E` (ensuring `M.rk M.E - F.ncard` is
non-truncated subtraction). -/
theorem ncard_le_rk_ground_of_isKFree_isMatroidBrokenCircuit {α L : Type*} [LinearOrder L]
    {M : Matroid α} [M.Finite] {ℓ : M.E → L} (hℓ : Function.Injective ℓ) {F : Set α}
    (hFE : F ⊆ M.E) (hFree : IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F) :
    F.ncard ≤ M.rk M.E := by
  rw [← rk_eq_ncard_of_isKFree_isMatroidBrokenCircuit hℓ hFE hFree]
  exact rk_mono_subset hFE

/-- Generalized Whitney no-broken-circuit formula for `tildeFlatCharPoly M` under an injective
labeling `ℓ : M.E → L`: `tildeFlatCharPoly M` equals the alternating cardinality generating sum
over broken-circuit-free subsets `F ⊆ M.E`. -/
theorem cor_matroid_charpol_nbc_forest {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] {ℓ : M.E → L} (hℓ : Function.Injective ℓ) :
    tildeFlatCharPoly M =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rk M.E - (F : Set α).ncard) := by
  rw [cor_matroid_charpol_nbc M ℓ]
  refine finsum_congr fun F ↦ ?_
  rw [rk_eq_ncard_of_isKFree_isMatroidBrokenCircuit hℓ F.2.1 F.2.2]

/-- Generalized Whitney no-broken-circuit formula for `Matroid.charPoly M` under an injective
labeling `ℓ : M.E → L`. -/
theorem cor_matroid_charpol_nbc_forest_charPoly {α L : Type*} [LinearOrder L]
    (M : Matroid α) [M.Finite] {ℓ : M.E → L} (hℓ : Function.Injective ℓ) :
    M.charPoly =
      ∑ᶠ F : { F : Set α // F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - (F : Set α).ncard) := by
  rw [← tildeFlatCharPoly_eq_charPoly, ← M.rk_ground]
  exact cor_matroid_charpol_nbc_forest M hℓ

/-- Recovery of Whitney's classical no-broken-circuit formula on `Matroid.IsNBC` for a linearly
ordered ground type `α` from `cor_matroid_charpol_nbc_forest_charPoly` via the order-dual ground
labeling `e ↦ OrderDual.toDual (e : α)`. -/
theorem cor_matroid_charpol_isNBC {α : Type*} [LinearOrder α] (M : Matroid α) [M.Finite] :
    M.charPoly =
      ∑ᶠ F : { F : Set α // M.IsNBC F },
        (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - (F : Set α).ncard) := by
  have hinj : Function.Injective (fun e : M.E ↦ OrderDual.toDual (e : α)) :=
    OrderDual.toDual.injective.comp Subtype.val_injective
  rw [cor_matroid_charpol_nbc_forest_charPoly M hinj]
  let eSub :
      { F : Set α //
        F ⊆ M.E ∧
          IsKFree { K | IsMatroidBrokenCircuit M (fun e : M.E ↦ OrderDual.toDual (e : α)) K } F } ≃
        { F : Set α // M.IsNBC F } :=
    Equiv.subtypeEquivRight (isKFree_isMatroidBrokenCircuit_toDual_iff_isNBC M)
  exact finsum_comp_equiv eSub
    (f := fun F : { F : Set α // M.IsNBC F } ↦
      (-1 : Polynomial ℤ) ^ (F : Set α).ncard * X ^ (M.rank - (F : Set α).ncard))

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuous loopless circuit-matroid witness on $U_{2,3}$ (`Matroid.unifOn univ 2` on
`Fin 3`): with the injective canonical labeling `Subtype.val : M.E → Fin 3`, `{0, 1}` is a
broken circuit, and `tildeFlatCharPoly M = M.charPoly = (X - 1) * (X - 2) ≠ 0`. -/
theorem unif23_brokenCircuit_charPoly_witness :
    let M : Matroid (Fin 3) := Matroid.unifOn (univ : Set (Fin 3)) 2
    let ℓ : M.E → Fin 3 := Subtype.val
    M.Loopless ∧ Function.Injective ℓ ∧
      IsMatroidBrokenCircuit M ℓ ({0, 1} : Set (Fin 3)) ∧
      tildeFlatCharPoly M = (X - 1) * (X - 2) ∧
      M.charPoly = (X - 1) * (X - 2) ∧
      tildeFlatCharPoly M ≠ 0 := by
  dsimp only
  let M : Matroid (Fin 3) := Matroid.unifOn (univ : Set (Fin 3)) 2
  let ℓ : M.E → Fin 3 := Subtype.val
  have hLoop : M.Loopless := by
    rw [loopless_iff_forall_mem_ground_indep_singleton]
    intro e _
    rw [Matroid.unifOn_indep_iff]
    exact ⟨by simp, by simp⟩
  have hCirc : M.IsCircuit (univ : Set (Fin 3)) := by
    rw [Matroid.unifOn_isCircuit_iff]
    refine ⟨Subset.rfl, ?_⟩
    rw [encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hBC01 : IsMatroidBrokenCircuit M ℓ ({0, 1} : Set (Fin 3)) := by
    refine ⟨univ, hCirc, ⟨2, by simp [M]⟩, mem_univ _, fun e' _ hle ↦ ?_, ?_⟩
    · ext
      have h2 : (e' : Fin 3) ≤ 2 := Fin.le_last _
      exact le_antisymm h2 hle
    · ext x
      fin_cases x <;> decide
  have hBC_iff : ∀ K : Set (Fin 3), IsMatroidBrokenCircuit M ℓ K ↔ K = {0, 1} := by
    intro K
    refine ⟨fun ⟨C, hC, e, heC, he_max, hK_eq⟩ ↦ ?_, fun hEq ↦ hEq ▸ hBC01⟩
    have hCcard : C.encard = 3 := (Matroid.unifOn_isCircuit_iff.mp hC).2
    have hCn : C.ncard = 3 := by
      rw [← (Set.toFinite C).cast_ncard_eq] at hCcard
      exact_mod_cast hCcard
    have hCeq : C = univ := eq_of_subset_of_ncard_le (subset_univ C)
      (by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hCn]) (Set.toFinite _)
    subst hCeq
    have he2 : (e : Fin 3) = 2 := by
      by_contra hne
      have hle : (e : Fin 3) ≤ 2 := Fin.le_last _
      have hEq := congrArg Subtype.val (he_max ⟨2, by simp [M]⟩ (mem_univ _) hle)
      exact hne hEq.symm
    rw [hK_eq, he2]
    ext x
    fin_cases x <;> decide
  have hrkE : M.rk M.E = 2 := by
    rw [Matroid.unifOn_ground, Matroid.unifOn_rk_eq finite_univ, inter_self, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hPoly : tildeFlatCharPoly M = (X - 1) * (X - 2) := by
    rw [cor_matroid_charpol_nbc_forest M (ℓ := ℓ) Subtype.val_injective, hrkE]
    have hcoe := finsum_set_coe_eq_finsum_mem
      { F : Set (Fin 3) | F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F }
      (f := fun F : Set (Fin 3) ↦ (-1 : Polynomial ℤ) ^ F.ncard * X ^ (2 - F.ncard))
    refine hcoe.trans ?_
    have hNBC_set :
        { F : Set (Fin 3) | F ⊆ M.E ∧ IsKFree { K | IsMatroidBrokenCircuit M ℓ K } F } =
          {∅, {0}, {1}, {2}, {0, 2}, {1, 2}} := by
      ext F
      simp only [mem_ofPred_eq, isKFree_iff, hBC_iff, forall_eq, M, Matroid.unifOn_ground,
        subset_univ, true_and]
      constructor
      · intro hnot
        by_cases h0 : (0 : Fin 3) ∈ F <;>
          by_cases h1 : (1 : Fin 3) ∈ F <;>
          by_cases h2 : (2 : Fin 3) ∈ F
        · exact False.elim (hnot (insert_subset h0 (singleton_subset_iff.mpr h1)))
        · exact False.elim (hnot (insert_subset h0 (singleton_subset_iff.mpr h1)))
        · right; right; right; right; left
          ext x; fin_cases x <;> simp_all
        · right; left
          ext x; fin_cases x <;> simp_all
        · right; right; right; right; right
          ext x; fin_cases x <;> simp_all
        · right; right; left
          ext x; fin_cases x <;> simp_all
        · right; right; right; left
          ext x; fin_cases x <;> simp_all
        · left
          ext x; fin_cases x <;> simp_all
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) hsub
        · exact False.elim (hsub (mem_insert (0 : Fin 3) {1}))
        · have h1 := hsub (mem_insert_of_mem 0 (mem_singleton 1))
          exact absurd (mem_singleton_iff.mp h1) (by decide)
        · have h0 := hsub (mem_insert 0 {1})
          exact absurd (mem_singleton_iff.mp h0) (by decide)
        · have h0 := hsub (mem_insert 0 {1})
          exact absurd (mem_singleton_iff.mp h0) (by decide)
        · have h1 := hsub (mem_insert_of_mem 0 (mem_singleton 1))
          rcases mem_insert_iff.mp h1 with h10 | h12
          · exact absurd h10 (by decide)
          · exact absurd (mem_singleton_iff.mp h12) (by decide)
        · have h0 := hsub (mem_insert 0 {1})
          rcases mem_insert_iff.mp h0 with h01 | h02
          · exact absurd h01 (by decide)
          · exact absurd (mem_singleton_iff.mp h02) (by decide)
    let S₀ : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 2}, {1, 2}}
    have hc02 : ({0, 2} : Set (Fin 3)).ncard = 2 := ncard_pair (by decide)
    have hc12 : ({1, 2} : Set (Fin 3)).ncard = 2 := ncard_pair (by decide)
    classical
    have hfin :
        ({∅, {0}, {1}, {2}, {0, 2}, {1, 2}} : Set (Set (Fin 3))).Finite := Set.toFinite _
    rw [hNBC_set, finsum_mem_eq_finite_toFinset_sum _ hfin]
    have htf : hfin.toFinset = S₀.map ⟨(↑), Finset.coe_injective⟩ := by
      ext F
      simp only [Set.Finite.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk, S₀,
        Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨∅, by simp⟩
        · exact ⟨{0}, by simp⟩
        · exact ⟨{1}, by simp⟩
        · exact ⟨{2}, by simp⟩
        · exact ⟨{0, 2}, by simp⟩
        · exact ⟨{1, 2}, by simp⟩
      · rintro ⟨s, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    rw [htf, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk, S₀]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Finset.coe_empty, Finset.coe_insert, Finset.coe_singleton,
      ncard_empty, ncard_singleton, hc02, hc12]
    ring
  have hChar : M.charPoly = (X - 1) * (X - 2) := by
    rw [← tildeFlatCharPoly_eq_charPoly, hPoly]
  have hNe : tildeFlatCharPoly M ≠ 0 := by
    rw [hPoly]
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  exact ⟨hLoop, Subtype.val_injective, hBC01, hPoly, hChar, hNe⟩

/-- Non-vacuous loopy matroid witness on `Fin 2`: in the direct sum of a loop on `{0}` and a
coloop on `{1}`, `0` is a loop so `∅` IS a broken circuit (`∅ ∈ 𝔉`), `M.closure ∅` is a nonempty
flat on which `lem_matroid_nbc_moeb` holds even with `∅ ∈ 𝔉`, and
`tildeFlatCharPoly M = M.charPoly = 0`. -/
theorem loopMatroid_emptyBrokenCircuit_moeb_witness :
    let hdisj : Disjoint (Matroid.loopyOn ({0} : Set (Fin 2))).E
        (Matroid.freeOn ({1} : Set (Fin 2))).E := by
      rw [Matroid.loopyOn_ground, Matroid.freeOn_ground]
      exact Set.disjoint_singleton.mpr (by decide)
    let M : Matroid (Fin 2) :=
      (Matroid.loopyOn ({0} : Set (Fin 2))).disjointSum (Matroid.freeOn ({1} : Set (Fin 2))) hdisj
    let ℓ : M.E → Fin 2 := Subtype.val
    let 𝔉 : Set (Set (Fin 2)) := { K | IsMatroidBrokenCircuit M ℓ K }
    (∅ : Set (Fin 2)) ∈ 𝔉 ∧
      M.IsFlat (M.closure ∅) ∧ M.closure ∅ ≠ ∅ ∧
      tildeFlatCharPoly M = 0 ∧ M.charPoly = 0 ∧
      ∀ a : 𝔉 → ℤ,
        (∑ᶠ B : { B : Set (Fin 2) // B ⊆ M.closure ∅ },
          (-1 : ℤ) ^ (B : Set (Fin 2)).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set (Fin 2)) ⊆ (B : Set (Fin 2)) }, a K.1) = 0 := by
  dsimp only
  have hdisj : Disjoint (Matroid.loopyOn ({0} : Set (Fin 2))).E
      (Matroid.freeOn ({1} : Set (Fin 2))).E := by
    rw [Matroid.loopyOn_ground, Matroid.freeOn_ground]
    exact Set.disjoint_singleton.mpr (by decide)
  let M : Matroid (Fin 2) :=
    (Matroid.loopyOn ({0} : Set (Fin 2))).disjointSum (Matroid.freeOn ({1} : Set (Fin 2))) hdisj
  let ℓ : M.E → Fin 2 := Subtype.val
  let 𝔉 : Set (Set (Fin 2)) := { K | IsMatroidBrokenCircuit M ℓ K }
  have h0E : (0 : Fin 2) ∈ M.E := by
    rw [show M.E = _ from Matroid.disjointSum_ground_eq, Matroid.loopyOn_ground]
    exact mem_union_left _ (mem_singleton 0)
  have h0Loop : M.IsLoop 0 := by
    rw [isLoop_iff_mem_ground_and_not_indep_singleton]
    refine ⟨h0E, fun hInd ↦ ?_⟩
    dsimp only [M] at hInd
    rw [Matroid.disjointSum_indep_iff] at hInd
    have h0sub := hInd.1
    rw [Matroid.loopyOn_indep_iff, Matroid.loopyOn_ground, inter_self] at h0sub
    exact singleton_ne_empty 0 h0sub
  have h0BC : (∅ : Set (Fin 2)) ∈ 𝔉 := by
    refine ⟨{0}, h0Loop.isCircuit, ⟨0, h0E⟩, mem_singleton 0, fun e' he' _ ↦ ?_, by simp⟩
    exact Subtype.ext (mem_singleton_iff.mp he')
  have hFlat0 : M.IsFlat (M.closure ∅) := M.isFlat_closure ∅
  have hclNe : M.closure ∅ ≠ ∅ := by
    intro h0
    have hmem : (0 : Fin 2) ∈ M.closure ∅ := h0Loop.mem_closure ∅
    rw [h0] at hmem
    exact hmem
  have hTilde0 : tildeFlatCharPoly M = 0 := tildeFlatCharPoly_of_closure_empty_ne_empty M hclNe
  have hChar0 : M.charPoly = 0 := h0Loop.charPoly_eq_zero
  refine ⟨h0BC, hFlat0, hclNe, hTilde0, hChar0, fun a ↦ ?_⟩
  rw [lem_matroid_nbc_moeb M ℓ (fun _ hK ↦ hK) a hFlat0, iverson_of_false hclNe, Int.cast_zero]

/-! ### 6. Vanishing Alternating Sum for Matroids (Section 8.4, Theorem 8.27) -/

/-- Deleting any subset `F` from a finite matroid `M` preserves finiteness. -/
theorem matroid_delete_finite {α : Type*} (M : Matroid α) [M.Finite] (F : Set α) :
    (M ＼ F).Finite :=
  ⟨M.ground_finite.subset sdiff_subset⟩

/-- For any subset `G ⊆ M.E \ F`, the rank function of the deletion `M ＼ F` agrees with `M.rk`. -/
theorem matroid_delete_rk_eq {α : Type*} (M : Matroid α) (F G : Set α) (hG : G ⊆ M.E \ F) :
    (M ＼ F).rk G = M.rk G := by
  rw [Matroid.rk_def, Matroid.rk_def, Matroid.delete_eq_restrict, Matroid.restrict_eRk_eq M hG]

/-- The ground-set rank of `M ＼ F` equals `M.rk (M.E \ F)`. -/
theorem matroid_delete_rk_ground_eq {α : Type*} (M : Matroid α) (F : Set α) :
    (M ＼ F).rk (M ＼ F).E = M.rk (M.E \ F) := by
  rw [Matroid.delete_ground]
  exact matroid_delete_rk_eq M F (M.E \ F) Subset.rfl

private theorem finsum_powerset_neg_one_pow_eq_iverson {α k : Type*} [CommRing k]
    {S : Set α} (hS : S.Finite) :
    (∑ᶠ J : { J : Set α // J ⊆ S }, (-1 : k) ^ (J : Set α).ncard) = (iverson (S = ∅) : k) := by
  have h := finsum_powerset_neg_one_pow_mul_prod_eq_iverson (k := k) hS
    (𝔉 := (∅ : Set (Set α))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)
    (fun ⟨d, hd⟩ ↦ ⟨d, hd, fun _ hK ↦ False.elim hK⟩)
  refine Eq.trans ?_ h
  refine finsum_congr fun J ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set α)) // (K : Set α) ⊆ (J : Set α) } :=
    ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, mul_one]

/-- Dahlberg–van Willigenburg vanishing alternating sum for matroids (Theorem 8.27 of
`arXiv:1604.03063v3`): for any finite matroid `M`, any circuit `C` of `M`, and any element
`e ∈ C`,
$$\sum_{F \subseteq C \setminus \{e\}} (-1)^{|F|} x^{r_M(E) - r_M(E \setminus F)}
  \cdot \widetilde{\chi}_{M \setminus F} = 0.$$ -/
theorem thm_dahwil_matroid {α : Type*} (M : Matroid α) [M.Finite] {C : Set α}
    (hC : M.IsCircuit C) {e : α} (he : e ∈ C) :
    (∑ᶠ F : { F : Set α // F ⊆ C \ {e} },
      (-1 : Polynomial ℤ) ^ (F : Set α).ncard *
        X ^ (M.rk M.E - M.rk (M.E \ (F : Set α))) *
        let _ : (M ＼ (F : Set α)).Finite := matroid_delete_finite M F.1
        tildeFlatCharPoly (M ＼ (F : Set α))) = 0 := by
  classical
  let B : Set α := C \ {e}
  have hBE : B ⊆ M.E := sdiff_subset.trans hC.subset_ground
  have hBfin : B.Finite := M.set_finite B hBE
  have hEfin : M.E.Finite := M.ground_finite
  have : Finite { J : Set α // J ⊆ B } := hBfin.powerset
  have : Finite { G : Set α // G ⊆ M.E } := hEfin.powerset
  let _ : Fintype { J : Set α // J ⊆ B } := Fintype.ofFinite _
  let _ : Fintype { G : Set α // G ⊆ M.E } := Fintype.ofFinite _
  -- Step 1 (Claim 1): expand each `X^(m - rk(E\J)) * tildeFlatCharPoly (M \ J)` over `G ⊆ E`
  -- satisfying `J ⊆ E \ G`.
  have hClaim1 : ∀ J : { J : Set α // J ⊆ B },
      X ^ (M.rk M.E - M.rk (M.E \ J.1)) *
        (let _ : (M ＼ J.1).Finite := matroid_delete_finite M J.1
         tildeFlatCharPoly (M ＼ J.1)) =
        ∑ G : { G : Set α // G ⊆ M.E },
          if J.1 ⊆ M.E \ G.1 then
            (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
          else 0 := by
    intro J
    let _ : (M ＼ J.1).Finite := matroid_delete_finite M J.1
    rw [thm_matroid_charpol_empty (M ＼ J.1)]
    have hfinJ : Finite { G : Set α // G ⊆ (M ＼ J.1).E } :=
      (M ＼ J.1).ground_finite.powerset
    let _ : Fintype { G : Set α // G ⊆ (M ＼ J.1).E } := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    have hterm : ∀ G : { G : Set α // G ⊆ (M ＼ J.1).E },
        X ^ (M.rk M.E - M.rk (M.E \ J.1)) *
          ((-1 : Polynomial ℤ) ^ G.1.ncard *
            X ^ ((M ＼ J.1).rk (M ＼ J.1).E - (M ＼ J.1).rk G.1)) =
          (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) := by
      intro G
      have hGsub : G.1 ⊆ M.E \ J.1 := by simpa [Matroid.delete_ground] using G.2
      rw [matroid_delete_rk_ground_eq, matroid_delete_rk_eq M J.1 G.1 hGsub]
      have hle1 : M.rk G.1 ≤ M.rk (M.E \ J.1) := rk_mono_subset hGsub
      have hle2 : M.rk (M.E \ J.1) ≤ M.rk M.E := rk_mono_subset sdiff_subset
      have hexp :
          (M.rk M.E - M.rk (M.E \ J.1)) + (M.rk (M.E \ J.1) - M.rk G.1) =
            M.rk M.E - M.rk G.1 := by omega
      calc X ^ (M.rk M.E - M.rk (M.E \ J.1)) *
            ((-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk (M.E \ J.1) - M.rk G.1))
          = (-1 : Polynomial ℤ) ^ G.1.ncard *
              (X ^ (M.rk M.E - M.rk (M.E \ J.1)) * X ^ (M.rk (M.E \ J.1) - M.rk G.1)) := by ring
        _ = (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) := by
            rw [← pow_add, hexp]
    rw [Finset.sum_congr rfl fun G _ ↦ hterm G]
    have hJE : J.1 ⊆ M.E := J.2.trans hBE
    have hiff : ∀ G : Set α, G ⊆ M.E → (G ⊆ M.E \ J.1 ↔ J.1 ⊆ M.E \ G) := fun G hGE ↦ by
      constructor
      · intro h x hxJ
        exact ⟨hJE hxJ, fun hxG ↦ (h hxG).2 hxJ⟩
      · intro h x hxG
        exact ⟨hGE hxG, fun hxJ ↦ (h hxJ).2 hxG⟩
    let sFilt : Finset { G : Set α // G ⊆ M.E } :=
      Finset.univ.filter fun G : { G : Set α // G ⊆ M.E } ↦ J.1 ⊆ M.E \ G.1
    rw [← Finset.sum_filter]
    change _ = ∑ G ∈ sFilt, (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
    rw [← Finset.sum_coe_sort sFilt]
    let eG : { G : Set α // G ⊆ (M ＼ J.1).E } ≃ sFilt :=
      { toFun := fun G ↦
          have hGsub : G.1 ⊆ M.E \ J.1 := by simpa [Matroid.delete_ground] using G.2
          have hGE : G.1 ⊆ M.E := hGsub.trans sdiff_subset
          ⟨⟨G.1, hGE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff G.1 hGE).mp hGsub⟩⟩
        invFun := fun G ↦
          have hJG : J.1 ⊆ M.E \ G.1.1 := (Finset.mem_filter.mp G.2).2
          ⟨G.1.1, by simpa [Matroid.delete_ground] using (hiff G.1.1 G.1.2).mpr hJG⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact Fintype.sum_equiv eG _ _ fun _ ↦ rfl
  -- Step 2 (Claim 2): show `∑_{G ⊆ E, B ⊆ G} (-1)^|G| X^(rk E - rk G) = 0` via
  -- `cor_matroid_charpol_kFree`.
  have hClaim2 :
      (∑ G : { G : Set α // G ⊆ M.E },
        if B ⊆ G.1 then
          (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
        else 0) = 0 := by
    let ℓ : M.E → ℕ := fun x ↦ if (x : α) = e then 1 else 0
    have hBC : IsMatroidBrokenCircuit M ℓ B := by
      refine ⟨C, hC, ⟨e, hC.subset_ground he⟩, he, fun e' _ hle ↦ ?_, rfl⟩
      dsimp only [ℓ] at hle
      simp only [↓reduceIte] at hle
      by_contra hne
      have hne' : (e' : α) ≠ e := fun h ↦ hne (Subtype.ext h)
      simp [hne'] at hle
    have hFull := thm_matroid_charpol_empty M
    have hFree := cor_matroid_charpol_kFree M ℓ (𝔉 := {B}) (by rintro K rfl; exact hBC)
    have hEq := hFull.symm.trans hFree
    rw [finsum_eq_sum_of_fintype] at hEq
    have hFree_sum :
        (∑ᶠ G : { G : Set α // G ⊆ M.E ∧ IsKFree ({B} : Set (Set α)) G },
          (-1 : Polynomial ℤ) ^ (G : Set α).ncard * X ^ (M.rk M.E - M.rk (G : Set α))) =
          ∑ G : { G : Set α // G ⊆ M.E },
            if ¬ B ⊆ G.1 then
              (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
            else 0 := by
      have : Finite { G : Set α // G ⊆ M.E ∧ IsKFree ({B} : Set (Set α)) G } :=
        (hEfin.powerset.subset (t := { G : Set α | G ⊆ M.E ∧ IsKFree ({B} : Set (Set α)) G })
          fun _ hG ↦ hG.1).to_subtype
      let _ : Fintype { G : Set α // G ⊆ M.E ∧ IsKFree ({B} : Set (Set α)) G } := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
      let sNotB : Finset { G : Set α // G ⊆ M.E } :=
        Finset.univ.filter fun G : { G : Set α // G ⊆ M.E } ↦ ¬ B ⊆ G.1
      change _ = ∑ G ∈ sNotB, (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
      rw [← Finset.sum_coe_sort sNotB]
      let eNB : { G : Set α // G ⊆ M.E ∧ IsKFree ({B} : Set (Set α)) G } ≃ sNotB :=
        { toFun := fun G ↦ ⟨⟨G.1, G.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hBG ↦
            isKFree_iff.mp G.2.2 B rfl hBG⟩⟩
          invFun := fun G ↦ ⟨G.1.1, G.1.2, isKFree_iff.mpr fun K hK hKG ↦ by
            rw [mem_singleton_iff.mp hK] at hKG
            exact (Finset.mem_filter.mp G.2).2 hKG⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      exact Fintype.sum_equiv eNB _ _ fun _ ↦ rfl
    rw [hFree_sum] at hEq
    have hsplit :
        (∑ G : { G : Set α // G ⊆ M.E },
          if B ⊆ G.1 then (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) else 0) +
        (∑ G : { G : Set α // G ⊆ M.E },
          if ¬ B ⊆ G.1 then (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) else 0) =
        ∑ G : { G : Set α // G ⊆ M.E },
          (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hBG : B ⊆ G.1 <;> simp [hBG]
    have hsub := congrArg (· - ∑ G : { G : Set α // G ⊆ M.E },
      if ¬ B ⊆ G.1 then (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) else 0) hsplit
    rw [add_sub_cancel_right, ← hEq, sub_self] at hsub
    exact hsub
  -- Step 3: swap the double sum over `J ⊆ B` and `G ⊆ E` and apply alternating-sum cancellation.
  rw [finsum_eq_sum_of_fintype]
  have hlhs :
      (∑ J : { J : Set α // J ⊆ B },
        (-1 : Polynomial ℤ) ^ J.1.ncard *
          X ^ (M.rk M.E - M.rk (M.E \ J.1)) *
          (let _ : (M ＼ J.1).Finite := matroid_delete_finite M J.1
           tildeFlatCharPoly (M ＼ J.1))) =
      ∑ G : { G : Set α // G ⊆ M.E },
        (∑ J : { J : Set α // J ⊆ B },
          if J.1 ⊆ M.E \ G.1 then (-1 : Polynomial ℤ) ^ J.1.ncard else 0) *
          ((-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)) := by
    calc (∑ J : { J : Set α // J ⊆ B },
          (-1 : Polynomial ℤ) ^ J.1.ncard *
            X ^ (M.rk M.E - M.rk (M.E \ J.1)) *
            (let _ : (M ＼ J.1).Finite := matroid_delete_finite M J.1
             tildeFlatCharPoly (M ＼ J.1)))
        = ∑ J : { J : Set α // J ⊆ B },
            (-1 : Polynomial ℤ) ^ J.1.ncard *
              (∑ G : { G : Set α // G ⊆ M.E },
                if J.1 ⊆ M.E \ G.1 then
                  (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)
                else 0) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [mul_assoc, hClaim1 J]
      _ = ∑ J : { J : Set α // J ⊆ B }, ∑ G : { G : Set α // G ⊆ M.E },
            (if J.1 ⊆ M.E \ G.1 then (-1 : Polynomial ℤ) ^ J.1.ncard else 0) *
              ((-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ G : { G : Set α // G ⊆ M.E }, ∑ J : { J : Set α // J ⊆ B },
            (if J.1 ⊆ M.E \ G.1 then (-1 : Polynomial ℤ) ^ J.1.ncard else 0) *
              ((-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [Finset.sum_mul]
  rw [hlhs]
  have hinner : ∀ G : { G : Set α // G ⊆ M.E },
      (∑ J : { J : Set α // J ⊆ B },
        if J.1 ⊆ M.E \ G.1 then (-1 : Polynomial ℤ) ^ J.1.ncard else 0) =
        if B ⊆ G.1 then 1 else 0 := by
    intro G
    have hBG_eq : B ∩ (M.E \ G.1) = B \ G.1 := by
      ext x
      exact ⟨fun ⟨hxB, _, hxG⟩ ↦ ⟨hxB, hxG⟩, fun ⟨hxB, hxG⟩ ↦ ⟨hxB, hBE hxB, hxG⟩⟩
    have hfinS : (B \ G.1).Finite := hBfin.subset sdiff_subset
    have : Finite { J : Set α // J ⊆ B \ G.1 } := hfinS.powerset
    let _ : Fintype { J : Set α // J ⊆ B \ G.1 } := Fintype.ofFinite _
    let sG : Finset { J : Set α // J ⊆ B } :=
      Finset.univ.filter fun J : { J : Set α // J ⊆ B } ↦ J.1 ⊆ M.E \ G.1
    rw [← Finset.sum_filter]
    change (∑ J ∈ sG, (-1 : Polynomial ℤ) ^ J.1.ncard) = _
    rw [← Finset.sum_coe_sort sG]
    let eJ : sG ≃ { J : Set α // J ⊆ B \ G.1 } :=
      { toFun := fun J ↦ ⟨J.1.1, by
          rw [← hBG_eq]
          exact subset_inter J.1.2 (Finset.mem_filter.mp J.2).2⟩
        invFun := fun J ↦ ⟨⟨J.1, J.2.trans sdiff_subset⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦
            ⟨hBE (J.2 hx).1, (J.2 hx).2⟩⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hsum_eq :
        (∑ J : sG, (-1 : Polynomial ℤ) ^ J.1.1.ncard) =
          ∑ J : { J : Set α // J ⊆ B \ G.1 }, (-1 : Polynomial ℤ) ^ J.1.ncard :=
      Fintype.sum_equiv eJ _ _ fun _ ↦ rfl
    rw [hsum_eq, ← finsum_eq_sum_of_fintype, finsum_powerset_neg_one_pow_eq_iverson hfinS,
      intCast_iverson]
    simp only [Set.sdiff_eq_empty]
  calc (∑ G : { G : Set α // G ⊆ M.E },
        (∑ J : { J : Set α // J ⊆ B },
          if J.1 ⊆ M.E \ G.1 then (-1 : Polynomial ℤ) ^ J.1.ncard else 0) *
          ((-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1)))
      = ∑ G : { G : Set α // G ⊆ M.E },
          if B ⊆ G.1 then (-1 : Polynomial ℤ) ^ G.1.ncard * X ^ (M.rk M.E - M.rk G.1) else 0 := by
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        rw [hinner G]
        split_ifs <;> simp
    _ = 0 := hClaim2

/-- Canonical `Matroid.charPoly` form of Theorem 8.27 (`thm.dahwil.matroid`). -/
theorem thm_dahwil_matroid_charPoly {α : Type*} (M : Matroid α) [M.Finite] {C : Set α}
    (hC : M.IsCircuit C) {e : α} (he : e ∈ C) :
    (∑ᶠ F : { F : Set α // F ⊆ C \ {e} },
      (-1 : Polynomial ℤ) ^ (F : Set α).ncard *
        X ^ (M.rank - M.rk (M.E \ (F : Set α))) *
        (M ＼ (F : Set α)).charPoly) = 0 := by
  have h := thm_dahwil_matroid M hC he
  rw [← h]
  refine finsum_congr fun F ↦ ?_
  let _ : (M ＼ (F : Set α)).Finite := matroid_delete_finite M F.1
  rw [← M.rk_ground, tildeFlatCharPoly_eq_charPoly]

end Papers.arxiv_1604_03063
