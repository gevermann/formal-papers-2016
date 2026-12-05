module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jordan S. Ellenberg, "Sumsets as Unions of Sumsets of
Subsets", arXiv:1612.01929 (submitted 2016-12-06, updated 2017-09-07; published
in Discrete Analysis 2017:14 on 2017-09-06, DOI 10.19086/da.2103),
https://arxiv.org/abs/1612.01929. Original paper copyright (c) 2016 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CrootLevPach

import PaperLib.LinearAlgebra.Matrix.Meshulam

/-!
# Sumsets as Unions of Sumsets of Subsets: Main Theorem and Exponential Bounds

This module formalizes the sumset-covering bound of Jordan S. Ellenberg (`arXiv:1612.01929`,
*Discrete Analysis* 2017:14) over arbitrary finite fields `F`.

Given subsets `S, T : Finset (Fin n → F)`, combining the Croot–Lev–Pach polynomial matrix rank
bound on the truncated polynomial subspace vanishing outside `S + T` with Meshulam's line-cover
theorem on lexicographic pivots yields subsets `S' ⊆ S` and `T' ⊆ T` satisfying
`S'.card + T'.card ≤ sumsetBound F n` and `(S' + T) ∪ (S + T') = S + T`, where
`sumsetBound F n = 3 * PaperLib.MvPolynomial.truncatedMonomialCount (Fintype.card F) n
  ((Fintype.card F - 1) * n / 3)` decays exponentially with base strictly smaller than
`Fintype.card F`.

## Main declarations

* `sumsetBound`, `sumsetBound_def`, `sumsetBound_eq`: the finite-field Ellenberg–Gijswijt
  upper-bound quantity `M(F^n) = 3 * m_{(q - 1)n / 3}` for `q = Fintype.card F`.
* `exists_sumsetBound_le_three_mul_pow`, `exists_eventually_sumsetBound_lt_pow`: all-`n` exponential
  bound `sumsetBound F n ≤ 3 * c ^ n` and eventual strict bound `sumsetBound F n < c ^ n` for a
  constant `0 < c < Fintype.card F`.
* `exists_sumset_union_cover`: for any `S, T : Finset (Fin n → F)` over a finite field `F`, there
  exist `S' ⊆ S` and `T' ⊆ T` with `S'.card + T'.card ≤ sumsetBound F n` and
  `(S' + T) ∪ (S + T') = S + T`.
* `exists_sumset_union_cover_le_three_mul_pow`, `exists_eventually_sumset_union_cover_lt_pow`:
  uniform all-`n` `3 * c ^ n` and eventual strict `< c ^ n` sumset union-cover bounds with
  `0 < c < Fintype.card F`.

## Source correspondence

Corresponds to `ellenberg2017.tex` (`arXiv:1612.01929`, *Discrete Analysis* 2017:14):

* Lines 230–234 (`M(\mathbb{F}_q^n) = 3 m_{(q-1)n/3}` and exponential upper bound):
  `sumsetBound`, `sumsetBound_def`, `sumsetBound_eq`, `exists_sumsetBound_le_three_mul_pow`,
  `exists_eventually_sumsetBound_lt_pow`.
* Theorem 1 (lines 236–242, proof lines 277–319 via Theorem 5, Meshulam's line-cover theorem in
  `PaperLib.LinearAlgebra.Matrix.Meshulam`): `exists_sumset_union_cover`.
* Abstract (line 219) and Introduction display (line 234):
  `exists_sumset_union_cover_le_three_mul_pow`, `exists_eventually_sumset_union_cover_lt_pow`.

## Formalization notes

In the informal notation on line 230 and line 234 (and the abstract on line 219), `m_d` is written
for degree `d` and the unprefactored inequality `< c^n` (or `≤ c^n`) with `c < q` holds for all
sufficiently large `n`, whereas at small dimensions (such as `n = 0`, where `M(F^0) = 3` and
`S = T = {0}` forces `S'.card + T'.card ≥ 1 = c^0`) the prefactor `3` in `3 * c ^ n` is retained
for an all-`n` bound; both the all-`n` `3 * c ^ n` bound and the eventual strict `< c ^ n` bound
are formalized here.
-/

public section

namespace Papers.arxiv_1612_01929

open Finset MvPolynomial
open scoped Pointwise

/-! ### 1. Finite-Field Sumset Bound `M(F^n)` and Exponential Decay -/

/-- The Ellenberg–Gijswijt upper-bound quantity `M(F^n)` on `Fin n → F`, equal to
`PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card F) n =
  3 * PaperLib.MvPolynomial.truncatedMonomialCount (Fintype.card F) n
    ((Fintype.card F - 1) * n / 3)`. -/
@[expose] def sumsetBound (F : Type*) [Fintype F] (n : ℕ) : ℕ :=
  ellenbergGijswijtBound (Fintype.card F) n

/-- Unfolds `sumsetBound` in terms of `PaperLib.MvPolynomial.ellenbergGijswijtBound`. -/
theorem sumsetBound_def (F : Type*) [Fintype F] (n : ℕ) :
    sumsetBound F n = ellenbergGijswijtBound (Fintype.card F) n :=
  rfl

@[simp, grind =]
theorem sumsetBound_eq (F : Type*) [Fintype F] (n : ℕ) :
    sumsetBound F n =
      3 * truncatedMonomialCount (Fintype.card F) n ((Fintype.card F - 1) * n / 3) := by
  rfl

/-- Over any finite field `F`, there exists a real constant `0 < c < Fintype.card F` such that
`(sumsetBound F n : ℝ) ≤ 3 * c ^ n` for every `n : ℕ`. -/
theorem exists_sumsetBound_le_three_mul_pow (F : Type*) [Field F] [Fintype F] :
    ∃ c : ℝ, 0 < c ∧ c < Fintype.card F ∧ ∀ n : ℕ, (sumsetBound F n : ℝ) ≤ 3 * c ^ n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨c, hc0, hcq, hle⟩ := exists_ellenbergGijswijtBound_le_three_mul_pow hq
  exact ⟨c, hc0, hcq, fun n ↦ by rw [sumsetBound_def]; exact hle n⟩

/-- Over any finite field `F`, there exists a real constant `0 < c < Fintype.card F` such that
`(sumsetBound F n : ℝ) < c ^ n` for all sufficiently large `n : ℕ`. -/
theorem exists_eventually_sumsetBound_lt_pow (F : Type*) [Field F] [Fintype F] :
    ∃ c : ℝ, 0 < c ∧ c < Fintype.card F ∧
      ∀ᶠ n : ℕ in Filter.atTop, (sumsetBound F n : ℝ) < c ^ n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨c, hc0, hcq, hev⟩ := exists_eventually_ellenbergGijswijtBound_lt_pow hq
  refine ⟨c, hc0, hcq, hev.mono fun n hn ↦ ?_⟩
  rwa [sumsetBound_def]

/-! ### 2. Sumsets as Unions of Sumsets of Subsets -/

/-- **Sumset Union-Cover Theorem**: for any finite field `F`, dimension `n : ℕ`, and finite subsets
`S, T : Finset (Fin n → F)`, there exist subsets `S' ⊆ S` and `T' ⊆ T` such that
`S'.card + T'.card ≤ sumsetBound F n` and `(S' + T) ∪ (S + T') = S + T`. -/
theorem exists_sumset_union_cover {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [DecidableEq (Fin n → F)] (S T : Finset (Fin n → F)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      S'.card + T'.card ≤ sumsetBound F n ∧ (S' + T) ∪ (S + T') = S + T := by
  let q : ℕ := Fintype.card F
  let d : ℕ := 2 * ((q - 1) * n) / 3
  let Sidx := {s : Fin n → F // s ∈ S}
  let Tidx := {t : Fin n → F // t ∈ T}
  let mS : ℕ := Fintype.card Sidx
  let mT : ℕ := Fintype.card Tidx
  let eS : Sidx ≃ Fin mS := Fintype.equivFin Sidx
  let eT : Tidx ≃ Fin mT := Fintype.equivFin Tidx
  let f : Fin mS → Fin n → F := fun i ↦ (eS.symm i).1
  let g : Fin mT → Fin n → F := fun j ↦ (eT.symm j).1
  let V := MvPolynomial.vanishingTruncatedSpace F q n d
    ((S + T : Finset (Fin n → F)) : Set _)ᶜ
  let Φ : V →ₗ[F] _root_.Matrix (Fin mS) (Fin mT) F :=
    (MvPolynomial.evalAddMatrixLinearMap F n f g).comp V.subtype
  have hST_rep : ∀ x ∈ ((S + T : Finset (Fin n → F)) : Set (Fin n → F)),
      ∃ i : Fin mS, ∃ j : Fin mT, f i + g j = x := by
    intro x hx
    obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hx)
    refine ⟨eS ⟨s, hs⟩, eT ⟨t, ht⟩, ?_⟩
    simp [f, g]
  have hΦ_inj : Function.Injective Φ := fun P Q hPQ ↦
    Subtype.ext (MvPolynomial.injOn_evalAddMatrixLinearMap_vanishingTruncatedSpace
      hST_rep P.2 Q.2 hPQ)
  let U : Submodule F (_root_.Matrix (Fin mS) (Fin mT) F) := LinearMap.range Φ
  have hU_finrank : Module.finrank F U = Module.finrank F V :=
    LinearMap.finrank_range_of_inj hΦ_inj
  have hV_dim : truncatedMonomialCount q n d + (S + T).card ≤ Module.finrank F V + q ^ n :=
    MvPolynomial.le_finrank_vanishingTruncatedSpace_compl_add_pow n d (S + T)
  have hU_rank : ∀ M ∈ U, M.rank ≤ 2 * truncatedMonomialCount q n (d / 2) := by
    rintro _ ⟨P, rfl⟩
    have hΦP : Φ P = _root_.Matrix.of fun s t ↦ P.1.eval (f s + g t) := by
      ext s t
      simp [Φ]
    rw [hΦP]
    exact MvPolynomial.rank_matrix_eval_add_le
      (MvPolynomial.mem_vanishingTruncatedSpace_iff.mp P.2).1 f g
  obtain ⟨R₀, C₀, hRC_card, hRC_cov⟩ := Matrix.exists_lexPivotFinset_lineCover hU_rank
  let S₀ : Finset (Fin n → F) := R₀.image f
  let T₀ : Finset (Fin n → F) := C₀.image g
  have hS₀_sub : S₀ ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (eS.symm i).2
  have hT₀_sub : T₀ ⊆ T := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact (eT.symm j).2
  let K : Finset (Fin n → F) := (S₀ + T) ∪ (S + T₀)
  have hK_sub : K ⊆ S + T :=
    Finset.union_subset (Finset.add_subset_add hS₀_sub Subset.rfl)
      (Finset.add_subset_add Subset.rfl hT₀_sub)
  let σ : Fin mS × Fin mT → Fin n → F := fun p ↦ f p.1 + g p.2
  have hσ_maps : ∀ p ∈ Matrix.lexPivotFinset U, σ p ∈ K := by
    intro p hp
    rcases hRC_cov p hp with hpR | hpC
    · exact Finset.mem_union_left _
        (Finset.add_mem_add (Finset.mem_image_of_mem f hpR) (eT.symm p.2).2)
    · exact Finset.mem_union_right _
        (Finset.add_mem_add (eS.symm p.1).2 (Finset.mem_image_of_mem g hpC))
  have hσ_not_lt : ∀ a b : Fin mS × Fin mT,
      b ∈ Matrix.lexPivotFinset U → σ a = σ b → ¬ toLex a < toLex b := by
    intro a b hb hab hlt
    obtain ⟨M, ⟨P, rfl⟩, hM0, hpiv⟩ := Matrix.mem_lexPivotFinset_iff.mp hb
    have ha0 : (Φ P) a.1 a.2 = 0 :=
      Matrix.apply_eq_zero_of_toLex_lt_lexPivot hM0 (hpiv.symm ▸ hlt)
    have hb_eq_a : (Φ P) b.1 b.2 = (Φ P) a.1 a.2 := by
      simp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype,
        MvPolynomial.evalAddMatrixLinearMap_apply]
      change P.1.eval (σ b) = P.1.eval (σ a)
      rw [hab]
    have hb_ne : (Φ P) b.1 b.2 ≠ 0 := by
      have hne := Matrix.apply_lexPivot_ne_zero (Φ P) hM0
      rwa [hpiv] at hne
    exact hb_ne (hb_eq_a.trans ha0)
  have hσ_inj : Set.InjOn σ (Matrix.lexPivotFinset U) := by
    intro p₁ hp₁ p₂ hp₂ hσ
    have hp₁' : p₁ ∈ Matrix.lexPivotFinset U := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ Matrix.lexPivotFinset U := Finset.mem_coe.mp hp₂
    rcases lt_trichotomy (toLex p₁) (toLex p₂) with hlt | heq | hgt
    · exact False.elim (hσ_not_lt p₁ p₂ hp₂' hσ hlt)
    · exact toLex.injective heq
    · exact False.elim (hσ_not_lt p₂ p₁ hp₁' hσ.symm hgt)
  have hU_le_K : Module.finrank F U ≤ K.card := by
    calc Module.finrank F U
        = (Matrix.lexPivotFinset U).card :=
          (Matrix.card_lexPivotFinset_eq_finrank U).symm
      _ = ((Matrix.lexPivotFinset U).image σ).card :=
          (Finset.card_image_of_injOn hσ_inj).symm
      _ ≤ K.card := Finset.card_le_card (Finset.image_subset_iff.mpr hσ_maps)
  let W_rem : Finset (Fin n → F) := (S + T) \ K
  have hW_rem_add : W_rem.card + K.card = (S + T).card :=
    Finset.card_sdiff_add_card_eq_card hK_sub
  have hm_le_pow : truncatedMonomialCount q n d ≤ q ^ n :=
    truncatedMonomialCount_le_pow q n d
  have hW_rem_le : W_rem.card ≤ q ^ n - truncatedMonomialCount q n d := by
    omega
  have hW_rep : ∀ w : {x : Fin n → F // x ∈ W_rem}, ∃ s ∈ S, ∃ t ∈ T, s + t = w.1 :=
    fun w ↦ Finset.mem_add.mp (Finset.mem_sdiff.mp w.2).1
  choose sFn hsS tFn htT hstEq using hW_rep
  let S₁ : Finset (Fin n → F) := Finset.univ.image sFn
  have hS₁_sub : S₁ ⊆ S := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact hsS w
  have hS₁_card : S₁.card ≤ W_rem.card := by
    calc S₁.card
        ≤ (Finset.univ : Finset {x : Fin n → F // x ∈ W_rem}).card := Finset.card_image_le
      _ = W_rem.card := by simp
  let S' : Finset (Fin n → F) := S₀ ∪ S₁
  have hS'_sub : S' ⊆ S := Finset.union_subset hS₀_sub hS₁_sub
  have hS₀_card : S₀.card ≤ R₀.card := Finset.card_image_le
  have hT₀_card : T₀.card ≤ C₀.card := Finset.card_image_le
  have hS'_card : S'.card ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
  have hopt : 2 * truncatedMonomialCount q n (d / 2) + (q ^ n - truncatedMonomialCount q n d) ≤
      sumsetBound F n := by
    rw [sumsetBound_def]
    exact two_mul_truncatedMonomialCount_add_sub_le Fintype.card_pos n
  refine ⟨S', hS'_sub, T₀, hT₀_sub, by omega, Subset.antisymm ?_ ?_⟩
  · exact Finset.union_subset (Finset.add_subset_add hS'_sub Subset.rfl)
      (Finset.add_subset_add Subset.rfl hT₀_sub)
  · intro x hx
    by_cases hxK : x ∈ K
    · have hK_le : K ⊆ (S' + T) ∪ (S + T₀) :=
        Finset.union_subset_union
          (Finset.add_subset_add Finset.subset_union_left Subset.rfl) Subset.rfl
      exact hK_le hxK
    · let w : {y : Fin n → F // y ∈ W_rem} := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxK⟩⟩
      have hs' : sFn w ∈ S' :=
        Finset.subset_union_right (Finset.mem_image_of_mem sFn (Finset.mem_univ w))
      have hwx : sFn w + tFn w = x := hstEq w
      rw [← hwx]
      exact Finset.mem_union_left _ (Finset.add_mem_add hs' (htT w))

/-! ### 3. Exponential Sumset Union-Cover Bounds -/

/-- **Uniform Exponential Sumset Union-Cover Theorem**: over any finite field `F`, there exists a
real constant `0 < c < Fintype.card F` such that for every dimension `n : ℕ` and all subsets
`S, T : Finset (Fin n → F)`, there exist `S' ⊆ S` and `T' ⊆ T` with
`(S'.card + T'.card : ℝ) ≤ 3 * c ^ n` and `(S' + T) ∪ (S + T') = S + T`. -/
theorem exists_sumset_union_cover_le_three_mul_pow (F : Type*) [Field F] [Fintype F] :
    ∃ c : ℝ, 0 < c ∧ c < Fintype.card F ∧
      ∀ (n : ℕ) [DecidableEq (Fin n → F)] (S T : Finset (Fin n → F)),
        ∃ S' ⊆ S, ∃ T' ⊆ T,
          (S'.card + T'.card : ℝ) ≤ 3 * c ^ n ∧ (S' + T) ∪ (S + T') = S + T := by
  obtain ⟨c, hc0, hcq, hbound⟩ := exists_sumsetBound_le_three_mul_pow F
  refine ⟨c, hc0, hcq, fun n _ S T ↦ ?_⟩
  obtain ⟨S', hS', T', hT', hcard, hunion⟩ := exists_sumset_union_cover S T
  refine ⟨S', hS', T', hT', ?_, hunion⟩
  have hcast : (S'.card + T'.card : ℝ) ≤ (sumsetBound F n : ℝ) := by exact_mod_cast hcard
  exact hcast.trans (hbound n)

/-- **Eventual Strict Exponential Sumset Union-Cover Theorem**: over any finite field `F`, there
exists a real constant `0 < c < Fintype.card F` such that for all sufficiently large `n : ℕ` and
all subsets `S, T : Finset (Fin n → F)`, there exist `S' ⊆ S` and `T' ⊆ T` with
`(S'.card + T'.card : ℝ) < c ^ n` and `(S' + T) ∪ (S + T') = S + T`. -/
theorem exists_eventually_sumset_union_cover_lt_pow (F : Type*) [Field F] [Fintype F] :
    ∃ c : ℝ, 0 < c ∧ c < Fintype.card F ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ [DecidableEq (Fin n → F)] (S T : Finset (Fin n → F)),
          ∃ S' ⊆ S, ∃ T' ⊆ T,
            (S'.card + T'.card : ℝ) < c ^ n ∧ (S' + T) ∪ (S + T') = S + T := by
  obtain ⟨c, hc0, hcq, hev⟩ := exists_eventually_sumsetBound_lt_pow F
  refine ⟨c, hc0, hcq, hev.mono fun n hn _ S T ↦ ?_⟩
  obtain ⟨S', hS', T', hT', hcard, hunion⟩ := exists_sumset_union_cover S T
  refine ⟨S', hS', T', hT', ?_, hunion⟩
  have hcast : (S'.card + T'.card : ℝ) ≤ (sumsetBound F n : ℝ) := by exact_mod_cast hcard
  exact hcast.trans_lt hn

end Papers.arxiv_1612_01929
