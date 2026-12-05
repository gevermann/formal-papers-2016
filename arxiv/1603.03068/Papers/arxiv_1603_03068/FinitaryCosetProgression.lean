module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_1603_03068.NonstandardSubgroups

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Finitary Abelian Coset Progressions and BSG–Freiman Theorem

This module develops the finitary progression carriers and additive-combinatorial coset-progression
theorem behind Section 3 (`lines 525–541`) of Terence Tao and Van Vu, *Sum-avoiding sets in groups*
(`arXiv:1603.03068`):

1. Symmetric multi-dimensional progressions `symBoxProg` and 1-indexed progressions `oneIdxProg`,
   membership characterizations, coordinate slicing, translation identities, and cardinality bounds.
2. The finitary abelian Balog–Szemerédi–Gowers + Freiman/Breuillard–Green–Tao coset progression
   theorem (`exists_abelian_cosetProgression_of_pairCount`), producing a bounded-rank 1-indexed
   coset progression `H + oneIdxProg a v N` commensurate with `A'` and having bounded formal-to-set
   volume ratio `|H| ∏_i N_i ≤ C_size |H + P|`.

## Main declarations

* `Papers.arxiv_1603_03068.symBoxProg`, `Papers.arxiv_1603_03068.oneIdxProg`
* `Papers.arxiv_1603_03068.symBoxProg_eq_oneIdxProg`,
  `Papers.arxiv_1603_03068.vadd_add_symBoxProg_eq_add_oneIdxProg`,
  `Papers.arxiv_1603_03068.oneIdxProg_eq_biUnion_succAbove`
* `Papers.arxiv_1603_03068.exists_abelian_cosetProgression_of_pairCount`

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 3 (`lines
  525–541`).

-/

public section

namespace Papers.arxiv_1603_03068

open scoped Pointwise Combinatorics.Additive

universe u

/-! ### Finitary Symmetric and One-Indexed Progressions -/

section Progressions

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

/-- Symmetric multi-dimensional progression `{∑ i, n_i • v_i : -N_i ≤ n_i ≤ N_i}` of rank `r`. -/
def symBoxProg {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) : Finset G :=
  (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)).image
    fun n ↦ ∑ i : Fin r, n i • v i

/-- Definitional unfolding of `symBoxProg`. -/
theorem symBoxProg_def {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    symBoxProg v N =
      (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)).image
        fun n ↦ ∑ i : Fin r, n i • v i := by rfl

/-- Membership characterization for `symBoxProg`. -/
@[simp]
theorem mem_symBoxProg_iff {r : ℕ} {v : Fin r → G} {N : Fin r → ℕ} {x : G} :
    x ∈ symBoxProg v N ↔
      ∃ n : Fin r → ℤ, (∀ i : Fin r, -(N i : ℤ) ≤ n i ∧ n i ≤ (N i : ℤ)) ∧
        ∑ i : Fin r, n i • v i = x := by
  simp [symBoxProg, Fintype.mem_piFinset]

/-- Characterization of `symBoxProg` membership via `Int.natAbs`. -/
theorem mem_symBoxProg_iff_natAbs {r : ℕ} {v : Fin r → G} {N : Fin r → ℕ} {x : G} :
    x ∈ symBoxProg v N ↔
      ∃ n : Fin r → ℤ, (∀ i : Fin r, (n i).natAbs ≤ N i) ∧ ∑ i : Fin r, n i • v i = x := by
  rw [mem_symBoxProg_iff]
  exact exists_congr fun n ↦ and_congr_left fun _ ↦ forall_congr' fun _ ↦ by omega

/-- Zero belongs to every symmetric progression `symBoxProg v N`. -/
theorem zero_mem_symBoxProg {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    (0 : G) ∈ symBoxProg v N :=
  mem_symBoxProg_iff_natAbs.mpr ⟨0, fun _ ↦ by simp, by simp⟩

/-- Negation invariance of `symBoxProg v N`. -/
@[simp]
theorem neg_symBoxProg {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    -symBoxProg v N = symBoxProg v N := by
  have hsub : ∀ x ∈ symBoxProg v N, -x ∈ symBoxProg v N := by
    intro x hx
    rcases mem_symBoxProg_iff_natAbs.mp hx with ⟨n, hn, rfl⟩
    refine mem_symBoxProg_iff_natAbs.mpr ⟨-n, fun i ↦ by simpa using hn i, ?_⟩
    simp [Finset.sum_neg_distrib]
  ext x
  rw [Finset.mem_neg']
  exact ⟨fun hx ↦ neg_neg x ▸ hsub (-x) hx, fun hx ↦ hsub x hx⟩

/-- Rank-`0` symmetric progressions collapse to `{0}`. -/
@[simp]
theorem symBoxProg_zero_rank (v : Fin 0 → G) (N : Fin 0 → ℕ) :
    symBoxProg v N = {0} := by
  ext x; simp [eq_comm]

/-- Monotonicity of `symBoxProg` in the scale tuple `N`. -/
theorem symBoxProg_mono {r : ℕ} (v : Fin r → G) {N₁ N₂ : Fin r → ℕ}
    (hN : ∀ i : Fin r, N₁ i ≤ N₂ i) :
    symBoxProg v N₁ ⊆ symBoxProg v N₂ := by
  intro x hx
  rcases mem_symBoxProg_iff_natAbs.mp hx with ⟨n, hn, rfl⟩
  exact mem_symBoxProg_iff_natAbs.mpr ⟨n, fun i ↦ (hn i).trans (hN i), rfl⟩

/-- One-indexed progression `P = {a + ∑ i, n_i • v_i : 1 ≤ n_i ≤ N_i}` (`taovu2016.tex:533`). -/
def oneIdxProg {r : ℕ} (a : G) (v : Fin r → G) (N : Fin r → ℕ) : Finset G :=
  (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (1 : ℤ) (N i : ℤ)).image
    fun n ↦ a + ∑ i : Fin r, n i • v i

/-- Definitional unfolding of `oneIdxProg`. -/
theorem oneIdxProg_def {r : ℕ} (a : G) (v : Fin r → G) (N : Fin r → ℕ) :
    oneIdxProg a v N =
      (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (1 : ℤ) (N i : ℤ)).image
        fun n ↦ a + ∑ i : Fin r, n i • v i := by rfl

/-- Membership characterization for `oneIdxProg`. -/
@[simp]
theorem mem_oneIdxProg_iff {r : ℕ} {a : G} {v : Fin r → G} {N : Fin r → ℕ} {x : G} :
    x ∈ oneIdxProg a v N ↔
      ∃ n : Fin r → ℤ, (∀ i : Fin r, 1 ≤ n i ∧ n i ≤ (N i : ℤ)) ∧
        a + ∑ i : Fin r, n i • v i = x := by
  simp [oneIdxProg, Fintype.mem_piFinset]

/-- When `1 ≤ N i` for all `i`, `oneIdxProg a v N` is nonempty. -/
theorem oneIdxProg_nonempty {r : ℕ} (a : G) (v : Fin r → G) {N : Fin r → ℕ}
    (hN : ∀ i : Fin r, 1 ≤ N i) : (oneIdxProg a v N).Nonempty :=
  ⟨a + ∑ i : Fin r, v i, mem_oneIdxProg_iff.mpr
    ⟨fun _ ↦ 1, fun i ↦ ⟨le_rfl, by simpa using hN i⟩, by simp⟩⟩

/-- Rank-`0` 1-indexed progressions collapse to `{a}`. -/
@[simp]
theorem oneIdxProg_zero_rank (a : G) (v : Fin 0 → G) (N : Fin 0 → ℕ) :
    oneIdxProg a v N = {a} := by
  ext x; simp [eq_comm]

/-- Left translation shifts the basepoint of `oneIdxProg`. -/
theorem vadd_oneIdxProg {r : ℕ} (x a : G) (v : Fin r → G) (N : Fin r → ℕ) :
    x +ᵥ oneIdxProg a v N = oneIdxProg (x + a) v N := by
  ext y
  simp only [Finset.mem_vadd_finset, vadd_eq_add, mem_oneIdxProg_iff]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by abel⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨a + ∑ i, n i • v i, ⟨n, hn, rfl⟩, by abel⟩

/-- Coordinate decomposition of `oneIdxProg a v N` along `i₀ : Fin (r + 1)` into `N i₀` rank-`r`
1-indexed progressions (`taovu2016.tex:540`). -/
theorem oneIdxProg_eq_biUnion_succAbove {r : ℕ} (i₀ : Fin (r + 1)) (a : G)
    (v : Fin (r + 1) → G) (N : Fin (r + 1) → ℕ) :
    oneIdxProg a v N =
      (Finset.Icc (1 : ℤ) (N i₀ : ℤ)).biUnion fun t ↦
        oneIdxProg (a + t • v i₀) (v ∘ i₀.succAbove) (N ∘ i₀.succAbove) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_oneIdxProg_iff, Function.comp_apply]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n i₀, hn i₀, fun j ↦ n (i₀.succAbove j), fun j ↦ hn (i₀.succAbove j), ?_⟩
    rw [Fin.sum_univ_succAbove _ i₀, add_assoc]
  · rintro ⟨t, ht, n', hn', rfl⟩
    refine ⟨i₀.insertNth t n', ?_, ?_⟩
    · refine i₀.succAboveCases ?_ fun j ↦ ?_
      · simpa using ht
      · simpa using hn' j
    · rw [Fin.sum_univ_succAbove _ i₀]
      simp [add_assoc]

/-- Rewriting `symBoxProg v N` as a 1-indexed progression of scales `2 * N i + 1`. -/
theorem symBoxProg_eq_oneIdxProg {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    symBoxProg v N =
      oneIdxProg (-∑ i : Fin r, ((N i : ℤ) + 1) • v i) v (fun i ↦ 2 * N i + 1) := by
  ext x
  simp only [mem_symBoxProg_iff, mem_oneIdxProg_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨fun i ↦ n i + (N i : ℤ) + 1, fun i ↦ ?_, ?_⟩
    · dsimp only; have := hn i; push_cast; omega
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← neg_zsmul, ← add_zsmul]; congr 1; ring
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i ↦ m i - ((N i : ℤ) + 1), fun i ↦ ?_, ?_⟩
    · dsimp only; have := hm i; push_cast at this; omega
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only; rw [sub_eq_neg_add, add_zsmul, neg_zsmul]

/-- Inclusion of `oneIdxProg 0 v N` into `symBoxProg v N`. -/
theorem oneIdxProg_zero_subset_symBoxProg {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    oneIdxProg 0 v N ⊆ symBoxProg v N := by
  intro x hx
  rcases mem_oneIdxProg_iff.mp hx with ⟨n, hn, rfl⟩
  exact mem_symBoxProg_iff.mpr ⟨n, fun i ↦ ⟨by linarith [(hn i).1], (hn i).2⟩, by simp⟩

/-- Decomposition `oneIdxProg a v N = {a} + oneIdxProg 0 v N`. -/
theorem oneIdxProg_eq_singleton_add {r : ℕ} (a : G) (v : Fin r → G) (N : Fin r → ℕ) :
    oneIdxProg a v N = ({a} : Finset G) + oneIdxProg 0 v N := by
  ext x
  simp only [Finset.singleton_add, Finset.mem_vadd_finset, mem_oneIdxProg_iff, zero_add]
  exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨∑ i, n i • v i, ⟨n, hn, rfl⟩, by simpa [vadd_eq_add] using hx⟩,
    fun ⟨_, ⟨n, hn, rfl⟩, hx⟩ ↦ ⟨n, hn, by simpa [vadd_eq_add] using hx⟩⟩

/-- Translation identity `x₀ +ᵥ (H.carrier + symBoxProg v L) = H.carrier + oneIdxProg ...`. -/
theorem vadd_add_symBoxProg_eq_add_oneIdxProg {r : ℕ} (x₀ : G) (H : FinAddSubgroup G)
    (v : Fin r → G) (L : Fin r → ℕ) :
    x₀ +ᵥ (H.carrier + symBoxProg v L) =
      H.carrier + oneIdxProg (x₀ - ∑ i : Fin r, ((L i : ℤ) + 1) • v i) v (fun i ↦ 2 * L i + 1) := by
  ext y
  simp only [Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_add, symBoxProg_eq_oneIdxProg,
    mem_oneIdxProg_iff]
  constructor
  · rintro ⟨_, ⟨h, hh, _, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩
    exact ⟨h, hh, _, ⟨n, hn, rfl⟩, by abel⟩
  · rintro ⟨h, hh, _, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨h + (-∑ i, ((L i : ℤ) + 1) • v i + ∑ i, n i • v i),
      ⟨h, hh, _, ⟨n, hn, rfl⟩, rfl⟩, by abel⟩

/-- Cardinality upper bound `(symBoxProg v N).card ≤ ∏ i, (2 * N i + 1)`. -/
theorem card_symBoxProg_le {r : ℕ} (v : Fin r → G) (N : Fin r → ℕ) :
    (symBoxProg v N).card ≤ ∏ i : Fin r, (2 * N i + 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega)

/-- Cardinality upper bound `(oneIdxProg a v N).card ≤ ∏ i, N i`. -/
theorem card_oneIdxProg_le {r : ℕ} (a : G) (v : Fin r → G) (N : Fin r → ℕ) :
    (oneIdxProg a v N).card ≤ ∏ i : Fin r, N i := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega)

/-- Cardinality upper bound for symmetric coset progressions `H + symBoxProg v N`. -/
theorem card_add_symBoxProg_le {r : ℕ} (H : FinAddSubgroup G) (v : Fin r → G) (N : Fin r → ℕ) :
    (H.carrier + symBoxProg v N).card ≤ H.carrier.card * ∏ i : Fin r, (2 * N i + 1) :=
  Finset.card_add_le.trans (Nat.mul_le_mul_left _ (card_symBoxProg_le v N))

/-- Cardinality upper bound for 1-indexed coset progressions `H + oneIdxProg a v N`. -/
theorem card_add_oneIdxProg_le {r : ℕ} (H : FinAddSubgroup G) (a : G) (v : Fin r → G)
    (N : Fin r → ℕ) :
    (H.carrier + oneIdxProg a v N).card ≤ H.carrier.card * ∏ i : Fin r, N i :=
  Finset.card_add_le.trans (Nat.mul_le_mul_left _ (card_oneIdxProg_le a v N))

end Progressions

/-! ### Finitary Abelian BSG + Freiman Coset Progression Theorem -/

section AbelianCosetProgression

private lemma card_vadd_finset_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    (x₀ : G) (S : Finset G) :
    (x₀ +ᵥ S).card = S.card := by
  refine Finset.card_bij (fun y _ ↦ -x₀ + y) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
    (fun z hz ↦ ⟨x₀ + z, ?_, by abel⟩)
  · rcases Finset.mem_vadd_finset.mp hy with ⟨z, hz, rfl⟩
    simpa [vadd_eq_add] using hz
  · exact add_left_cancel h
  · exact Finset.mem_vadd_finset.mpr ⟨z, hz, rfl⟩

private lemma pairCount_sq_le_card_mul_addEnergy {G : Type u} [AddCommGroup G] [DecidableEq G]
    (A' : Finset G) :
    (((A' ×ˢ A').filter fun p ↦ p.1 + p.2 ∈ A').card : ℝ) ^ 2 ≤
      (A'.card : ℝ) * (E[A'] : ℝ) := by
  have hfib : ((A' ×ˢ A').filter fun p ↦ p.1 + p.2 ∈ A').card =
      ∑ s ∈ A', A'.addConvolution A' s := by
    simp only [Finset.addConvolution, Finset.sum_card_fiberwise_eq_card_filter]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A' (fun _ ↦ (1 : ℝ))
    (fun s ↦ (A'.addConvolution A' s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ s ∈ A', A'.addConvolution A' s ^ 2 ≤ E[A'] := by
    rw [Finset.addEnergy_eq_sum_sq_addConvolution]
    refine Finset.sum_le_sum_of_ne_zero fun s _ hne ↦ ?_
    have hcpos : 0 < A'.addConvolution A' s :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    rcases Finset.card_pos.mp hcpos with ⟨p, hp⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.2 ▸ Finset.add_mem_add hp.1.1 hp.1.2
  calc (((A' ×ˢ A').filter fun p ↦ p.1 + p.2 ∈ A').card : ℝ) ^ 2
      = (∑ s ∈ A', (A'.addConvolution A' s : ℝ)) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hfib
    _ ≤ (A'.card : ℝ) * ∑ s ∈ A', (A'.addConvolution A' s : ℝ) ^ 2 := hcs
    _ ≤ (A'.card : ℝ) * (E[A'] : ℝ) := by gcongr; exact_mod_cast hsub

private lemma nsmul_symmClosure_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    (A'' : Finset G) (k : ℕ) :
    k • insert (0 : G) (A'' ∪ -A'') ⊆
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).biUnion
        (fun p ↦ p.1 • A'' - p.2 • A'') := by
  induction k with
  | zero =>
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact hx ▸ Finset.mem_biUnion.mpr ⟨(0, 0), by simp, by simp⟩
  | succ k ih =>
    intro z hz
    rw [succ_nsmul, Finset.mem_add] at hz
    rcases hz with ⟨u, hu, b, hb, rfl⟩
    rcases Finset.mem_biUnion.mp (ih hu) with ⟨⟨m, n⟩, hmn, humn⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmn
    rcases Finset.mem_sub.mp humn with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact Finset.mem_biUnion.mpr ⟨(m, n),
        by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega,
        by simpa using Finset.sub_mem_sub hx hy⟩
    · rcases Finset.mem_union.mp hb' with hbA | hbN
      · refine Finset.mem_biUnion.mpr ⟨(m + 1, n),
          by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega, ?_⟩
        rw [show x - y + b = (x + b) - y by abel]
        exact Finset.sub_mem_sub (by rw [succ_nsmul]; exact Finset.add_mem_add hx hbA) hy
      · refine Finset.mem_biUnion.mpr ⟨(m, n + 1),
          by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega, ?_⟩
        rw [show x - y + b = x - (y + -b) by abel]
        exact Finset.sub_mem_sub hx
          (by rw [succ_nsmul]; exact Finset.add_mem_add hy (Finset.mem_neg'.mp hbN))

private lemma card_nsmul_symmClosure_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A'' : Finset G} (hA'' : A''.Nonempty) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hdoub : ((A'' + A'').card : ℝ) ≤ K₀ * (A''.card : ℝ)) (k : ℕ) :
    ((k • insert (0 : G) (A'' ∪ -A'')).card : ℝ) ≤
      ((k + 1 : ℝ) ^ 2 * K₀ ^ (2 * k)) * (A''.card : ℝ) := by
  have hApos : (0 : ℝ) < (A''.card : ℝ) := Nat.cast_pos.mpr hA''.card_pos
  have hpiece : ∀ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
      ((p.1 • A'' - p.2 • A'').card : ℝ) ≤ K₀ ^ (2 * k) * (A''.card : ℝ) := by
    rintro ⟨m, n⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hprR : (((m • A'' - n • A'').card : ℚ≥0) : ℝ) ≤
        ((((A'' + A'').card / A''.card : ℚ≥0) ^ (m + n) * A''.card : ℚ≥0) : ℝ) :=
      NNRat.cast_le.mpr (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA'' A'' m n)
    push_cast at hprR
    have hrat : ((A'' + A'').card : ℝ) / (A''.card : ℝ) ≤ K₀ := (div_le_iff₀ hApos).mpr hdoub
    have hpow : (((A'' + A'').card : ℝ) / (A''.card : ℝ)) ^ (m + n) ≤ K₀ ^ (2 * k) :=
      (pow_le_pow_left₀ (by positivity) hrat (m + n)).trans (pow_le_pow_right₀ hK₀ (by omega))
    exact hprR.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hbi : ((k • insert (0 : G) (A'' ∪ -A'')).card : ℝ) ≤
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), ((p.1 • A'' - p.2 • A'').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (nsmul_symmClosure_subset A'' k)).trans
      Finset.card_biUnion_le
  refine hbi.trans ((Finset.sum_le_sum hpiece).trans ?_)
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)

private def wordCoeff {r : ℕ} (w : List (Fin r × Bool)) (i : Fin r) : ℤ :=
  match w with
  | [] => 0
  | (j, b) :: tl => (if j = i then (if b then 1 else -1) else 0) + wordCoeff tl i

private lemma natAbs_wordCoeff_le {r : ℕ} (w : List (Fin r × Bool)) (i : Fin r) :
    (wordCoeff w i).natAbs ≤ w.countP (fun p ↦ p.1 == i) := by
  induction w with
  | nil => simp [wordCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨j, b⟩
    simp only [wordCoeff, List.countP_cons]
    by_cases hji : j = i
    · subst hji; cases b <;> simp <;> omega
    · simp only [hji, ↓reduceIte, zero_add, beq_eq_false_iff_ne.mpr hji, Bool.false_eq_true]
      exact ih

private lemma toAdd_evalSignedWord_eq_sum {G : Type u} [AddCommGroup G] {r : ℕ}
    (u : Fin r → Multiplicative G) (w : List (Fin r × Bool)) :
    Multiplicative.toAdd (Group.evalSignedWord u w) =
      ∑ i : Fin r, wordCoeff w i • Multiplicative.toAdd (u i) := by
  induction w with
  | nil => simp [wordCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨j, b⟩
    rw [Group.evalSignedWord_cons, toAdd_mul, ih]
    have hhead : Multiplicative.toAdd (Group.signedGen (u j) b) =
        ∑ i : Fin r, (if j = i then (if b then (1 : ℤ) else -1) else 0) •
          Multiplicative.toAdd (u i) := by
      simp only [ite_smul, zero_smul, Fintype.sum_ite_eq j]
      cases b <;> simp [Group.signedGen_true, Group.signedGen_false]
    rw [hhead, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [wordCoeff, add_zsmul]

private lemma toAdd_evalOrderedBox_eq_sum {G : Type u} [AddCommGroup G] {r : ℕ}
    (u : Fin r → Multiplicative G) (n : Fin r → ℤ) :
    Multiplicative.toAdd (Group.evalOrderedBox u n) =
      ∑ i : Fin r, n i • Multiplicative.toAdd (u i) := by
  rw [Group.evalOrderedBox_def]
  have hprod : ∀ l : List (Fin r),
      Multiplicative.toAdd ((l.map fun i ↦ u i ^ n i).prod) =
        (l.map fun i ↦ n i • Multiplicative.toAdd (u i)).sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [toAdd_mul, toAdd_zpow, ih]
  simpa [List.ofFn_eq_map, Fin.sum_univ_def] using hprod (List.finRange r)

private lemma toAdd_image_noncommProgression {G : Type u} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (u : Fin r → Multiplicative G) {scale : Fin r → ℝ}
    (hscale : ∀ i : Fin r, 1 ≤ scale i) :
    Multiplicative.toAdd '' Group.noncommProgression u scale =
      (symBoxProg (fun i ↦ Multiplicative.toAdd (u i))
        (fun i ↦ (⌊scale i⌋).toNat) : Set G) := by
  have hfloor : ∀ i : Fin r, (((⌊scale i⌋).toNat : ℕ) : ℤ) = ⌊scale i⌋ := fun i ↦
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (zero_le_one.trans (hscale i)))
  ext x
  simp only [Set.mem_image, Group.mem_noncommProgression_iff, Finset.mem_coe,
    mem_symBoxProg_iff_natAbs]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun i ↦ wordCoeff w i, fun i ↦ ?_, (toAdd_evalSignedWord_eq_sum u w).symm⟩
    dsimp only
    have hc := natAbs_wordCoeff_le w i
    have hw' := hw i
    have hf := hfloor i
    omega
  · rintro ⟨n, hn, rfl⟩
    have hbox : n ∈ Group.orderedBox r scale 1 := fun i ↦ by
      have hni := hn i
      have hf := hfloor i
      have hle_fl : (⌊scale i⌋ : ℝ) ≤ scale i := Int.floor_le (scale i)
      have h1 : -(⌊scale i⌋) ≤ n i ∧ n i ≤ ⌊scale i⌋ := by omega
      have h1r : -(⌊scale i⌋ : ℝ) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ (⌊scale i⌋ : ℝ) :=
        ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      simp only [div_one]; exact ⟨by linarith, by linarith⟩
    exact ⟨Group.evalOrderedBox u n,
      Group.mapsTo_evalOrderedBox u le_rfl (fun i ↦ zero_le_one.trans (hscale i)) hbox,
      toAdd_evalOrderedBox_eq_sum u n⟩

private lemma map_evalOrderedBox_hom {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂] (f : Q₁ →* Q₂)
    {r : ℕ} (u : Fin r → Q₁) (n : Fin r → ℤ) :
    f (Group.evalOrderedBox u n) = Group.evalOrderedBox (f ∘ u) n := by
  rw [Group.evalOrderedBox_def, Group.evalOrderedBox_def, map_list_prod]
  congr 1; ext i; simp

private lemma card_mul_prod_le_card_add_symBoxProg {G : Type u} [AddCommGroup G] [DecidableEq G]
    {r s : ℕ} {Cnf : ℝ} (D : Group.CosetNilprogression (Multiplicative G) r)
    (hD : D.IsInNormalForm s Cnf) (H : FinAddSubgroup G)
    (hH : ∀ x : G, x ∈ H.carrier ↔ Multiplicative.ofAdd x ∈ D.finitePart) :
    (H.carrier.card : ℝ) *
        (∏ i : Fin r, ((2 * (⌊D.scale i⌋).toNat + 1 : ℕ) : ℝ)) ≤
      (6 * Cnf) ^ r *
        ((H.carrier + symBoxProg (fun i ↦ Multiplicative.toAdd (D.ambientGen i))
          (fun i ↦ (⌊D.scale i⌋).toNat)).card : ℝ) := by
  rcases hD with ⟨_, hCnf, ⟨hscale1, _⟩, _, hinj, _⟩
  let v : Fin r → G := fun i ↦ Multiplicative.toAdd (D.ambientGen i)
  let L : Fin r → ℕ := fun i ↦ (⌊D.scale i⌋).toNat
  let M : Fin r → ℕ := fun i ↦ (⌊D.scale i / Cnf⌋).toNat
  have hCpos : 0 < Cnf := zero_lt_one.trans_le hCnf
  have hM_eq : ∀ i : Fin r, ((M i : ℕ) : ℤ) = ⌊D.scale i / Cnf⌋ := fun i ↦
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg (zero_le_one.trans (hscale1 i)) hCpos.le))
  have hML : ∀ i : Fin r, M i ≤ L i := fun i ↦
    Int.toNat_le_toNat (Int.floor_mono (div_le_self (zero_le_one.trans (hscale1 i)) hCnf))
  let B_inj : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun i : Fin r ↦ Finset.Icc (-(M i : ℤ)) (M i : ℤ)
  have hBinj_card : B_inj.card = ∏ i : Fin r, (2 * M i + 1) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega
  have hBinj_sub : (B_inj : Set (Fin r → ℤ)) ⊆ Group.orderedBox r D.scale Cnf := by
    intro n hn i
    simp only [B_inj, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hn
    have hfl : (⌊D.scale i / Cnf⌋ : ℝ) ≤ D.scale i / Cnf := Int.floor_le _
    have h1 : -((M i : ℤ) : ℝ) ≤ (n i : ℝ) := by exact_mod_cast (hn i).1
    have h2 : (n i : ℝ) ≤ ((M i : ℤ) : ℝ) := by exact_mod_cast (hn i).2
    rw [hM_eq i] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hinj_card : H.carrier.card * (∏ i : Fin r, (2 * M i + 1)) ≤
      (H.carrier + symBoxProg v L).card := by
    rw [← hBinj_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p : G × (Fin r → ℤ) ↦ p.1 + ∑ i, p.2 i • v i) ?_ ?_
    · rintro ⟨h, n⟩ hp
      simp only [B_inj, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_Icc] at hp
      refine Finset.mem_coe.mpr (Finset.add_mem_add hp.1 (mem_symBoxProg_iff.mpr ⟨n, ?_, rfl⟩))
      intro i
      have hle : (M i : ℤ) ≤ (L i : ℤ) := by exact_mod_cast hML i
      exact ⟨by linarith [(hp.2 i).1], (hp.2 i).2.trans hle⟩
    · rintro ⟨h₁, n₁⟩ hp₁ ⟨h₂, n₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      change h₁ + ∑ i, n₁ i • v i = h₂ + ∑ i, n₂ i • v i at heq
      let p₁ := Group.evalOrderedBox D.normalizerGen n₁
      let p₂ := Group.evalOrderedBox D.normalizerGen n₂
      have hp_val : ∀ n, ((Group.evalOrderedBox D.normalizerGen n :
          Subgroup.normalizer (D.finitePart : Set (Multiplicative G))) : Multiplicative G) =
          Multiplicative.ofAdd (∑ i, n i • v i) := fun n ↦ by
        have hsub := map_evalOrderedBox_hom
          (Subgroup.normalizer (D.finitePart : Set (Multiplicative G))).subtype D.normalizerGen n
        have hval : Group.evalOrderedBox D.ambientGen n =
            Multiplicative.ofAdd (∑ i, n i • v i) :=
          Multiplicative.toAdd.injective
            (by simpa [v] using toAdd_evalOrderedBox_eq_sum D.ambientGen n)
        exact hsub.trans hval
      have hdiff_mem : ((p₁ * p₂⁻¹ : Subgroup.normalizer (D.finitePart : Set (Multiplicative G))) :
          Multiplicative G) ∈ D.finitePart := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, hp_val n₁, hp_val n₂]
        have hmul : Multiplicative.ofAdd h₁ * Multiplicative.ofAdd (∑ i, n₁ i • v i) =
            Multiplicative.ofAdd h₂ * Multiplicative.ofAdd (∑ i, n₂ i • v i) := by
          rw [← ofAdd_add, ← ofAdd_add, heq]
        have heq_inv : Multiplicative.ofAdd (∑ i, n₁ i • v i) *
            (Multiplicative.ofAdd (∑ i, n₂ i • v i))⁻¹ =
            (Multiplicative.ofAdd h₁)⁻¹ * Multiplicative.ofAdd h₂ := by
          calc Multiplicative.ofAdd (∑ i, n₁ i • v i) *
                (Multiplicative.ofAdd (∑ i, n₂ i • v i))⁻¹
              = (Multiplicative.ofAdd h₁)⁻¹ *
                  (Multiplicative.ofAdd h₁ * Multiplicative.ofAdd (∑ i, n₁ i • v i)) *
                  (Multiplicative.ofAdd (∑ i, n₂ i • v i))⁻¹ := by group
            _ = (Multiplicative.ofAdd h₁)⁻¹ *
                  (Multiplicative.ofAdd h₂ * Multiplicative.ofAdd (∑ i, n₂ i • v i)) *
                  (Multiplicative.ofAdd (∑ i, n₂ i • v i))⁻¹ := by rw [hmul]
            _ = (Multiplicative.ofAdd h₁)⁻¹ * Multiplicative.ofAdd h₂ := by group
        rw [heq_inv]
        exact D.finitePart.mul_mem (D.finitePart.inv_mem ((hH h₁).mp hp₁.1)) ((hH h₂).mp hp₂.1)
      have hq_eq : Group.evalOrderedBox D.quotientProgression.gen n₁ =
          Group.evalOrderedBox D.quotientProgression.gen n₂ := by
        have h1 : D.finitePart.normalizerQuotientMk (p₁ * p₂⁻¹) = 1 :=
          (D.finitePart.normalizerQuotientMk_eq_one_iff _).mpr hdiff_mem
        rw [map_mul, map_inv, mul_inv_eq_one, map_evalOrderedBox_hom, map_evalOrderedBox_hom] at h1
        exact h1
      have hn_eq : n₁ = n₂ := hinj (hBinj_sub hp₁.2) (hBinj_sub hp₂.2) hq_eq
      subst hn_eq; exact Prod.ext (add_right_cancel heq) rfl
  have hfactor : ∀ i : Fin r,
      ((2 * L i + 1 : ℕ) : ℝ) ≤ (6 * Cnf) * ((2 * M i + 1 : ℕ) : ℝ) := fun i ↦ by
    have hLi : (L i : ℝ) ≤ D.scale i := by
      have hf : ((L i : ℕ) : ℤ) = ⌊D.scale i⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr (zero_le_one.trans (hscale1 i)))
      exact (show (L i : ℝ) = (⌊D.scale i⌋ : ℝ) by exact_mod_cast hf).trans_le (Int.floor_le _)
    have hsub1 : D.scale i / Cnf - 1 < (M i : ℝ) :=
      (Int.sub_one_lt_floor _).trans_eq (by exact_mod_cast (hM_eq i).symm)
    have hsc : D.scale i < Cnf * ((M i : ℝ) + 1) := by
      have := (div_lt_iff₀ hCpos).mp (by linarith : D.scale i / Cnf < (M i : ℝ) + 1)
      linarith
    push_cast
    rcases Nat.eq_zero_or_pos (M i) with hM0 | hMpos
    · rw [hM0] at hsc ⊢; simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at hsc ⊢; linarith
    · have hM1 : (1 : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hMpos
      nlinarith
  have hprod : ∏ i : Fin r, ((2 * L i + 1 : ℕ) : ℝ) ≤
      (6 * Cnf) ^ r * ∏ i : Fin r, ((2 * M i + 1 : ℕ) : ℝ) := by
    calc ∏ i : Fin r, ((2 * L i + 1 : ℕ) : ℝ)
        ≤ ∏ i : Fin r, ((6 * Cnf) * ((2 * M i + 1 : ℕ) : ℝ)) := by
          gcongr with i
          exact hfactor i
      _ = (6 * Cnf) ^ r * ∏ i : Fin r, ((2 * M i + 1 : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinjR : (H.carrier.card : ℝ) * (∏ i : Fin r, ((2 * M i + 1 : ℕ) : ℝ)) ≤
      ((H.carrier + symBoxProg v L).card : ℝ) := by exact_mod_cast hinj_card
  calc (H.carrier.card : ℝ) * (∏ i : Fin r, ((2 * L i + 1 : ℕ) : ℝ))
      ≤ (H.carrier.card : ℝ) * ((6 * Cnf) ^ r * ∏ i : Fin r, ((2 * M i + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = (6 * Cnf) ^ r * ((H.carrier.card : ℝ) * ∏ i : Fin r, ((2 * M i + 1 : ℕ) : ℝ)) := by ring
    _ ≤ (6 * Cnf) ^ r * ((H.carrier + symBoxProg v L).card : ℝ) :=
        mul_le_mul_of_nonneg_left hinjR (by positivity)

/-- **Finitary Abelian BSG + Freiman Coset Progression Theorem** (`taovu2016.tex:528–535`):
if a nonempty finite subset `A'` of an additive commutative group `G` has at least `c |A'|^2`
ordered pairs summing into `A'` (`c > 0`), then there exists a 1-indexed coset progression
`H + oneIdxProg a v N` of rank `r ≤ r_max(c)` occupying at least `c_occ(c) |A'|` elements of `A'`,
having size at most `C_size(c) |A'|`, and satisfying `|H| ∏ N_i ≤ C_size(c) |H + P|`. -/
theorem exists_abelian_cosetProgression_of_pairCount.{u_g} {c : ℝ} (hc : 0 < c) :
    ∃ (r_max : ℕ) (C_size c_occ : ℝ),
      1 ≤ C_size ∧ 0 < c_occ ∧
      ∀ {G : Type u_g} [AddCommGroup G] [DecidableEq G] (A' : Finset G),
        A'.Nonempty →
        c * (A'.card : ℝ) ^ 2 ≤
          (((A' ×ˢ A').filter fun p ↦ p.1 + p.2 ∈ A').card : ℝ) →
        ∃ (r : ℕ) (H : FinAddSubgroup G) (a : G) (v : Fin r → G) (N : Fin r → ℕ),
          r ≤ r_max ∧
          (∀ i : Fin r, 1 ≤ N i) ∧
          c_occ * (A'.card : ℝ) ≤
            ((A' ∩ (H.carrier + oneIdxProg a v N)).card : ℝ) ∧
          ((H.carrier + oneIdxProg a v N).card : ℝ) ≤ C_size * (A'.card : ℝ) ∧
          (H.carrier.card : ℝ) * (∏ i : Fin r, (N i : ℝ)) ≤
            C_size * ((H.carrier + oneIdxProg a v N).card : ℝ) := by
  let K₀ : ℝ := max 1 ((2 ^ 41 / (c ^ 2) ^ 19) * (8 / c ^ 2))
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  let K_trip : ℝ := 16 * K₀ ^ 6
  have hK_trip : 1 ≤ K_trip := by have : (1 : ℝ) ≤ K₀ ^ 6 := one_le_pow₀ hK₀; linarith
  obtain ⟨Ccov, Cnf, R, _S, hCcov, hCnf, hBGT⟩ :=
    Group.exists_cosetNilprogression_of_small_tripling.{u_g} hK_trip
  let C_size : ℝ := max (81 * K₀ ^ 16) ((6 * Cnf) ^ R)
  let c_occ : ℝ := c ^ 2 / (8 * Ccov)
  have hC_size : 1 ≤ C_size := by
    have : (1 : ℝ) ≤ K₀ ^ 16 := one_le_pow₀ hK₀
    exact le_trans (by linarith : (1 : ℝ) ≤ 81 * K₀ ^ 16) (le_max_left _ _)
  refine ⟨R, C_size, c_occ, hC_size, div_pos (sq_pos_of_pos hc) (by positivity), ?_⟩
  intro G _ _ A' hA' hpair
  have hA'pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'.card_pos
  have hE : c ^ 2 * (A'.card : ℝ) ^ 3 ≤ (E[A'] : ℝ) := by
    have hsq := mul_self_le_mul_self (by positivity) hpair
    have hcs := pairCount_sq_le_card_mul_addEnergy A'
    nlinarith
  obtain ⟨A'', hA''_sub, hA''_ne, hA''_card, -, hA''_add⟩ :=
    Finset.balog_szemeredi_gowers_self_add hA' (sq_pos_of_pos hc) hE
  have hA''_doub : ((A'' + A'').card : ℝ) ≤ K₀ * (A''.card : ℝ) := by
    have hA'_le : (A'.card : ℝ) ≤ (8 / c ^ 2) * (A''.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]; linarith
    have h1 := mul_le_mul_of_nonneg_left hA'_le (by positivity : (0 : ℝ) ≤ 2 ^ 41 / (c ^ 2) ^ 19)
    exact (by linarith : ((A'' + A'').card : ℝ) ≤
      ((2 ^ 41 / (c ^ 2) ^ 19) * (8 / c ^ 2)) * (A''.card : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  let B : Finset G := insert 0 (A'' ∪ -A'')
  have hA''_B : A'' ⊆ B := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hB_neg_mem : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | h'
    · simp [B]
    · rcases Finset.mem_union.mp h' with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_neg'.mpr (by simpa)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_neg'.mp h2))
  let B_mul : Set (Multiplicative G) := Multiplicative.ofAdd '' (B : Set G)
  have hBmul_pow : ∀ k : ℕ, B_mul ^ k = Multiplicative.ofAdd '' ((k • B : Finset G) : Set G) := by
    intro k
    induction k with
    | zero => ext g; simp [Set.mem_one]
    | succ k ih =>
      rw [pow_succ, ih, succ_nsmul, Finset.coe_add]
      ext g; simp only [Set.mem_mul, Set.mem_image, Set.mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ofAdd_add x y⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (ofAdd_add x y).symm⟩
  have hBmul_ncard : B_mul.ncard = B.card := by
    rw [Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, Set.ncard_coe_finset]
  have hBmul_pow_ncard : ∀ k : ℕ, (B_mul ^ k).ncard = (k • B).card := fun k ↦ by
    rw [hBmul_pow k, Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective,
      Set.ncard_coe_finset]
  have hBmul_one : (1 : Multiplicative G) ∈ B_mul := ⟨0, Finset.mem_insert_self 0 _, rfl⟩
  have hBmul_inv : B_mul⁻¹ = B_mul := by
    ext g; simp only [B_mul, Set.mem_inv, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, hgx⟩
      exact ⟨-x, hB_neg_mem x hx, inv_inj.mp (by simpa [ofAdd_neg] using hgx)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hB_neg_mem x hx, by simp [ofAdd_neg]⟩
  have hBmul_trip : ((B_mul ^ 3).ncard : ℝ) ≤ K_trip * (B_mul.ncard : ℝ) := by
    rw [hBmul_pow_ncard 3, hBmul_ncard]
    have h3 := card_nsmul_symmClosure_le hA''_ne hK₀ hA''_doub 3
    have hAB_le : (A''.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hA''_B
    exact (h3.trans_eq (by dsimp [K_trip]; ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (by positivity))
  obtain ⟨X, P, r, s, hX_fin, _, hr_le, _, hP_nf, hP_B8, hX_card, hB_cov⟩ :=
    hBGT (Multiplicative G) B_mul (B.finite_toSet.image _) hBmul_one hBmul_inv hBmul_trip
  rcases hP_nf with ⟨D, hD_nf, rfl⟩
  have hscale1 : ∀ i : Fin r, 1 ≤ D.scale i := hD_nf.2.2.1.1
  let H : FinAddSubgroup G :=
    { carrier := (hD_nf.1.image Multiplicative.toAdd).toFinset
      zero_mem' := by simp [D.finitePart.one_mem]
      add_mem' := fun hx hy ↦ by
        simp only [Set.Finite.mem_toFinset, Set.mem_image] at hx hy ⊢
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ⟨a * b, D.finitePart.mul_mem ha hb, toAdd_mul a b⟩
      neg_mem' := fun hx ↦ by
        simp only [Set.Finite.mem_toFinset, Set.mem_image] at hx ⊢
        rcases hx with ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, D.finitePart.inv_mem ha, toAdd_inv a⟩ }
  have hH_mem : ∀ x : G, x ∈ H.carrier ↔ Multiplicative.ofAdd x ∈ D.finitePart := fun x ↦ by
    simp only [H, Set.Finite.mem_toFinset, Set.mem_image]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨Multiplicative.ofAdd x, hx, rfl⟩⟩
  let v : Fin r → G := fun i ↦ Multiplicative.toAdd (D.ambientGen i)
  let L : Fin r → ℕ := fun i ↦ (⌊D.scale i⌋).toNat
  let P_sym : Finset G := H.carrier + symBoxProg v L
  have hD_coe : Multiplicative.toAdd '' D.carrier = (P_sym : Set G) := by
    rw [Group.CosetNilprogression.carrier_def]
    ext y; simp only [Set.mem_image, Set.mem_mul, P_sym, Finset.coe_add, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨h, hh, p, hp, rfl⟩, rfl⟩
      rw [toAdd_mul]
      refine ⟨Multiplicative.toAdd h, Finset.mem_coe.mpr ((hH_mem _).mpr (by simpa using hh)),
        Multiplicative.toAdd p, ?_, rfl⟩
      rw [← toAdd_image_noncommProgression D.ambientGen hscale1]; exact ⟨p, hp, rfl⟩
    · rintro ⟨h, hh, p, hp, rfl⟩
      have hp' : p ∈ Multiplicative.toAdd '' Group.noncommProgression D.ambientGen D.scale := by
        rwa [toAdd_image_noncommProgression D.ambientGen hscale1]
      rcases hp' with ⟨pm, hpm, rfl⟩
      exact ⟨Multiplicative.ofAdd h * pm,
        ⟨Multiplicative.ofAdd h, (hH_mem h).mp (Finset.mem_coe.mp hh), pm, hpm, rfl⟩,
        by simp [toAdd_mul]⟩
  have hPsym_sub : P_sym ⊆ 8 • B := fun y hy ↦ by
    have hmemD : Multiplicative.ofAdd y ∈ D.carrier := by
      have : y ∈ Multiplicative.toAdd '' D.carrier := by rw [hD_coe]; exact hy
      rcases this with ⟨g, hg, rfl⟩; simpa using hg
    rcases hBmul_pow 8 ▸ hP_B8 hmemD with ⟨z, hz, hzy⟩
    exact Multiplicative.ofAdd.injective hzy ▸ hz
  have hPsym_size : (P_sym.card : ℝ) ≤ C_size * (A'.card : ℝ) := by
    have h8 := card_nsmul_symmClosure_le hA''_ne hK₀ hA''_doub 8
    have hA''A' : (A''.card : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast Finset.card_le_card hA''_sub
    have h1 : (P_sym.card : ℝ) ≤ ((8 • B).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hPsym_sub
    exact ((h1.trans h8).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hA''A' (by positivity)))
  let X_G : Finset G := (hX_fin.image Multiplicative.toAdd).toFinset
  have hXG_card : (X_G.card : ℝ) ≤ Ccov := by
    have hnc : X_G.card = X.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        Set.ncard_image_of_injective _ Multiplicative.toAdd.injective]
    rwa [hnc]
  have hA''_cov : A'' ⊆ X_G.biUnion (fun x ↦ A'' ∩ (x +ᵥ P_sym)) := fun y hy ↦ by
    rcases Set.mem_mul.mp (hB_cov ⟨y, hA''_B hy, rfl⟩) with ⟨xm, hxm, dm, hdm, hprod_eq⟩
    refine Finset.mem_biUnion.mpr ⟨Multiplicative.toAdd xm, ?_, Finset.mem_inter.mpr ⟨hy, ?_⟩⟩
    · simp only [X_G, Set.Finite.mem_toFinset, Set.mem_image]; exact ⟨xm, hxm, rfl⟩
    · refine Finset.mem_vadd_finset.mpr ⟨Multiplicative.toAdd dm, ?_, ?_⟩
      · rw [← Finset.mem_coe, ← hD_coe]; exact ⟨dm, hdm, rfl⟩
      · simpa [vadd_eq_add, toAdd_mul] using congrArg Multiplicative.toAdd hprod_eq
  have hXG_ne : X_G.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hA''_ne
    rcases Finset.mem_biUnion.mp (hA''_cov hy₀) with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have hsum_ge : ∑ _x ∈ X_G, ((A''.card : ℝ) / Ccov) ≤
      ∑ x ∈ X_G, ((A'' ∩ (x +ᵥ P_sym)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (X_G.card : ℝ) * ((A''.card : ℝ) / Ccov) ≤ (A''.card : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hCcov), mul_comm (A''.card : ℝ)]
      exact mul_le_mul_of_nonneg_right hXG_card (Nat.cast_nonneg _)
    have h2 : (A''.card : ℝ) ≤ ∑ x ∈ X_G, ((A'' ∩ (x +ᵥ P_sym)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hA''_cov).trans Finset.card_biUnion_le
    exact h1.trans h2
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_le_of_sum_le hXG_ne hsum_ge
  let a : G := x₀ - ∑ i : Fin r, ((L i : ℤ) + 1) • v i
  let N : Fin r → ℕ := fun i ↦ 2 * L i + 1
  have hconv : x₀ +ᵥ P_sym = H.carrier + oneIdxProg a v N :=
    vadd_add_symBoxProg_eq_add_oneIdxProg x₀ H v L
  have hcard_eq : (H.carrier + oneIdxProg a v N).card = P_sym.card := by
    rw [← hconv, card_vadd_finset_eq]
  refine ⟨r, H, a, v, N, hr_le, fun i ↦ by dsimp [N]; omega, ?_, ?_, ?_⟩
  · rw [← hconv]
    have hint_le : ((A'' ∩ (x₀ +ᵥ P_sym)).card : ℝ) ≤ ((A' ∩ (x₀ +ᵥ P_sym)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hA''_sub)
    calc c_occ * (A'.card : ℝ)
        = (c ^ 2 / 8 * (A'.card : ℝ)) / Ccov := by dsimp [c_occ]; ring
      _ ≤ (A''.card : ℝ) / Ccov := div_le_div_of_nonneg_right hA''_card (by positivity)
      _ ≤ ((A' ∩ (x₀ +ᵥ P_sym)).card : ℝ) := hx₀.trans hint_le
  · rwa [hcard_eq]
  · rw [hcard_eq]
    have hvol := card_mul_prod_le_card_add_symBoxProg D hD_nf H hH_mem
    have hrpow : (6 * Cnf) ^ r ≤ C_size :=
      (pow_le_pow_right₀ (by linarith) hr_le).trans (le_max_right _ _)
    exact hvol.trans (mul_le_mul_of_nonneg_right hrpow (Nat.cast_nonneg _))

end AbelianCosetProgression

end Papers.arxiv_1603_03068
