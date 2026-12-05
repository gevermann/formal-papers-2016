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
public import Mathlib.Algebra.Field.ZMod

/-!
# Formalization Notes Counterexamples for Sumsets as Unions of Sumsets of Subsets

This file formalizes explicit counterexamples on `Fin n → ZMod p` for three statement
discrepancies in `ellenberg2017.tex` (`arXiv:1612.01929`, *Discrete Analysis* 2017:14):

1. **Unprefactored exponential upper bounds at small dimensions**:
   * `erratum_sumset_cover_zero_dim_counterexample`: in dimension `n = 0` over `ZMod 2`,
     `S = T = Finset.univ` admits no subsets `S' ⊆ S`, `T' ⊆ T` covering `S + T` with
     `|S'| + |T'| < c ^ 0` for any `c : ℝ`.
   * `erratum_ellenbergGijswijtBound_small_dim_counterexamples`:
     `PaperLib.MvPolynomial.ellenbergGijswijtBound q n` exceeds `c ^ n` for all `c < q` at `n = 0`
     (`3 > 1`), `(q, n) = (2, 1)` (`3 > 2`), and `(q, n) = (3, 3)` (`30 > 27`).
2. **Distinct-triple 3-AP-free subsets in characteristic `2`**:
   * `erratum_cor3_char_two_counterexample`: in `Fin 4 → ZMod 2`, `S = Finset.univ`
     contains no three distinct elements with `x + z = 2 • y` yet satisfies
     `PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 4 < S.card` (`15 < 16`).
   * `erratum_cor3_proof_double_counterexample`: in `Fin 1 → ZMod 2`, `S = Finset.univ` is
     distinct-triple 3-AP-free and `S' = {fun _ ↦ 1} ⊂ S` omits `s = 0`, yet `2 • s ∈ S' + S` and
     `S' + S = S + S`.
3. **Dimension parameter in the symmetric three-set matching bound**:
   * `erratum_question7_dim_three_counterexample`: in `Fin 26 → ZMod 2`, explicit subsets
     `S, T, U` of cardinality `13` have `{(s, t, u) ∈ S × T × U | s + t + u = 0}` forming a
     perfect matching between all three sets, with
     `PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 3 < S.card` (`12 < 13`)
     while `S.card ≤ PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 26`.

## Main declarations

* `erratum_sumset_cover_zero_dim_counterexample`: counterexample to `< c ^ 0` sumset covers
  in `Fin 0 → ZMod 2`.
* `erratum_ellenbergGijswijtBound_small_dim_counterexamples`: small-dimension counterexamples
  to `PaperLib.MvPolynomial.ellenbergGijswijtBound q n ≤ c ^ n` for `c < q` at `n = 0`, `(2, 1)`,
  and `(3, 3)`.
* `erratum_cor3_char_two_counterexample`: characteristic-`2` counterexample in
  `Fin 4 → ZMod 2` to the distinct-triple 3-AP-free cardinality bound `≤ M(𝔽_q^n)`.
* `erratum_cor3_proof_double_counterexample`: characteristic-`2` counterexample in
  `Fin 1 → ZMod 2` to `2 • s ∉ S' + S` and `S' + S ⊂ S + S` for proper subsets `S' ⊂ S`.
* `erratum_question7_dim_three_counterexample`: counterexample in `Fin 26 → ZMod 2` to the
  typographical `M(𝔽_q^3)` bound for symmetric three-set zero-sum perfect matchings.

## Source correspondence

* `ellenberg2017.tex` (`arXiv:1612.01929`), Abstract (line 219) and Introduction display
  (lines 231–234): `erratum_sumset_cover_zero_dim_counterexample`,
  `erratum_ellenbergGijswijtBound_small_dim_counterexamples`.
* `ellenberg2017.tex`, Corollary 3 and proof (lines 256–261):
  `erratum_cor3_char_two_counterexample`, `erratum_cor3_proof_double_counterexample`.
* `ellenberg2017.tex`, Question 7 (lines 332–336):
  `erratum_question7_dim_three_counterexample`.

## Formalization notes

* **Small-dimension exponential bounds (lines 219, 231–234)**: Without the multiplicative prefactor
  `3` (or restricting to sufficiently large `n`), `< c_q ^ n` in the abstract fails at `n = 0` for
  nonempty `S, T`, and `M(𝔽_q^n) ≤ c ^ n` with `c < q` fails at `n = 0`, `(q, n) = (2, 1)`, and
  `(q, n) = (3, 3)`. Including the factor `3`
  (`PaperLib.MvPolynomial.ellenbergGijswijtBound_le_three_mul_pow`) or taking `n` sufficiently large
  (`PaperLib.MvPolynomial.exists_eventually_ellenbergGijswijtBound_lt_pow`) restores the bound.
* **Characteristic `2` in the 3-AP-free corollary (lines 256–261)**: Over `𝔽_2^n`, `2 • y = 0`, so
  every subset has no three distinct elements with `x + z = 2 • y`; at `n = 4`,
  `2 ^ 4 = 16 > 15 = M(𝔽_2^4)`, and `2 • s = 0` can still belong to `S' + S` when `s ∉ S'`.
  Requiring `(2 : F) ≠ 0` (i.e., `ringChar F ≠ 2`) or using non-constant progression freeness
  (`ThreeAPFree`) restores the implication.
* **Dimension typo `M(𝔽_q^3)` vs. `M(𝔽_q^n)` in Question 7 (line 336)**: For `S, T, U ⊆ 𝔽_q^n`
  with `{(s, t, u) ∈ S × T × U | s + t + u = 0}` forming a perfect matching, the bound holds with
  `M(𝔽_q^n)` rather than `M(𝔽_q^3)`, as witnessed at `q = 2`, `n = 26` with cardinality `13 > 12`.
-/

public section

namespace Papers.arxiv_1612_01929

open Finset MvPolynomial
open scoped Pointwise

/-! ### 1. Small-Dimension Counterexamples to Unprefactored Exponential Bounds -/

/-- In dimension `n = 0` over `ZMod 2`, taking `S = T = Finset.univ` yields a nonempty sumset
`S + T`, so no subsets `S' ⊆ S` and `T' ⊆ T` with `(S' + T) ∪ (S + T') = S + T` can satisfy
`(S'.card + T'.card : ℝ) < c ^ 0` for any real constant `c`. -/
theorem erratum_sumset_cover_zero_dim_counterexample :
    let S : Finset (Fin 0 → ZMod 2) := Finset.univ
    let T : Finset (Fin 0 → ZMod 2) := Finset.univ
    ∀ c : ℝ, ¬ ∃ S' ⊆ S, ∃ T' ⊆ T,
      (S'.card + T'.card : ℝ) < c ^ 0 ∧ (S' + T) ∪ (S + T') = S + T := by
  intro S T c ⟨S', _, T', _, hlt, hcov⟩
  have hmem : (0 : Fin 0 → ZMod 2) ∈ (S' + T) ∪ (S + T') := by
    rw [hcov]
    exact Finset.add_mem_add (Finset.mem_univ 0) (Finset.mem_univ 0)
  have hpos : 1 ≤ S'.card + T'.card := by
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_add.mp h1 with ⟨s, hs, _, _, _⟩
      have hc : 0 < S'.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    · rcases Finset.mem_add.mp h2 with ⟨_, _, t, ht, _⟩
      have hc : 0 < T'.card := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  have hge : (1 : ℝ) ≤ (S'.card + T'.card : ℝ) := by exact_mod_cast hpos
  rw [pow_zero] at hlt
  linarith

/-- Small-dimension counterexamples showing that `MvPolynomial.ellenbergGijswijtBound q n` is not
bounded above by `c ^ n` for `c < q` without a constant prefactor or large-`n` restriction:
1. at `n = 0`, `MvPolynomial.ellenbergGijswijtBound q 0 = 3 > 1 = c ^ 0` for all `q : ℕ` and
   `c : ℝ`;
2. at `(q, n) = (2, 1)`, `MvPolynomial.ellenbergGijswijtBound 2 1 = 3 > 2 ^ 1`, refuting `≤ c ^ 1`
   for `c < 2`;
3. at `(q, n) = (3, 3)`, `MvPolynomial.ellenbergGijswijtBound 3 3 = 30 > 3 ^ 3`, refuting
   `≤ c ^ 3` for `c < 3`. -/
theorem erratum_ellenbergGijswijtBound_small_dim_counterexamples :
    (∀ q : ℕ, ∀ c : ℝ, ¬ (ellenbergGijswijtBound q 0 : ℝ) ≤ c ^ 0) ∧
      (2 ^ 1 < ellenbergGijswijtBound 2 1 ∧
        ∀ c : ℝ, c < 2 → ¬ (ellenbergGijswijtBound 2 1 : ℝ) ≤ c ^ 1) ∧
      (3 ^ 3 < ellenbergGijswijtBound 3 3 ∧
        ∀ c : ℝ, c < 3 → ¬ (ellenbergGijswijtBound 3 3 : ℝ) ≤ c ^ 3) := by
  have h21 : ellenbergGijswijtBound 2 1 = 3 := by decide
  have h33 : ellenbergGijswijtBound 3 3 = 30 := by decide
  refine ⟨fun q c hle ↦ ?_, ⟨by omega, fun c hc hle ↦ ?_⟩, ⟨by omega, fun c hc hle ↦ ?_⟩⟩
  · rw [ellenbergGijswijtBound_zero_right, pow_zero] at hle
    norm_num at hle
  · rw [h21, pow_one] at hle
    norm_num at hle
    linarith
  · rw [h33] at hle
    norm_num at hle
    have hpos : 0 < (3 - c) * ((c + 3 / 2) ^ 2 + 27 / 4) :=
      mul_pos (by linarith) (by positivity)
    have hid : (3 - c) * ((c + 3 / 2) ^ 2 + 27 / 4) = 27 - c ^ 3 := by ring
    linarith

/-! ### 2. Characteristic-2 Counterexamples to the 3-AP-Free Sumset Argument -/

private lemma eq_of_add_eq_two_nsmul_zmod_two {n : ℕ} {x y z : Fin n → ZMod 2}
    (h : x + z = 2 • y) : x = z := by
  have h2 : ∀ a b c : ZMod 2, a + c = 2 • b → a = c := by decide
  ext i
  exact h2 (x i) (y i) (z i) (congrFun h i)

/-- Over `ZMod 2` in dimension `n = 4`, the full space `S = Finset.univ` contains no three pairwise
distinct elements `x, y, z` satisfying `x + z = 2 • y`, yet its cardinality `16` strictly exceeds
`MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 4 = 15`. -/
theorem erratum_cor3_char_two_counterexample :
    let S : Finset (Fin 4 → ZMod 2) := Finset.univ
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y) ∧
      ellenbergGijswijtBound (Fintype.card (ZMod 2)) 4 < S.card := by
  intro S
  have hap : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y :=
    fun _ _ _ _ _ _ _ _ hxz heq ↦ hxz (eq_of_add_eq_two_nsmul_zmod_two heq)
  have hb : ellenbergGijswijtBound (Fintype.card (ZMod 2)) 4 = 15 := by
    rw [ZMod.card 2]
    decide
  have hs : S.card = 16 := by simp [S]
  exact ⟨hap, by omega⟩

/-- Over `ZMod 2` in dimension `n = 1`, `S = Finset.univ` has no three pairwise distinct elements in
arithmetic progression, `S' = {fun _ ↦ 1}` is a proper subset of `S`, and `s = 0` lies in `S \ S'`,
yet `2 • s ∈ S' + S` and `S' + S = S + S`. -/
theorem erratum_cor3_proof_double_counterexample :
    let S : Finset (Fin 1 → ZMod 2) := Finset.univ
    let S' : Finset (Fin 1 → ZMod 2) := {fun _ ↦ 1}
    let s : Fin 1 → ZMod 2 := fun _ ↦ 0
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y) ∧
      S' ⊂ S ∧
      s ∈ S \ S' ∧
      2 • s ∈ S' + S ∧
      S' + S = S + S := by
  intro S S' s
  have hap : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y :=
    fun _ _ _ _ _ _ _ _ hxz heq ↦ hxz (eq_of_add_eq_two_nsmul_zmod_two heq)
  have hs_not : s ∉ S' := by
    rw [Finset.mem_singleton]
    intro heq
    have h01 : (0 : ZMod 2) = 1 := congrFun heq 0
    exact absurd h01 (by decide)
  have hs_sdiff : s ∈ S \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs_not⟩
  have hssub : S' ⊂ S :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ S')).mpr ⟨s, Finset.mem_univ s, hs_not⟩
  have h2s : 2 • s ∈ S' + S := by
    have hsum : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ : Fin 1 ↦ (1 : ZMod 2)) =
        2 • (fun _ : Fin 1 ↦ (0 : ZMod 2)) := by
      decide
    change 2 • (fun _ : Fin 1 ↦ (0 : ZMod 2)) ∈ S' + S
    rw [← hsum]
    exact Finset.add_mem_add (Finset.mem_singleton_self _) (Finset.mem_univ _)
  have heq_add : S' + S = S + S := by
    decide
  exact ⟨hap, hssub, hs_sdiff, h2s, heq_add⟩

/-! ### 3. Counterexample to the Fixed-Dimension `M(𝔽_q^3)` Bound for Symmetric Matchings -/

private def matchingLeftVec (i : Fin 13) : Fin 26 → ZMod 2 :=
  Pi.single (Fin.castAdd 13 i) 1

private def matchingRightVec (i : Fin 13) : Fin 26 → ZMod 2 :=
  Pi.single (Fin.natAdd 13 i) 1

private def matchingSumVec (i : Fin 13) : Fin 26 → ZMod 2 :=
  matchingLeftVec i + matchingRightVec i

private lemma castAdd_ne_natAdd_thirteen (i j : Fin 13) :
    Fin.castAdd 13 i ≠ Fin.natAdd 13 j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma matchingLeftVec_castAdd (i m : Fin 13) :
    matchingLeftVec i (Fin.castAdd 13 m) = if m = i then 1 else 0 := by
  simp only [matchingLeftVec, Pi.single_apply, (Fin.castAdd_injective 13 13).eq_iff]

private lemma matchingLeftVec_natAdd (i m : Fin 13) :
    matchingLeftVec i (Fin.natAdd 13 m) = 0 := by
  rw [matchingLeftVec, Pi.single_eq_of_ne (castAdd_ne_natAdd_thirteen i m).symm]

private lemma matchingRightVec_castAdd (j m : Fin 13) :
    matchingRightVec j (Fin.castAdd 13 m) = 0 := by
  rw [matchingRightVec, Pi.single_eq_of_ne (castAdd_ne_natAdd_thirteen m j)]

private lemma matchingRightVec_natAdd (j m : Fin 13) :
    matchingRightVec j (Fin.natAdd 13 m) = if m = j then 1 else 0 := by
  simp only [matchingRightVec, Pi.single_apply, (Fin.natAdd_injective 13 13).eq_iff]

private lemma matchingLeftVec_injective : Function.Injective matchingLeftVec := by
  intro i j hij
  have h := congrFun hij (Fin.castAdd 13 i)
  simp only [matchingLeftVec_castAdd, ↓reduceIte] at h
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  exact absurd h (by decide)

private lemma matchingRightVec_injective : Function.Injective matchingRightVec := by
  intro i j hij
  have h := congrFun hij (Fin.natAdd 13 i)
  simp only [matchingRightVec_natAdd, ↓reduceIte] at h
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  exact absurd h (by decide)

private lemma matchingSumVec_injective : Function.Injective matchingSumVec := by
  intro i j hij
  have h := congrFun hij (Fin.castAdd 13 i)
  simp only [matchingSumVec, Pi.add_apply, matchingLeftVec_castAdd, matchingRightVec_castAdd,
    add_zero, ↓reduceIte] at h
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  exact absurd h (by decide)

private lemma matching_triple_add_eq_zero_iff (i j k : Fin 13) :
    matchingLeftVec i + matchingRightVec j + matchingSumVec k = 0 ↔ i = k ∧ j = k := by
  constructor
  · intro h
    have hi : i = k := by
      have hc := congrFun h (Fin.castAdd 13 i)
      simp only [matchingSumVec, Pi.add_apply, Pi.zero_apply, matchingLeftVec_castAdd,
        matchingRightVec_castAdd, add_zero, ↓reduceIte] at hc
      by_contra hne
      simp only [hne, ↓reduceIte] at hc
      exact absurd hc (by decide)
    have hj : j = k := by
      have hc := congrFun h (Fin.natAdd 13 j)
      simp only [matchingSumVec, Pi.add_apply, Pi.zero_apply, matchingLeftVec_natAdd,
        matchingRightVec_natAdd, zero_add, ↓reduceIte] at hc
      by_contra hne
      simp only [hne, ↓reduceIte] at hc
      exact absurd hc (by decide)
    exact ⟨hi, hj⟩
  · rintro ⟨hik, hjk⟩
    rw [hik, hjk]
    have h2 : ∀ a b : ZMod 2, a + b + (a + b) = 0 := by decide
    ext x
    exact h2 (matchingLeftVec k x) (matchingRightVec k x)

/-- In `Fin 26 → ZMod 2`, the `13`-element subsets `S`, `T`, `U` spanned by disjoint coordinate
blocks `e_i`, `e_{13 + i}`, and `e_i + e_{13 + i}` satisfy the three-set zero-sum perfect-matching
condition, yet `PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 3 < S.card`
(`12 < 13`), while
`S.card ≤ PaperLib.MvPolynomial.ellenbergGijswijtBound (Fintype.card (ZMod 2)) 26`. -/
theorem erratum_question7_dim_three_counterexample :
    let S : Finset (Fin 26 → ZMod 2) :=
      (Finset.univ : Finset (Fin 13)).image fun i ↦ Pi.single (Fin.castAdd 13 i) 1
    let T : Finset (Fin 26 → ZMod 2) :=
      (Finset.univ : Finset (Fin 13)).image fun i ↦ Pi.single (Fin.natAdd 13 i) 1
    let U : Finset (Fin 26 → ZMod 2) :=
      (Finset.univ : Finset (Fin 13)).image fun i ↦
        Pi.single (Fin.castAdd 13 i) 1 + Pi.single (Fin.natAdd 13 i) 1
    (S.card = 13 ∧ T.card = 13 ∧ U.card = 13) ∧
      ((∀ s ∈ S, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
          p.1 ∈ T ∧ p.2 ∈ U ∧ s + p.1 + p.2 = 0) ∧
        (∀ t ∈ T, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
          p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 + t + p.2 = 0) ∧
        (∀ u ∈ U, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 + u = 0)) ∧
      ellenbergGijswijtBound (Fintype.card (ZMod 2)) 3 < S.card ∧
      S.card ≤ ellenbergGijswijtBound (Fintype.card (ZMod 2)) 26 := by
  intro S T U
  have hS_eq : S = Finset.univ.image matchingLeftVec := rfl
  have hT_eq : T = Finset.univ.image matchingRightVec := rfl
  have hU_eq : U = Finset.univ.image matchingSumVec := rfl
  have hScard : S.card = 13 := by
    rw [hS_eq, Finset.card_image_of_injective _ matchingLeftVec_injective, Finset.card_fin]
  have hTcard : T.card = 13 := by
    rw [hT_eq, Finset.card_image_of_injective _ matchingRightVec_injective, Finset.card_fin]
  have hUcard : U.card = 13 := by
    rw [hU_eq, Finset.card_image_of_injective _ matchingSumVec_injective, Finset.card_fin]
  have hmatchS : ∀ s ∈ S, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
      p.1 ∈ T ∧ p.2 ∈ U ∧ s + p.1 + p.2 = 0 := by
    intro s hs
    rw [hS_eq, Finset.mem_image] at hs
    rcases hs with ⟨i, _, rfl⟩
    refine ⟨(matchingRightVec i, matchingSumVec i), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rw [hU_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact (matching_triple_add_eq_zero_iff i i i).mpr ⟨rfl, rfl⟩
    · rintro ⟨t, u⟩ ⟨ht, hu, hsum⟩
      rw [hT_eq, Finset.mem_image] at ht
      rw [hU_eq, Finset.mem_image] at hu
      rcases ht with ⟨j, _, rfl⟩
      rcases hu with ⟨k, _, rfl⟩
      rcases (matching_triple_add_eq_zero_iff i j k).mp hsum with ⟨ rfl, rfl ⟩
      rfl
  have hmatchT : ∀ t ∈ T, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
      p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 + t + p.2 = 0 := by
    intro t ht
    rw [hT_eq, Finset.mem_image] at ht
    rcases ht with ⟨j, _, rfl⟩
    refine ⟨(matchingLeftVec j, matchingSumVec j), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · rw [hU_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · exact (matching_triple_add_eq_zero_iff j j j).mpr ⟨rfl, rfl⟩
    · rintro ⟨s, u⟩ ⟨hs, hu, hsum⟩
      rw [hS_eq, Finset.mem_image] at hs
      rw [hU_eq, Finset.mem_image] at hu
      rcases hs with ⟨i, _, rfl⟩
      rcases hu with ⟨k, _, rfl⟩
      rcases (matching_triple_add_eq_zero_iff i j k).mp hsum with ⟨rfl, hjk⟩
      subst hjk
      rfl
  have hmatchU : ∀ u ∈ U, ∃! p : (Fin 26 → ZMod 2) × (Fin 26 → ZMod 2),
      p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 + u = 0 := by
    intro u hu
    rw [hU_eq, Finset.mem_image] at hu
    rcases hu with ⟨k, _, rfl⟩
    refine ⟨(matchingLeftVec k, matchingRightVec k), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    · rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    · exact (matching_triple_add_eq_zero_iff k k k).mpr ⟨rfl, rfl⟩
    · rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩
      rw [hS_eq, Finset.mem_image] at hs
      rw [hT_eq, Finset.mem_image] at ht
      rcases hs with ⟨i, _, rfl⟩
      rcases ht with ⟨j, _, rfl⟩
      rcases (matching_triple_add_eq_zero_iff i j k).mp hsum with ⟨rfl, rfl⟩
      rfl
  have hb3 : ellenbergGijswijtBound (Fintype.card (ZMod 2)) 3 = 12 := by
    rw [ZMod.card 2]
    decide
  have hoff : ∀ i j : Fin 13, i ≠ j → ∀ k : Fin 13,
      matchingLeftVec i + matchingRightVec j ≠ matchingLeftVec k + matchingRightVec k := by
    intro i j hij k heq
    have hzero : matchingLeftVec i + matchingRightVec j + matchingSumVec k = 0 := by
      rw [heq]
      exact (matching_triple_add_eq_zero_iff k k k).mpr ⟨rfl, rfl⟩
    rcases (matching_triple_add_eq_zero_iff i j k).mp hzero with ⟨rfl, rfl⟩
    exact hij rfl
  have hb26 : Fintype.card (Fin 13) ≤ ellenbergGijswijtBound (Fintype.card (ZMod 2)) 26 :=
    MvPolynomial.card_le_ellenbergGijswijtBound_of_inj_add matchingSumVec_injective hoff
  rw [Fintype.card_fin, ← hScard] at hb26
  exact ⟨⟨hScard, hTcard, hUcard⟩, ⟨hmatchS, hmatchT, hmatchU⟩, by omega, hb26⟩

end Papers.arxiv_1612_01929
