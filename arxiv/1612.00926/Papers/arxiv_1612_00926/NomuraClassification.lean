module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Complex
   Hadamard matrices attached to even orthogonal schemes of class 4", arXiv:1612.00926v1
   (2016-12-03), https://arxiv.org/abs/1612.00926. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.HadamardMatrix.NomuraAlgebra
public import PaperLib.Combinatorics.HadamardMatrix.TypeII
public import Papers.arxiv_1612_00926.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nomura Algebra Classification and Non-Tensor-Product Decomposability

Proves Lemma 6 (symmetry of the Nomura algebra $N(W)$), the connectedness of the off-diagonal
Jones graph via $R_0 \cup R_4$ equivalence classes and two counting claims, and Theorem 2
($N(W) = \mathrm{span}_{\mathbb{C}}\{I, J\}$ and non-equivalence to nontrivial generalized tensor
products) for the complex Hadamard matrices of `arXiv:1612.00926v1` (2016-12-03), Cases (i) and
(ii). All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme Matrix
open scoped BigOperators

/-! ### Section 1: Fiber Partition and Nomura Vector Dot Products -/

section FiberPartition

private noncomputable def relIndex {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y : X) : Fin 5 :=
  Classical.choose (hA.existsUnique_apply_eq_one x y).exists

private lemma relIndex_apply {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y : X) :
    A (relIndex hA x y) x y = 1 :=
  Classical.choose_spec (hA.existsUnique_apply_eq_one x y).exists

private lemma relIndex_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (i : Fin 5) (x y : X) :
    A i x y = 1 ↔ relIndex hA x y = i :=
  ⟨fun hi ↦ (hA.existsUnique_apply_eq_one x y).unique (relIndex_apply hA x y) hi,
   fun hi ↦ hi ▸ relIndex_apply hA x y⟩

private lemma relIndex_eq_zero_iff {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y : X) :
    relIndex hA x y = 0 ↔ x = y := by
  rw [← relIndex_eq_iff hA 0 x y, hA.apply_i₀]
  by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]

private lemma relIndex_symm {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A) (x y : X) :
    relIndex hS.isAssociationScheme x y = relIndex hS.isAssociationScheme y x := by
  symm; rw [← relIndex_eq_iff hS.isAssociationScheme, (hS.isSymm _).apply x y]
  exact relIndex_apply hS.isAssociationScheme x y

private lemma schemeMatrix_apply_relIndex {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (w : Fin 5 → ℂ)
    (x y : X) : schemeMatrix w A x y = w (relIndex hA x y) :=
  schemeMatrix_apply_of_apply_eq_one hA w (relIndex_apply hA x y)

private lemma ne_zero_of_isTypeII_schemeMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) {w : Fin 5 → ℂ}
    (hWT : (schemeMatrix w A).IsTypeII) (j : Fin 5) : w j ≠ 0 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : X, A j x y ≠ 0 := by
    by_contra! h; exact hA.ne_zero j (Matrix.ext fun x y ↦ h x y)
  rw [← schemeMatrix_apply_of_apply_eq_one hA w ((hA.isZeroOneMatrix j x y).resolve_left hxy)]
  exact hWT.apply_ne_zero x y

private lemma card_filter_relIndex_pair {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {i j k : Fin 5} {x y : X} (hk : A k x y = 1)
    [DecidablePred fun z : X ↦
      relIndex hS.isAssociationScheme x z = i ∧ relIndex hS.isAssociationScheme z y = j] :
    ((Finset.univ.filter fun z : X ↦ relIndex hS.isAssociationScheme x z = i ∧
        relIndex hS.isAssociationScheme z y = j).card : ℂ) = sympTraceIntRational q m i j k := by
  classical
  have hfilt : (Finset.univ.filter fun z : X ↦
      relIndex hS.isAssociationScheme x z = i ∧ relIndex hS.isAssociationScheme z y = j) =
      Finset.univ.filter fun z : X ↦ A i x z = 1 ∧ A j z y = 1 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      relIndex_eq_iff hS.isAssociationScheme]
  rw [hfilt]; exact card_filter_eq_sympTraceIntRational hS hE hq hm hP hk

/-- Dot product of a Nomura vector `Y_{b,c}` with itself for `A i b c = 1` expressed via
the rational intersection numbers `sympTraceIntRational`. -/
theorem dotProduct_nomuraVector_self_eq_sympTraceIntRational
    {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) (w : Fin 5 → ℂ)
    {i : Fin 5} {b c : X} (hi : A i b c = 1) :
    dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
      ∑ j : Fin 5, ∑ k : Fin 5, sympTraceIntRational q m j k i * (w j ^ 2 / w k ^ 2) := by
  classical
  let hA := hS.isAssociationScheme
  have hdot :
      dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
        ∑ x : X, w (relIndex hA b x) ^ 2 / w (relIndex hA x c) ^ 2 := by
    simp only [dotProduct, Matrix.nomuraVector_apply, schemeMatrix_apply_relIndex hA w]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [relIndex_symm hS x b]; ring
  rw [hdot, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin 5 × Fin 5)))
    (g := fun x : X ↦ (relIndex hA b x, relIndex hA x c))
    (f := fun x : X ↦ w (relIndex hA b x) ^ 2 / w (relIndex hA x c) ^ 2)
    (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (∑ x ∈ Finset.univ with (relIndex hA b x, relIndex hA x c) = (j, k),
      w (relIndex hA b x) ^ 2 / w (relIndex hA x c) ^ 2) =
      ∑ _x ∈ Finset.univ.filter (fun x : X ↦ relIndex hA b x = j ∧ relIndex hA x c = k),
        w j ^ 2 / w k ^ 2 := by
    rw [show (Finset.univ.filter fun x : X ↦ (relIndex hA b x, relIndex hA x c) = (j, k)) =
        Finset.univ.filter fun x : X ↦ relIndex hA b x = j ∧ relIndex hA x c = k by
      ext x; simp [Prod.ext_iff]]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hj, hk⟩ := (Finset.mem_filter.mp hx).2; rw [hj, hk]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, card_filter_relIndex_pair hS hE hq hm hP hi]

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma fin5_mem_one_two_three {i : Fin 5} (h0 : i ≠ 0) (h4 : i ≠ 4) :
    i ∈ ({1, 2, 3} : Finset (Fin 5)) := by
  fin_cases i <;> simp_all

private lemma sum_fin5_lt_eq (f : Fin 5 → Fin 5 → ℂ) :
    (∑ j : Fin 5, ∑ k : Fin 5 with j < k, f j k) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4 := by
  simp [Fin.sum_univ_five, Finset.sum_filter]; ring

private lemma sum_fin5_symm_ratio (p : Fin 5 → Fin 5 → ℂ) (hp : ∀ j k, p j k = p k j)
    {w : Fin 5 → ℂ} (hw : ∀ j, w j ≠ 0) :
    ∑ j : Fin 5, ∑ k : Fin 5, p j k * (w j ^ 2 / w k ^ 2) =
      (∑ j : Fin 5, ∑ k : Fin 5 with j < k, p j k * (Matrix.pairRatioSum w j k ^ 2 - 2)) +
        ∑ j : Fin 5, p j j := by
  rw [sum_fin5_lt_eq]; simp only [Fin.sum_univ_five, Fin.isValue, Matrix.pairRatioSum_apply]
  rw [hp 1 0, hp 2 0, hp 3 0, hp 4 0, hp 2 1, hp 3 1, hp 4 1, hp 3 2, hp 4 2, hp 4 3]
  field_simp [hw 0, hw 1, hw 2, hw 3, hw 4]; ring

/-- Dot product of a Nomura vector `Y_{b,c}` with itself rewritten via `pairRatioSum w j k`. -/
theorem dotProduct_nomuraVector_self_eq_pairRatioSum {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw : ∀ j, w j ≠ 0) {i : Fin 5} {b c : X} (hi : A i b c = 1) :
    dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
      (∑ j : Fin 5, ∑ k : Fin 5 with j < k,
        sympTraceIntRational q m j k i * (Matrix.pairRatioSum w j k ^ 2 - 2)) +
        ∑ j : Fin 5, sympTraceIntRational q m j j i := by
  rw [dotProduct_nomuraVector_self_eq_sympTraceIntRational hS hE hq hm hP w hi]
  exact sum_fin5_symm_ratio (fun j k ↦ sympTraceIntRational q m j k i)
    (fun j k ↦ sympTraceIntRational_comm q m j k i) hw

end FiberPartition

/-! ### Section 2: Symmetry of the Nomura Algebra -/

section Lemma6

private lemma pow_2m1_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * (q : ℂ) ^ (2 * m - 2) := by
  rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]

private lemma pow_2m_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
  rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]

private lemma pow_4m2_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (4 * m - 2) = (q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * m - 2)) ^ 2 := by
  rw [show 4 * m - 2 = (2 * m - 1) * 2 by omega, pow_mul, pow_2m1_eq hm]; ring

private lemma sympTrace_pp_pos_real {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    let qr : ℝ := q; let sr : ℝ := qr ^ (2 * m - 2)
    0 < qr ^ 5 * sr ^ 3 + 2 * qr ^ 5 * sr ^ 2 + qr ^ 5 * sr - 20 * qr ^ 4 * sr ^ 2 -
      4 * qr ^ 4 * sr + 28 * qr ^ 3 * sr ^ 2 + 12 * qr ^ 3 * sr - 4 * qr ^ 3 +
      16 * qr ^ 2 - 32 * qr * sr - 32 * qr + 32 := by
  intro qr sr
  have hq4 : (4 : ℝ) ≤ qr := Nat.cast_le.mpr hq
  have hs16 : (16 : ℝ) ≤ sr := pow_two_mul_sub_two_ge hq hm
  let u : ℝ := qr - 4; let v : ℝ := sr - 16
  have hu : 0 ≤ u := sub_nonneg.mpr hq4; have hv : 0 ≤ v := sub_nonneg.mpr hs16
  have hpp :
      qr ^ 5 * sr ^ 3 + 2 * qr ^ 5 * sr ^ 2 + qr ^ 5 * sr - 20 * qr ^ 4 * sr ^ 2 -
        4 * qr ^ 4 * sr + 28 * qr ^ 3 * sr ^ 2 + 12 * qr ^ 3 * sr - 4 * qr ^ 3 +
        16 * qr ^ 2 - 32 * qr * sr - 32 * qr + 32 =
      u ^ 5 * v ^ 3 + 50 * u ^ 5 * v ^ 2 + 833 * u ^ 5 * v + 4624 * u ^ 5 +
      20 * u ^ 4 * v ^ 3 + 980 * u ^ 4 * v ^ 2 + 16016 * u ^ 4 * v + 87296 * u ^ 4 +
      160 * u ^ 3 * v ^ 3 + 7708 * u ^ 3 * v ^ 2 + 123884 * u ^ 3 * v + 664252 * u ^ 3 +
      640 * u ^ 2 * v ^ 3 + 30416 * u ^ 2 * v ^ 2 + 482192 * u ^ 2 * v + 2549984 * u ^ 2 +
      1280 * u * v ^ 3 + 60224 * u * v ^ 2 + 944928 * u * v + 4944288 * u +
      1024 * v ^ 3 + 47872 * v ^ 2 + 746112 * v + 3876768 := by dsimp [u, v]; ring
  rw [hpp]; positivity

private lemma sympTrace_denoms_ne_zero {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    (q : ℂ) ≠ 0 ∧ s ≠ 0 ∧ (q : ℂ) - 2 ≠ 0 ∧ (q : ℂ) * s - 1 ≠ 0 ∧
      (q : ℂ) * s + (q : ℂ) - 2 ≠ 0 ∧ (q : ℂ) ^ 2 * s - 1 ≠ 0 ∧
      (q : ℂ) ^ 2 * s - 4 ≠ 0 ∧
      (q : ℂ) ^ 5 * s ^ 3 + 2 * (q : ℂ) ^ 5 * s ^ 2 + (q : ℂ) ^ 5 * s -
        20 * (q : ℂ) ^ 4 * s ^ 2 - 4 * (q : ℂ) ^ 4 * s + 28 * (q : ℂ) ^ 3 * s ^ 2 +
        12 * (q : ℂ) ^ 3 * s - 4 * (q : ℂ) ^ 3 + 16 * (q : ℂ) ^ 2 -
        32 * (q : ℂ) * s - 32 * (q : ℂ) + 32 ≠ 0 := by
  intro s
  let qr : ℝ := q; let sr : ℝ := qr ^ (2 * m - 2)
  have hq4 : (4 : ℝ) ≤ qr := Nat.cast_le.mpr hq
  have hs16 : (16 : ℝ) ≤ sr := pow_two_mul_sub_two_ge hq hm
  have hnz : ∀ (r : ℝ) {x : ℂ}, x = (r : ℂ) → 0 < r → x ≠ 0 :=
    fun r x hx hr ↦ hx ▸ Complex.ofReal_ne_zero.mpr hr.ne'
  have hq0 : (q : ℂ) ≠ 0 := hnz qr (by push_cast [qr]; ring) (by linarith)
  have hpp := sympTrace_pp_pos_real hq hm; dsimp only at hpp
  refine ⟨hq0, pow_ne_zero _ hq0, hnz (qr - 2) (by push_cast [qr]; ring) (by linarith),
    hnz (qr * sr - 1) (by push_cast [s, qr, sr]; ring) (by nlinarith),
    hnz (qr * sr + qr - 2) (by push_cast [s, qr, sr]; ring) (by nlinarith),
    hnz (qr ^ 2 * sr - 1) (by push_cast [s, qr, sr]; ring) (by nlinarith),
    hnz (qr ^ 2 * sr - 4) (by push_cast [s, qr, sr]; ring) (by nlinarith), ?_⟩
  convert Complex.ofReal_ne_zero.mpr hpp.ne' using 1; push_cast [s]; ring

private lemma caseOne_w2_ne_zero {q m : ℕ} {w : Fin 5 → ℂ}
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0) :
    w 2 ≠ 0 := fun h0 ↦ by rw [h0] at hw2; norm_num at hw2

private lemma caseOne_w_ne_zero {q m : ℕ} {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (j : Fin 5) : w j ≠ 0 := by
  fin_cases j <;> simp [hw0, hw1, hw3, hw4, caseOne_w2_ne_zero hw2]

private lemma caseOne_pairRatioSum {q m : ℕ} {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0) :
    Matrix.pairRatioSum w 0 1 = 2 ∧ Matrix.pairRatioSum w 0 2 = paramA12 q m ∧
    Matrix.pairRatioSum w 0 3 = 2 ∧ Matrix.pairRatioSum w 0 4 = 2 ∧
    Matrix.pairRatioSum w 1 2 = paramA12 q m ∧ Matrix.pairRatioSum w 1 3 = 2 ∧
    Matrix.pairRatioSum w 1 4 = 2 ∧ Matrix.pairRatioSum w 2 3 = paramA12 q m ∧
    Matrix.pairRatioSum w 2 4 = paramA12 q m ∧ Matrix.pairRatioSum w 3 4 = 2 := by
  have ha12 : 1 / w 2 + w 2 / 1 = paramA12 q m := by
    rw [paramA12_def, neg_div]; field_simp [caseOne_w2_ne_zero hw2]; linear_combination hw2
  simp only [Matrix.pairRatioSum_apply, hw0, hw1, hw3, hw4]
  refine ⟨by norm_num, ha12, by norm_num, by norm_num, ha12, by norm_num, by norm_num,
    ?_, ?_, by norm_num⟩ <;> [rw [add_comm]; rw [add_comm]] <;> exact ha12

/-- Self-dot-product of `W.nomuraVector b c` in Case (i) for `b ≠ c` (`A i b c = 1`, `i ≠ 0`). -/
theorem lemma6_dotProduct_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    {i : Fin 5} (hi0 : i ≠ 0) {b c : X} (hi : A i b c = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
      ((q : ℂ) ^ 2 * s - 4) * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) := by
  dsimp only
  obtain ⟨hq0, hs0, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw := caseOne_w_ne_zero hw0 hw1 hw3 hw4 hw2
  have ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ :=
    caseOne_pairRatioSum hw0 hw1 hw3 hw4 hw2
  rw [dotProduct_nomuraVector_self_eq_pairRatioSum hS hE hq hm hP hw hi, sum_fin5_lt_eq,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  simp only [Fin.sum_univ_five]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi0
  all_goals
    simp only [sympTraceIntRational_eq_s hm, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, paramA12_def, pow_2m_eq hm,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; generalize (q : ℂ) ^ (2 * m - 2) = s' at hs0 ⊢; field_simp [hq0, hs0]; ring

/-- Non-vanishing of `dotProduct (W.nomuraVector b c) (W.nomuraVector b c)` for `b ≠ c` in
Case (i). -/
theorem lemma6_dotProduct_ne_zero_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    {b c : X} (hbc : b ≠ c) :
    dotProduct ((schemeMatrix w A).nomuraVector b c)
      ((schemeMatrix w A).nomuraVector b c) ≠ 0 := by
  let hA := hS.isAssociationScheme
  have hi0 : relIndex hA b c ≠ 0 := fun h ↦ hbc ((relIndex_eq_zero_iff hA b c).mp h)
  rw [lemma6_dotProduct_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hi0 (relIndex_apply hA b c)]
  obtain ⟨hq0, hs0, -, -, -, hq2s1, hq2s4, -⟩ := sympTrace_denoms_ne_zero hq hm
  exact div_ne_zero (mul_ne_zero hq2s4 hq2s1) (mul_ne_zero (pow_ne_zero 2 hq0) hs0)

/-- Symmetry of the Nomura algebra `N(W)` in Case (i). -/
theorem lemma6_nomuraSubalgebra_isSymm_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hWT : (schemeMatrix w A).IsTypeII) :
    ∀ M ∈ (schemeMatrix w A).nomuraSubalgebra, M.IsSymm :=
  hWT.isSymm_of_dotProduct_nomuraVector_ne_zero fun _ _ hbc ↦
    lemma6_dotProduct_ne_zero_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hbc

private lemma caseTwo_w1_sq {q m : ℕ} {w : Fin 5 → ℂ} (hw0 : w 0 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) : w 1 ^ 2 = paramA01 q m * w 1 - 1 := by
  rw [Matrix.pairRatioSum_apply, hw0] at ha01
  have h1 : (1 / w 1 + w 1 / 1) * w 1 = paramA01 q m * w 1 := by rw [ha01]
  field_simp [hw1] at h1; linear_combination h1

private lemma caseTwo_w1_quad {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 ≠ 0) (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    ((q : ℂ) * s + (q : ℂ) - 2) * ((q : ℂ) * s) * w 1 ^ 2 -
      2 * ((q : ℂ) ^ 2 * s ^ 2 - ((q : ℂ) + 2) * ((q : ℂ) * s) + 2) * w 1 +
      ((q : ℂ) * s + (q : ℂ) - 2) * ((q : ℂ) * s) = 0 := by
  dsimp only
  obtain ⟨hq0, hs0, -, -, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw1_sq := caseTwo_w1_sq hw0 hw1 ha01
  rw [paramA01_def, pow_2m1_eq hm, pow_4m2_eq hm] at hw1_sq; rw [hw1_sq]
  generalize (q : ℂ) ^ (2 * m - 2) = s at hs0 hqsq2 ⊢
  generalize (q : ℂ) * s + (q : ℂ) - 2 = d at hqsq2 ⊢
  field_simp [hq0, hs0, hqsq2]; ring

private lemma caseTwo_w2_sq {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 ≠ 0) (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m)
    (hw2 : w 2 = paramW2 q m (w 1)) : w 2 ^ 2 = paramA02 q m * w 2 - 1 := by
  obtain ⟨hq0, hs0, -, hqs1, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hquad := caseTwo_w1_quad hq hm hw0 hw1 ha01; dsimp only at hquad
  rw [hw2, paramW2_def, paramA02_def, pow_2m1_eq hm, pow_2m_eq hm]
  generalize (q : ℂ) ^ (2 * m - 2) = s at hs0 hqs1 hqsq2 hquad ⊢
  generalize hqs1_eq : (q : ℂ) * s - 1 = d₁ at hqs1 ⊢
  generalize hd_eq : (q : ℂ) * s + (q : ℂ) - 2 = d at hqsq2 hquad ⊢
  apply sub_eq_zero.mp; field_simp [hq0, hs0, hqs1, hqsq2]
  rw [← hd_eq] at hquad ⊢; rw [← hqs1_eq]
  linear_combination ((q : ℂ) * s * ((q : ℂ) - 1) ^ 2) * hquad

private lemma caseTwo_w2_ne_zero {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 ≠ 0) (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m)
    (hw2 : w 2 = paramW2 q m (w 1)) : w 2 ≠ 0 := fun h0 ↦ by
  have hsq := caseTwo_w2_sq hq hm hw0 hw1 ha01 hw2; rw [h0] at hsq; norm_num at hsq

private lemma caseTwo_w_ne_zero {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (j : Fin 5) : w j ≠ 0 := by
  have hw2_ne := caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2
  fin_cases j <;> simp [hw0, hw1, hw2_ne, hw3, hw4]

private lemma caseTwo_pairRatioSum_one_two {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 ≠ 0) (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m)
    (hw2 : w 2 = paramW2 q m (w 1)) : Matrix.pairRatioSum w 1 2 = paramA12 q m := by
  obtain ⟨hq0, hs0, -, hqs1, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw2_ne := caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2
  have hquad := caseTwo_w1_quad hq hm hw0 hw1 ha01; dsimp only at hquad
  rw [Matrix.pairRatioSum_apply]
  suffices hnum : w 1 ^ 2 + w 2 ^ 2 - paramA12 q m * w 1 * w 2 = 0 by
    field_simp [hw1, hw2_ne]; linear_combination hnum
  rw [hw2, paramW2_def, paramA12_def, pow_2m1_eq hm, pow_2m_eq hm]
  generalize (q : ℂ) ^ (2 * m - 2) = s at hs0 hqs1 hqsq2 hquad ⊢
  generalize hqs1_eq : (q : ℂ) * s - 1 = d₁ at hqs1 ⊢
  generalize hd_eq : (q : ℂ) * s + (q : ℂ) - 2 = d at hqsq2 hquad ⊢
  field_simp [hq0, hs0, hqs1]; rw [← hd_eq] at hquad; rw [← hqs1_eq]
  linear_combination ((q : ℂ) * s + (q : ℂ) - 2) * hquad

private lemma caseTwo_pairRatioSum {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1)) :
    Matrix.pairRatioSum w 0 1 = paramA01 q m ∧ Matrix.pairRatioSum w 0 2 = paramA02 q m ∧
    Matrix.pairRatioSum w 0 3 = 2 ∧ Matrix.pairRatioSum w 0 4 = 2 ∧
    Matrix.pairRatioSum w 1 2 = paramA12 q m ∧ Matrix.pairRatioSum w 1 3 = paramA01 q m ∧
    Matrix.pairRatioSum w 1 4 = paramA01 q m ∧ Matrix.pairRatioSum w 2 3 = paramA02 q m ∧
    Matrix.pairRatioSum w 2 4 = paramA02 q m ∧ Matrix.pairRatioSum w 3 4 = 2 := by
  have hw2_ne := caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2
  have ha02 : 1 / w 2 + w 2 / 1 = paramA02 q m := by
    field_simp [hw2_ne]; linear_combination caseTwo_w2_sq hq hm hw0 hw1 ha01 hw2
  have ha12 := caseTwo_pairRatioSum_one_two hq hm hw0 hw1 ha01 hw2
  refine ⟨ha01, ?_, ?_, ?_, ha12, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.pairRatioSum_apply, hw0, hw3, hw4] at ha01 ⊢
  exacts [ha02, by norm_num, by norm_num, by rwa [add_comm], by rwa [add_comm],
    by rwa [add_comm] at ha02, by rwa [add_comm] at ha02, by norm_num]

/-- Self-dot-product of `W.nomuraVector b c` in Case (ii) when `A 4 b c = 1`. -/
theorem lemma6_dotProduct_of_caseTwo_four {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    {b c : X} (hi : A 4 b c = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
      ((q : ℂ) ^ 2 * s - 4) * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) := by
  dsimp only
  obtain ⟨hq0, hs0, -, -, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw := caseTwo_w_ne_zero hq hm hw0 hw3 hw4 hw1 ha01 hw2
  have ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ :=
    caseTwo_pairRatioSum hq hm hw0 hw3 hw4 hw1 ha01 hw2
  rw [dotProduct_nomuraVector_self_eq_pairRatioSum hS hE hq hm hP hw hi, sum_fin5_lt_eq,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  simp only [Fin.sum_univ_five, sympTraceIntRational_eq_s hm, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, paramA01_def, paramA02_def, paramA12_def,
    pow_2m1_eq hm, pow_2m_eq hm, pow_4m2_eq hm,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; generalize (q : ℂ) ^ (2 * m - 2) = s' at hs0 hqsq2 ⊢
  generalize (q : ℂ) * s' + (q : ℂ) - 2 = d at hqsq2 ⊢; field_simp [hq0, hs0, hqsq2]; ring

/-- Self-dot-product of `W.nomuraVector b c` in Case (ii) when `A i b c = 1` for
`i ∈ {1, 2, 3}`. -/
theorem lemma6_dotProduct_of_caseTwo_of_mem {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    {i : Fin 5} (hi_mem : i ∈ ({1, 2, 3} : Finset (Fin 5))) {b c : X} (hi : A i b c = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    let pp : ℂ :=
      (q : ℂ) ^ 5 * s ^ 3 + 2 * (q : ℂ) ^ 5 * s ^ 2 + (q : ℂ) ^ 5 * s -
        20 * (q : ℂ) ^ 4 * s ^ 2 - 4 * (q : ℂ) ^ 4 * s + 28 * (q : ℂ) ^ 3 * s ^ 2 +
        12 * (q : ℂ) ^ 3 * s - 4 * (q : ℂ) ^ 3 + 16 * (q : ℂ) ^ 2 -
        32 * (q : ℂ) * s - 32 * (q : ℂ) + 32
    dotProduct ((schemeMatrix w A).nomuraVector b c) ((schemeMatrix w A).nomuraVector b c) =
      ((q : ℂ) ^ 2 * s - 1) * pp / ((q : ℂ) ^ 3 * s * ((q : ℂ) * s + (q : ℂ) - 2) ^ 2) := by
  dsimp only
  obtain ⟨hq0, hs0, -, -, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw := caseTwo_w_ne_zero hq hm hw0 hw3 hw4 hw1 ha01 hw2
  have ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ :=
    caseTwo_pairRatioSum hq hm hw0 hw3 hw4 hw1 ha01 hw2
  rw [dotProduct_nomuraVector_self_eq_pairRatioSum hS hE hq hm hP hw hi, sum_fin5_lt_eq,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  simp only [Fin.sum_univ_five]
  rcases (by simpa using hi_mem : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
    · simp only [sympTraceIntRational_eq_s hm, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, paramA01_def, paramA02_def, paramA12_def,
        pow_2m1_eq hm, pow_2m_eq hm, pow_4m2_eq hm, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      norm_num; generalize (q : ℂ) ^ (2 * m - 2) = s' at hs0 hqsq2 ⊢
      generalize hd_eq : (q : ℂ) * s' + (q : ℂ) - 2 = d at hqsq2 ⊢
      field_simp [hq0, hs0, hqsq2]; rw [← hd_eq]; ring

/-- Non-vanishing of `dotProduct (W.nomuraVector b c) (W.nomuraVector b c)` for `b ≠ c` in
Case (ii). -/
theorem lemma6_dotProduct_ne_zero_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    {b c : X} (hbc : b ≠ c) :
    dotProduct ((schemeMatrix w A).nomuraVector b c)
      ((schemeMatrix w A).nomuraVector b c) ≠ 0 := by
  let hA := hS.isAssociationScheme
  have hi0 : relIndex hA b c ≠ 0 := fun h ↦ hbc ((relIndex_eq_zero_iff hA b c).mp h)
  obtain ⟨hq0, hs0, -, -, hqsq2, hq2s1, hq2s4, hpp⟩ := sympTrace_denoms_ne_zero hq hm
  have hrel := relIndex_apply hA b c
  by_cases hi4 : relIndex hA b c = 4
  · rw [hi4] at hrel
    rw [lemma6_dotProduct_of_caseTwo_four hS hE hq hm hP hw0 hw3 hw4 hw1 ha01 hw2 hrel]
    exact div_ne_zero (mul_ne_zero hq2s4 hq2s1) (mul_ne_zero (pow_ne_zero 2 hq0) hs0)
  · rw [lemma6_dotProduct_of_caseTwo_of_mem hS hE hq hm hP hw0 hw3 hw4 hw1 ha01 hw2
        (fin5_mem_one_two_three hi0 hi4) hrel]
    exact div_ne_zero (mul_ne_zero hq2s1 hpp)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hq0) hs0) (pow_ne_zero 2 hqsq2))

/-- Symmetry of the Nomura algebra `N(W)` in Case (ii). -/
theorem lemma6_nomuraSubalgebra_isSymm_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hWT : (schemeMatrix w A).IsTypeII) :
    ∀ M ∈ (schemeMatrix w A).nomuraSubalgebra, M.IsSymm :=
  hWT.isSymm_of_dotProduct_nomuraVector_ne_zero fun _ _ hbc ↦
    lemma6_dotProduct_ne_zero_of_caseTwo hS hE hq hm hP hw0 hw3 hw4
      (ne_zero_of_isTypeII_schemeMatrix hS.isAssociationScheme hWT 1) ha01 hw2 hbc

end Lemma6

/-! ### Section 3: The $R_0 \cup R_4$ Equivalence Relation and First Claim -/

section FirstClaim

private lemma symm_apply_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    {i : Fin 5} {a b : X} (h : A i a b = 1) : A i b a = 1 := by
  have heq : (A i)ᵀ = A i := (hS.isSymm i).eq; rwa [← heq, Matrix.transpose_apply]

/-- The union relation $R_0 \cup R_4$ on vertex pairs `(x, y)`. -/
def r04Rel {X : Type*} (A : Fin 5 → Matrix X X ℂ) (x y : X) : Prop :=
  A 0 x y = 1 ∨ A 4 x y = 1

/-- Definitional unfolding of `r04Rel`. -/
theorem r04Rel_def {X : Type*} (A : Fin 5 → Matrix X X ℂ) :
    r04Rel A = fun x y ↦ A 0 x y = 1 ∨ A 4 x y = 1 := by rfl

/-- Characterization of `r04Rel`. -/
@[simp, grind =]
theorem r04Rel_iff {X : Type*} (A : Fin 5 → Matrix X X ℂ) (x y : X) :
    r04Rel A x y ↔ A 0 x y = 1 ∨ A 4 x y = 1 := Iff.rfl

/-- Under `sympTraceEigenmatrix q m` ($q \ge 4$, $m \ge 2$), `r04Rel A` is an equivalence
relation on `X`. -/
theorem r04Rel_equivalence {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) :
    Equivalence (r04Rel A) where
  refl x := by
    rw [r04Rel_iff, hS.isAssociationScheme.apply_i₀, Matrix.one_apply_eq]; exact Or.inl rfl
  symm {x y} h := by
    rw [r04Rel_iff] at h ⊢
    rcases h with h0 | h4 <;> [left; right] <;> exact symm_apply_eq_one hS ‹_›
  trans {x y z} hxy hyz := by
    classical
    rw [r04Rel_iff] at hxy hyz ⊢
    rcases hxy with hx0 | hx4
    · rw [(relIndex_eq_zero_iff hS.isAssociationScheme x y).mp
        ((relIndex_eq_iff _ 0 x y).mp hx0)]; exact hyz
    rcases hyz with hy0 | hy4
    · rw [← (relIndex_eq_zero_iff hS.isAssociationScheme y z).mp
        ((relIndex_eq_iff _ 0 y z).mp hy0)]; exact Or.inr hx4
    let hA := hS.isAssociationScheme; have hk := relIndex_apply hA x z
    have hne : ((Finset.univ.filter fun u : X ↦ A 4 x u = 1 ∧ A 4 u z = 1).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hy4⟩⟩).ne'
    rw [card_filter_eq_sympTraceIntRational hS hE hq hm hP hk] at hne
    rcases fin5_cases (relIndex hA x z) with hk0 | hk1 | hk2 | hk3 | hk4
    · exact Or.inl (hk0 ▸ hk)
    · rw [hk1, sympTraceIntRational_def] at hne; norm_num at hne
    · rw [hk2, sympTraceIntRational_def] at hne; norm_num at hne
    · rw [hk3, sympTraceIntRational_def] at hne; norm_num at hne
    · exact Or.inr (hk4 ▸ hk)

private lemma sympTraceIntRational_four_ne_zero_imp {q m : ℕ} {i j : Fin 5}
    (h : sympTraceIntRational q m i j 4 ≠ 0) :
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 4) ∨
      (i = 3 ∧ j = 3) ∨ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) := by
  rw [sympTraceIntRational_def] at h; fin_cases i <;> fin_cases j <;> simp_all

private lemma relIndex_pair_of_four {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {a b : X} (hab : A 4 a b = 1) (u : X) :
    let i := relIndex hS.isAssociationScheme a u; let j := relIndex hS.isAssociationScheme b u
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 4) ∨
      (i = 3 ∧ j = 3) ∨ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) := by
  classical
  let hA := hS.isAssociationScheme
  have hau : A (relIndex hA a u) a u = 1 := relIndex_apply hA a u
  have hub : A (relIndex hA b u) u b = 1 :=
    (relIndex_symm hS u b) ▸ relIndex_apply hA u b
  have hpos : 0 < (Finset.univ.filter fun v : X ↦
      A (relIndex hA a u) a v = 1 ∧ A (relIndex hA b u) v b = 1).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, hub⟩⟩
  have hne : ((Finset.univ.filter fun v : X ↦
      A (relIndex hA a u) a v = 1 ∧ A (relIndex hA b u) v b = 1).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  rw [card_filter_eq_sympTraceIntRational hS hE hq hm hP hab] at hne
  exact sympTraceIntRational_four_ne_zero_imp hne

private def firstClaimTriples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  {(0, 4, 4), (4, 0, 4), (4, 4, 0), (4, 4, 4), (3, 3, 3),
   (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2)}

private lemma mem_firstClaimTriples_fin5 (i j k : Fin 5)
    (h1 : (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 4) ∨
      (i = 3 ∧ j = 3) ∨ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)))
    (h2 : (j = 0 ∧ k = 4) ∨ (j = 4 ∧ k = 0) ∨ (j = 4 ∧ k = 4) ∨
      (j = 3 ∧ k = 3) ∨ ((j = 1 ∨ j = 2) ∧ (k = 1 ∨ k = 2)))
    (h3 : (k = 0 ∧ i = 4) ∨ (k = 4 ∧ i = 0) ∨ (k = 4 ∧ i = 4) ∨
      (k = 3 ∧ i = 3) ∨ ((k = 1 ∨ k = 2) ∧ (i = 1 ∨ i = 2))) :
    (i, j, k) ∈ firstClaimTriples := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases h2 with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl | rfl⟩ <;>
    simp_all [firstClaimTriples]

private lemma mem_firstClaimTriples {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) (u : X) :
    (relIndex hS.isAssociationScheme x u, relIndex hS.isAssociationScheme y u,
      relIndex hS.isAssociationScheme z u) ∈ firstClaimTriples :=
  mem_firstClaimTriples_fin5 _ _ _ (relIndex_pair_of_four hS hE hq hm hP hxy u)
    (relIndex_pair_of_four hS hE hq hm hP hyz u) (relIndex_pair_of_four hS hE hq hm hP hzx u)

private noncomputable def tripleCount {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y z : X)
    (i j k : Fin 5) : ℂ :=
  ((Finset.univ.filter fun u : X ↦
    relIndex hA x u = i ∧ relIndex hA y u = j ∧ relIndex hA z u = k).card : ℂ)

private lemma tripleCount_swap_fst {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y z : X)
    (i j k : Fin 5) : tripleCount hA y x z j i k = tripleCount hA x y z i j k := by
  simp only [tripleCount]; congr 2; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma tripleCount_rot {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) (x y z : X)
    (i j k : Fin 5) : tripleCount hA z x y k i j = tripleCount hA x y z i j k := by
  simp only [tripleCount]; congr 2; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma card_triple_singleton {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    {a b c : X} (hab : A 4 b a = 1) (hac : A 4 c a = 1) :
    tripleCount hS.isAssociationScheme a b c 0 4 4 = 1 := by
  let hA := hS.isAssociationScheme
  have hfilt : (Finset.univ.filter fun u : X ↦
      relIndex hA a u = 0 ∧ relIndex hA b u = 4 ∧ relIndex hA c u = 4) = {a} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      relIndex_eq_zero_iff hA]
    refine ⟨fun h ↦ h.1.symm, fun hua ↦ by
      rw [hua]; exact ⟨rfl, (relIndex_eq_iff hA 4 b a).mp hab, (relIndex_eq_iff hA 4 c a).mp hac⟩⟩
  simp [tripleCount, hfilt]

private lemma card_triple_four_four_four {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) :
    tripleCount hS.isAssociationScheme x y z 4 4 4 = (q : ℂ) - 4 := by
  let hA := hS.isAssociationScheme
  let S4 := Finset.univ.filter fun u : X ↦
    relIndex hA x u = 4 ∧ relIndex hA y u = 4 ∧ relIndex hA z u = 4
  let P44 := Finset.univ.filter fun u : X ↦ relIndex hA x u = 4 ∧ relIndex hA u y = 4
  have hz_not : z ∉ S4 := fun hmem ↦
    absurd (((relIndex_eq_zero_iff hA z z).mpr rfl).symm.trans
      (Finset.mem_filter.mp hmem).2.2.2) (by decide)
  have hP44 : P44 = insert z S4 := by
    ext u; simp only [P44, S4, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [relIndex_symm hS u y]
    constructor
    · rintro ⟨hx4, hy4⟩
      rcases relIndex_pair_of_four hS hE hq hm hP hyz u with
        ⟨_, _⟩ | ⟨_, hk0⟩ | ⟨_, hk4⟩ | ⟨_, _⟩ | ⟨hy12, _⟩
      · simp_all
      · exact Or.inl ((relIndex_eq_zero_iff hA z u).mp hk0).symm
      · exact Or.inr ⟨hx4, hy4, hk4⟩
      · simp_all
      · rcases hy12 with h | h <;> simp_all
    · rintro (huz | ⟨hx4, hy4, _⟩)
      · rw [huz]; exact ⟨(relIndex_eq_iff hA 4 x z).mp (symm_apply_eq_one hS hzx),
          (relIndex_eq_iff hA 4 y z).mp hyz⟩
      · exact ⟨hx4, hy4⟩
  have hcard : (P44.card : ℂ) = (S4.card : ℂ) + 1 := by
    rw [hP44, Finset.card_insert_of_notMem hz_not, Nat.cast_add, Nat.cast_one]
  have hP44_val : (P44.card : ℂ) = (q : ℂ) - 3 := by
    rw [card_filter_relIndex_pair hS hE hq hm hP hxy, sympTraceIntRational_def]; norm_num
  change (S4.card : ℂ) = (q : ℂ) - 4; linear_combination hP44_val - hcard

private lemma card_triple_three_three_three {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {x y z : X} (hxy : A 4 x y = 1) (hzx : A 4 z x = 1) :
    tripleCount hS.isAssociationScheme x y z 3 3 3 = (q : ℂ) * ((q : ℂ) ^ (2 * m - 2) - 1) := by
  classical
  let hA := hS.isAssociationScheme
  have hfilt : (Finset.univ.filter fun u : X ↦
      relIndex hA x u = 3 ∧ relIndex hA y u = 3 ∧ relIndex hA z u = 3) =
      Finset.univ.filter fun u : X ↦ A 3 x u = 1 := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, relIndex_eq_iff hA]
    refine ⟨fun h ↦ h.1, fun hx3 ↦ ⟨hx3, ?_, ?_⟩⟩
    · rcases relIndex_pair_of_four hS hE hq hm hP hxy u with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hj⟩ | ⟨h | h, _⟩ <;> simp_all
    · rcases relIndex_pair_of_four hS hE hq hm hP hzx u with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk, _⟩ | ⟨_, h | h⟩ <;> simp_all
  rw [tripleCount, hfilt, hA.card_row_eq_valency 3 x, valency_eq_of_firstEigenmatrix hS hE hP 3]
  simp [sympTraceEigenmatrix_apply]

private lemma card_triple_sum_first {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {a b c : X} (hab : A 4 a b = 1) (hbc : A 4 b c = 1) {j k : Fin 5} (hj : j = 1 ∨ j = 2) :
    tripleCount hS.isAssociationScheme a b c 1 j k +
        tripleCount hS.isAssociationScheme a b c 2 j k = sympTraceIntRational q m j k 4 := by
  let hA := hS.isAssociationScheme
  let S1 := Finset.univ.filter fun u : X ↦
    relIndex hA a u = 1 ∧ relIndex hA b u = j ∧ relIndex hA c u = k
  let S2 := Finset.univ.filter fun u : X ↦
    relIndex hA a u = 2 ∧ relIndex hA b u = j ∧ relIndex hA c u = k
  let S := Finset.univ.filter fun u : X ↦ relIndex hA b u = j ∧ relIndex hA u c = k
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
    absurd ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1) (by decide)
  have hunion : S = S1 ∪ S2 := by
    ext u; simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [relIndex_symm hS u c]
    constructor
    · rintro ⟨hbj, hck⟩
      have hi12 : relIndex hA a u = 1 ∨ relIndex hA a u = 2 := by
        rcases relIndex_pair_of_four hS hE hq hm hP hab u with
          ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨hi, _⟩
        all_goals first | exact hi | (rcases hj with rfl | rfl <;> simp_all)
      rcases hi12 with h | h <;> [exact Or.inl ⟨h, hbj, hck⟩; exact Or.inr ⟨h, hbj, hck⟩]
    · rintro (⟨_, hbj, hck⟩ | ⟨_, hbj, hck⟩) <;> exact ⟨hbj, hck⟩
  have hcard : (S.card : ℂ) = (S1.card : ℂ) + (S2.card : ℂ) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  change (S1.card : ℂ) + (S2.card : ℂ) = sympTraceIntRational q m j k 4
  rw [← hcard]; exact card_filter_relIndex_pair hS hE hq hm hP hbc

/-- First Claim identity: for any $R_4$-triangle `(x, y, z)`, the sum of the ordinary dot products
$\langle Y_{xy}, Y_{xz} \rangle + \langle Y_{yx}, Y_{zx} \rangle$ equals
`-4 * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s)`. -/
theorem firstClaim_dotProduct_add {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    (ha12 : Matrix.pairRatioSum w 1 2 = paramA12 q m)
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z) +
      dotProduct ((schemeMatrix w A).nomuraVector y x) ((schemeMatrix w A).nomuraVector z x) =
      -4 * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) := by
  dsimp only
  let hA := hS.isAssociationScheme; let W := schemeMatrix w A; let c := tripleCount hA x y z
  let trip : X → Fin 5 × Fin 5 × Fin 5 := fun u ↦
    (relIndex hA x u, relIndex hA y u, relIndex hA z u)
  let f : Fin 5 × Fin 5 × Fin 5 → ℂ := fun p ↦
    w p.1 ^ 2 / (w p.2.1 * w p.2.2) + (w p.2.1 * w p.2.2) / w p.1 ^ 2
  have hsum :
      dotProduct (W.nomuraVector x y) (W.nomuraVector x z) +
        dotProduct (W.nomuraVector y x) (W.nomuraVector z x) =
        ∑ p ∈ firstClaimTriples, c p.1 p.2.1 p.2.2 * f p := by
    have hpt :
        dotProduct (W.nomuraVector x y) (W.nomuraVector x z) +
          dotProduct (W.nomuraVector y x) (W.nomuraVector z x) = ∑ u : X, f (trip u) := by
      simp only [dotProduct, W, Matrix.nomuraVector_apply, schemeMatrix_apply_relIndex hA w]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [f, trip]; rw [relIndex_symm hS u x, relIndex_symm hS u y, relIndex_symm hS u z]
      ring
    rw [hpt, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := firstClaimTriples)
      (g := trip) (f := fun u : X ↦ f (trip u))
      (fun u _ ↦ mem_firstClaimTriples hS hE hq hm hP hxy hyz hzx u)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : (∑ u ∈ Finset.univ.filter fun u : X ↦ trip u = p, f (trip u)) =
        ∑ _u ∈ Finset.univ.filter (fun u : X ↦ trip u = p), f p :=
      Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; dsimp only [c, tripleCount]; congr 2
  have hyx := symm_apply_eq_one hS hxy; have hzy := symm_apply_eq_one hS hyz
  have hxz := symm_apply_eq_one hS hzx
  have hc044 : c 0 4 4 = 1 := card_triple_singleton hS hyx hzx
  have hc404 : c 4 0 4 = 1 :=
    (tripleCount_swap_fst hA x y z 4 0 4).symm.trans (card_triple_singleton hS hxy hzy)
  have hc440 : c 4 4 0 = 1 :=
    (tripleCount_rot hA x y z 4 4 0).symm.trans (card_triple_singleton hS hxz hyz)
  have hc444 : c 4 4 4 = (q : ℂ) - 4 := card_triple_four_four_four hS hE hq hm hP hxy hyz hzx
  have hc333 : c 3 3 3 = (q : ℂ) * ((q : ℂ) ^ (2 * m - 2) - 1) :=
    card_triple_three_three_three hS hE hq hm hP hxy hzx
  let p11 := sympTraceIntRational q m 1 1 4; let p12 := sympTraceIntRational q m 1 2 4
  have h_fst : ∀ {j k : Fin 5}, j = 1 ∨ j = 2 →
      c 1 j k + c 2 j k = sympTraceIntRational q m j k 4 :=
    fun hj ↦ card_triple_sum_first hS hE hq hm hP hxy hyz hj
  have h_snd : ∀ {i k : Fin 5}, i = 1 ∨ i = 2 →
      c i 1 k + c i 2 k = sympTraceIntRational q m i k 4 :=
    fun {i k} hi ↦ by simpa only [tripleCount_swap_fst hA x y z] using
      card_triple_sum_first hS hE hq hm hP hyx hxz (j := i) (k := k) hi
  have h_trd : ∀ {i j : Fin 5}, i = 1 ∨ i = 2 →
      c i j 1 + c i j 2 = sympTraceIntRational q m i j 4 :=
    fun {i j} hi ↦ by simpa only [tripleCount_rot hA x y z] using
      card_triple_sum_first hS hE hq hm hP hzx hxy (j := i) (k := j) hi
  have h211 : c 2 1 1 = p11 - c 1 1 1 := by linear_combination h_fst (k := 1) (Or.inl rfl)
  have h121 : c 1 2 1 = p11 - c 1 1 1 := by linear_combination h_snd (k := 1) (Or.inl rfl)
  have h112 : c 1 1 2 = p11 - c 1 1 1 := by linear_combination h_trd (j := 1) (Or.inl rfl)
  have h122 : c 1 2 2 = p12 - (p11 - c 1 1 1) := by
    linear_combination h_trd (j := 2) (Or.inl rfl) - h121
  have h212 : c 2 1 2 = p12 - (p11 - c 1 1 1) := by
    have h := h_trd (j := 1) (Or.inr rfl)
    rw [sympTraceIntRational_comm q m 2 1 4] at h; linear_combination h - h211
  have h221 : c 2 2 1 = p12 - (p11 - c 1 1 1) := by
    have h := h_snd (k := 1) (Or.inr rfl)
    rw [sympTraceIntRational_comm q m 2 1 4] at h; linear_combination h - h211
  have h222 : c 2 2 2 = p11 - c 1 1 1 := by
    have h := h_fst (k := 2) (Or.inr rfl)
    rw [show sympTraceIntRational q m 2 2 4 = p12 by simp [p12, sympTraceIntRational_def]] at h
    linear_combination h - h122
  obtain ⟨hq0, hs0, -⟩ := sympTrace_denoms_ne_zero hq hm
  have ha12' : w 1 / w 2 + w 2 / w 1 = paramA12 q m := by rwa [Matrix.pairRatioSum_apply] at ha12
  have hf_d : f (0, 4, 4) = 2 ∧ f (4, 0, 4) = 2 ∧ f (4, 4, 0) = 2 ∧
      f (4, 4, 4) = 2 ∧ f (3, 3, 3) = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · dsimp only [f]; simp only [hw0, hw3, hw4]; norm_num
  have hf_eq : f (1, 1, 1) = 2 ∧ f (2, 2, 2) = 2 := by
    refine ⟨?_, ?_⟩ <;> · dsimp only [f]; field_simp [hw1, hw2]; norm_num
  have hf_12a : f (1, 1, 2) = paramA12 q m ∧ f (1, 2, 1) = paramA12 q m := by
    refine ⟨?_, ?_⟩ <;> · dsimp only [f]; rw [← ha12']; field_simp [hw1, hw2]
  have hf_12b : f (2, 1, 2) = paramA12 q m ∧ f (2, 2, 1) = paramA12 q m := by
    refine ⟨?_, ?_⟩ <;> · dsimp only [f]; rw [← ha12']; field_simp [hw1, hw2]; ring
  have hf_sq : f (1, 2, 2) = paramA12 q m ^ 2 - 2 ∧ f (2, 1, 1) = paramA12 q m ^ 2 - 2 := by
    refine ⟨?_, ?_⟩ <;> · dsimp only [f]; rw [← ha12']; field_simp [hw1, hw2]; ring
  rw [hsum]
  simp only [firstClaimTriples, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [hf_d.1, hf_d.2.1, hf_d.2.2.1, hf_d.2.2.2.1, hf_d.2.2.2.2, hf_eq.1, hf_eq.2,
    hf_12a.1, hf_12a.2, hf_12b.1, hf_12b.2, hf_sq.1, hf_sq.2,
    hc044, hc404, hc440, hc444, hc333, h211, h121, h112, h122, h212, h221, h222]
  simp only [p11, p12, sympTraceIntRational_eq_s hm, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, paramA12_def, pow_2m_eq hm]
  generalize (q : ℂ) ^ (2 * m - 2) = s at hs0 ⊢; field_simp [hq0, hs0]; ring

/-- First Claim identity specialized to Case (i). -/
theorem firstClaim_dotProduct_add_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z) +
      dotProduct ((schemeMatrix w A).nomuraVector y x) ((schemeMatrix w A).nomuraVector z x) =
      -4 * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) :=
  firstClaim_dotProduct_add hS hE hq hm hP hw0 hw3 hw4 (by simp [hw1])
    (caseOne_w2_ne_zero hw2) (caseOne_pairRatioSum hw0 hw1 hw3 hw4 hw2).2.2.2.2.1 hxy hyz hzx

/-- First Claim identity specialized to Case (ii). -/
theorem firstClaim_dotProduct_add_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z) +
      dotProduct ((schemeMatrix w A).nomuraVector y x) ((schemeMatrix w A).nomuraVector z x) =
      -4 * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) :=
  firstClaim_dotProduct_add hS hE hq hm hP hw0 hw3 hw4 hw1
    (caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2)
    (caseTwo_pairRatioSum_one_two hq hm hw0 hw1 ha01 hw2) hxy hyz hzx

private lemma ne_of_apply_four_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A) {a b : X}
    (hab : A 4 a b = 1) : a ≠ b := fun h ↦
  absurd (((relIndex_eq_zero_iff hA a b).mpr h).symm.trans ((relIndex_eq_iff hA 4 a b).mp hab))
    (by decide)

private lemma firstClaim_reachable_core {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    (ha12 : Matrix.pairRatioSum w 1 2 = paramA12 q m) (hWT : (schemeMatrix w A).IsTypeII)
    {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1) (hzx : A 4 z x = 1) :
    (schemeMatrix w A).jonesGraph.Reachable (x, y) (x, z) := by
  let W := schemeMatrix w A; let hA := hS.isAssociationScheme
  have hxy_ne : x ≠ y := ne_of_apply_four_eq_one hA hxy
  have hxz_ne : x ≠ z := ne_of_apply_four_eq_one hA (symm_apply_eq_one hS hzx)
  have hyz_ne : y ≠ z := ne_of_apply_four_eq_one hA hyz
  have hadd := firstClaim_dotProduct_add hS hE hq hm hP hw0 hw3 hw4 hw1 hw2 ha12 hxy hyz hzx
  obtain ⟨hq0, hs0, -, -, -, hq2s1, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hadd_ne : dotProduct (W.nomuraVector x y) (W.nomuraVector x z) +
      dotProduct (W.nomuraVector y x) (W.nomuraVector z x) ≠ 0 := by
    rw [hadd]
    exact div_ne_zero (mul_ne_zero (by norm_num) hq2s1) (mul_ne_zero (pow_ne_zero 2 hq0) hs0)
  by_cases h1 : dotProduct (W.nomuraVector x y) (W.nomuraVector x z) = 0
  · have h2 : dotProduct (W.nomuraVector y x) (W.nomuraVector z x) ≠ 0 := fun h2 ↦
      hadd_ne (by rw [h1, h2, add_zero])
    have hadj : W.jonesGraph.Adj (y, x) (z, x) :=
      (jonesGraph_adj W (y, x) (z, x)).mpr ⟨fun h ↦ hyz_ne (Prod.ext_iff.mp h).1, h2⟩
    exact (jonesGraph_adj_swap hWT hxy_ne).reachable.trans
      (hadj.reachable.trans (jonesGraph_adj_swap hWT hxz_ne.symm).reachable)
  · exact ((jonesGraph_adj W (x, y) (x, z)).mpr
      ⟨fun h ↦ hyz_ne (Prod.ext_iff.mp h).2, h1⟩).reachable

/-- Reachability `(x, y) ~ (x, z)` in `W.jonesGraph` for any `R_4`-triangle `(x, y, z)` in
Case (i). -/
theorem firstClaim_reachable_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hWT : (schemeMatrix w A).IsTypeII) {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1)
    (hzx : A 4 z x = 1) : (schemeMatrix w A).jonesGraph.Reachable (x, y) (x, z) :=
  firstClaim_reachable_core hS hE hq hm hP hw0 hw3 hw4 (by simp [hw1])
    (caseOne_w2_ne_zero hw2) (caseOne_pairRatioSum hw0 hw1 hw3 hw4 hw2).2.2.2.2.1 hWT hxy hyz hzx

/-- Reachability `(x, y) ~ (x, z)` in `W.jonesGraph` for any `R_4`-triangle `(x, y, z)` in
Case (ii). -/
theorem firstClaim_reachable_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hWT : (schemeMatrix w A).IsTypeII) {x y z : X} (hxy : A 4 x y = 1) (hyz : A 4 y z = 1)
    (hzx : A 4 z x = 1) : (schemeMatrix w A).jonesGraph.Reachable (x, y) (x, z) := by
  have hw1 : w 1 ≠ 0 := ne_zero_of_isTypeII_schemeMatrix hS.isAssociationScheme hWT 1
  exact firstClaim_reachable_core hS hE hq hm hP hw0 hw3 hw4 hw1
    (caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2)
    (caseTwo_pairRatioSum_one_two hq hm hw0 hw1 ha01 hw2) hWT hxy hyz hzx

private lemma reachable_same_fst_of_four {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    (ha12 : Matrix.pairRatioSum w 1 2 = paramA12 q m) (hWT : (schemeMatrix w A).IsTypeII)
    {x y z : X} (hxy : A 4 x y = 1) (hxz : A 4 x z = 1) :
    (schemeMatrix w A).jonesGraph.Reachable (x, y) (x, z) := by
  by_cases hyz : y = z
  · subst hyz; exact SimpleGraph.Reachable.refl _
  · have heq := r04Rel_equivalence hS hE hq hm hP
    have hyz_rel := (r04Rel_iff A y z).mp
      (heq.trans (heq.symm ((r04Rel_iff A x y).mpr (Or.inr hxy)))
        ((r04Rel_iff A x z).mpr (Or.inr hxz)))
    have hyz4 : A 4 y z = 1 := hyz_rel.resolve_left fun h0 ↦
      hyz ((relIndex_eq_zero_iff hS.isAssociationScheme y z).mp
        ((relIndex_eq_iff _ 0 y z).mp h0))
    exact firstClaim_reachable_core hS hE hq hm hP hw0 hw3 hw4 hw1 hw2 ha12 hWT
      hxy hyz4 (symm_apply_eq_one hS hxz)

private lemma r04Rel_jonesGraph_reachable_core {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    (ha12 : Matrix.pairRatioSum w 1 2 = paramA12 q m) (hWT : (schemeMatrix w A).IsTypeII)
    {x y a b : X} (hxy : A 4 x y = 1) (hab : A 4 a b = 1) (hxa : r04Rel A x a) :
    (schemeMatrix w A).jonesGraph.Reachable (x, y) (a, b) := by
  by_cases hxa_eq : x = a
  · subst hxa_eq
    exact reachable_same_fst_of_four hS hE hq hm hP hw0 hw3 hw4 hw1 hw2 ha12 hWT hxy hab
  · have hxa4 : A 4 x a = 1 := ((r04Rel_iff A x a).mp hxa).resolve_left fun h0 ↦
      hxa_eq ((relIndex_eq_zero_iff hS.isAssociationScheme x a).mp
        ((relIndex_eq_iff _ 0 x a).mp h0))
    exact (reachable_same_fst_of_four hS hE hq hm hP hw0 hw3 hw4 hw1 hw2 ha12 hWT hxy hxa4).trans
      ((jonesGraph_adj_swap hWT hxa_eq).reachable.trans
        (reachable_same_fst_of_four hS hE hq hm hP hw0 hw3 hw4 hw1 hw2 ha12 hWT
          (symm_apply_eq_one hS hxa4) hab))

/-- Any two `R_4`-pairs whose first coordinates lie in the same `R_0 ∪ R_4` class are reachable
in `W.jonesGraph` in Case (i). -/
theorem r04Rel_jonesGraph_reachable_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hWT : (schemeMatrix w A).IsTypeII) {x y a b : X} (hxy : A 4 x y = 1) (hab : A 4 a b = 1)
    (hxa : r04Rel A x a) : (schemeMatrix w A).jonesGraph.Reachable (x, y) (a, b) :=
  r04Rel_jonesGraph_reachable_core hS hE hq hm hP hw0 hw3 hw4 (by simp [hw1])
    (caseOne_w2_ne_zero hw2) (caseOne_pairRatioSum hw0 hw1 hw3 hw4 hw2).2.2.2.2.1
    hWT hxy hab hxa

/-- Any two `R_4`-pairs whose first coordinates lie in the same `R_0 ∪ R_4` class are reachable
in `W.jonesGraph` in Case (ii). -/
theorem r04Rel_jonesGraph_reachable_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hWT : (schemeMatrix w A).IsTypeII) {x y a b : X} (hxy : A 4 x y = 1) (hab : A 4 a b = 1)
    (hxa : r04Rel A x a) : (schemeMatrix w A).jonesGraph.Reachable (x, y) (a, b) := by
  have hw1 : w 1 ≠ 0 := ne_zero_of_isTypeII_schemeMatrix hS.isAssociationScheme hWT 1
  exact r04Rel_jonesGraph_reachable_core hS hE hq hm hP hw0 hw3 hw4 hw1
    (caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2)
    (caseTwo_pairRatioSum_one_two hq hm hw0 hw1 ha01 hw2) hWT hxy hab hxa

end FirstClaim

/-! ### Section 4: Second Claim, Off-Diagonal Connectivity, and Theorem 2 -/

section SecondClaimAndMain2

/-- Triple-sum identity for the sum of `dotProduct (W.nomuraVector x y) (W.nomuraVector x z)`
over `y` with `A 4 x y = 1` when `A l x z = 1`. -/
theorem sum_filter_four_dotProduct_nomuraVector {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) (w : Fin 5 → ℂ)
    {l : Fin 5} {x z : X} (hl : A l x z = 1) [DecidablePred fun y : X ↦ A 4 x y = 1] :
    (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
        dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z)) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j l * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w k * w j)) := by
  classical
  let hA := hS.isAssociationScheme
  have h1 :
      (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
          dotProduct ((schemeMatrix w A).nomuraVector x y)
            ((schemeMatrix w A).nomuraVector x z)) =
        ∑ u : X, ∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
          w (relIndex hA x u) ^ 2 / (w (relIndex hA y u) * w (relIndex hA z u)) := by
    simp only [dotProduct, Matrix.nomuraVector_apply, schemeMatrix_apply_relIndex hA w]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [relIndex_symm hS u x, relIndex_symm hS u y, relIndex_symm hS u z]; ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin 5 × Fin 5)))
    (g := fun u : X ↦ (relIndex hA x u, relIndex hA z u))
    (f := fun u : X ↦ ∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
      w (relIndex hA x u) ^ 2 / (w (relIndex hA y u) * w (relIndex hA z u)))
    (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      ∀ u ∈ Finset.univ.filter (fun u : X ↦ (relIndex hA x u, relIndex hA z u) = (i, j)),
        (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
          w (relIndex hA x u) ^ 2 / (w (relIndex hA y u) * w (relIndex hA z u))) =
          ∑ k : Fin 5, sympTraceIntRational q m 4 k i * (w i ^ 2 / (w k * w j)) := by
    intro u hu
    obtain ⟨hxi, hzj⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hu).2; dsimp only at hxi hzj
    have hxi_A : A i x u = 1 := (relIndex_eq_iff hA i x u).mpr hxi
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun y : X ↦ A 4 x y = 1)
      (t := (Finset.univ : Finset (Fin 5))) (g := fun y : X ↦ relIndex hA y u)
      (f := fun y : X ↦ w (relIndex hA x u) ^ 2 / (w (relIndex hA y u) * w (relIndex hA z u)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : ((Finset.univ.filter fun y : X ↦ A 4 x y = 1).filter
        fun y : X ↦ relIndex hA y u = k) =
        Finset.univ.filter fun y : X ↦ A 4 x y = 1 ∧ A k y u = 1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, relIndex_eq_iff hA]
    have hsum_k : (∑ y ∈ (Finset.univ.filter fun y : X ↦ A 4 x y = 1).filter
          fun y : X ↦ relIndex hA y u = k,
          w (relIndex hA x u) ^ 2 / (w (relIndex hA y u) * w (relIndex hA z u))) =
        ∑ _y ∈ Finset.univ.filter (fun y : X ↦ A 4 x y = 1 ∧ A k y u = 1),
          w i ^ 2 / (w k * w j) := by
      rw [hfilt]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hxi, hzj, (relIndex_eq_iff hA k y u).mp (Finset.mem_filter.mp hy).2.2]
    rw [hsum_k, Finset.sum_const, nsmul_eq_mul,
      card_filter_eq_sympTraceIntRational hS hE hq hm hP hxi_A]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hfilt_u : (Finset.univ.filter fun u : X ↦ (relIndex hA x u, relIndex hA z u) = (i, j)) =
      Finset.univ.filter fun u : X ↦ A i x u = 1 ∧ A j u z = 1 := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    rw [relIndex_symm hS z u, relIndex_eq_iff hA, relIndex_eq_iff hA]
  rw [hfilt_u, card_filter_eq_sympTraceIntRational hS hE hq hm hP hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sympTrace_four_k_sum {q m : ℕ} (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (i j : Fin 5) :
    (∑ k : Fin 5, sympTraceIntRational q m 4 k i * (w i ^ 2 / (w k * w j))) =
      match i with
      | 0 => ((q : ℂ) - 2) / w j
      | 1 => (((q : ℂ) - 4) / 2) * (w 1 ^ 2 / (w 1 * w j)) +
          ((q : ℂ) / 2) * (w 1 ^ 2 / (w 2 * w j))
      | 2 => (((q : ℂ) - 2) / 2) * (w 2 ^ 2 / (w 1 * w j)) +
          (((q : ℂ) - 2) / 2) * (w 2 ^ 2 / (w 2 * w j))
      | 3 => ((q : ℂ) - 2) / w j
      | 4 => ((q : ℂ) - 2) / w j := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Fin.sum_univ_five, sympTraceIntRational_eq_s hm, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw0, hw3, hw4]
      ring

private lemma tripleSum_factor {q m : ℕ} (w : Fin 5 → ℂ) (r : Fin 5) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      sympTraceIntRational q m i j r * sympTraceIntRational q m 4 k i *
        (w i ^ 2 / (w k * w j))) =
    ∑ i : Fin 5, ∑ j : Fin 5, sympTraceIntRational q m i j r *
      ∑ k : Fin 5, sympTraceIntRational q m 4 k i * (w i ^ 2 / (w k * w j)) := by
  simp_rw [Finset.mul_sum, mul_assoc]

private lemma secondClaim_tripleSum_eq_one {q m : ℕ} (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5))) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j l * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w k * w j))) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j 1 * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w k * w j)) := by
  rw [tripleSum_factor w l, tripleSum_factor w 1]
  simp_rw [sympTrace_four_k_sum hm hw0 hw3 hw4]
  have hdisj : l = 1 ∨ l = 2 ∨ l = 3 := by simpa using hl
  rcases hdisj with rfl | rfl | rfl
  · rfl
  all_goals
    simp only [Fin.sum_univ_five, sympTraceIntRational_eq_s hm, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw0, hw3, hw4,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; generalize (q : ℂ) ^ (2 * m - 2) = s; field_simp [hw1, hw2]; ring

private lemma secondClaim_tripleSum_reduce {q m : ℕ} (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0)
    {a01 a02 a12 : ℂ} (ha01 : Matrix.pairRatioSum w 0 1 = a01)
    (ha02 : Matrix.pairRatioSum w 0 2 = a02) (ha12 : Matrix.pairRatioSum w 1 2 = a12) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    let c00 := -((q : ℂ) - 2) * (a01 ^ 2 * (q : ℂ) ^ 2 * s - 2 * a01 ^ 2 * (q : ℂ) * s -
      2 * a01 * (q : ℂ) * s + 8 * a01 * s + a02 ^ 2 * (q : ℂ) ^ 2 * s -
      2 * a02 * (q : ℂ) * s - 4 * (q : ℂ) ^ 2 * s + 8 * (q : ℂ) * s - 16 * s + 8) / 8
    let c01 := (q : ℂ) * s * ((q : ℂ) - 2) * (a01 ^ 2 * a02 * (q : ℂ) - 2 * a01 ^ 2 * a02 +
      2 * a01 * a02 + 2 * a01 * (q : ℂ) - 2 * a01 + 2 * a02) / 8
    let c10 := (q : ℂ) * s * ((q : ℂ) - 2) * (a01 * a02 ^ 2 * (q : ℂ) + 2 * a01 * a02 -
      2 * a01 + 2 * a02 * (q : ℂ) - 6 * a02) / 8
    let c11 := -(q : ℂ) * s * ((q : ℂ) - 2) * (a01 * a02 * (q : ℂ) - a01 * a02 + a01 + a02 +
      2 * (q : ℂ) - 4) / 4
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j 1 * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w k * w j))) =
      (c00 - c11 * a12 / 2) + (c10 + c11 * a02 / 2) * w 1 + (c01 + c11 * a01 / 2) * w 2 := by
  dsimp only
  have hw1_inv : (w 1)⁻¹ = a01 - w 1 := by
    rw [Matrix.pairRatioSum_apply, hw0, one_div, div_one] at ha01; linear_combination ha01
  have hw2_inv : (w 2)⁻¹ = a02 - w 2 := by
    rw [Matrix.pairRatioSum_apply, hw0, one_div, div_one] at ha02; linear_combination ha02
  have hw1_2 : w 1 ^ 2 = a01 * w 1 - 1 := by
    field_simp [hw1] at hw1_inv; linear_combination hw1_inv
  have hw2_2 : w 2 ^ 2 = a02 * w 2 - 1 := by
    field_simp [hw2] at hw2_inv; linear_combination hw2_inv
  have hw1_3 : w 1 ^ 3 = (a01 ^ 2 - 1) * w 1 - a01 := by linear_combination (w 1 + a01) * hw1_2
  have hw2_3 : w 2 ^ 3 = (a02 ^ 2 - 1) * w 2 - a02 := by linear_combination (w 2 + a02) * hw2_2
  have hw1_4 : w 1 ^ 4 = (a01 ^ 3 - 2 * a01) * w 1 - (a01 ^ 2 - 1) := by
    rw [pow_succ, hw1_3]; linear_combination (a01 ^ 2 - 1) * hw1_2
  have hw2_4 : w 2 ^ 4 = (a02 ^ 3 - 2 * a02) * w 2 - (a02 ^ 2 - 1) := by
    rw [pow_succ, hw2_3]; linear_combination (a02 ^ 2 - 1) * hw2_2
  have hw1_w2 : w 1 * w 2 = (a02 * w 1 + a01 * w 2 - a12) / 2 := by
    rw [Matrix.pairRatioSum_apply, div_eq_mul_inv, div_eq_mul_inv, hw1_inv, hw2_inv] at ha12
    linear_combination -ha12 / 2
  rw [tripleSum_factor w 1]
  simp_rw [sympTrace_four_k_sum hm hw0 hw3 hw4]
  simp only [Fin.sum_univ_five, sympTraceIntRational_eq_s hm, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw0, hw3, hw4,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [div_eq_mul_inv, mul_inv, hw1_inv, hw2_inv]
  generalize (q : ℂ) ^ (2 * m - 2) = s
  ring_nf
  simp only [hw1_4, hw1_3, hw1_2, hw2_4, hw2_3, hw2_2]
  linear_combination (-(q : ℂ) * s * ((q : ℂ) - 2) *
    (a01 * a02 * (q : ℂ) - a01 * a02 + a01 + a02 + 2 * (q : ℂ) - 4) / 4) * hw1_w2

/-- Second Claim sum evaluation in Case (i) for `l ∈ {1, 2, 3}` and `A l x z = 1`. -/
theorem secondClaim_sum_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5))) {x z : X} (hxz : A l x z = 1)
    [DecidablePred fun y : X ↦ A 4 x y = 1] :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
        dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z)) =
      -2 * ((q : ℂ) - 2) * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s) := by
  dsimp only
  obtain ⟨hq0, hs0, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw1_ne : w 1 ≠ 0 := by simp [hw1]
  have hw2_ne : w 2 ≠ 0 := caseOne_w2_ne_zero hw2
  have ⟨h01, h02, _, _, h12, _⟩ := caseOne_pairRatioSum hw0 hw1 hw3 hw4 hw2
  rw [sum_filter_four_dotProduct_nomuraVector hS hE hq hm hP w hxz,
    secondClaim_tripleSum_eq_one hm hw0 hw3 hw4 hw1_ne hw2_ne hl,
    secondClaim_tripleSum_reduce hm hw0 hw3 hw4 hw1_ne hw2_ne h01 h02 h12,
    hw1, paramA12_def, pow_2m_eq hm]
  generalize (q : ℂ) ^ (2 * m - 2) = s at hs0 ⊢; field_simp [hq0, hs0]; ring

/-- Second Claim sum evaluation in Case (ii) for `l ∈ {1, 2, 3}` and `A l x z = 1`. -/
theorem secondClaim_sum_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1) (hw1 : w 1 ≠ 0)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5))) {x z : X} (hxz : A l x z = 1)
    [DecidablePred fun y : X ↦ A 4 x y = 1] :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 x y = 1,
        dotProduct ((schemeMatrix w A).nomuraVector x y) ((schemeMatrix w A).nomuraVector x z)) =
      (-2 * ((q : ℂ) - 2) * ((q : ℂ) ^ 2 * s - 1) / ((q : ℂ) ^ 2 * s)) * w 2 := by
  dsimp only
  obtain ⟨hq0, hs0, -, hqs1, hqsq2, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw2_ne : w 2 ≠ 0 := caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2
  have ⟨h01, h02, _, _, h12, _⟩ := caseTwo_pairRatioSum hq hm hw0 hw3 hw4 hw1 ha01 hw2
  rw [sum_filter_four_dotProduct_nomuraVector hS hE hq hm hP w hxz,
    secondClaim_tripleSum_eq_one hm hw0 hw3 hw4 hw1 hw2_ne hl,
    secondClaim_tripleSum_reduce hm hw0 hw3 hw4 hw1 hw2_ne h01 h02 h12]
  generalize hsq_eq : (q : ℂ) ^ (2 * m - 2) = s at hs0 hqs1 hqsq2 ⊢
  have ha01_eq : paramA01 q m =
      2 * ((q : ℂ) ^ 2 * s ^ 2 - ((q : ℂ) + 2) * ((q : ℂ) * s) + 2) /
        (((q : ℂ) * s + (q : ℂ) - 2) * ((q : ℂ) * s)) := by
    rw [paramA01_def, pow_2m1_eq hm, pow_4m2_eq hm, hsq_eq]
  have ha02_eq : paramA02 q m = -(2 * ((q : ℂ) ^ 2 * s - (q : ℂ) ^ 2 + 2 * (q : ℂ) - 2)) /
      ((q : ℂ) * ((q : ℂ) * s + (q : ℂ) - 2)) := by
    rw [paramA02_def, pow_2m1_eq hm, pow_2m_eq hm, hsq_eq]
  have ha12_eq : paramA12 q m = -(2 * ((q : ℂ) ^ 2 * s - 2)) / ((q : ℂ) ^ 2 * s) := by
    rw [paramA12_def, pow_2m_eq hm, hsq_eq]
  have hw2_eq : w 2 = -(((q : ℂ) - 1) * ((q : ℂ) * s) * w 1 + ((q : ℂ) * s + (q : ℂ) - 2)) /
      (((q : ℂ) * s - 1) * (q : ℂ)) := by
    rw [hw2, paramW2_def, pow_2m1_eq hm, hsq_eq]; ring
  generalize hd_eq : (q : ℂ) * s + (q : ℂ) - 2 = d at hqsq2 ha01_eq ha02_eq hw2_eq ⊢
  generalize hd1_eq : (q : ℂ) * s - 1 = d₁ at hqs1 hw2_eq ⊢
  rw [ha01_eq, ha02_eq, ha12_eq, hw2_eq]
  field_simp [hq0, hs0, hqs1, hqsq2]
  rw [← hd_eq, ← hd1_eq]; ring

private lemma star_div_eq_div_of_norm_eq_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    star (a / b) = b / a := by
  have hmul : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := fun z hz ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have ha' := hmul a ha; have hb' := hmul b hb
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : star b ≠ 0 := fun h ↦ by simp [h] at hb'
  rw [star_div₀, div_eq_div_iff hb0 ha0, mul_comm (star a) a, ha', hb']

private lemma secondClaim_exists_adj_core {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    {w : Fin 5 → ℂ} (hW : (schemeMatrix w A).IsHadamard)
    {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5))) {x z : X} (hxz : A l x z = 1)
    (hsum_ne : ∀ {a b : X}, A l a b = 1 →
      (∑ y ∈ Finset.univ.filter fun y : X ↦ A 4 a y = 1,
        dotProduct ((schemeMatrix w A).nomuraVector a y)
          ((schemeMatrix w A).nomuraVector a b)) ≠ 0) :
    (∃ y : X, A 4 x y = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (x, y) (x, z)) ∧
      (∃ y' : X, A 4 z y' = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (y', z) (x, z)) := by
  classical
  let W := schemeMatrix w A; let hA := hS.isAssociationScheme
  have hl4 : l ≠ 4 := by
    rcases (by simpa using hl : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_ne hxz)
    have hxy : A 4 x y = 1 := (Finset.mem_filter.mp hy_mem).2
    have hyz : y ≠ z := fun h ↦ by
      subst h; exact hl4 ((relIndex_eq_iff hA l x y).mp hxz ▸ (relIndex_eq_iff hA 4 x y).mp hxy)
    exact ⟨y, hxy,
      (jonesGraph_adj W (x, y) (x, z)).mpr ⟨fun h ↦ hyz (Prod.ext_iff.mp h).2, hy_ne⟩⟩
  · obtain ⟨y', hy'_mem, hy'_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (hsum_ne (symm_apply_eq_one hS hxz))
    have hzy' : A 4 z y' = 1 := (Finset.mem_filter.mp hy'_mem).2
    have hy'x : y' ≠ x := fun h ↦ by
      subst h; exact hl4 ((relIndex_eq_iff hA l y' z).mp hxz ▸
        (relIndex_eq_iff hA 4 y' z).mp (symm_apply_eq_one hS hzy'))
    have hnorm := (Matrix.isHadamard_iff_isTypeII_and_norm_eq_one.mp hW).2
    have hstar : dotProduct (W.nomuraVector y' z) (W.nomuraVector x z) =
        star (dotProduct (W.nomuraVector z y') (W.nomuraVector z x)) := by
      simp only [dotProduct, Matrix.nomuraVector_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [star_div_eq_div_of_norm_eq_one (hnorm u z) (hnorm u y'),
        star_div_eq_div_of_norm_eq_one (hnorm u z) (hnorm u x), mul_comm]
    exact ⟨y', hzy', (jonesGraph_adj W (y', z) (x, z)).mpr
      ⟨fun h ↦ hy'x (Prod.ext_iff.mp h).1, hstar ▸ star_ne_zero.mpr hy'_ne⟩⟩

/-- Second Claim adjacency existence in Case (i). -/
theorem secondClaim_exists_adj_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hW : (schemeMatrix w A).IsHadamard) {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5)))
    {x z : X} (hxz : A l x z = 1) :
    (∃ y : X, A 4 x y = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (x, y) (x, z)) ∧
      (∃ y' : X, A 4 z y' = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (y', z) (x, z)) := by
  classical
  obtain ⟨hq0, hs0, hq2, -, -, hq2s1, -⟩ := sympTrace_denoms_ne_zero hq hm
  refine secondClaim_exists_adj_core hS hW hl hxz fun hab ↦ ?_
  rw [secondClaim_sum_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hl hab]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq2) hq2s1)
    (mul_ne_zero (pow_ne_zero 2 hq0) hs0)

/-- Second Claim adjacency existence in Case (ii). -/
theorem secondClaim_exists_adj_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hW : (schemeMatrix w A).IsHadamard) {l : Fin 5} (hl : l ∈ ({1, 2, 3} : Finset (Fin 5)))
    {x z : X} (hxz : A l x z = 1) :
    (∃ y : X, A 4 x y = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (x, y) (x, z)) ∧
      (∃ y' : X, A 4 z y' = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (y', z) (x, z)) := by
  classical
  obtain ⟨hq0, hs0, hq2, -, -, hq2s1, -⟩ := sympTrace_denoms_ne_zero hq hm
  have hw1 : w 1 ≠ 0 := ne_zero_of_isTypeII_schemeMatrix hS.isAssociationScheme hW.isTypeII 1
  have hw2_ne : w 2 ≠ 0 := caseTwo_w2_ne_zero hq hm hw0 hw1 ha01 hw2
  refine secondClaim_exists_adj_core hS hW hl hxz fun hab ↦ ?_
  rw [secondClaim_sum_of_caseTwo hS hE hq hm hP hw0 hw3 hw4 hw1 ha01 hw2 hl hab]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq2) hq2s1)
    (mul_ne_zero (pow_ne_zero 2 hq0) hs0)) hw2_ne

private lemma jonesGraph_reachable_offDiag_core {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hWT : (schemeMatrix w A).IsTypeII)
    (hr04 : ∀ {x y a b : X}, A 4 x y = 1 → A 4 a b = 1 → r04Rel A x a →
      (schemeMatrix w A).jonesGraph.Reachable (x, y) (a, b))
    (hadj : ∀ {l : Fin 5} {x z : X}, l ∈ ({1, 2, 3} : Finset (Fin 5)) → A l x z = 1 →
      (∃ y : X, A 4 x y = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (x, y) (x, z)) ∧
        (∃ y' : X, A 4 z y' = 1 ∧ (schemeMatrix w A).jonesGraph.Adj (y', z) (x, z)))
    {p₁ p₂ : X × X} (hp₁ : p₁.1 ≠ p₁.2) (hp₂ : p₂.1 ≠ p₂.2) :
    (schemeMatrix w A).jonesGraph.Reachable p₁ p₂ := by
  let hA := hS.isAssociationScheme; have heq := r04Rel_equivalence hS hE hq hm hP
  have hfour_conn : ∀ {a b c d : X}, A 4 a b = 1 → A 4 c d = 1 →
      (schemeMatrix w A).jonesGraph.Reachable (a, b) (c, d) := by
    intro a b c d hab hcd
    by_cases hrel : r04Rel A a c
    · exact hr04 hab hcd hrel
    · have hl0 : relIndex hA a c ≠ 0 :=
        fun h0 ↦ hrel ((r04Rel_iff A a c).mpr (Or.inl ((relIndex_eq_iff hA 0 a c).mpr h0)))
      have hl4 : relIndex hA a c ≠ 4 :=
        fun h4 ↦ hrel ((r04Rel_iff A a c).mpr (Or.inr ((relIndex_eq_iff hA 4 a c).mpr h4)))
      obtain ⟨⟨y, hay, hadj1⟩, ⟨y', hcy', hadj2⟩⟩ :=
        hadj (fin5_mem_one_two_three hl0 hl4) (relIndex_apply hA a c)
      exact (hr04 hab hay (heq.refl a)).trans (hadj1.reachable.trans (hadj2.symm.reachable.trans
        ((jonesGraph_adj_swap hWT (ne_of_apply_four_eq_one hA
          (symm_apply_eq_one hS hcy'))).reachable.trans (hr04 hcy' hcd (heq.refl c)))))
  have hto_four : ∀ {u : X × X}, u.1 ≠ u.2 →
      ∃ a b : X, A 4 a b = 1 ∧ (schemeMatrix w A).jonesGraph.Reachable u (a, b) := by
    rintro ⟨x, z⟩ hxz
    have hl0 : relIndex hA x z ≠ 0 := fun h0 ↦ hxz ((relIndex_eq_zero_iff hA x z).mp h0)
    by_cases hl4 : relIndex hA x z = 4
    · exact ⟨x, z, hl4 ▸ relIndex_apply hA x z, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨⟨y, hxy, hadj1⟩, _⟩ :=
        hadj (fin5_mem_one_two_three hl0 hl4) (relIndex_apply hA x z)
      exact ⟨x, y, hxy, hadj1.symm.reachable⟩
  obtain ⟨a, b, hab, h1⟩ := hto_four hp₁; obtain ⟨c, d, hcd, h2⟩ := hto_four hp₂
  exact h1.trans ((hfour_conn hab hcd).trans h2.symm)

/-- Full off-diagonal connectivity of `W.jonesGraph` in Case (i). -/
theorem jonesGraph_reachable_offDiag_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hW : (schemeMatrix w A).IsHadamard) {p₁ p₂ : X × X} (hp₁ : p₁.1 ≠ p₁.2)
    (hp₂ : p₂.1 ≠ p₂.2) : (schemeMatrix w A).jonesGraph.Reachable p₁ p₂ :=
  jonesGraph_reachable_offDiag_core hS hE hq hm hP hW.isTypeII
    (fun hab hcd hrel ↦ r04Rel_jonesGraph_reachable_of_caseOne hS hE hq hm hP
      hw0 hw1 hw3 hw4 hw2 hW.isTypeII hab hcd hrel)
    (fun hl hxz ↦ secondClaim_exists_adj_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hW hl hxz)
    hp₁ hp₂

/-- Full off-diagonal connectivity of `W.jonesGraph` in Case (ii). -/
theorem jonesGraph_reachable_offDiag_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hW : (schemeMatrix w A).IsHadamard) {p₁ p₂ : X × X} (hp₁ : p₁.1 ≠ p₁.2)
    (hp₂ : p₂.1 ≠ p₂.2) : (schemeMatrix w A).jonesGraph.Reachable p₁ p₂ :=
  jonesGraph_reachable_offDiag_core hS hE hq hm hP hW.isTypeII
    (fun hab hcd hrel ↦ r04Rel_jonesGraph_reachable_of_caseTwo hS hE hq hm hP
      hw0 hw3 hw4 ha01 hw2 hW.isTypeII hab hcd hrel)
    (fun hl hxz ↦ secondClaim_exists_adj_of_caseTwo hS hE hq hm hP hw0 hw3 hw4 ha01 hw2 hW hl hxz)
    hp₁ hp₂

private lemma theorem2_span_finrank {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hWT : (schemeMatrix w A).IsTypeII)
    (hsym : ∀ M ∈ (schemeMatrix w A).nomuraSubalgebra, M.IsSymm)
    (hconn : ∀ p q : X × X, p.1 ≠ p.2 → q.1 ≠ q.2 → (schemeMatrix w A).jonesGraph.Reachable p q) :
    (schemeMatrix w A).nomuraSubalgebra.toSubmodule =
        Submodule.span ℂ {(1 : Matrix X X ℂ), AssociationScheme.allOnes X ℂ} ∧
      Module.finrank ℂ (schemeMatrix w A).nomuraSubalgebra.toSubmodule = 2 := by
  have hcard := (card_eq_of_firstEigenmatrix hS hE hm hP).2
  have : 16 ≤ q ^ (2 * m) := le_trans (by norm_num)
    (le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hc : 2 ≤ Fintype.card X := by omega
  exact ⟨hWT.nomuraSubalgebra_eq_span_one_allOnes_of_reachable_offDiag hc hsym hconn,
    hWT.finrank_nomuraSubalgebra_eq_two_of_reachable_offDiag hc hsym hconn⟩

/-- Theorem 2 for Case (i): `N(W) = span {I, J}`, `dim N(W) = 2`, and `W`
is neither Hadamard-equivalent nor Type-II-equivalent to any nontrivial generalized tensor
product. -/
theorem theorem2_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw1 : w 1 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (hw2 : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hW : (schemeMatrix w A).IsHadamard) :
    let W := schemeMatrix w A
    W.nomuraSubalgebra.toSubmodule =
        Submodule.span ℂ {(1 : Matrix X X ℂ), AssociationScheme.allOnes X ℂ} ∧
      Module.finrank ℂ W.nomuraSubalgebra.toSubmodule = 2 ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
          ¬ W.IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
          ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  have hsf := theorem2_span_finrank hS hE hq hm hP hW.isTypeII
    (lemma6_nomuraSubalgebra_isSymm_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hW.isTypeII)
    fun _ _ hp hq' ↦
      jonesGraph_reachable_offDiag_of_caseOne hS hE hq hm hP hw0 hw1 hw3 hw4 hw2 hW hp hq'
  refine ⟨hsf.1, hsf.2,
    fun {I Λ} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] hI hΛ A' B' hA' hB' ↦
      ⟨IsHadamard.not_isHadamardEquiv_genTensorProd hsf.2.le hI hΛ hA' hB',
        IsHadamard.not_isHadamardEquiv_genTensorProdLeft hsf.2.le hI hΛ hA' hB'⟩,
    fun {I Λ} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] hI hΛ A' B' hA' hB' ↦
      ⟨IsTypeII.not_isTypeIIEquiv_genTensorProd hsf.2.le hI hΛ hA' hB',
        IsTypeII.not_isTypeIIEquiv_genTensorProdLeft hsf.2.le hI hΛ hA' hB'⟩⟩

/-- Theorem 2 for Case (ii): `N(W) = span {I, J}`, `dim N(W) = 2`, and `W`
is neither Hadamard-equivalent nor Type-II-equivalent to any nontrivial generalized tensor
product. -/
theorem theorem2_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) (hw4 : w 4 = 1)
    (ha01 : Matrix.pairRatioSum w 0 1 = paramA01 q m) (hw2 : w 2 = paramW2 q m (w 1))
    (hW : (schemeMatrix w A).IsHadamard) :
    let W := schemeMatrix w A
    W.nomuraSubalgebra.toSubmodule =
        Submodule.span ℂ {(1 : Matrix X X ℂ), AssociationScheme.allOnes X ℂ} ∧
      Module.finrank ℂ W.nomuraSubalgebra.toSubmodule = 2 ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
          ¬ W.IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
          ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  have hsf := theorem2_span_finrank hS hE hq hm hP hW.isTypeII
    (lemma6_nomuraSubalgebra_isSymm_of_caseTwo hS hE hq hm hP hw0 hw3 hw4 ha01 hw2 hW.isTypeII)
    fun _ _ hp hq' ↦
      jonesGraph_reachable_offDiag_of_caseTwo hS hE hq hm hP hw0 hw3 hw4 ha01 hw2 hW hp hq'
  refine ⟨hsf.1, hsf.2,
    fun {I Λ} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] hI hΛ A' B' hA' hB' ↦
      ⟨IsHadamard.not_isHadamardEquiv_genTensorProd hsf.2.le hI hΛ hA' hB',
        IsHadamard.not_isHadamardEquiv_genTensorProdLeft hsf.2.le hI hΛ hA' hB'⟩,
    fun {I Λ} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] hI hΛ A' B' hA' hB' ↦
      ⟨IsTypeII.not_isTypeIIEquiv_genTensorProd hsf.2.le hI hΛ hA' hB',
        IsTypeII.not_isTypeIIEquiv_genTensorProdLeft hsf.2.le hI hΛ hA' hB'⟩⟩

end SecondClaimAndMain2

end Papers.arxiv_1612_00926
