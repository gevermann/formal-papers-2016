module

public import Papers.arxiv_1606_08193.NPotent
public import Papers.arxiv_1606_08193.DetPrelims

/-!
# Matrix Weights, Abutments, and the Auxiliary Matrix `Z_f`

Formalizes the `lastIdx` / `castPredIdx` boundary-indexed versions of the last-column cofactor and
multilinear row-sum determinant identities, the Kronecker delta stabilization lemma for maps fixing
`lastIdx`, the `n`-potent weight and abutment functionals, and the auxiliary matrix `Z_f` together
with its kernel vector and determinant characterization from Darij Grinberg, Karthik Karnik, and
Anya Zhang, *From Chio Pivotal Condensation to the Matrix-Tree theorem*
(`arXiv:1606.08193v2`, `kazh-gen.tex`, revised 2026-05-07).

## Main declarations

All declarations live in `namespace Papers.arxiv_1606_08193`:

- **Boundary-indexed determinant identities**:
  - `det_eq_lastIdx_mul_det_castPredIdx`
  - `det_row_sum_mul_eq_sum_fixed_lastIdx`
- **Kronecker delta stabilization**:
  - `kroneckerDelta_iterate_sub_one_eq`
- **`n`-Potent weights and abutments**:
  - `nPotentWeight`, `nPotentWeight_def`, `map_nPotentWeight`
  - `nPotentAbut`, `nPotentAbut_def`, `map_nPotentAbut`, `nPotentAbut_eq_prod_erase`,
    `mul_nPotentAbut_eq_prod`, `nPotentAbut_eq_unit_inv_mul_prod`
- **The matrix `Z_f`, kernel vector `v_f`, and determinant characterization**:
  - `matZ`, `matZ_def`, `matZ_apply`, `matZ_apply_castPredIdx`, `matZ_apply_lastIdx`,
    `map_matZ`, `example_matZ_fin4`
  - `vecV`, `vecV_def`, `vecV_apply`, `vecVCol`, `vecVCol_def`, `vecVCol_apply`,
    `matZ_mulVec_vecV`, `matZ_mul_vecVCol`
  - `det_matZ_eq_one`, `det_matZ_eq_zero`

## Source correspondence

Anchored to `kazh-gen.tex` (`arXiv:1606.08193v2`, revised 2026-05-07):

- Section 2.2, Definition 2.7 (lines 300–323):
  `nPotentWeight`, `nPotentWeight_def`, `map_nPotentWeight`,
  `nPotentAbut`, `nPotentAbut_def`, `map_nPotentAbut`.
- Section 2.2, Remark 2.8 (lines 325–342; Appendix Section 4, lines 1739–1806):
  `nPotentAbut_eq_unit_inv_mul_prod` (part (a)), `mul_nPotentAbut_eq_prod`,
  `nPotentAbut_eq_prod_erase` (part (b)).
- Section 3.1, Lemma 3.2 (lines 604–641):
  `det_row_sum_mul_eq_sum_fixed_lastIdx`.
- Section 3.3, Corollary 3.6 (lines 929–935; Appendix Section 4, lines 2012–2041):
  `kroneckerDelta_iterate_sub_one_eq`.
- Section 3.4, Definition 3.8 (lines 1019–1028) and Example 3.9 (`n = 4`, lines 1030–1047):
  `matZ`, `matZ_def`, `matZ_apply`, `matZ_apply_castPredIdx`, `matZ_apply_lastIdx`,
  `map_matZ`, `example_matZ_fin4`.
- Section 3.4, Proposition 3.10 (Equation (10), lines 1051–1138):
  `vecV`, `vecV_def`, `vecV_apply`, `vecVCol`, `vecVCol_def`, `vecVCol_apply`,
  `matZ_mulVec_vecV`, `matZ_mul_vecVCol`.
- Section 3.4, Lemma 3.12 (Equation (11), lines 1151–1161):
  `det_eq_lastIdx_mul_det_castPredIdx`.
- Section 3.4, Proposition 3.13 (Equations (12)–(15), lines 1165–1323):
  `det_matZ_eq_one` (part (a)), `det_matZ_eq_zero` (part (b)).
-/

@[expose] public section

namespace Papers.arxiv_1606_08193

open Matrix

/-! ### 1. Boundary-Indexed Determinant Reduction and Row-Sum Expansion -/

/-- Lemma 3.12: if all entries above the bottom-right corner in column `lastIdx hn` of an `n × n`
matrix `A` over a commutative ring vanish (for `1 ≤ n`), then `A.det` equals
`A (lastIdx hn) (lastIdx hn)` times the determinant of the `(n - 1) × (n - 1)` submatrix indexed
by `castPredIdx`. -/
theorem det_eq_lastIdx_mul_det_castPredIdx {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ i : Fin (n - 1), A (castPredIdx i) (lastIdx hn) = 0) :
    A.det =
      A (lastIdx hn) (lastIdx hn) *
        (Matrix.of fun i j : Fin (n - 1) ↦ A (castPredIdx i) (castPredIdx j)).det := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finSuccEquiv hn
  let A' : Matrix (Fin ((n - 1) + 1)) (Fin ((n - 1) + 1)) K := A.submatrix e e
  have hcol' : ∀ i : Fin (n - 1), A' i.castSucc (Fin.last (n - 1)) = 0 := by
    intro i
    simpa only [A', e, Matrix.submatrix_apply, finSuccEquiv_castSucc, finSuccEquiv_last]
      using hcol i
  have hdet := det_eq_last_mul_det_castSucc A' hcol'
  rw [Matrix.det_submatrix_equiv_self e A] at hdet
  exact hdet

/-- Lemma 3.2: expanding the determinant of an `(n - 1) × (n - 1)` matrix over a commutative ring
(for `1 ≤ n`) with `(i, j)`-entry `∑ k : Fin n, b i k * d i j k` as a sum over self-maps
`f : Fin n → Fin n` fixing `lastIdx hn`. -/
theorem det_row_sum_mul_eq_sum_fixed_lastIdx {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (b : Fin (n - 1) → Fin n → K) (d : Fin (n - 1) → Fin (n - 1) → Fin n → K) :
    (Matrix.of fun i j : Fin (n - 1) ↦ ∑ k : Fin n, b i k * d i j k).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n ↦ f (lastIdx hn) = lastIdx hn),
        (∏ i : Fin (n - 1), b i (f (castPredIdx i))) *
          (Matrix.of fun i j : Fin (n - 1) ↦ d i j (f (castPredIdx i))).det := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finSuccEquiv hn
  have hmat :
      (Matrix.of fun i j : Fin (n - 1) ↦ ∑ k : Fin n, b i k * d i j k) =
        Matrix.of fun i j : Fin (n - 1) ↦ ∑ k : Fin ((n - 1) + 1), b i (e k) * d i j (e k) := by
    ext i j
    simp only [Matrix.of_apply]
    exact (Equiv.sum_comp e fun k ↦ b i k * d i j k).symm
  rw [hmat, det_row_sum_mul_eq_sum_fixed_last_succ
    (fun i k ↦ b i (e k)) (fun i j k ↦ d i j (e k))]
  refine Finset.sum_bij (fun g _ ↦ e ∘ g ∘ e.symm) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    simp only [Function.comp_apply, e, finSuccEquiv_symm_lastIdx, hg, finSuccEquiv_last]
  · intro g₁ _ g₂ _ h
    funext x
    have hx := congr($h (e x))
    simp only [Function.comp_apply, e.symm_apply_apply] at hx
    exact e.injective hx
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨e.symm ∘ f ∘ e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, e,
        finSuccEquiv_last, hf, finSuccEquiv_symm_lastIdx]
    · funext x
      simp only [Function.comp_apply, e.apply_symm_apply]
  · intro g _
    simp only [Function.comp_apply, e, finSuccEquiv_symm_castPredIdx]

/-! ### 2. Kronecker Delta Stabilization Under Iteration -/

/-- Corollary 3.6: if `f : Fin n → Fin n` fixes `lastIdx hn` (with `1 ≤ n`), then for any
`i : Fin n`, `kroneckerDelta (f^[n - 1] i) (lastIdx hn)` equals
`kroneckerDelta (f^[n] i) (lastIdx hn)`. -/
theorem kroneckerDelta_iterate_sub_one_eq {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Zero K] [One K]
    {f : Fin n → Fin n} (hf : f (lastIdx hn) = lastIdx hn) (i : Fin n) :
    (kroneckerDelta (f^[n - 1] i) (lastIdx hn) : K) =
      kroneckerDelta (f^[n] i) (lastIdx hn) := by
  have heq : f^[n] i = lastIdx hn ↔ f^[n - 1] i = lastIdx hn := by
    constructor
    · intro h
      exact (iterate_sub_one_eq_lastIdx_iff hn hf i).mpr ⟨n, h⟩
    · intro h
      calc
        f^[n] i = f^[(n - 1) + 1] i := congrArg (fun k ↦ f^[k] i) (Nat.sub_add_cancel hn).symm
        _ = f (f^[n - 1] i) := Function.iterate_succ_apply' f (n - 1) i
        _ = lastIdx hn := by rw [h, hf]
  by_cases h : f^[n - 1] i = lastIdx hn
  · have hn_eq : f^[n] i = lastIdx hn := heq.mpr h
    rw [h, hn_eq, kroneckerDelta_self]
  · have hn_ne : f^[n] i ≠ lastIdx hn := mt heq.mp h
    rw [kroneckerDelta_of_ne h, kroneckerDelta_of_ne hn_ne]

/-! ### 3. `n`-Potent Weights and Abutments -/

/-- Definition 2.7(a): the `n`-potent weight
`∏ i : Fin (n - 1), A (castPredIdx i) (f (castPredIdx i))` of an `n × n` matrix `A` over a
commutative monoid with respect to `f : Fin n → Fin n`. -/
def nPotentWeight {n : ℕ} {K : Type*} [CommMonoid K] (f : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) K) : K :=
  ∏ i : Fin (n - 1), A (castPredIdx i) (f (castPredIdx i))

/-- Definitional expansion of `nPotentWeight`. -/
theorem nPotentWeight_def {n : ℕ} {K : Type*} [CommMonoid K] (f : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) K) :
    nPotentWeight f A = ∏ i : Fin (n - 1), A (castPredIdx i) (f (castPredIdx i)) :=
  rfl

/-- Applying a monoid homomorphism entrywise to a matrix preserves `nPotentWeight`. -/
@[simp]
theorem map_nPotentWeight {n : ℕ} {K S F : Type*} [CommMonoid K] [CommMonoid S]
    [FunLike F K S] [MonoidHomClass F K S] (φ : F) (f : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) K) :
    φ (nPotentWeight f A) = nPotentWeight f (A.map φ) := by
  simp only [nPotentWeight_def, map_prod, Matrix.map_apply]

/-- Definition 2.7(b): the `n`-potent abutment of an `n × n` matrix `A` over a commutative ring
(for `2 ≤ n`) with respect to an `n`-potent map `f : Fin n → Fin n`. -/
def nPotentAbut {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K] {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) (A : Matrix (Fin n) (Fin n) K) :
    K :=
  A (lastIdx (Nat.le_trans (by decide) hn)) (lastIdx (Nat.le_trans (by decide) hn)) ^
      ((⟨(Finset.univ.filter fun i : Fin n ↦
        f i = lastIdx (Nat.le_trans (by decide) hn)).card,
        hf.two_le_card_filter_eq_lastIdx hn⟩ : {m : ℕ // 2 ≤ m}).1 - 2) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦
      f (castPredIdx i) ≠ lastIdx (Nat.le_trans (by decide) hn)),
      A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn))

/-- Definitional expansion of `nPotentAbut`. -/
theorem nPotentAbut_def {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K] {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) (A : Matrix (Fin n) (Fin n) K) :
    nPotentAbut hn hf A =
      A (lastIdx (Nat.le_trans (by decide) hn)) (lastIdx (Nat.le_trans (by decide) hn)) ^
          ((Finset.univ.filter fun i : Fin n ↦
            f i = lastIdx (Nat.le_trans (by decide) hn)).card - 2) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦
          f (castPredIdx i) ≠ lastIdx (Nat.le_trans (by decide) hn)),
          A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) :=
  rfl

/-- Applying a monoid homomorphism entrywise to a matrix preserves `nPotentAbut`. -/
@[simp]
theorem map_nPotentAbut {n : ℕ} (hn : 2 ≤ n) {K S F : Type*} [CommRing K] [CommRing S]
    [FunLike F K S] [MonoidHomClass F K S] {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) (φ : F)
    (A : Matrix (Fin n) (Fin n) K) :
    φ (nPotentAbut hn hf A) = nPotentAbut hn hf (A.map φ) := by
  simp only [nPotentAbut_def, map_mul, map_pow, map_prod, Matrix.map_apply]

/-- Remark 2.8(b): for `2 ≤ n`, an `n`-potent map `f`, and any `g : Fin (n - 1)` with
`f (castPredIdx g) = lastIdx _`, `nPotentAbut hn hf A` equals the product over all `i ≠ g` in
`Fin (n - 1)` of `A (f (castPredIdx i)) (lastIdx _)`. -/
theorem nPotentAbut_eq_prod_erase {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    {f : Fin n → Fin n} (hf : IsNPotent (Nat.le_trans (by decide) hn) f)
    (A : Matrix (Fin n) (Fin n) K) {g : Fin (n - 1)}
    (hg : f (castPredIdx g) = lastIdx (Nat.le_trans (by decide) hn)) :
    nPotentAbut hn hf A =
      ∏ i ∈ Finset.univ.erase g,
        A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f i = lastIdx hn1
  let U : Finset (Fin (n - 1)) := Finset.univ.erase g
  let Ueq : Finset (Fin (n - 1)) := U.filter fun i ↦ f (castPredIdx i) = lastIdx hn1
  let Une : Finset (Fin (n - 1)) := U.filter fun i ↦ f (castPredIdx i) ≠ lastIdx hn1
  have hS_ge : 2 ≤ S.card := hf.two_le_card_filter_eq_lastIdx hn
  have hlast_mem : lastIdx hn1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hf.map_last]
  have hg_mem : castPredIdx g ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hg]
  have hg_ne_last : castPredIdx g ≠ lastIdx hn1 := castPredIdx_ne_lastIdx hn1 g
  have himg :
      Ueq.image castPredIdx = (S.erase (lastIdx hn1)).erase (castPredIdx g) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true,
      true_and, Ueq, U, S]
    constructor
    · rintro ⟨i, ⟨hig, hfi⟩, rfl⟩
      exact ⟨fun h ↦ hig (castPredIdx_injective h), castPredIdx_ne_lastIdx hn1 i, hfi⟩
    · rintro ⟨hxg, hxlast, hfx⟩
      rcases eq_castPredIdx_or_eq_lastIdx hn1 x with ⟨i, rfl⟩ | rfl
      · exact ⟨i, ⟨fun hig ↦ hxg (congrArg castPredIdx hig), hfx⟩, rfl⟩
      · exact absurd rfl hxlast
  have hUeq_card : Ueq.card = S.card - 2 := by
    rw [← Finset.card_image_of_injective Ueq castPredIdx_injective, himg,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hg_ne_last, hg_mem⟩),
      Finset.card_erase_of_mem hlast_mem]
    omega
  have hUne_eq : Une = Finset.univ.filter fun i : Fin (n - 1) ↦
      f (castPredIdx i) ≠ lastIdx hn1 := by
    ext i
    simp only [Une, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      and_iff_right_iff_imp]
    intro hne heq
    exact hne (heq ▸ hg)
  have hsplit : (∏ i ∈ U, A (f (castPredIdx i)) (lastIdx hn1)) =
      (∏ i ∈ Ueq, A (f (castPredIdx i)) (lastIdx hn1)) *
        (∏ i ∈ Une, A (f (castPredIdx i)) (lastIdx hn1)) :=
    (Finset.prod_filter_mul_prod_filter_not U (fun i ↦ f (castPredIdx i) = lastIdx hn1)
      (fun i ↦ A (f (castPredIdx i)) (lastIdx hn1))).symm
  have hprod_eq : (∏ i ∈ Ueq, A (f (castPredIdx i)) (lastIdx hn1)) =
      A (lastIdx hn1) (lastIdx hn1) ^ (S.card - 2) := by
    calc
      (∏ i ∈ Ueq, A (f (castPredIdx i)) (lastIdx hn1))
        = ∏ _i ∈ Ueq, A (lastIdx hn1) (lastIdx hn1) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp only [Ueq, Finset.mem_filter] at hi
          rw [hi.2]
      _ = A (lastIdx hn1) (lastIdx hn1) ^ Ueq.card := Finset.prod_const _
      _ = A (lastIdx hn1) (lastIdx hn1) ^ (S.card - 2) := by rw [hUeq_card]
  rw [nPotentAbut_def, ← hUne_eq, ← hprod_eq, ← hsplit]

/-- Multiplying `nPotentAbut hn hf A` by the bottom-right corner entry
`A (lastIdx _) (lastIdx _)` yields the product over `Fin (n - 1)` of
`A (f (castPredIdx i)) (lastIdx _)`. -/
theorem mul_nPotentAbut_eq_prod {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    {f : Fin n → Fin n} (hf : IsNPotent (Nat.le_trans (by decide) hn) f)
    (A : Matrix (Fin n) (Fin n) K) :
    A (lastIdx (Nat.le_trans (by decide) hn)) (lastIdx (Nat.le_trans (by decide) hn)) *
        nPotentAbut hn hf A =
      ∏ i : Fin (n - 1),
        A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) := by
  obtain ⟨g, hg⟩ := hf.exists_castPredIdx_eq_lastIdx hn
  calc
    A (lastIdx (Nat.le_trans (by decide) hn)) (lastIdx (Nat.le_trans (by decide) hn)) *
          nPotentAbut hn hf A =
        A (f (castPredIdx g)) (lastIdx (Nat.le_trans (by decide) hn)) *
          ∏ i ∈ Finset.univ.erase g,
            A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) := by
      rw [nPotentAbut_eq_prod_erase hn hf A hg, hg]
    _ = ∏ i : Fin (n - 1),
          A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) :=
      Finset.mul_prod_erase Finset.univ
        (fun i : Fin (n - 1) ↦
          A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)))
        (Finset.mem_univ g)

/-- Remark 2.8(a): when the bottom-right corner entry `A (lastIdx _) (lastIdx _)` is a unit in
`K`, `nPotentAbut hn hf A` equals `(↑hu.unit⁻¹ : K)` times
`∏ i : Fin (n - 1), A (f (castPredIdx i)) (lastIdx _)`. -/
theorem nPotentAbut_eq_unit_inv_mul_prod {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    {f : Fin n → Fin n} (hf : IsNPotent (Nat.le_trans (by decide) hn) f)
    (A : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit
      (A (lastIdx (Nat.le_trans (by decide) hn))
        (lastIdx (Nat.le_trans (by decide) hn)))) :
    nPotentAbut hn hf A =
      (↑(hu.unit⁻¹) : K) *
        ∏ i : Fin (n - 1),
          A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) := by
  have hmul := mul_nPotentAbut_eq_prod hn hf A
  rw [← hu.unit_spec] at hmul
  calc
    nPotentAbut hn hf A = ((↑(hu.unit⁻¹) : K) * (hu.unit : K)) * nPotentAbut hn hf A := by
      simp only [Units.inv_mul, one_mul]
    _ = (↑(hu.unit⁻¹) : K) * ((hu.unit : K) * nPotentAbut hn hf A) := mul_assoc _ _ _
    _ = (↑(hu.unit⁻¹) : K) *
          ∏ i : Fin (n - 1),
            A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) := by
      rw [hmul]

/-! ### 4. The Auxiliary Matrix `Z_f`, Kernel Vector `v_f`, and Determinant Characterization -/

/-- Definition 3.8: the `n × n` matrix `Z_f` associated to a self-map `f : Fin n → Fin n`
(`1 ≤ n`) over a ring `K`, with `(i, j)`-entry `δ_{i, j} - (1 - δ_{i, lastIdx}) δ_{f i, j}`. -/
def matZ {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    (kroneckerDelta i j : K) -
      (1 - (kroneckerDelta i (lastIdx hn) : K)) * kroneckerDelta (f i) j

/-- Definitional expansion of `matZ`. -/
theorem matZ_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) :
    matZ hn (K := K) f =
      Matrix.of fun i j ↦
        (kroneckerDelta i j : K) -
          (1 - (kroneckerDelta i (lastIdx hn) : K)) * kroneckerDelta (f i) j :=
  rfl

/-- Entrywise evaluation of `matZ`. -/
@[simp, grind =]
theorem matZ_apply {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) (i j : Fin n) :
    matZ hn (K := K) f i j =
      (kroneckerDelta i j : K) -
        (1 - (kroneckerDelta i (lastIdx hn) : K)) * kroneckerDelta (f i) j :=
  rfl

/-- Entrywise evaluation of `matZ` on non-last rows `castPredIdx i`. -/
theorem matZ_apply_castPredIdx {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K]
    (f : Fin n → Fin n) (i : Fin (n - 1)) (j : Fin n) :
    matZ hn (K := K) f (castPredIdx i) j =
      (kroneckerDelta (castPredIdx i) j : K) - kroneckerDelta (f (castPredIdx i)) j := by
  rw [matZ_apply, kroneckerDelta_of_ne (castPredIdx_ne_lastIdx hn i), sub_zero, one_mul]

/-- Entrywise evaluation of `matZ` in the last row `lastIdx hn`. -/
theorem matZ_apply_lastIdx {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K]
    (f : Fin n → Fin n) (j : Fin n) :
    matZ hn (K := K) f (lastIdx hn) j = kroneckerDelta (lastIdx hn) j := by
  simp only [matZ_apply, kroneckerDelta_self, sub_self, zero_mul, sub_zero]

/-- Applying a ring homomorphism entrywise preserves `matZ`. -/
@[simp]
theorem map_matZ {n : ℕ} (hn : 1 ≤ n) {K S F : Type*} [Ring K] [Ring S]
    [FunLike F K S] [RingHomClass F K S] (φ : F) (f : Fin n → Fin n) :
    (matZ hn (K := K) f).map φ = matZ hn (K := S) f := by
  ext i j
  simp only [Matrix.map_apply, matZ_apply, map_sub, map_mul, map_one, map_kroneckerDelta]

/-- Example 3.9: explicit `4 × 4` example of `matZ` for `f = ![1, 3, 0, 3]`. -/
theorem example_matZ_fin4 {K : Type*} [Ring K] :
    matZ (by decide : 1 ≤ 4) (K := K) ![1, 3, 0, 3] =
      Matrix.of ![![1, -1, 0, 0], ![0, 1, 0, -1], ![-1, 0, 1, 0], ![0, 0, 0, 1]] := by
  have hlast : lastIdx (by decide : 1 ≤ 4) = 3 := Fin.ext rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matZ_apply, hlast]

/-- The vector `v_f` (Proposition 3.10) with `i`-th entry `1 - δ_{f^[n - 1] i, lastIdx}` over a
ring `K`. -/
def vecV {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) : Fin n → K :=
  fun i ↦ 1 - kroneckerDelta (f^[n - 1] i) (lastIdx hn)

/-- Definitional expansion of `vecV`. -/
theorem vecV_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) :
    vecV hn (K := K) f = fun i ↦ 1 - kroneckerDelta (f^[n - 1] i) (lastIdx hn) :=
  rfl

/-- Componentwise evaluation of `vecV`. -/
@[simp, grind =]
theorem vecV_apply {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) (i : Fin n) :
    vecV hn (K := K) f i = 1 - kroneckerDelta (f^[n - 1] i) (lastIdx hn) :=
  rfl

/-- The `n × 1` column matrix form of `vecV hn f`. -/
def vecVCol {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) :
    Matrix (Fin n) (Fin 1) K :=
  Matrix.of fun i _ ↦ vecV hn f i

/-- Definitional expansion of `vecVCol`. -/
theorem vecVCol_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n) :
    vecVCol hn (K := K) f = Matrix.of fun i _ ↦ vecV hn f i :=
  rfl

/-- Entrywise evaluation of `vecVCol`. -/
@[simp, grind =]
theorem vecVCol_apply {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] (f : Fin n → Fin n)
    (i : Fin n) (j : Fin 1) :
    vecVCol hn (K := K) f i j = vecV hn f i :=
  rfl

/-- Proposition 3.10 (vector form): when `f : Fin n → Fin n` fixes `lastIdx hn` (with `1 ≤ n`),
`vecV hn f` lies in the right kernel of `matZ hn f`. -/
theorem matZ_mulVec_vecV {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] {f : Fin n → Fin n}
    (hf : f (lastIdx hn) = lastIdx hn) :
    matZ hn (K := K) f *ᵥ vecV hn f = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, matZ_apply, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kroneckerDelta_mul, vecV_apply]
  have h1 : (kroneckerDelta (f^[n - 1] i) (lastIdx hn) : K) =
      kroneckerDelta (f^[n] i) (lastIdx hn) :=
    kroneckerDelta_iterate_sub_one_eq hn hf i
  have h2 : f^[n - 1] (f i) = f^[n] i := by
    have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hsub]
  rw [h1, h2]
  by_cases hi : i = lastIdx hn
  · subst hi
    have hfn : f^[n] (lastIdx hn) = lastIdx hn := Function.iterate_fixed hf n
    simp only [hfn, kroneckerDelta_self, sub_self, mul_zero]
  · simp only [kroneckerDelta_of_ne hi, zero_mul, sub_zero, one_mul, sub_self]

/-- Proposition 3.10 (column-matrix form): `matZ hn f * vecVCol hn f = 0`. -/
theorem matZ_mul_vecVCol {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Ring K] {f : Fin n → Fin n}
    (hf : f (lastIdx hn) = lastIdx hn) :
    matZ hn (K := K) f * vecVCol hn (K := K) f = 0 := by
  ext i j
  have hi := congr_fun (matZ_mulVec_vecV hn (K := K) hf) i
  simpa only [Matrix.mul_apply, vecVCol_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
    Pi.zero_apply] using hi

/-- Proposition 3.13(a): if `f : Fin n → Fin n` (`1 ≤ n`) is `n`-potent, then
`(matZ hn f).det = 1`. -/
theorem det_matZ_eq_one {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K] {f : Fin n → Fin n}
    (hf : IsNPotent hn f) :
    (matZ hn (K := K) f).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.one_apply, one_mul]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = lastIdx hn
    · subst hi
      rw [matZ_apply_lastIdx, kroneckerDelta_self]
    · have hne : f i ≠ i := hf.ne_self_of_ne_last hi
      simp only [matZ_apply, kroneckerDelta_self, kroneckerDelta_of_ne hne, mul_zero, sub_zero]
  · intro σ _ hσ
    obtain ⟨i, hσi, hσfi⟩ := hf.exists_perm_ne_and_ne hn hσ
    have hzero : matZ hn (K := K) f i (σ i) = 0 := by
      simp only [matZ_apply, kroneckerDelta_of_ne hσi.symm, kroneckerDelta_of_ne hσfi.symm,
        mul_zero, sub_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Proposition 3.13(b): if `f : Fin n → Fin n` (`1 ≤ n`) fixes `lastIdx hn` and is not
`n`-potent, then `(matZ hn f).det = 0`. -/
theorem det_matZ_eq_zero {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K] {f : Fin n → Fin n}
    (hf_last : f (lastIdx hn) = lastIdx hn) (hf : ¬ IsNPotent hn f) :
    (matZ hn (K := K) f).det = 0 := by
  have hnot : ¬ ∀ i : Fin n, f^[n - 1] i = lastIdx hn := fun hall ↦
    hf ((isNPotent_iff_forall_iterate_sub_one hn f).mpr ⟨hf_last, hall⟩)
  push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  have hker := det_smul_eq_zero_of_mulVec_eq_zero (matZ hn (K := K) f) (vecV hn f)
    (matZ_mulVec_vecV hn hf_last)
  have hcomp := congr_fun hker u
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecV_apply,
    kroneckerDelta_of_ne hu, sub_zero, mul_one] using hcomp

end Papers.arxiv_1606_08193
