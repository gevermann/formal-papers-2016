module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Wenxia Li, Fan Lü, Martijn de
   Vries, "Univoque bases and Hausdorff dimensions", arXiv:1606.03791,
   https://arxiv.org/abs/1606.03791. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_03791.SubshiftBlocks
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Affine IFS Embedding into the Subshift and Positive Dimension

Formalizes the two-branch contracting affine IFS embedding into the finite-type subshift
`X_A^{(n)}` and proves `0 < dim_H π_{M+1}(U'_r \ U'_{q_0^*})` for every `r ∈ (q_0^*, M + 1]` from
Section 3.1 of Kong, Li, Lü, and de Vries (`arXiv:1606.03791`).

## Main declarations

* `Papers.arxiv_1606_03791.embedWord₀`, `Papers.arxiv_1606_03791.embedWord₁`,
  `Papers.arxiv_1606_03791.embedBlock`: the two 3-block return cycles `w₀, w₁` of length
  `3 * 2^n * t.length` starting and ending at state `ξ_n`.
* `Papers.arxiv_1606_03791.embedSubshiftSeq`,
  `Papers.arxiv_1606_03791.embedSubshiftSeq_mem_inSubshiftXAFrom`,
  `Papers.arxiv_1606_03791.prependWord_reflect_embedSubshiftSeq_mem_inSubshiftXAFrom`:
  symbolic binary-tree embedding into `X_A^{(n)}(ξ_n)` and `X_A^{(n)}(\overline{ξ_n})`.
* `Papers.arxiv_1606_03791.subshiftIFS`,
  `Papers.arxiv_1606_03791.le_dimH_of_prependWord_embedSubshiftSeq`,
  `Papers.arxiv_1606_03791.pos_ofReal_neg_log_two_div_log_subshiftIFS_ratio`:
  separated affine Cantor IFS and reusable positive Hausdorff dimension lower bound.
* `Papers.arxiv_1606_03791.lemma33_dimH_pos`: for every admissible block `t` and every
  `r ∈ (q_0^*, M + 1]`, `0 < dim_H π_{M+1}(U'_r \ U'_{q_0^*})`.

## Source correspondence

* `main.tex`: Lemma 3.3 (`\label{lem:33}`, lines 497–502), Eq. `(3.4)` (`\label{eq:34}`,
  lines 521–523), and Eq. `(3.5)` (`\label{eq:35}`, lines 536–540). Proved for general
  `IsAdmissibleBlock t`, generalizing `IsComponentBlock t` via `IsComponentBlock.isAdmissibleBlock`.
-/

public section

namespace Papers.arxiv_1606_03791

open Filter Topology PaperLib PaperLib.Real.BetaExpansion
open scoped ENNReal

section Lemma33

/-- First 3-block return cycle `w₀ = ξ_n \overline{ξ_n} ξ_n^-` of length `3 * 2^n * t.length`
in `X_A^{(n)}`. -/
def embedWord₀ {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) :=
  gtmPrefix t n ++ reflectWord (gtmPrefix t n) ++ wordPred (gtmPrefix t n)

/-- Definitional unfolding of `embedWord₀`. -/
lemma embedWord₀_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    embedWord₀ t n = gtmPrefix t n ++ reflectWord (gtmPrefix t n) ++ wordPred (gtmPrefix t n) :=
  (rfl)

@[simp] lemma embedWord₀_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (embedWord₀ t n).length = 3 * (2 ^ n * t.length) := by
  simp only [embedWord₀_def, List.length_append, reflectWord_length, wordPred_length,
    gtmPrefix_length]; ring

/-- Second 3-block return cycle `w₁ = ξ_n \overline{ξ_n^-} \overline{ξ_n}` of length
`3 * 2^n * t.length` in `X_A^{(n)}`. -/
def embedWord₁ {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) :=
  gtmPrefix t n ++ reflectWord (wordPred (gtmPrefix t n)) ++ reflectWord (gtmPrefix t n)

/-- Definitional unfolding of `embedWord₁`. -/
lemma embedWord₁_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    embedWord₁ t n = gtmPrefix t n ++ reflectWord (wordPred (gtmPrefix t n)) ++
      reflectWord (gtmPrefix t n) := (rfl)

@[simp] lemma embedWord₁_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (embedWord₁ t n).length = 3 * (2 ^ n * t.length) := by
  simp only [embedWord₁_def, List.length_append, reflectWord_length, wordPred_length,
    gtmPrefix_length]; ring

/-- Branch block `embedWord₀ t n` (for `i = 0`) or `embedWord₁ t n` (for `i = 1`). -/
def embedBlock {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (i : Fin 2) : List (Fin (M + 1)) :=
  if i = 0 then embedWord₀ t n else embedWord₁ t n

/-- Definitional unfolding of `embedBlock`. -/
lemma embedBlock_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (i : Fin 2) :
    embedBlock t n i = if i = 0 then embedWord₀ t n else embedWord₁ t n := (rfl)

@[simp] lemma embedBlock_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (i : Fin 2) :
    (embedBlock t n i).length = 3 * (2 ^ n * t.length) := by rw [embedBlock_def]; split_ifs <;> simp

/-- Symbolic block concatenation of `w₀ = embedWord₀ t n` and `w₁ = embedWord₁ t n` along a
binary sequence `α : ℕ → Fin 2`. -/
def embedSubshiftSeq {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (α : ℕ → Fin 2) (k : ℕ) :
    Fin (M + 1) :=
  if ht : t = [] then 0 else
    let L := 3 * (2 ^ n * t.length)
    have hL : 0 < L := Nat.mul_pos (by omega)
      (Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht))
    (embedBlock t n (α (k / L)))[k % L]'(by rw [embedBlock_length]; exact Nat.mod_lt k hL)

/-- Definitional unfolding of `embedSubshiftSeq`. -/
lemma embedSubshiftSeq_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (α : ℕ → Fin 2) :
    embedSubshiftSeq t n α = fun k ↦ if ht : t = [] then 0 else
      let L := 3 * (2 ^ n * t.length)
      have hL : 0 < L := Nat.mul_pos (by omega)
        (Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht))
      (embedBlock t n (α (k / L)))[k % L]'(by rw [embedBlock_length]; exact Nat.mod_lt k hL) :=
  (rfl)

@[simp] lemma embedSubshiftSeq_apply {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n : ℕ) (α : ℕ → Fin 2) (k : ℕ) :
    embedSubshiftSeq t n α k =
      (embedBlock t n (α (k / (3 * (2 ^ n * t.length)))))[k % (3 * (2 ^ n * t.length))]'(by
        rw [embedBlock_length]
        exact Nat.mod_lt k (Nat.mul_pos (by omega)
          (Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)))) := by
  rw [embedSubshiftSeq_def]; simp [ht]

/-- Unfolding the first block `embedBlock t n (α 0)` from `embedSubshiftSeq t n α`. -/
lemma embedSubshiftSeq_prepend {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n : ℕ) (α : ℕ → Fin 2) :
    embedSubshiftSeq t n α = prependWord (embedBlock t n (α 0))
      (embedSubshiftSeq t n (fun j ↦ α (j + 1))) := by
  set L := 3 * (2 ^ n * t.length)
  have hL_pos : 0 < L := Nat.mul_pos (by omega)
    (Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht))
  ext k; rw [embedSubshiftSeq_apply ht]
  by_cases hk : k < L
  · rw [prependWord_of_lt _ _ (by rw [embedBlock_length]; exact hk)]
    simp only [show 3 * (2 ^ n * t.length) = L from rfl, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  · rw [prependWord_of_le _ _ (by rw [embedBlock_length]; omega), embedSubshiftSeq_apply ht]
    have hdiv : k / L = (k - L) / L + 1 := by
      conv_lhs => rw [show k = (k - L) + L by omega]
      rw [Nat.add_div_right _ hL_pos]
    have hmod : k % L = (k - L) % L := by
      conv_lhs => rw [show k = (k - L) + L by omega]
      rw [Nat.add_mod_right]
    simp only [embedBlock_length, show 3 * (2 ^ n * t.length) = L from rfl, hdiv, hmod]

/-- Every sequence `embedSubshiftSeq t n α` lies in the follower set `X_A^{(n)}(ξ_n)`. -/
theorem embedSubshiftSeq_mem_inSubshiftXAFrom {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n : ℕ) (α : ℕ → Fin 2) : embedSubshiftSeq t n α ∈ inSubshiftXAFrom t n .xi := by
  rw [mem_inSubshiftXAFrom_iff]
  set N := 2 ^ n * t.length; set L := 3 * N
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)
  have hL_pos : 0 < L := Nat.mul_pos (by omega) hN_pos
  let s : ℕ → SubshiftState := fun k ↦
    if k % 3 = 0 then .xi
    else if k % 3 = 1 then (if α (k / 3) = 0 then .reflXi else .reflXiPred)
    else (if α (k / 3) = 0 then .xiPred else .reflXi)
  refine ⟨s, by simp [s], fun k ↦ ?_, fun k j hj ↦ ?_⟩
  · have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk3 with h0 | h1 | h2
    · have h11 : (k + 1) % 3 = 1 := by omega
      have hdiv : (k + 1) / 3 = k / 3 := by omega
      dsimp only [s]; simp only [h0, h11, hdiv, Nat.one_ne_zero, ↓reduceIte]; split_ifs <;> simp
    · have h20 : (k + 1) % 3 ≠ 0 := by omega
      have h21 : (k + 1) % 3 ≠ 1 := by omega
      have hdiv : (k + 1) / 3 = k / 3 := by omega
      dsimp only [s]; simp only [h1, h20, h21, hdiv, Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> simp
    · have h0' : (k + 1) % 3 = 0 := by omega
      dsimp only [s]; simp only [h2, h0', show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; split_ifs <;> simp
  · rw [embedSubshiftSeq_apply ht]
    have hk_split : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hrem : k % 3 * N + j < L := by
      have hm : k % 3 * N ≤ 2 * N := Nat.mul_le_mul_right N (by omega)
      dsimp only [L]; omega
    have hsplit : k * N + j = L * (k / 3) + (k % 3 * N + j) := by
      calc k * N + j = (3 * (k / 3) + k % 3) * N + j := by rw [← hk_split]
        _ = (3 * N) * (k / 3) + (k % 3 * N + j) := by ring
    have hdiv_eq : (k * N + j) / L = k / 3 := by
      rw [hsplit, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod_eq : (k * N + j) % L = (k % 3) * N + j := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    refine (List.getElem_of_eq (congrArg (embedBlock t n) (congrArg α hdiv_eq)) _).trans ?_
    have hidx : (k * (2 ^ n * t.length) + j) % (3 * (2 ^ n * t.length)) = k % 3 * N + j := hmod_eq
    suffices ∀ (m : ℕ) (hm : m < (embedBlock t n (α (k / 3))).length), m = k % 3 * N + j →
        (embedBlock t n (α (k / 3)))[m] = (subshiftBlock t n (s k))[j]'(by simp [hj]) from
      this _ _ hidx
    rintro m hm rfl
    have hN' : 2 ^ n * t.length = N := rfl
    have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk3 with h0 | h1 | h2
    · dsimp only [s, embedBlock]; simp only [h0, ↓reduceIte, zero_mul, zero_add]
      split_ifs
      · refine (List.getElem_of_eq (by rw [embedWord₀_def, List.append_assoc]) _).trans ?_
        rw [List.getElem_append_left (by rw [gtmPrefix_length]; exact hj)]
        exact List.getElem_of_eq (subshiftBlock_xi t n).symm _
      · refine (List.getElem_of_eq (by rw [embedWord₁_def, List.append_assoc]) _).trans ?_
        rw [List.getElem_append_left (by rw [gtmPrefix_length]; exact hj)]
        exact List.getElem_of_eq (subshiftBlock_xi t n).symm _
    · dsimp only [s, embedBlock]; simp only [h1, ↓reduceIte, Nat.one_ne_zero, one_mul]
      have hidx1 : N + j - (gtmPrefix t n).length = j := by rw [gtmPrefix_length, hN']; omega
      split_ifs
      · refine (List.getElem_of_eq (by rw [embedWord₀_def, List.append_assoc]) _).trans ?_
        rw [List.getElem_append_right (by rw [gtmPrefix_length, hN']; omega)]; simp only [hidx1]
        rw [List.getElem_append_left (by rw [reflectWord_length, gtmPrefix_length]; exact hj)]
        exact List.getElem_of_eq (subshiftBlock_reflXi t n).symm _
      · refine (List.getElem_of_eq (by rw [embedWord₁_def, List.append_assoc]) _).trans ?_
        rw [List.getElem_append_right (by rw [gtmPrefix_length, hN']; omega)]; simp only [hidx1]
        rw [List.getElem_append_left
          (by rw [reflectWord_length, wordPred_length, gtmPrefix_length]; exact hj)]
        exact List.getElem_of_eq (subshiftBlock_reflXiPred t n).symm _
    · dsimp only [s, embedBlock]
      simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      split_ifs
      · refine (List.getElem_of_eq (embedWord₀_def t n) _).trans ?_
        rw [List.getElem_append_right (by
          simp only [List.length_append, reflectWord_length, gtmPrefix_length, hN']; omega)]
        have hidx2 : 2 * N + j - (gtmPrefix t n ++ reflectWord (gtmPrefix t n)).length = j := by
          simp only [List.length_append, reflectWord_length, gtmPrefix_length, hN']; omega
        simp only [hidx2]; exact List.getElem_of_eq (subshiftBlock_xiPred t n).symm _
      · refine (List.getElem_of_eq (embedWord₁_def t n) _).trans ?_
        rw [List.getElem_append_right (by
          simp only [List.length_append, reflectWord_length, wordPred_length,
            gtmPrefix_length, hN']; omega)]
        have hidx2 :
            2 * N + j - (gtmPrefix t n ++ reflectWord (wordPred (gtmPrefix t n))).length = j := by
          simp only [List.length_append, reflectWord_length, wordPred_length,
            gtmPrefix_length, hN']; omega
        simp only [hidx2]; exact List.getElem_of_eq (subshiftBlock_reflXi t n).symm _

/-- Every sequence `embedSubshiftSeq t n α` belongs to `X_A^{(n)}`. -/
theorem embedSubshiftSeq_mem_inSubshiftXA {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n : ℕ) (α : ℕ → Fin 2) : embedSubshiftSeq t n α ∈ inSubshiftXA t n := by
  rw [mem_inSubshiftXA_iff]; exact ⟨.xi, embedSubshiftSeq_mem_inSubshiftXAFrom ht n α⟩

/-- Prepending `\overline{ξ_n}` to `embedSubshiftSeq t n α` yields a sequence in the follower set
`X_A^{(n)}(\overline{ξ_n})`. -/
theorem prependWord_reflect_embedSubshiftSeq_mem_inSubshiftXAFrom {M : ℕ} {t : List (Fin (M + 1))}
    (ht : t ≠ []) (n : ℕ) (α : ℕ → Fin 2) :
    prependWord (reflectWord (gtmPrefix t n)) (embedSubshiftSeq t n α) ∈
      inSubshiftXAFrom t n .reflXi := by
  simpa using prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .reflXi) (s₀ := .xi) (by simp)
    (embedSubshiftSeq_mem_inSubshiftXAFrom ht n α)

/-- Two-branch contracting affine IFS on `ℝ` representing base-`(M + 1)` concatenation of
`w₀ = embedWord₀ t n` and `w₁ = embedWord₁ t n`. -/
noncomputable def subshiftIFS (M : ℕ) (t : List (Fin (M + 1))) (n : ℕ) : Fin 2 → ℝ → ℝ :=
  fun i u ↦ piBase ((M : ℝ) + 1) (appendZeroSeq (embedBlock t n i)) +
    (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)) * u

/-- Definitional unfolding of `subshiftIFS`. -/
lemma subshiftIFS_def (M : ℕ) (t : List (Fin (M + 1))) (n : ℕ) :
    subshiftIFS M t n = fun i u ↦ piBase ((M : ℝ) + 1) (appendZeroSeq (embedBlock t n i)) +
      (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)) * u := (rfl)

@[simp] lemma subshiftIFS_apply (M : ℕ) (t : List (Fin (M + 1))) (n : ℕ) (i : Fin 2) (u : ℝ) :
    subshiftIFS M t n i u =
      piBase ((M : ℝ) + 1) (appendZeroSeq (if i = 0 then embedWord₀ t n else embedWord₁ t n)) +
        (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)) * u := by
  dsimp only [subshiftIFS, embedBlock]

private lemma piBase_prependWord_eq {M : ℕ} (hM : 0 < M) (w : List (Fin (M + 1)))
    (d : ℕ → Fin (M + 1)) :
    piBase ((M : ℝ) + 1) (prependWord w d) =
      piBase ((M : ℝ) + 1) (appendZeroSeq w) +
        (((M : ℝ) + 1)⁻¹) ^ w.length * piBase ((M : ℝ) + 1) d := by
  have hq : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have h1 := piBase_eq_sum_add_shift hq (prependWord w d) w.length
  have h2 := piBase_eq_sum_add_shift hq (appendZeroSeq w) w.length
  rw [shiftSeq_iterate_prependWord] at h1
  rw [appendZeroSeq_def, shiftSeq_iterate_prependWord, piBase_zero, zero_div, add_zero] at h2
  have hsum :
      (∑ i ∈ Finset.range w.length, ((prependWord w d i).1 : ℝ) / ((M : ℝ) + 1) ^ (i + 1)) =
      ∑ i ∈ Finset.range w.length, ((prependWord w 0 i).1 : ℝ) / ((M : ℝ) + 1) ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiw : i < w.length := Finset.mem_range.mp hi
    rw [prependWord_of_lt _ _ hiw, prependWord_of_lt _ _ hiw]
  rw [appendZeroSeq_def, h1, hsum, ← h2, div_eq_mul_inv, inv_pow, mul_comm (piBase _ _)]

/-- Symbolic evaluation of `embedSubshiftSeq t n α` lies in every `k`-step IFS interval
`[ifsEval (subshiftIFS M t n) k α 0, ifsEval (subshiftIFS M t n) k α 1]`. -/
theorem piBase_embedSubshiftSeq_mem_ifsEval_Icc {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) (n : ℕ) (α : ℕ → Fin 2) (k : ℕ) :
    piBase ((M : ℝ) + 1) (embedSubshiftSeq t n α) ∈
      Set.Icc (Dynamics.ifsEval (subshiftIFS M t n) k α 0)
        (Dynamics.ifsEval (subshiftIFS M t n) k α 1) := by
  have hq : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hM_top : (M : ℝ) / (((M : ℝ) + 1) - 1) = 1 := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [add_sub_cancel_right, div_self hM0]
  have hslope : ∀ i u v, subshiftIFS M t n i u - subshiftIFS M t n i v =
      (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)) * (u - v) := fun i u v ↦ by
    simp only [subshiftIFS_apply]; ring
  induction k generalizing α with
  | zero =>
    rw [Dynamics.ifsEval_zero, Dynamics.ifsEval_zero]
    exact ⟨piBase_nonneg (by linarith) _, (piBase_le hq _).trans_eq hM_top⟩
  | succ k ih =>
    rw [Dynamics.ifsEval_succ_left, Dynamics.ifsEval_succ_left]
    have hpre : piBase ((M : ℝ) + 1) (embedSubshiftSeq t n α) =
        subshiftIFS M t n (α 0)
          (piBase ((M : ℝ) + 1) (embedSubshiftSeq t n fun j ↦ α (j + 1))) := by
      conv_lhs => rw [embedSubshiftSeq_prepend ht.ne_nil n α]
      rw [piBase_prependWord_eq hM, subshiftIFS_apply, embedBlock_length, embedBlock_def]
    rw [hpre]
    have hmem := ih (fun j ↦ α (j + 1))
    exact ⟨by rw [← Dynamics.ifsEval_one (subshiftIFS M t n) (fun _ ↦ α 0)]
              exact Dynamics.ifsEval_mono (by positivity) hslope 1 (fun _ ↦ α 0) hmem.1,
           by rw [← Dynamics.ifsEval_one (subshiftIFS M t n) (fun _ ↦ α 0)]
              exact Dynamics.ifsEval_mono (by positivity) hslope 1 (fun _ ↦ α 0) hmem.2⟩

/-- Uniqueness of the IFS limit point: any `x` in all nested IFS intervals equals
`piBase (M + 1) (embedSubshiftSeq t n α)`. -/
theorem eq_piBase_embedSubshiftSeq_of_forall_mem_ifsEval_Icc {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) (n : ℕ) (α : ℕ → Fin 2) {x : ℝ}
    (hx : ∀ k, x ∈ Set.Icc (Dynamics.ifsEval (subshiftIFS M t n) k α 0)
      (Dynamics.ifsEval (subshiftIFS M t n) k α 1)) :
    x = piBase ((M : ℝ) + 1) (embedSubshiftSeq t n α) := by
  set r := (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length))
  have hr₀ : 0 ≤ r := by positivity
  have hL_pos : 0 < 3 * (2 ^ n * t.length) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos)
  have hr₁ : r < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.succ_lt_succ hM))
      hL_pos.ne'
  have hslope : ∀ i u v, subshiftIFS M t n i u - subshiftIFS M t n i v = r * (u - v) :=
    fun i u v ↦ by simp only [subshiftIFS_apply, r]; ring
  have hdist : ∀ k, dist x (piBase ((M : ℝ) + 1) (embedSubshiftSeq t n α)) ≤ r ^ k := fun k ↦ by
    have hx_k := hx k; have hy_k := piBase_embedSubshiftSeq_mem_ifsEval_Icc hM ht n α k
    have hsub := Dynamics.ifsEval_sub hslope k α 1 0; rw [sub_zero, mul_one] at hsub
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx_k.1, hy_k.2], by linarith [hx_k.2, hy_k.1]⟩
  exact dist_le_zero.mp (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    (Filter.Eventually.of_forall hdist))

private lemma subshiftIFS_sep {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    subshiftIFS M t n 0 1 < subshiftIFS M t n 1 0 := by
  have hq : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hM_top : (M : ℝ) / (((M : ℝ) + 1) - 1) = 1 := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [add_sub_cancel_right, div_self hM0]
  set u := gtmPrefix t n
  set N := 2 ^ n * t.length
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hu_len : u.length = N := gtmPrefix_length t n
  have href_ne : reflectWord u ≠ [] := by simpa [u] using gtmPrefix_ne_nil ht.ne_nil n
  have href_last : (reflectWord u).getLast href_ne < Fin.last M :=
    reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt n
  let d₀ := prependWord (embedWord₀ t n) (fun _ ↦ Fin.last M)
  let d₁ := appendZeroSeq (embedWord₁ t n)
  have hT0 : subshiftIFS M t n 0 1 = piBase ((M : ℝ) + 1) d₀ := by
    simp only [subshiftIFS_apply, ↓reduceIte]
    rw [piBase_prependWord_eq hM, piBase_const_last hq, hM_top, embedWord₀_length, mul_one]
  have hT1 : subshiftIFS M t n 1 0 = piBase ((M : ℝ) + 1) d₁ := by
    simp only [subshiftIFS_apply, one_ne_zero, ↓reduceIte, mul_zero, add_zero]; rfl
  rw [hT0, hT1]
  have hd_agree : ∀ j < 2 * N - 1, d₀ j = d₁ j := fun j hj ↦ by
    have hlhs : d₀ j = (u ++ (reflectWord u ++ wordPred u))[j]'(by
        simp only [List.length_append, reflectWord_length, wordPred_length, hu_len]; omega) := by
      dsimp only [d₀]
      rw [prependWord_of_lt _ _ (by rw [embedWord₀_length]; omega)]
      exact List.getElem_of_eq (by rw [embedWord₀_def, List.append_assoc]) _
    have hrhs : d₁ j = (u ++ (wordSucc (reflectWord u) ++ reflectWord u))[j]'(by
        simp only [List.length_append, wordSucc_length, reflectWord_length, hu_len]; omega) := by
      dsimp only [d₁]
      rw [appendZeroSeq_of_lt _ (by rw [embedWord₁_length]; omega)]
      exact List.getElem_of_eq (by rw [embedWord₁_def, List.append_assoc, reflectWord_wordPred]) _
    rw [hlhs, hrhs]
    by_cases hjN : j < N
    · rw [List.getElem_append_left (by rw [hu_len]; exact hjN),
        List.getElem_append_left (by rw [hu_len]; exact hjN)]
    · conv_lhs =>
        rw [List.getElem_append_right (by rw [hu_len]; omega),
          List.getElem_append_left (by rw [reflectWord_length, hu_len]; omega)]
      conv_rhs =>
        rw [List.getElem_append_right (by rw [hu_len]; omega),
          List.getElem_append_left (by rw [wordSucc_length, reflectWord_length, hu_len]; omega),
          wordSucc_getElem_of_lt (reflectWord u) (by rw [reflectWord_length, hu_len]; omega)]
  have hd_diff : (d₁ (2 * N - 1) : ℝ) = (d₀ (2 * N - 1) : ℝ) + 1 := by
    have hlhs : d₀ (2 * N - 1) =
        (reflectWord u)[N - 1]'(by rw [reflectWord_length, hu_len]; omega) := by
      dsimp only [d₀]
      rw [prependWord_of_lt _ _ (by rw [embedWord₀_length]; omega)]
      have he1 := List.getElem_of_eq (by rw [embedWord₀_def, List.append_assoc])
        (by rw [embedWord₀_length]; omega : 2 * N - 1 < (embedWord₀ t n).length)
      rw [he1, List.getElem_append_right (by rw [hu_len]; omega),
        List.getElem_append_left (by rw [reflectWord_length, hu_len]; omega)]
      congr 1; rw [hu_len]; omega
    have hrhs : d₁ (2 * N - 1) = (wordSucc (reflectWord u))[N - 1]'(by
        rw [wordSucc_length, reflectWord_length, hu_len]; omega) := by
      dsimp only [d₁]; rw [appendZeroSeq_of_lt _ (by rw [embedWord₁_length]; omega)]
      have he1 := List.getElem_of_eq
        (by rw [embedWord₁_def, List.append_assoc, reflectWord_wordPred])
        (by rw [embedWord₁_length]; omega : 2 * N - 1 < (embedWord₁ t n).length)
      rw [he1, List.getElem_append_right (by rw [hu_len]; omega),
        List.getElem_append_left (by rw [wordSucc_length, reflectWord_length, hu_len]; omega)]
      congr 1; rw [hu_len]; omega
    rw [hlhs, hrhs, wordSucc_getElem]
    have hnot : ¬ (N - 1 + 1 < (reflectWord u).length) := by rw [reflectWord_length, hu_len]; omega
    have href_elem : (reflectWord u)[N - 1]'(by rw [reflectWord_length, hu_len]; omega) <
        Fin.last M := by
      simpa [List.getLast_eq_getElem, reflectWord_length, hu_len] using href_last
    simp only [hnot, ↓reduceIte, href_elem]; exact_mod_cast fin_val_add_one href_elem
  have htail_lt : piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₀) < 1 := by
    refine lt_of_le_of_ne ((piBase_le hq _).trans_eq hM_top) fun heq ↦ ?_
    have htop := (piBase_eq_top_iff hq).mp (heq.trans hM_top.symm)
    have h3N := congrFun htop (N - 1)
    rw [shiftSeq_iterate, show N - 1 + 2 * N = 3 * N - 1 by omega] at h3N
    have hd3N : d₀ (3 * N - 1) = (gtmIter t n).getLast (gtmIter_ne_nil ht.ne_nil n) := by
      dsimp only [d₀]; rw [prependWord_of_lt _ _ (by rw [embedWord₀_length]; omega)]
      have he1 := List.getElem_of_eq (embedWord₀_def t n)
        (by rw [embedWord₀_length]; omega : 3 * N - 1 < (embedWord₀ t n).length)
      rw [he1, List.getElem_append_right
        (by simp only [List.length_append, reflectWord_length, gtmPrefix_length]; omega)]
      simp only [List.length_append, reflectWord_length, gtmPrefix_length, N]
      have hidx : 3 * (2 ^ n * t.length) - 1 - (2 ^ n * t.length + 2 ^ n * t.length) =
          (gtmIter t n).length - 1 := by rw [gtmIter_length]; omega
      simp only [hidx, wordPred_gtmPrefix_eq_gtmIter ht.ne_nil ht.getLast_lt n,
        List.getLast_eq_getElem]
    rw [hd3N] at h3N; exact ne_of_lt (gtmIter_getLast_lt ht.ne_nil ht.getLast_lt n) h3N
  have h1 := piBase_eq_sum_add_shift hq d₁ (2 * N)
  have h0 := piBase_eq_sum_add_shift hq d₀ (2 * N)
  have hrange : 2 * N = (2 * N - 1) + 1 := by omega
  rw [hrange, Finset.sum_range_succ, ← hrange] at h1 h0
  have hsum_eq : (∑ j ∈ Finset.range (2 * N - 1), (d₁ j : ℝ) / ((M : ℝ) + 1) ^ (j + 1)) =
      ∑ j ∈ Finset.range (2 * N - 1), (d₀ j : ℝ) / ((M : ℝ) + 1) ^ (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hd_agree j (Finset.mem_range.mp hj)]
  have htail1 : 0 ≤ piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₁) := piBase_nonneg (by linarith) _
  have hqpow : (0 : ℝ) < ((M : ℝ) + 1) ^ (2 * N) := by positivity
  rw [h1, h0, hsum_eq, hd_diff]
  have hstep : piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₀) / ((M : ℝ) + 1) ^ (2 * N) <
      1 / ((M : ℝ) + 1) ^ (2 * N) +
        piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₁) / ((M : ℝ) + 1) ^ (2 * N) := by
    simpa [add_div] using div_lt_div_of_pos_right (by linarith :
      piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₀) <
        1 + piBase ((M : ℝ) + 1) (shiftSeq^[2 * N] d₁)) hqpow
  have hrw : ((d₀ (2 * N - 1) : ℝ) + 1) / ((M : ℝ) + 1) ^ (2 * N) =
      (d₀ (2 * N - 1) : ℝ) / ((M : ℝ) + 1) ^ (2 * N) + 1 / ((M : ℝ) + 1) ^ (2 * N) := by ring
  rw [hrw]; linarith

/-- Reusable affine-IFS Hausdorff dimension lower bound: if every
`π_{M+1}(p ⬝ embedSubshiftSeq t n α)` belongs to `S`, then
`-log 2 / log ((M + 1)^{-3 · 2^n |t|}) ≤ dimH S`. -/
theorem le_dimH_of_prependWord_embedSubshiftSeq {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) (n : ℕ)
    (p : List (Fin (M + 1))) {S : Set ℝ}
    (hmem : ∀ α : ℕ → Fin 2, piBase ((M : ℝ) + 1) (prependWord p (embedSubshiftSeq t n α)) ∈ S) :
    ENNReal.ofReal (-Real.log 2 /
        Real.log ((((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)))) ≤ dimH S := by
  have hq : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hM_top : (M : ℝ) / (((M : ℝ) + 1) - 1) = 1 := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [add_sub_cancel_right, div_self hM0]
  set L := 3 * (2 ^ n * t.length); set r := (((M : ℝ) + 1)⁻¹) ^ L
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) hL_pos.ne'
  set c₀ := piBase ((M : ℝ) + 1) (appendZeroSeq p); set s₀ := (((M : ℝ) + 1)⁻¹) ^ p.length
  have hs₀ : s₀ ≠ 0 := by positivity
  refine (Dynamics.le_dimH_of_affine_ifs_add_mul (N := 2) le_rfl hr₀ hr₁
    (T := subshiftIFS M t n) (fun i u v ↦ by simp only [subshiftIFS_apply]; ring)
    (fun i ↦ by
      simp only [subshiftIFS_apply, mul_zero, add_zero]; exact piBase_nonneg (by linarith) _)
    (fun i ↦ ?_) (fun i j hij ↦ ?_) c₀ hs₀ ?_).trans_eq rfl
  · rw [subshiftIFS_apply]
    have heq :
        piBase ((M : ℝ) + 1) (appendZeroSeq (if i = 0 then embedWord₀ t n else embedWord₁ t n)) +
          (((M : ℝ) + 1)⁻¹) ^ L =
        piBase ((M : ℝ) + 1) (prependWord (if i = 0 then embedWord₀ t n else embedWord₁ t n)
          (fun _ ↦ Fin.last M)) := by
      rw [piBase_prependWord_eq hM, piBase_const_last hq, hM_top, mul_one]
      congr 2; split_ifs <;> simp [L]
    rw [mul_one, heq]; exact (piBase_le hq _).trans_eq hM_top
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (subshiftIFS_sep hM ht n)
    · exact Or.inr (subshiftIFS_sep hM ht n)
    · exact absurd rfl hij
  · intro α x hx
    rw [eq_piBase_embedSubshiftSeq_of_forall_mem_ifsEval_Icc hM ht n α hx,
      ← piBase_prependWord_eq hM]
    exact hmem α

/-- Strict positivity of the Cantor-IFS dimension lower bound
`ENNReal.ofReal (-Real.log 2 / Real.log (((M + 1)⁻¹) ^ (3 * (2 ^ n * t.length))))`. -/
theorem pos_ofReal_neg_log_two_div_log_subshiftIFS_ratio {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) (n : ℕ) :
    0 < ENNReal.ofReal (-Real.log 2 /
      Real.log ((((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length)))) := by
  have hq : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hL_pos : 0 < 3 * (2 ^ n * t.length) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos)
  set r := (((M : ℝ) + 1)⁻¹) ^ (3 * (2 ^ n * t.length))
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) hL_pos.ne'
  rw [ENNReal.ofReal_pos]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos one_lt_two)) (Real.log_neg hr₀ hr₁)

private lemma lemma33_prefix_gt_gtmPrefix {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    let ξ := gtmPrefix t n; let ξ' := wordPred ξ; let rξ := reflectWord ξ; let rξ' := reflectWord ξ'
    wordLt (gtmPrefix t (n + 3)) (ξ ++ rξ' ++ rξ ++ ξ ++ rξ ++ ξ ++ rξ ++ ξ) := by
  dsimp only
  set ξ := gtmPrefix t n; set ξ' := wordPred ξ; set rξ := reflectWord ξ; set rξ' := reflectWord ξ'
  have hξ_ne : ξ ≠ [] := gtmPrefix_ne_nil ht.ne_nil n
  have hξ_pos : 0 < ξ.getLast hξ_ne := gtmPrefix_getLast_pos ht.ne_nil ht.getLast_lt n
  have hrξ_ne : rξ ≠ [] := by simpa [rξ] using hξ_ne
  have hrξ' : rξ' = wordSucc rξ := by simp [rξ', rξ, ξ']
  have hξ1 : gtmPrefix t (n + 1) = ξ ++ rξ' := by
    rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt n, hrξ']
  have hξ'_ne : ξ' ≠ [] := by simpa [ξ'] using hξ_ne
  have hrξ1 : wordSucc (reflectWord (gtmPrefix t (n + 1))) = rξ ++ ξ := by
    rw [hξ1, reflectWord_append, show reflectWord ξ = rξ by rfl,
      show reflectWord rξ' = ξ' by simp [rξ'], wordSucc_append_of_ne_nil _ hξ'_ne,
      wordSucc_wordPred hξ_ne hξ_pos]
  have hξ2 : gtmPrefix t (n + 2) = ξ ++ rξ' ++ rξ ++ ξ := by
    rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt (n + 1), hrξ1, hξ1]; simp only [List.append_assoc]
  have hrξ2 : wordSucc (reflectWord (gtmPrefix t (n + 2))) = rξ ++ ξ' ++ ξ ++ rξ' := by
    rw [hξ2]; simp only [reflectWord_append, show reflectWord ξ = rξ by rfl,
      show reflectWord rξ = ξ by simp [rξ], show reflectWord rξ' = ξ' by simp [rξ']]
    rw [wordSucc_append_of_ne_nil _ hrξ_ne, ← hrξ']
  rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt (n + 2), hrξ2, hξ2]; simp only [List.append_assoc]
  iterate 5 refine wordLt_append_right (by simp [ξ', rξ, rξ']) ?_
  exact wordLt_append_left (by simp [ξ']) (wordPred_wordLt hξ_ne hξ_pos)

/-- For `0 < M`, every admissible block `t`, and every `r ∈ (univoqueComponentRight M t, M + 1]`,
the projected difference `π_{M+1}(U'_r \ U'_{q_0^*})` has strictly positive Hausdorff dimension. -/
theorem lemma33_dimH_pos {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {r : ℝ} (hr_gt : univoqueComponentRight M t < r) (hr_le : r ≤ (M : ℝ) + 1) :
    0 < dimH (piBase ((M : ℝ) + 1) ''
      (univoqueCodeSet M r \ univoqueCodeSet M (univoqueComponentRight M t))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_upperBase hM ht).eventually (gt_mem_nhds hr_gt))
  set n := max 1 N₀
  have hn : 1 ≤ n := le_max_left 1 N₀
  have hr_n : upperBase M t n < r := hN₀ n (le_max_right 1 N₀)
  have hr_n_1 : 1 < upperBase M t n :=
    (univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hn)).1
  have hq0_1 : 1 < univoqueComponentRight M t :=
    (univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht)).1
  have hr_n2_lt : univoqueComponentRight M t < upperBase M t (n + 2) :=
    univoqueComponentRight_lt_upperBase hM ht (by omega)
  have hr_n2_M : upperBase M t (n + 2) ≤ (M : ℝ) + 1 :=
    (univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht (n := n + 2) (by omega))).2
  set ξ := gtmPrefix t n; set ξ' := wordPred ξ; set rξ := reflectWord ξ; set rξ' := reflectWord ξ'
  set N := 2 ^ n * t.length
  obtain ⟨w7, hw7_def⟩ : ∃ w, w = ξ ++ rξ' ++ rξ ++ ξ ++ rξ ++ ξ ++ rξ := ⟨_, rfl⟩
  let c8 := ξ' ++ w7
  have hw7_len : w7.length = 7 * N := by
    simp only [hw7_def, List.length_append, reflectWord_length, wordPred_length, gtmPrefix_length,
      ξ, rξ, rξ', ξ', N]; ring
  have hc8_len : c8.length = 8 * N := by
    simp only [c8, List.length_append, hw7_len, wordPred_length, gtmPrefix_length, ξ', ξ, N]; omega
  have hsub : ∀ α : ℕ → Fin 2,
      prependWord c8 (embedSubshiftSeq t n α) ∈
        univoqueCodeSet M r \ univoqueCodeSet M (univoqueComponentRight M t) := by
    intro α; set d := prependWord c8 (embedSubshiftSeq t n α)
    have hd_XA : d ∈ inSubshiftXA t n := by
      have he0 := embedSubshiftSeq_mem_inSubshiftXAFrom ht.ne_nil n α
      have he1 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .reflXi) (by simp) he0
      have he2 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .xi) (by simp) he1
      have he3 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .reflXi) (by simp) he2
      have he4 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .xi) (by simp) he3
      have he5 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .reflXi) (by simp) he4
      have he6 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .reflXiPred) (by simp) he5
      have he7 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .xi) (by simp) he6
      have he8 := prependWord_mem_inSubshiftXAFrom_of_edge t n (s₁ := .xiPred) (by simp) he7
      rw [mem_inSubshiftXA_iff]; refine ⟨.xiPred, ?_⟩
      simpa only [d, c8, hw7_def, subshiftBlock_xi, subshiftBlock_xiPred, subshiftBlock_reflXi,
        subshiftBlock_reflXiPred, ← List.append_assoc, prependWord_append] using he8
    refine ⟨univoqueCodeSet_mono hM hr_n_1 hr_n.le hr_le
      (subshiftXA_subset_univoqueCodeSet hM ht hn hd_XA), fun hd_q0 ↦ ?_⟩
    have hd_rn2 : d ∈ univoqueCodeSet M (upperBase M t (n + 2)) :=
      univoqueCodeSet_mono hM hq0_1 hr_n2_lt.le hr_n2_M hd_q0
    have hrn2_1 : 1 < upperBase M t (n + 2) :=
      (univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht (n := n + 2) (by omega))).1
    rw [mem_univoqueCodeSet_iff_shift hM hrn2_1 hr_n2_M] at hd_rn2
    have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
    have hξ_len : ξ.length = N := gtmPrefix_length t n
    have hξ'_len : ξ'.length = N := by simp [ξ', hξ_len]
    have hd_last : d (N - 1) < Fin.last M := by
      dsimp only [d, c8]
      rw [prependWord_of_lt _ _ (by rw [hc8_len]; omega),
        List.getElem_append_left (by rw [hξ'_len]; omega)]
      have hξ'_eq : ξ'[N - 1]'(by rw [hξ'_len]; omega) =
          (gtmIter t n)[N - 1]'(by rw [gtmIter_length]; omega) :=
        List.getElem_of_eq (wordPred_gtmPrefix_eq_gtmIter ht.ne_nil ht.getLast_lt n) _
      rw [hξ'_eq]
      simpa [List.getLast_eq_getElem, gtmIter_length, N] using
        gtmIter_getLast_lt ht.ne_nil ht.getLast_lt n
    have hshift_lt := hd_rn2.1 (N - 1) hd_last
    rw [show N - 1 + 1 = N by omega, upperBase_quasiGreedyExp hM ht (by omega)] at hshift_lt
    let w_d := w7 ++ ξ
    have hw_d_len : w_d.length = 8 * N := by
      simp only [w_d, List.length_append, hw7_len, hξ_len]; omega
    have hw_gtm_len : (gtmPrefix t (n + 3)).length = w_d.length := by
      rw [gtmPrefix_length, hw_d_len]; ring
    have hagree_gtm : ∀ j (hj : j < (gtmPrefix t (n + 3)).length),
        upperBaseSeq t (n + 2) j = (gtmPrefix t (n + 3))[j] := fun j hj ↦ by
      have hj_pow : j < 2 ^ (n + 3) * t.length := by simpa [gtmPrefix_length] using hj
      rw [upperBaseSeq_agree_gtmLimit_two_mul ht (n + 2) j hj_pow]
      exact gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 3) j hj_pow
    have hagree_d : ∀ j (hj : j < w_d.length), shiftSeq^[N] d j = w_d[j] := fun j hj ↦ by
      have hj8N : j < 8 * N := hw_d_len ▸ hj
      rw [shiftSeq_iterate]; dsimp only [d]
      by_cases hj7 : j < 7 * N
      · rw [prependWord_of_lt _ _ (by rw [hc8_len]; omega)]
        have hc8_eq : c8 = ξ' ++ w7 := rfl
        have hw_d_eq : w_d = w7 ++ ξ := rfl
        refine (List.getElem_of_eq hc8_eq _).trans ?_
        rw [List.getElem_append_right (by rw [hξ'_len]; omega)]
        have h1 : w7[j + N - ξ'.length]'(by rw [hw7_len, hξ'_len]; omega) =
            (w7 ++ ξ)[j]'(by rw [List.length_append, hw7_len, hξ_len]; omega) := by
          rw [List.getElem_append_left (by rw [hw7_len]; exact hj7)]; congr 1; rw [hξ'_len]; omega
        exact h1.trans (List.getElem_of_eq hw_d_eq.symm _)
      · rw [prependWord_of_le _ _ (by rw [hc8_len]; omega)]
        have hrem : j + N - c8.length = j - 7 * N := by rw [hc8_len]; omega
        rw [hrem, embedSubshiftSeq_prepend ht.ne_nil n α,
          prependWord_of_lt _ _ (by rw [embedBlock_length]; omega)]
        have hpref_eq : (embedBlock t n (α 0))[j - 7 * N]'(by rw [embedBlock_length]; omega) =
            ξ[j - 7 * N]'(by rw [hξ_len]; omega) := by
          rw [List.getElem_of_eq (embedBlock_def t n (α 0)) _]
          split_ifs
          · have he1 := List.getElem_of_eq (by rw [embedWord₀_def, List.append_assoc])
              (by rw [embedWord₀_length]; omega : j - 7 * N < (embedWord₀ t n).length)
            exact he1.trans (List.getElem_append_left (by rw [hξ_len]; omega))
          · have he1 := List.getElem_of_eq (by rw [embedWord₁_def, List.append_assoc])
              (by rw [embedWord₁_length]; omega : j - 7 * N < (embedWord₁ t n).length)
            exact he1.trans (List.getElem_append_left (by rw [hξ_len]; omega))
        rw [hpref_eq]; dsimp only [w_d]
        rw [List.getElem_append_right (by rw [hw7_len]; omega)]; simp only [hw7_len]
    have hgt := lemma33_prefix_gt_gtmPrefix ht n; dsimp only at hgt
    have hw_eq : ξ ++ rξ' ++ rξ ++ ξ ++ rξ ++ ξ ++ rξ ++ ξ = w_d := by
      dsimp only [w_d]; rw [hw7_def]
    rw [hw_eq] at hgt
    exact lt_irrefl _
      (lt_trans hshift_lt (lexLt_of_prefix_wordLt hw_gtm_len hgt hagree_gtm hagree_d))
  refine lt_of_lt_of_le (pos_ofReal_neg_log_two_div_log_subshiftIFS_ratio hM ht n)
    (le_dimH_of_prependWord_embedSubshiftSeq hM ht n c8 fun α ↦ ⟨_, hsub α, rfl⟩)

end Lemma33

end Papers.arxiv_1606_03791
