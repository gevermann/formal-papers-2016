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

public import Papers.arxiv_1606_03791.UpperApproximation

/-!
# Subshift Block Inequalities and Code-Set Inclusion

Formalizes the six two-block shift inequalities over `{ξ_n, ξ_n^-, \overline{ξ_n},
\overline{ξ_n^-}}` and the resulting subshift of finite type `X_A^{(n)} ⊆ U'_{r_n}` from
Section 3.1 of Kong, Li, Lü, and de Vries (`arXiv:1606.03791`).

## Main declarations

* `Papers.arxiv_1606_03791.lemma32_subshift_block_ineqs`: all six strict/weak shift-block
  inequalities comparing two-block transitions against `θ_0 ⋯ θ_{2^{n+1} p - i - 1}` and its
  reflection.
* `Papers.arxiv_1606_03791.SubshiftState`, `Papers.arxiv_1606_03791.subshiftAdj`,
  `Papers.arxiv_1606_03791.subshiftBlock`: the 4-state directed graph and block coding of
  `X_A^{(n)}`.
* `Papers.arxiv_1606_03791.inSubshiftXAFrom`, `Papers.arxiv_1606_03791.inSubshiftXA`:
  follower sets `X_A^{(n)}(s₀)` and full subshift `X_A^{(n)}`.
* `Papers.arxiv_1606_03791.inSubshiftXA_shift_lt_upperBaseSeq`,
  `Papers.arxiv_1606_03791.reflectSeq_upperBaseSeq_lt_inSubshiftXA_shift`,
  `Papers.arxiv_1606_03791.subshiftXA_subset_univoqueCodeSet`: shift bounds and code-set
  inclusion `X_A^{(n)} ⊆ U'_{r_n}`.

## Source correspondence

* `main.tex`: Lemma 3.2 (`\label{lem:32}`, lines 447–463), Eq. `(3.2)` (`\label{eq:32}`,
  lines 449–455), Eq. `(3.3)` (`\label{eq:k33}`, lines 480–482), adjacency matrix `A`
  (lines 507–518), and Eq. `(3.4)` (`\label{eq:34}`, lines 521–523). Proved for general
  `IsAdmissibleBlock t`, generalizing `IsComponentBlock t` via `IsComponentBlock.isAdmissibleBlock`.
-/

public section

namespace Papers.arxiv_1606_03791

open PaperLib.Real.BetaExpansion

section Lemma32AndSubshift

private lemma wordLt_reflectWord_gtmPrefix_of_ge_two {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    wordLt (reflectWord (gtmPrefix t n)) (wordPred (gtmPrefix t n)) := by
  have hN_ge2 : 2 ≤ 2 ^ n * t.length := by
    simpa using Nat.mul_le_mul (Nat.pow_le_pow_right zero_lt_two hn) ht.length_pos
  rw [wordLt_iff_of_length_eq (by simp)]
  refine ⟨0, by rw [reflectWord_length, gtmPrefix_length]
                exact Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos,
    fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
  rw [reflectWord_getElem, wordPred_getElem_of_lt _ (by rw [gtmPrefix_length]; omega)]
  have hgp0 : (gtmPrefix t n)[0]'(by rw [gtmPrefix_length]; omega) = gtmLimit t 0 :=
    (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n 0 (by omega)).symm
  rw [hgp0]; exact gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht

/-- For every admissible block `t`, `n ≥ 1`, and `0 ≤ i < 2^n * t.length`, all six two-block
shift inequalities hold comparing `ξ_n`, `ξ_n^-`, `\overline{ξ_n}`, and `\overline{ξ_n^-}`
against `θ_0 ⋯ θ_{2^{n+1} p - i - 1}` and its reflection. -/
theorem lemma32_subshift_block_ineqs {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < 2 ^ n * t.length) :
    let ξ := gtmPrefix t n
    let ξ' := wordPred ξ
    let θ := List.ofFn fun j : Fin (2 ^ (n + 1) * t.length - i) ↦ gtmLimit t j
    (wordLt (reflectWord θ) ((ξ ++ reflectWord ξ).drop i) ∧
      wordLt ((ξ ++ reflectWord ξ).drop i) θ) ∧
    (wordLt (reflectWord θ) ((ξ ++ reflectWord ξ').drop i) ∧
      wordLe ((ξ ++ reflectWord ξ').drop i) θ) ∧
    (wordLt (reflectWord θ) ((ξ' ++ ξ).drop i) ∧
      wordLt ((ξ' ++ ξ).drop i) θ) ∧
    (wordLt (reflectWord θ) ((reflectWord ξ ++ ξ).drop i) ∧
      wordLt ((reflectWord ξ ++ ξ).drop i) θ) ∧
    (wordLe (reflectWord θ) ((reflectWord ξ ++ ξ').drop i) ∧
      wordLt ((reflectWord ξ ++ ξ').drop i) θ) ∧
    (wordLt (reflectWord θ) ((reflectWord ξ' ++ reflectWord ξ).drop i) ∧
      wordLt ((reflectWord ξ' ++ reflectWord ξ).drop i) θ) := by
  dsimp only
  set ξ := gtmPrefix t n
  set ξ' := wordPred ξ
  set N := 2 ^ n * t.length
  have h2N : 2 ^ (n + 1) * t.length = 2 * N := by ring
  have hξ_len : ξ.length = N := gtmPrefix_length t n
  have hξ'_len : ξ'.length = N := by simp [ξ', hξ_len]
  have hξ_ne : ξ ≠ [] := gtmPrefix_ne_nil ht.ne_nil n
  have href_ne : reflectWord ξ ≠ [] := by simpa using hξ_ne
  have href_last : (reflectWord ξ).getLast href_ne < Fin.last M :=
    reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt n
  have hξ_pos : 0 < ξ.getLast hξ_ne := gtmPrefix_getLast_pos ht.ne_nil ht.getLast_lt n
  let θ := List.ofFn fun j : Fin (2 ^ (n + 1) * t.length - i) ↦ gtmLimit t j
  have hθ_len : θ.length = 2 * N - i := by simp [θ, h2N]
  have hθ_eq : θ = (gtmPrefix t (n + 1)).take (2 * N - i) := by
    rw [gtmPrefix_eq_ofFn ht.ne_nil (n + 1)]
    refine List.ext_getElem (by simp [θ, h2N]) fun j hj _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
  have hsucc_eq : ξ ++ reflectWord ξ' = gtmPrefix t (n + 1) := by
    rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt n]; simp [ξ, ξ', reflectWord_wordPred]
  have h2 : wordLt (reflectWord θ) ((ξ ++ reflectWord ξ').drop i) ∧
      wordLe ((ξ ++ reflectWord ξ').drop i) θ := by
    rw [hsucc_eq, hθ_eq]; simpa [h2N] using gtmPrefix_ineq ht (n + 1) i (by rw [h2N]; omega)
  have hpred_eq : ξ ++ reflectWord ξ = wordPred (gtmPrefix t (n + 1)) := by
    rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt n,
      wordPred_append_of_ne_nil _ (by simpa using hξ_ne), wordPred_wordSucc href_ne href_last]
  have hθ_take : θ.take (N - i) = ξ.take (N - i) := by
    rw [hθ_eq, ← hsucc_eq, List.take_take, min_eq_left (by omega), List.take_append, hξ_len]
    have hzero : N - i - N = 0 := by omega
    simp [hzero]
  have hθ_split : θ = ξ.take (N - i) ++ θ.drop (N - i) := by
    conv_lhs => rw [← List.take_append_drop (N - i) θ, hθ_take]
  have h1 : wordLt (reflectWord θ) ((ξ ++ reflectWord ξ).drop i) ∧
      wordLt ((ξ ++ reflectWord ξ).drop i) θ := by
    have hdrop_pred : (ξ ++ reflectWord ξ).drop i =
        wordPred ((gtmPrefix t (n + 1)).drop i) := by
      rw [hpred_eq, wordPred_drop_eq_drop_wordPred (by rw [gtmPrefix_length, h2N]; omega)]
    have hdrop_ne : (gtmPrefix t (n + 1)).drop i ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop, gtmPrefix_length, h2N]; omega)
    have hdrop_last : 0 < ((gtmPrefix t (n + 1)).drop i).getLast hdrop_ne := by
      rw [List.getLast_drop]; exact gtmPrefix_getLast_pos ht.ne_nil ht.getLast_lt (n + 1)
    have hupper : wordLt ((ξ ++ reflectWord ξ).drop i) θ := by
      rw [hdrop_pred]
      exact wordLt_of_wordLt_of_wordLe (wordPred_wordLt hdrop_ne hdrop_last) (hsucc_eq ▸ h2.2)
    have hlower : wordLt (reflectWord θ) ((ξ ++ reflectWord ξ).drop i) := by
      have hsplit_lhs : reflectWord θ =
          reflectWord (ξ.take (N - i)) ++ reflectWord (θ.drop (N - i)) := by
        conv_lhs => rw [hθ_split, reflectWord_append]
      have hsplit_rhs : (ξ ++ reflectWord ξ).drop i = ξ.drop i ++ reflectWord ξ := by
        simp [List.drop_append, hξ_len, hi.le]
      rw [hsplit_lhs, hsplit_rhs]
      exact wordLt_append_left (by simp [hξ_len]) (gtmPrefix_ineq ht n i hi).1
    exact ⟨hlower, hupper⟩
  have h3 : wordLt (reflectWord θ) ((ξ' ++ ξ).drop i) ∧ wordLt ((ξ' ++ ξ).drop i) θ := by
    have hdrop_rhs : (ξ' ++ ξ).drop i = ξ'.drop i ++ ξ := by
      simp [List.drop_append, hξ'_len, hi.le]
    have hdrop_ξ' : ξ'.drop i = wordPred (ξ.drop i) :=
      wordPred_drop_eq_drop_wordPred (by rw [hξ_len]; exact hi)
    have hdrop_ne : ξ.drop i ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop, hξ_len]; omega)
    have hdrop_last : 0 < (ξ.drop i).getLast hdrop_ne := by rw [List.getLast_drop]; exact hξ_pos
    have hupper : wordLt ((ξ' ++ ξ).drop i) θ := by
      rw [hdrop_rhs, hθ_split, hdrop_ξ']
      exact wordLt_append_left (by simp [hξ_len])
        (wordLt_of_wordLt_of_wordLe (wordPred_wordLt hdrop_ne hdrop_last)
          (gtmPrefix_ineq ht n i hi).2)
    have hlower : wordLt (reflectWord θ) ((ξ' ++ ξ).drop i) := by
      rw [hdrop_rhs]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp only [List.drop_zero]
        have hθN : θ.take N = ξ := by
          have h1 := hθ_take; simp only [Nat.sub_zero] at h1
          exact h1.trans (by rw [← hξ_len, List.take_length])
        rw [← List.take_append_drop N θ, reflectWord_append, hθN]
        exact wordLt_append_left (by simp [hξ_len, hξ'_len])
          (wordLt_reflectWord_gtmPrefix_of_ge_two ht hn)
      · rw [hθ_split, reflectWord_append, hdrop_ξ']
        have hle_pre : wordLe (reflectWord (ξ.take (N - i))) (wordPred (ξ.drop i)) :=
          (wordLe_wordPred_iff_wordLt hdrop_ne (by simp [hξ_len]) hdrop_last).mpr
            (gtmPrefix_ineq ht n i hi).1
        have hlen_pre : (reflectWord (ξ.take (N - i))).length = (wordPred (ξ.drop i)).length := by
          simp [hξ_len]
        rcases (wordLe_iff_eq_or_wordLt hlen_pre).mp hle_pre with heq | hlt_pre
        · rw [heq]; refine wordLt_append_right
            (by simp only [reflectWord_length, List.length_drop, hθ_len, hξ_len]; omega) ?_
          have hdrop_θ : (reflectWord (θ.drop (N - i))).take i = reflectWord (ξ.drop (N - i)) := by
            rw [list_take_reflectWord_comm]; congr 1; rw [hθ_eq, ← hsucc_eq]
            refine List.ext_getElem
              (by simp only [List.length_take, List.length_drop, List.length_append,
                    reflectWord_length, hξ_len, hξ'_len]; omega) fun j hj _ ↦ ?_
            have hj' : j < i := by
              simp only [List.length_take, List.length_drop, List.length_append,
                reflectWord_length, hξ_len, hξ'_len] at hj; omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take,
              List.getElem_append_left (by rw [hξ_len]; omega), List.getElem_drop]
          have hlt_tail : wordLt (reflectWord (ξ.drop (N - i))) (ξ.take i) := by
            have hrev := (gtmPrefix_ineq ht n (N - i) (by omega)).1
            have hsub : 2 ^ n * t.length - (N - i) = i := by dsimp only [N]; omega
            simp only [hsub] at hrev
            have h1 := (wordLt_reflectWord_iff
              (by rw [reflectWord_length, List.length_take, List.length_drop, gtmPrefix_length]
                  dsimp only [N]; omega)).mpr hrev
            simpa only [reflectWord_reflectWord] using h1
          rw [← List.take_append_drop i (reflectWord (θ.drop (N - i))), hdrop_θ]
          conv_rhs => rw [← List.take_append_drop i ξ]
          exact wordLt_append_left
            (by simp only [reflectWord_length, List.length_drop, List.length_take, hξ_len]; omega)
            hlt_tail
        · exact wordLt_append_left hlen_pre hlt_pre
    exact ⟨hlower, hupper⟩
  have hsymm : ∀ {w : List (Fin (M + 1))}, w.length = 2 * N →
      (wordLt (reflectWord θ) (w.drop i) → wordLt ((reflectWord w).drop i) θ) ∧
      (wordLe (reflectWord θ) (w.drop i) → wordLe ((reflectWord w).drop i) θ) ∧
      (wordLt (w.drop i) θ → wordLt (reflectWord θ) ((reflectWord w).drop i)) ∧
      (wordLe (w.drop i) θ → wordLe (reflectWord θ) ((reflectWord w).drop i)) := by
    intro w hw; have hlen_w : (w.drop i).length = θ.length := by simp [hw, hθ_len]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [list_drop_reflectWord_comm, ← reflectWord_reflectWord θ,
        wordLt_reflectWord_iff (by simp [hlen_w])]; exact h
    · rw [list_drop_reflectWord_comm, ← reflectWord_reflectWord θ,
        wordLe_reflectWord_iff (by simp [hlen_w])]; exact h
    · rw [list_drop_reflectWord_comm, wordLt_reflectWord_iff (by simp [hlen_w])]; exact h
    · rw [list_drop_reflectWord_comm, wordLe_reflectWord_iff (by simp [hlen_w])]; exact h
  have hs1 := hsymm (w := ξ ++ reflectWord ξ) (by simp [hξ_len, two_mul])
  have hs2 := hsymm (w := ξ ++ reflectWord ξ') (by simp [hξ_len, hξ'_len, two_mul])
  have hs3 := hsymm (w := ξ' ++ ξ) (by simp [hξ_len, hξ'_len, two_mul])
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simpa [reflectWord_append] using And.intro (hs1.2.2.1 h1.2) (hs1.1 h1.1)
  · simpa [reflectWord_append] using And.intro (hs2.2.2.2 h2.2) (hs2.1 h2.1)
  · simpa [reflectWord_append] using And.intro (hs3.2.2.1 h3.2) (hs3.1 h3.1)

/-- The four states indexing blocks of length `2^n p` in the subshift of finite type `X_A^{(n)}`:
`ξ_n`, `ξ_n^-`, `\overline{ξ_n}`, and `\overline{ξ_n^-}`. -/
inductive SubshiftState : Type
  /-- Block state `ξ_n`. -/
  | xi
  /-- Block state `ξ_n^-`. -/
  | xiPred
  /-- Block state `\overline{ξ_n}`. -/
  | reflXi
  /-- Block state `\overline{ξ_n^-}`. -/
  | reflXiPred
  deriving DecidableEq, Repr

/-- Reflection involution on `SubshiftState` swapping `ξ_n ↔ \overline{ξ_n}` and
`ξ_n^- ↔ \overline{ξ_n^-}`. -/
def SubshiftState.reflect : SubshiftState → SubshiftState
  | .xi => .reflXi
  | .xiPred => .reflXiPred
  | .reflXi => .xi
  | .reflXiPred => .xiPred

/-- Definitional unfolding of `SubshiftState.reflect`. -/
lemma SubshiftState.reflect_def (s : SubshiftState) :
    s.reflect = match s with
      | .xi => .reflXi
      | .xiPred => .reflXiPred
      | .reflXi => .xi
      | .reflXiPred => .xiPred := (rfl)

@[simp] lemma SubshiftState.reflect_xi : SubshiftState.reflect .xi = .reflXi := (rfl)
@[simp] lemma SubshiftState.reflect_xiPred : SubshiftState.reflect .xiPred = .reflXiPred := (rfl)
@[simp] lemma SubshiftState.reflect_reflXi : SubshiftState.reflect .reflXi = .xi := (rfl)
@[simp] lemma SubshiftState.reflect_reflXiPred :
    SubshiftState.reflect .reflXiPred = .xiPred := (rfl)

@[simp] lemma SubshiftState.reflect_reflect (s : SubshiftState) : s.reflect.reflect = s := by
  cases s <;> rfl

/-- Adjacency relation `A` of the four-state subshift of finite type `X_A^{(n)}`. -/
def subshiftAdj : SubshiftState → SubshiftState → Bool
  | .xi, .reflXi | .xi, .reflXiPred => true
  | .xiPred, .xi => true
  | .reflXi, .xi | .reflXi, .xiPred => true
  | .reflXiPred, .reflXi => true
  | _, _ => false

/-- Definitional unfolding of `subshiftAdj`. -/
lemma subshiftAdj_def (s₁ s₂ : SubshiftState) :
    subshiftAdj s₁ s₂ = match s₁, s₂ with
      | .xi, .reflXi | .xi, .reflXiPred => true
      | .xiPred, .xi => true
      | .reflXi, .xi | .reflXi, .xiPred => true
      | .reflXiPred, .reflXi => true
      | _, _ => false := (rfl)

@[simp] lemma subshiftAdj_xi_reflXi : subshiftAdj .xi .reflXi = true := (rfl)
@[simp] lemma subshiftAdj_xi_reflXiPred : subshiftAdj .xi .reflXiPred = true := (rfl)
@[simp] lemma subshiftAdj_xiPred_xi : subshiftAdj .xiPred .xi = true := (rfl)
@[simp] lemma subshiftAdj_reflXi_xi : subshiftAdj .reflXi .xi = true := (rfl)
@[simp] lemma subshiftAdj_reflXi_xiPred : subshiftAdj .reflXi .xiPred = true := (rfl)
@[simp] lemma subshiftAdj_reflXiPred_reflXi : subshiftAdj .reflXiPred .reflXi = true := (rfl)

@[simp] lemma subshiftAdj_reflect (s₁ s₂ : SubshiftState) :
    subshiftAdj s₁.reflect s₂.reflect = subshiftAdj s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-- The block of length `2^n * t.length` corresponding to a state `s : SubshiftState`. -/
def subshiftBlock {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    SubshiftState → List (Fin (M + 1))
  | .xi => gtmPrefix t n
  | .xiPred => wordPred (gtmPrefix t n)
  | .reflXi => reflectWord (gtmPrefix t n)
  | .reflXiPred => reflectWord (wordPred (gtmPrefix t n))

/-- Definitional unfolding of `subshiftBlock`. -/
lemma subshiftBlock_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (s : SubshiftState) :
    subshiftBlock t n s = match s with
      | .xi => gtmPrefix t n
      | .xiPred => wordPred (gtmPrefix t n)
      | .reflXi => reflectWord (gtmPrefix t n)
      | .reflXiPred => reflectWord (wordPred (gtmPrefix t n)) := (rfl)

@[simp] lemma subshiftBlock_xi {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    subshiftBlock t n .xi = gtmPrefix t n := (rfl)

@[simp] lemma subshiftBlock_xiPred {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    subshiftBlock t n .xiPred = wordPred (gtmPrefix t n) := (rfl)

@[simp] lemma subshiftBlock_reflXi {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    subshiftBlock t n .reflXi = reflectWord (gtmPrefix t n) := (rfl)

@[simp] lemma subshiftBlock_reflXiPred {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    subshiftBlock t n .reflXiPred = reflectWord (wordPred (gtmPrefix t n)) := (rfl)

@[simp] lemma subshiftBlock_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (s : SubshiftState) :
    (subshiftBlock t n s).length = 2 ^ n * t.length := by
  cases s <;> simp

@[simp] lemma subshiftBlock_reflect {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (s : SubshiftState) :
    subshiftBlock t n s.reflect = reflectWord (subshiftBlock t n s) := by
  cases s <;> simp

/-- Sequences in the subshift `X_A^{(n)}` starting in state `s₀` (follower set `X_A^{(n)}(s₀)`). -/
def inSubshiftXAFrom {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (s₀ : SubshiftState) :
    Set (ℕ → Fin (M + 1)) :=
  {d | ∃ s : ℕ → SubshiftState, s 0 = s₀ ∧ (∀ k, subshiftAdj (s k) (s (k + 1)) = true) ∧
    ∀ k j (hj : j < 2 ^ n * t.length),
      d (k * (2 ^ n * t.length) + j) = (subshiftBlock t n (s k))[j]'(by simp [hj])}

/-- Definitional unfolding of `inSubshiftXAFrom`. -/
lemma inSubshiftXAFrom_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) (s₀ : SubshiftState) :
    inSubshiftXAFrom t n s₀ = {d | ∃ s : ℕ → SubshiftState, s 0 = s₀ ∧
      (∀ k, subshiftAdj (s k) (s (k + 1)) = true) ∧ ∀ k j (hj : j < 2 ^ n * t.length),
        d (k * (2 ^ n * t.length) + j) = (subshiftBlock t n (s k))[j]'(by simp [hj])} := (rfl)

@[simp] lemma mem_inSubshiftXAFrom_iff {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ)
    (s₀ : SubshiftState) (d : ℕ → Fin (M + 1)) :
    d ∈ inSubshiftXAFrom t n s₀ ↔ ∃ s : ℕ → SubshiftState, s 0 = s₀ ∧
      (∀ k, subshiftAdj (s k) (s (k + 1)) = true) ∧ ∀ k j (hj : j < 2 ^ n * t.length),
        d (k * (2 ^ n * t.length) + j) = (subshiftBlock t n (s k))[j]'(by simp [hj]) :=
  Iff.rfl

/-- The subshift of finite type `X_A^{(n)}` over states `{ξ_n, ξ_n^-, \overline{ξ_n},
\overline{ξ_n^-}}`. -/
def inSubshiftXA {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : Set (ℕ → Fin (M + 1)) :=
  {d | ∃ s₀, d ∈ inSubshiftXAFrom t n s₀}

/-- Definitional unfolding of `inSubshiftXA`. -/
lemma inSubshiftXA_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    inSubshiftXA t n = {d | ∃ s₀, d ∈ inSubshiftXAFrom t n s₀} := (rfl)

@[simp] lemma mem_inSubshiftXA_iff {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ)
    (d : ℕ → Fin (M + 1)) :
    d ∈ inSubshiftXA t n ↔ ∃ s₀, d ∈ inSubshiftXAFrom t n s₀ := Iff.rfl

/-- Prepending a state block `subshiftBlock t n s₁` along a valid edge `s₁ → s₀` keeps a
sequence in `X_A^{(n)}(s₁)`. -/
theorem prependWord_mem_inSubshiftXAFrom_of_edge {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ)
    {s₁ s₀ : SubshiftState} (hadj : subshiftAdj s₁ s₀ = true) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ inSubshiftXAFrom t n s₀) :
    prependWord (subshiftBlock t n s₁) d ∈ inSubshiftXAFrom t n s₁ := by
  obtain ⟨s, hs0, hs_adj, hs_dig⟩ := hd
  set N := 2 ^ n * t.length
  refine ⟨fun k ↦ if k = 0 then s₁ else s (k - 1), rfl, fun k ↦ ?_, fun k j hj ↦ ?_⟩
  · rcases k with _ | k
    · simpa [hs0] using hadj
    · simpa using hs_adj k
  · rcases k with _ | k
    · rw [zero_mul, zero_add, prependWord_of_lt _ _ (by simp [hj])]; simp
    · have hge : (subshiftBlock t n s₁).length ≤ (k + 1) * N + j := by
        rw [subshiftBlock_length]
        exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left N (by omega))
      rw [prependWord_of_le _ _ hge, subshiftBlock_length,
        show (k + 1) * N + j - N = k * N + j by simp only [Nat.succ_mul]; omega]
      simpa using hs_dig k j hj

/-- Digit-wise reflection preserves membership in the subshift `X_A^{(n)}`. -/
lemma reflectSeq_mem_inSubshiftXA_iff {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ)
    (d : ℕ → Fin (M + 1)) :
    reflectSeq d ∈ inSubshiftXA t n ↔ d ∈ inSubshiftXA t n := by
  suffices h : ∀ e, e ∈ inSubshiftXA t n → reflectSeq e ∈ inSubshiftXA t n from
    ⟨fun h' ↦ by simpa using h (reflectSeq d) h', h d⟩
  rintro e ⟨s₀, s, rfl, hs_adj, hs_dig⟩
  refine ⟨(s 0).reflect, fun k ↦ (s k).reflect, rfl, fun k ↦ by simp [hs_adj k], fun k j hj ↦ ?_⟩
  rw [reflectSeq_apply, hs_dig k j hj]; simp [reflectWord_getElem]

/-- Every `m`-shift of a sequence in `X_A^{(n)}` is strictly lexicographically smaller than
`upperBaseSeq t n`. -/
theorem inSubshiftXA_shift_lt_upperBaseSeq {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ inSubshiftXA t n) (m : ℕ) :
    toLex (shiftSeq^[m] d) < toLex (upperBaseSeq t n) := by
  obtain ⟨s₀, s, _, hs_adj, hs_dig⟩ := hd
  set N := 2 ^ n * t.length
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have h2N : 2 ^ (n + 1) * t.length = 2 * N := by ring
  set k := m / N; set i := m % N
  have hi : i < N := Nat.mod_lt m hN_pos
  have hm_eq : m = k * N + i := (Nat.div_add_mod' m N).symm
  let b₀ := subshiftBlock t n (s k); let b₁ := subshiftBlock t n (s (k + 1))
  let θ := List.ofFn fun j : Fin (2 ^ (n + 1) * t.length - i) ↦ gtmLimit t j
  have hlen_drop : ((b₀ ++ b₁).drop i).length = θ.length := by
    simp only [List.length_drop, List.length_append, b₀, b₁, subshiftBlock_length, θ,
      List.length_ofFn, h2N]; omega
  have hagree_d : ∀ j (hj : j < ((b₀ ++ b₁).drop i).length),
      shiftSeq^[m] d j = ((b₀ ++ b₁).drop i)[j] := fun j hj ↦ by
    have hj_lt : j < 2 * N - i := by
      simp only [List.length_drop, List.length_append, b₀, b₁, subshiftBlock_length] at hj; omega
    rw [shiftSeq_iterate, hm_eq, List.getElem_drop]
    by_cases hij : i + j < N
    · rw [List.getElem_append_left (by simp only [b₀, subshiftBlock_length]; exact hij),
        show j + (k * N + i) = k * N + (i + j) by omega, hs_dig k (i + j) hij]
    · rw [List.getElem_append_right (by simp only [b₀, subshiftBlock_length]; omega),
        show j + (k * N + i) = (k + 1) * N + (i + j - N) by rw [Nat.succ_mul]; omega,
        hs_dig (k + 1) (i + j - N) (by omega)]
      congr 1; simp [b₀, N]
  have hagree_up : ∀ j (hj : j < θ.length), upperBaseSeq t n j = θ[j] := fun j hj ↦ by
    have hj_lt : j < 2 * N - i := by simpa [θ, h2N] using hj
    rw [upperBaseSeq_agree_gtmLimit_two_mul ht n j (by rw [h2N]; omega)]; simp [θ]
  have hstrict : wordLt ((b₀ ++ b₁).drop i) θ →
      toLex (shiftSeq^[m] d) < toLex (upperBaseSeq t n) :=
    fun h ↦ lexLt_of_prefix_wordLt hlen_drop h hagree_d hagree_up
  have h32 := lemma32_subshift_block_ineqs ht hn hi
  dsimp only at h32
  have hadj_k := hs_adj k
  cases hsk : s k <;> cases hsk1 : s (k + 1) <;>
    simp only [hsk, hsk1, subshiftAdj] at hadj_k <;> cases hadj_k
  · exact hstrict (by simpa [b₀, b₁, hsk, hsk1] using h32.1.2)
  · have hle : wordLe ((b₀ ++ b₁).drop i) θ := by
      simpa [b₀, b₁, hsk, hsk1] using h32.2.1.2
    rcases (wordLe_iff_eq_or_wordLt hlen_drop).mp hle with heq | hlt
    · rcases Nat.eq_zero_or_pos i with hi0 | hi_pos
      · have hsk2 : s (k + 2) = .reflXi := by
          have h23 := hs_adj (k + 1); rw [hsk1] at h23
          cases h2v : s (k + 2) <;> simp [h2v, subshiftAdj] at h23 ⊢
        have href_ne : reflectWord (gtmPrefix t n) ≠ [] := by
          simpa using gtmPrefix_ne_nil ht.ne_nil n
        have href_last : (reflectWord (gtmPrefix t n)).getLast href_ne < Fin.last M :=
          reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt n
        have hv_len : (wordSucc (reflectWord (gtmPrefix t n))).length = N := by
          simp [gtmPrefix_length, N]
        let w₀ := (b₀ ++ b₁) ++ subshiftBlock t n (s (k + 2))
        let w₁ := (b₀ ++ b₁) ++ wordSucc (reflectWord (gtmPrefix t n))
        have hw₀_len : w₀.length = 3 * N := by
          simp only [w₀, List.length_append, b₀, b₁, subshiftBlock_length]; omega
        have hw₁_len : w₁.length = 3 * N := by
          simp only [w₁, List.length_append, b₀, b₁, subshiftBlock_length, hv_len]; omega
        have hlt_w : wordLt w₀ w₁ :=
          wordLt_append_right (by simp [hsk2, hv_len, N])
            (by simpa [hsk2] using wordLt_wordSucc href_ne href_last)
        refine lexLt_of_prefix_wordLt (hw₀_len.trans hw₁_len.symm) hlt_w (fun j hj ↦ ?_)
          (fun j hj ↦ ?_)
        · have hj3N : j < 3 * N := hw₀_len ▸ hj
          rw [shiftSeq_iterate]
          by_cases hj2N : j < 2 * N
          · have h1 := hagree_d j (by
              simp only [List.length_drop, List.length_append, b₀, b₁, subshiftBlock_length,
                hi0, ← two_mul]; exact hj2N)
            rw [shiftSeq_iterate] at h1; rw [h1]; simp only [hi0, List.drop_zero]; dsimp only [w₀]
            conv_rhs => rw [List.getElem_append_left (by
              simp only [List.length_append, b₀, b₁, subshiftBlock_length, ← two_mul]; exact hj2N)]
          · have hm_idx : j + m = (k + 2) * N + (j - 2 * N) := by
              rw [hm_eq, hi0]; have hstep : (k + 2) * N = k * N + 2 * N := by ring
              omega
            rw [hm_idx, hs_dig (k + 2) (j - 2 * N) (by omega)]
            dsimp only [w₀]
            rw [List.getElem_append_right
              (by simp only [List.length_append, b₀, b₁, subshiftBlock_length, ← two_mul]; omega)]
            have hsub : j - (b₀ ++ b₁).length = j - 2 * N := by
              simp only [List.length_append, b₀, b₁, subshiftBlock_length]; omega
            simp only [hsub]
        · have hj3N : j < 3 * N := hw₁_len ▸ hj
          by_cases hj2N : j < 2 * N
          · have heq_opt := congrArg (fun l ↦ l[j]?) heq
            rw [List.getElem?_eq_getElem (by
                simp only [List.length_drop, List.length_append, b₀, b₁, subshiftBlock_length,
                  hi0, ← two_mul]; exact hj2N),
              List.getElem?_eq_getElem (by
                simp only [θ, List.length_ofFn, h2N, hi0]; exact hj2N)] at heq_opt
            rw [hagree_up j (by simp only [θ, List.length_ofFn, h2N, hi0]; exact hj2N),
              ← Option.some.inj heq_opt]
            simp only [hi0, List.drop_zero]; dsimp only [w₁]
            conv_rhs => rw [List.getElem_append_left (by
              simp only [List.length_append, b₀, b₁, subshiftBlock_length, ← two_mul]; exact hj2N)]
          · dsimp only [w₁]
            rw [List.getElem_append_right
                (by simp only [List.length_append, b₀, b₁, subshiftBlock_length, ← two_mul]; omega),
              upperBaseSeq_apply ht.ne_nil n,
              prependWord_of_le _ _ (by rw [gtmPrefix_length]; omega)]
            simp only [periodicSeq_apply]
            have hlen_bb : (b₀ ++ b₁).length = 2 * N := by
              simp only [List.length_append, b₀, b₁, subshiftBlock_length]; omega
            have hmod : (j - (gtmPrefix t n).length) %
                (wordSucc (reflectWord (gtmPrefix t n))).length = j - (b₀ ++ b₁).length := by
              rw [gtmPrefix_length, hv_len, hlen_bb,
                show j - N = 1 * N + (j - 2 * N) by omega, Nat.add_mod, Nat.mul_mod_left,
                zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod]
      · exfalso
        have hlt_rev := (gtmPrefix_ineq ht n (N - i) (by omega)).1
        have hsub_rev : 2 ^ n * t.length - (N - i) = i := by dsimp only [N]; omega
        rw [hsub_rev] at hlt_rev
        have hgp_eq : ∀ (idx : ℕ) (hidx : idx < (gtmPrefix t n).length),
            (gtmPrefix t n)[idx] = gtmLimit t idx := fun idx hidx ↦ by
          refine (List.getElem_of_eq (gtmPrefix_eq_ofFn ht.ne_nil n) _).trans ?_
          rw [List.getElem_ofFn]
        have h_eq_slice : reflectWord ((gtmPrefix t n).take i) = (gtmPrefix t n).drop (N - i) := by
          refine List.ext_getElem
            (by simp only [reflectWord_length, List.length_take, List.length_drop,
                  gtmPrefix_length]; dsimp only [N]; omega) fun j hj _ ↦ ?_
          have hj_i : j < i := by
            simp only [reflectWord_length, List.length_take, gtmPrefix_length] at hj; omega
          have hidx : N - i + j < 2 * N - i := by omega
          have heq_opt := congrArg (fun l ↦ l[N - i + j]?) heq
          rw [List.getElem?_eq_getElem (by
              simp only [List.length_drop, List.length_append, b₀, b₁, subshiftBlock_length,
                ← two_mul]; exact hidx),
            List.getElem?_eq_getElem (by
              simp only [θ, List.length_ofFn, h2N]; exact hidx)] at heq_opt
          have hget := Option.some.inj heq_opt
          simp only [b₀, b₁, hsk, hsk1, subshiftBlock_xi, subshiftBlock_reflXiPred, θ,
            List.getElem_drop, List.getElem_ofFn] at hget
          rw [List.getElem_append_right (by simp only [gtmPrefix_length]; omega)] at hget
          have hidx_j : i + (N - i + j) - (gtmPrefix t n).length = j := by
            rw [gtmPrefix_length]; omega
          simp only [hidx_j] at hget
          rw [reflectWord_getElem, wordPred_getElem_of_lt _ (by rw [gtmPrefix_length]; omega),
            hgp_eq] at hget
          rw [reflectWord_getElem, List.getElem_take, List.getElem_drop, hgp_eq, hgp_eq]
          exact hget
        rw [h_eq_slice] at hlt_rev
        obtain ⟨_, _, _, hk⟩ := (wordLt_iff_of_length_eq rfl).mp hlt_rev
        exact lt_irrefl _ hk
    · exact hstrict hlt
  · exact hstrict (by simpa [b₀, b₁, hsk, hsk1] using h32.2.2.1.2)
  · exact hstrict (by simpa [b₀, b₁, hsk, hsk1] using h32.2.2.2.1.2)
  · exact hstrict (by simpa [b₀, b₁, hsk, hsk1] using h32.2.2.2.2.1.2)
  · exact hstrict (by simpa [b₀, b₁, hsk, hsk1] using h32.2.2.2.2.2.2)

/-- Every `m`-shift of a sequence in `X_A^{(n)}` is strictly lexicographically greater than
`reflectSeq (upperBaseSeq t n)`. -/
theorem reflectSeq_upperBaseSeq_lt_inSubshiftXA_shift {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ inSubshiftXA t n) (m : ℕ) :
    toLex (reflectSeq (upperBaseSeq t n)) < toLex (shiftSeq^[m] d) := by
  have hlt := inSubshiftXA_shift_lt_upperBaseSeq ht hn
    ((reflectSeq_mem_inSubshiftXA_iff t n d).mpr hd) m
  rwa [← reflectSeq_shift_iterate, ← reflectSeq_reflectSeq (upperBaseSeq t n),
    toLex_reflectSeq_lt_iff] at hlt

/-- For `0 < M`, admissible `t`, and `n ≥ 1`, `X_A^{(n)} ⊆ univoqueCodeSet M (upperBase M t n)`. -/
theorem subshiftXA_subset_univoqueCodeSet {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    inSubshiftXA t n ⊆ univoqueCodeSet M (upperBase M t n) := by
  intro d hd
  have hr_mem := upperBase_mem_univoqueBases hM ht hn
  have hr1 : 1 < upperBase M t n := (univoqueBases_subset_Ioc M hr_mem).1
  have hrM : upperBase M t n ≤ (M : ℝ) + 1 := (univoqueBases_subset_Ioc M hr_mem).2
  rw [mem_univoqueCodeSet_iff_shift hM hr1 hrM, upperBase_quasiGreedyExp hM ht hn]
  exact ⟨fun m _ ↦ inSubshiftXA_shift_lt_upperBaseSeq ht hn hd (m + 1),
    fun m _ ↦ reflectSeq_upperBaseSeq_lt_inSubshiftXA_shift ht hn hd (m + 1)⟩

end Lemma32AndSubshift

end Papers.arxiv_1606_03791
