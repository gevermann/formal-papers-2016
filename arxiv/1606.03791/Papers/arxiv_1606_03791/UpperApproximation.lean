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

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Components

/-!
# Upper Approximating Univoque Bases

Formalizes the strictly decreasing sequence of univoque bases `r_n → q_0^*` from Section 3.1 of
Kong, Li, Lü, and de Vries (`arXiv:1606.03791`), together with finite-word and generalized
Thue–Morse prefix helpers used across the subshift and Hausdorff dimension arguments.

## Main declarations

* `list_take_reflectWord_comm`, `list_drop_reflectWord_comm`: commutation of `List.take` and
  `List.drop` with `reflectWord` (used across `SubshiftBlocks.lean` and `DimensionLower.lean`).
* `Papers.arxiv_1606_03791.xiPrefix`: prefix block `ξ_n = θ_0 ⋯ θ_{2^n p - 1}` of `gtmLimit t`.
* `Papers.arxiv_1606_03791.upperBaseSeq`: eventually periodic sequence
  `θ_0 ⋯ θ_{2^n p - 1} (θ_{2^n p} ⋯ θ_{2^{n+1} p - 1})^∞`.
* `Papers.arxiv_1606_03791.upperBase`: `n`-th upper approximating univoque base `r_n ∈ U(M)`.
* `Papers.arxiv_1606_03791.lemma31_upperBase`: bundled statement that `r_n ∈ U(M)`,
  `α(r_n) = β(r_n) = upperBaseSeq t n`, `q_0^* < r_n`, `(r_n)` is strictly decreasing, and
  `r_n → q_0^*` as `n → ∞`.

## Source correspondence

* `main.tex`: Lemma 3.1 (`\label{lem:31}`, lines 377–384) and Eq. `(3.1)` (`\label{eq:31}`,
  lines 392–395). Proved for general `IsAdmissibleBlock t`, which strictly generalizes connected
  component generators `IsComponentBlock t` via `IsComponentBlock.isAdmissibleBlock`.
-/

public section

namespace Papers.arxiv_1606_03791

open Filter Topology PaperLib.Real.BetaExpansion

section Helpers

/-- Incrementing a non-maximal digit in `Fin (M + 1)` adds `1` to its underlying natural value. -/
lemma fin_val_add_one {M : ℕ} {a : Fin (M + 1)} (ha : a < Fin.last M) :
    (a + 1 : Fin (M + 1)).1 = a.1 + 1 := by
  rw [Fin.lt_def, Fin.val_last] at ha
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega))
  rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ ha)

/-- `List.take` commutes with digit-wise reflection `reflectWord`. -/
lemma list_take_reflectWord_comm {M : ℕ} (w : List (Fin (M + 1))) (k : ℕ) :
    (reflectWord w).take k = reflectWord (w.take k) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_take, reflectWord_getElem]

/-- `List.drop` commutes with digit-wise reflection `reflectWord`. -/
lemma list_drop_reflectWord_comm {M : ℕ} (w : List (Fin (M + 1))) (k : ℕ) :
    (reflectWord w).drop k = reflectWord (w.drop k) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_drop, reflectWord_getElem]

/-- Dropping a proper prefix `i < w.length` commutes with `wordSucc`. -/
lemma wordSucc_drop_eq_drop_wordSucc {M : ℕ} {w : List (Fin (M + 1))} {i : ℕ} (hi : i < w.length) :
    (wordSucc w).drop i = wordSucc (w.drop i) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj_drop : j < (w.drop i).length := by
    simp only [List.length_drop, wordSucc_length] at hj ⊢; omega
  rw [List.getElem_drop, wordSucc_getElem, wordSucc_getElem]
  by_cases hlast : j + 1 < (w.drop i).length
  · have h1 : i + j + 1 < w.length := by simp only [List.length_drop] at hlast; omega
    simp only [h1, ↓reduceIte, hlast, List.getElem_drop]
  · have h1 : ¬ (i + j + 1 < w.length) := by simp only [List.length_drop] at hlast; omega
    simp only [h1, ↓reduceIte, hlast, List.getElem_drop]

/-- Dropping a proper prefix `i < w.length` commutes with `wordPred`. -/
lemma wordPred_drop_eq_drop_wordPred {M : ℕ} {w : List (Fin (M + 1))} {i : ℕ} (hi : i < w.length) :
    (wordPred w).drop i = wordPred (w.drop i) := by
  rw [← reflectWord_inj, ← list_drop_reflectWord_comm, reflectWord_wordPred,
    wordSucc_drop_eq_drop_wordSucc (by simpa using hi), list_drop_reflectWord_comm,
    reflectWord_wordPred]

/-- Taking a strict prefix `k < w.length` ignores the final-digit increment of `wordSucc`. -/
lemma take_wordSucc_of_lt {M : ℕ} (w : List (Fin (M + 1))) {k : ℕ} (hk : k < w.length) :
    (wordSucc w).take k = w.take k := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj_lt : j < k := by simpa [List.length_take, wordSucc_length w, hk.le] using hj
  rw [List.getElem_take, List.getElem_take, wordSucc_getElem_of_lt _ (by omega)]

/-- `wordSucc` distributes into a nonempty right factor of `u ++ v`. -/
lemma wordSucc_append_of_ne_nil {M : ℕ} (u : List (Fin (M + 1))) {v : List (Fin (M + 1))}
    (hv : v ≠ []) : wordSucc (u ++ v) = u ++ wordSucc v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => cases v with | nil => exact (hv rfl).elim | cons b v => simp [wordSucc_cons_cons]
    | cons b u => simpa [List.cons_append, wordSucc_cons_cons] using ih

/-- `wordPred` distributes into a nonempty right factor of `u ++ v`. -/
lemma wordPred_append_of_ne_nil {M : ℕ} (u : List (Fin (M + 1))) {v : List (Fin (M + 1))}
    (hv : v ≠ []) : wordPred (u ++ v) = u ++ wordPred v := by
  rw [← reflectWord_inj, reflectWord_wordPred, reflectWord_append, reflectWord_append,
    reflectWord_wordPred]
  exact wordSucc_append_of_ne_nil (reflectWord u) (by simpa using hv)

/-- Strict lexicographic inequality `u < v` on equal-length prefixes implies `toLex a < toLex b`. -/
lemma lexLt_of_prefix_wordLt {M : ℕ} {a b : ℕ → Fin (M + 1)} {u v : List (Fin (M + 1))}
    (hlen : u.length = v.length) (hlt : wordLt u v)
    (ha : ∀ j (hj : j < u.length), a j = u[j]) (hb : ∀ j (hj : j < v.length), b j = v[j]) :
    toLex a < toLex b := by
  obtain ⟨k, hk, hpre, hlt_k⟩ := (wordLt_iff_of_length_eq hlen).mp hlt
  refine ⟨k, fun j hj ↦ ?_, ?_⟩ <;> dsimp only [Pi.toLex_apply]
  · rw [ha j (hj.trans hk), hb j (hlen ▸ hj.trans hk), hpre j hj]
  · rw [ha k hk, hb k (hlen ▸ hk)]; exact hlt_k

/-- For nonempty `t`, every generalized Thue–Morse prefix `gtmPrefix t n` is nonempty. -/
lemma gtmPrefix_ne_nil {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    gtmPrefix t n ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, gtmPrefix_length]
  exact Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)

/-- Decrementing the last digit of `gtmPrefix t n` recovers `gtmIter t n`. -/
lemma wordPred_gtmPrefix_eq_gtmIter {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) : wordPred (gtmPrefix t n) = gtmIter t n :=
  wordPred_wordSucc (gtmIter_ne_nil ht n) (gtmIter_getLast_lt ht hlast n)

/-- The last digit of `gtmPrefix t n` is strictly positive whenever `t.getLast < M`. -/
lemma gtmPrefix_getLast_pos {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) :
    0 < (gtmPrefix t n).getLast (gtmPrefix_ne_nil ht n) := by
  have hn_ne : gtmIter t n ≠ [] := gtmIter_ne_nil ht n
  have hn_last : (gtmIter t n).getLast hn_ne < Fin.last M := gtmIter_getLast_lt ht hlast n
  have hgp : gtmPrefix t n = wordSucc (gtmIter t n) := rfl
  simp only [hgp, wordSucc_getLast hn_ne, hn_last, ↓reduceIte]
  rw [Fin.lt_def, Fin.val_zero, fin_val_add_one hn_last]; omega

/-- The reflected prefix `reflectWord (gtmPrefix t n)` has last digit strictly less than `M`. -/
lemma reflect_gtmPrefix_getLast_lt {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) :
    (reflectWord (gtmPrefix t n)).getLast (by simpa using gtmPrefix_ne_nil ht n) < Fin.last M := by
  have hpos := gtmPrefix_getLast_pos ht hlast n
  have hne := gtmPrefix_ne_nil ht n
  rw [List.getLast_eq_getElem] at hpos ⊢
  simp only [reflectWord_length, reflectWord_getElem]
  rw [Fin.lt_def, Fin.val_rev, Fin.val_last]
  have hval : 0 < ((gtmPrefix t n)[(gtmPrefix t n).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil hne) zero_lt_one)).1 := hpos
  omega

/-- Incrementing `reflectWord (gtmPrefix t n)` yields a word with strictly positive last digit. -/
lemma wordSucc_reflect_gtmPrefix_getLast_pos {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) :
    0 < (wordSucc (reflectWord (gtmPrefix t n))).getLast
      (by simpa using gtmPrefix_ne_nil ht n) := by
  have href_ne : reflectWord (gtmPrefix t n) ≠ [] := by simpa using gtmPrefix_ne_nil ht n
  have href_last := reflect_gtmPrefix_getLast_lt ht hlast n
  rw [wordSucc_getLast href_ne, ite_eq_left_iff.mpr (fun h ↦ (h href_last).elim), Fin.lt_def,
    Fin.val_zero, fin_val_add_one href_last]; omega

/-- `gtmPrefix t n` coincides with the initial `2^n * t.length` digits of `gtmLimit t`. -/
lemma gtmPrefix_eq_ofFn {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    gtmPrefix t n = List.ofFn fun j : Fin (2 ^ n * t.length) ↦ gtmLimit t j := by
  refine List.ext_getElem (by simp [gtmPrefix_length]) fun j hj _ ↦ ?_
  have hj' : j < 2 ^ n * t.length := by simpa [gtmPrefix_length] using hj
  rw [List.getElem_ofFn]; exact (gtmLimit_eq_wordSucc_gtmIter ht n j hj').symm

end Helpers

section Lemma31

/-- Prefix word `ξ_n = θ_0 ⋯ θ_{2^n p - 1}` of length `2^n p` of `gtmLimit t`. -/
def xiPrefix {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) := gtmPrefix t n

/-- Definitional unfolding of `xiPrefix`. -/
lemma xiPrefix_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : xiPrefix t n = gtmPrefix t n := (rfl)

@[simp] lemma xiPrefix_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (xiPrefix t n).length = 2 ^ n * t.length := gtmPrefix_length t n

@[simp] lemma xiPrefix_zero {M : ℕ} (t : List (Fin (M + 1))) : xiPrefix t 0 = wordSucc t :=
  gtmPrefix_zero t

/-- `xiPrefix t n` equals the list of the first `2^n * t.length` entries of `gtmLimit t`. -/
lemma xiPrefix_eq_ofFn {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    xiPrefix t n = List.ofFn fun j : Fin (2 ^ n * t.length) ↦ gtmLimit t j :=
  gtmPrefix_eq_ofFn ht n

/-- The quasi-greedy sequence `θ_0 ⋯ θ_{2^n p - 1} (θ_{2^n p} ⋯ θ_{2^{n+1} p - 1})^∞`
defining the `n`-th upper approximating base `r_n`. -/
def upperBaseSeq {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : ℕ → Fin (M + 1) :=
  if ht : t = [] then 0 else
    prependWord (gtmPrefix t n) (periodicSeq (wordSucc (reflectWord (gtmPrefix t n)))
      (by simpa [gtmPrefix_length] using
        Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)))

/-- Definitional unfolding of `upperBaseSeq`. -/
lemma upperBaseSeq_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    upperBaseSeq t n = if ht : t = [] then 0 else
      prependWord (gtmPrefix t n) (periodicSeq (wordSucc (reflectWord (gtmPrefix t n)))
        (by simpa [gtmPrefix_length] using
          Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht))) := (rfl)

@[simp] lemma upperBaseSeq_apply {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    upperBaseSeq t n =
      prependWord (gtmPrefix t n) (periodicSeq (wordSucc (reflectWord (gtmPrefix t n)))
        (by simpa [gtmPrefix_length] using
          Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht))) := by
  rw [upperBaseSeq_def]; simp only [ht, ↓reduceDIte]

private lemma upperBaseSeq_shift_bounds {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    ∀ i ≥ 1,
      toLex (reflectSeq (upperBaseSeq t n)) < toLex (shiftSeq^[i] (upperBaseSeq t n)) ∧
      toLex (shiftSeq^[i] (upperBaseSeq t n)) < toLex (upperBaseSeq t n) := by
  set u := gtmPrefix t n; set v := wordSucc (reflectWord u); set N := 2 ^ n * t.length
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hu_len : u.length = N := gtmPrefix_length t n
  have hv_len : v.length = N := by simp [v, hu_len]
  have href_ne : reflectWord u ≠ [] := by simpa using gtmPrefix_ne_nil ht.ne_nil n
  have href_last : (reflectWord u).getLast href_ne < Fin.last M :=
    reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt n
  have hv_pos : 0 < v.length := by rw [hv_len]; exact hN_pos
  have hα_eq : upperBaseSeq t n = prependWord u (periodicSeq v hv_pos) :=
    upperBaseSeq_apply ht.ne_nil n
  set α := upperBaseSeq t n
  have hα_u : ∀ j (hj : j < u.length), α j = u[j] := fun j hj ↦ by
    rw [hα_eq, prependWord_of_lt _ _ hj]
  have href_u : ∀ {k : ℕ}, k ≤ N → ∀ j (hj : j < (reflectWord (u.take k)).length),
      reflectSeq α j = (reflectWord (u.take k))[j] := fun {k} hk j hj ↦ by
    have hjk : j < k := by simpa [hu_len, hk] using hj
    rw [reflectSeq_apply, hα_u j (by rw [hu_len]; omega), reflectWord_getElem, List.getElem_take]
  have hbound_small : ∀ i : ℕ, 1 ≤ i → i < 2 * N →
      toLex (reflectSeq α) < toLex (shiftSeq^[i] α) ∧ toLex (shiftSeq^[i] α) < toLex α := by
    intro i hi1 hi2N
    rcases lt_trichotomy i N with hi_lt | hi_eq | hi_gt
    · have hineq := gtmPrefix_ineq ht n i hi_lt
      have hlen_w : ((u.drop i) ++ (v.take i)).length = N := by
        simp only [List.length_append, List.length_drop, List.length_take, hu_len, hv_len]; omega
      have hagree : ∀ j (hj : j < ((u.drop i) ++ (v.take i)).length),
          shiftSeq^[i] α j = ((u.drop i) ++ (v.take i))[j] := fun j hj ↦ by
        have hjN : j < N := hlen_w ▸ hj
        rw [shiftSeq_iterate, hα_eq]
        by_cases hju : j < N - i
        · rw [prependWord_of_lt _ _ (by rw [hu_len]; omega),
            List.getElem_append_left (by simp only [List.length_drop, hu_len]; exact hju),
            List.getElem_drop]; congr 1; omega
        · rw [prependWord_of_le _ _ (by rw [hu_len]; omega),
            periodicSeq_of_lt _ _ (by rw [hv_len]; omega),
            List.getElem_append_right (by simp only [List.length_drop, hu_len]; omega),
            List.getElem_take]; congr 1; simp only [List.length_drop, hu_len]; omega
      have hupper : wordLt ((u.drop i) ++ (v.take i)) u := by
        conv_rhs => rw [← List.take_append_drop (N - i) u]
        rw [wordLt_append_iff (by simp only [List.length_drop, List.length_take, hu_len]; omega)
          (by simp only [List.length_take, hv_len, List.length_drop, hu_len]; omega)]
        rcases (wordLe_iff_eq_or_wordLt (by simp)).mp hineq.2 with heq | hlt
        · right; refine ⟨heq, ?_⟩
          rw [take_wordSucc_of_lt _ (by simp only [reflectWord_length, hu_len]; exact hi_lt),
            list_take_reflectWord_comm]
          have hineq_rev := (gtmPrefix_ineq ht n (N - i) (by omega)).1
          rwa [show N - (N - i) = i by omega] at hineq_rev
        · exact Or.inl hlt
      refine ⟨lexLt_of_prefix_wordLt (by simp) hineq.1 (href_u (by omega)) fun j hj ↦ ?_,
        lexLt_of_prefix_wordLt (hlen_w.trans hu_len.symm) hupper hagree hα_u⟩
      have hjN : j < N - i := by simp only [List.length_drop, gtmPrefix_length] at hj; omega
      rw [hagree j (by rw [hlen_w]; omega),
        List.getElem_append_left (by simp only [List.length_drop, hu_len]; exact hjN)]
    · subst hi_eq
      have hshift_N : shiftSeq^[N] α = periodicSeq v hv_pos := by
        rw [hα_eq, ← hu_len, shiftSeq_iterate_prependWord]
      refine ⟨lexLt_of_prefix_wordLt (by simp [hu_len])
        (wordLt_wordSucc href_ne href_last) (fun j hj ↦ ?_) (fun j hj ↦ ?_), ?_⟩
      · have hjN : j < N := by simpa [hu_len] using hj
        rw [reflectSeq_apply, hα_u j (by rw [hu_len]; exact hjN), reflectWord_getElem]
      · rw [hshift_N, periodicSeq_of_lt _ _ hj]
      · rw [hshift_N]; refine ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
        dsimp only [Pi.toLex_apply]
        have hN_ge2 : 2 ≤ N := by
          simpa using Nat.mul_le_mul (Nat.pow_le_pow_right zero_lt_two hn) ht.length_pos
        rw [periodicSeq_of_lt _ _ (by rw [hv_len]; omega),
          wordSucc_getElem_of_lt _ (by simp only [reflectWord_length, hu_len]; omega),
          reflectWord_getElem, hα_u 0 (by rw [hu_len]; exact hN_pos)]
        have hgp0 : u[0]'(by rw [hu_len]; exact hN_pos) = gtmLimit t 0 :=
          (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n 0 hN_pos).symm
        rw [hgp0]; exact gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht
    · set j := i - N
      have hj_lt : j < N := by omega
      have hshift_i : shiftSeq^[i] α = shiftSeq^[j] (periodicSeq v hv_pos) := by
        rw [show i = j + N by omega, Function.iterate_add_apply, hα_eq, ← hu_len,
          shiftSeq_iterate_prependWord]
      have hineq := gtmPrefix_ineq ht n j hj_lt
      have hv_drop : v.drop j = wordSucc (reflectWord (u.drop j)) := by
        rw [wordSucc_drop_eq_drop_wordSucc (by simp only [reflectWord_length, hu_len]; exact hj_lt),
          list_drop_reflectWord_comm]
      have hdrop_ne : u.drop j ≠ [] :=
        List.ne_nil_of_length_pos (by simp only [List.length_drop, hu_len]; omega)
      have hdrop_ref_ne : reflectWord (u.drop j) ≠ [] := by simpa using hdrop_ne
      have hdrop_ref_last : (reflectWord (u.drop j)).getLast hdrop_ref_ne < Fin.last M := by
        have heq_last : (reflectWord (u.drop j)).getLast hdrop_ref_ne =
            (reflectWord u).getLast href_ne := by
          simp only [← list_drop_reflectWord_comm]; exact List.getLast_drop _
        rwa [heq_last]
      have hlen_w : ((v.drop j) ++ (v.take j)).length = N := by
        simp only [List.length_append, List.length_drop, List.length_take, hv_len]; omega
      have hagree : ∀ k (hk : k < ((v.drop j) ++ (v.take j)).length),
          shiftSeq^[i] α k = ((v.drop j) ++ (v.take j))[k] := fun k hk ↦ by
        have hkN : k < N := hlen_w ▸ hk
        rw [hshift_i, shiftSeq_iterate]
        by_cases hk_j : k < N - j
        · rw [periodicSeq_of_lt _ _ (by rw [hv_len]; omega),
            List.getElem_append_left (by simp only [List.length_drop, hv_len]; exact hk_j),
            List.getElem_drop]; congr 1; exact Nat.add_comm k j
        · have hmod : (k + j) % v.length = k - (N - j) := by
            rw [hv_len, show k + j = 1 * N + (k - (N - j)) by omega, Nat.add_mod,
              Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [periodicSeq_apply, hv_len] at hmod ⊢
          rw [List.getElem_append_right (by simp only [List.length_drop, hv_len]; omega),
            List.getElem_take]; congr 1; simp only [hmod, List.length_drop, hv_len]
      have hlen_sub : (u.drop j).length = (reflectWord (u.take (N - j))).length := by
        simp only [reflectWord_length, List.length_take, List.length_drop, hu_len]; omega
      have hupper : wordLt ((v.drop j) ++ (v.take j)) u := by
        conv_rhs => rw [← List.take_append_drop (N - j) u]
        rw [wordLt_append_iff
          (by simp only [List.length_drop, List.length_take, hu_len, hv_len]; omega)
          (by simp only [List.length_take, hv_len, List.length_drop, hu_len]; omega)]
        have hle_drop : wordLe (v.drop j) (u.take (N - j)) := by
          rw [hv_drop]
          refine (wordSucc_le_iff_wordLt hdrop_ref_ne
            (by simp only [reflectWord_length, List.length_drop, List.length_take, hu_len]; omega)
            hdrop_ref_last).mpr ?_
          rw [← reflectWord_reflectWord (u.take (N - j)), wordLt_reflectWord_iff hlen_sub]
          exact hineq.1
        rcases (wordLe_iff_eq_or_wordLt
          (by simp only [List.length_drop, List.length_take, hu_len, hv_len]; omega)).mp hle_drop
          with heq | hlt
        · right; refine ⟨heq, ?_⟩
          rw [take_wordSucc_of_lt _ (by simp only [reflectWord_length, hu_len]; exact hj_lt),
            list_take_reflectWord_comm]
          have hineq_rev := (gtmPrefix_ineq ht n (N - j) (by omega)).1
          have hsub : 2 ^ n * t.length - (N - j) = j := by dsimp only [N]; omega
          rwa [hsub] at hineq_rev
        · exact Or.inl hlt
      have hlower : wordLt (reflectWord (u.take (N - j))) (v.drop j) := by
        rw [hv_drop]
        have hle' := (wordLe_reflectWord_iff (by simp)).mpr hineq.2
        exact wordLt_of_wordLe_of_wordLt hle' (wordLt_wordSucc hdrop_ref_ne hdrop_ref_last)
      have hlen_low : (reflectWord (u.take (N - j))).length = (v.drop j).length := by
        rw [← hlen_sub, hv_drop, wordSucc_length, reflectWord_length]
      refine ⟨lexLt_of_prefix_wordLt hlen_low hlower (href_u (by omega)) fun k hk ↦ ?_,
        lexLt_of_prefix_wordLt (hlen_w.trans hu_len.symm) hupper hagree hα_u⟩
      have hkN : k < N - j := by rw [List.length_drop, hv_len] at hk; omega
      rw [hagree k (by rw [hlen_w]; omega),
        List.getElem_append_left (by simp only [List.length_drop, hv_len]; exact hkN)]
  intro i hi1
  by_cases hi2N : i < 2 * N
  · exact hbound_small i hi1 hi2N
  · set r := (i - N) % N
    have hr_lt : r < N := Nat.mod_lt _ hN_pos
    have hshift_eq : shiftSeq^[i] α = shiftSeq^[N + r] α := by
      rw [show N + r = r + N by omega, Function.iterate_add_apply,
        show i = (i - N) + N by omega, Function.iterate_add_apply, hα_eq, ← hu_len,
        shiftSeq_iterate_prependWord]
      ext k; simp only [shiftSeq_iterate, periodicSeq_apply]
      have hmod : (k + (i - u.length)) % v.length = (k + r) % v.length := by
        rw [hu_len, hv_len]; dsimp only [r]
        rw [Nat.add_mod k ((i - N) % N), Nat.mod_mod, ← Nat.add_mod]
      simp only [hmod]
    rw [hshift_eq]; exact hbound_small (N + r) (by omega) (by omega)

private lemma upperBaseSeq_isInfiniteSeq {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) : IsInfiniteSeq (upperBaseSeq t n) := by
  have hN_pos : 0 < 2 ^ n * t.length := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hv_len : 0 < (wordSucc (reflectWord (gtmPrefix t n))).length := by simpa using hN_pos
  rw [upperBaseSeq_apply ht.ne_nil n, isInfiniteSeq_prependWord_of_ne_zero]
  · exact isInfiniteSeq_periodicSeq _ hv_len
  · intro h0
    have hlast := wordSucc_reflect_gtmPrefix_getLast_pos ht.ne_nil ht.getLast_lt n
    have hpos : 0 < (wordSucc (reflectWord (gtmPrefix t n)))[
        (wordSucc (reflectWord (gtmPrefix t n))).length - 1]'(Nat.sub_lt hv_len zero_lt_one) := by
      simpa [List.getLast_eq_getElem] using hlast
    have hz := congrFun h0 ((wordSucc (reflectWord (gtmPrefix t n))).length - 1)
    rw [periodicSeq_of_lt _ _ (Nat.sub_lt hv_len zero_lt_one), Pi.zero_apply] at hz
    rw [hz] at hpos; exact lt_irrefl 0 hpos

private lemma upperBaseSeq_at_N_lt_last {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    upperBaseSeq t n (2 ^ n * t.length) < Fin.last M := by
  have hN_pos : 0 < 2 ^ n * t.length := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hv_pos : 0 < (wordSucc (reflectWord (gtmPrefix t n))).length := by
    simpa [gtmPrefix_length] using hN_pos
  have hN_ge2 : 2 ≤ 2 ^ n * t.length := by
    have h2 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right zero_lt_two hn
    have htp : 1 ≤ t.length := ht.length_pos; nlinarith
  rw [upperBaseSeq_apply ht.ne_nil n, prependWord_of_le _ _ (by simp [gtmPrefix_length]),
    gtmPrefix_length, Nat.sub_self, periodicSeq_of_lt _ _ hv_pos,
    wordSucc_getElem_of_lt _ (by simp only [reflectWord_length, gtmPrefix_length]; omega),
    reflectWord_getElem]
  have hgp0 : (gtmPrefix t n)[0]'(by rw [gtmPrefix_length]; exact hN_pos) = gtmLimit t 0 :=
    (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n 0 hN_pos).symm
  rw [hgp0]; exact lt_of_lt_of_le (gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht) (Fin.le_last _)

/-- Existence and uniqueness of the univoque base `r_n` whose quasi-greedy expansion is
`upperBaseSeq t n`. -/
theorem existsUnique_mem_univoqueBases_upperBaseSeq {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    ∃! r : ℝ, r ∈ univoqueBases M ∧ quasiGreedyExp M r = upperBaseSeq t n := by
  have hN_pos : 0 < 2 ^ n * t.length := Nat.mul_pos (pow_pos zero_lt_two n) ht.length_pos
  have hshift := upperBaseSeq_shift_bounds ht hn
  have hqg : IsQuasiGreedySeq (upperBaseSeq t n) :=
    isQuasiGreedySeq_iff.mpr
      ⟨upperBaseSeq_isInfiniteSeq ht n, fun k _ ↦ (hshift (k + 1) (Nat.succ_pos k)).2.le⟩
  obtain ⟨r, hr_Icc, hr_eq_lex⟩ := (bijOn_quasiGreedyExp hM).2.2 hqg
  have hr_eq : quasiGreedyExp M r = upperBaseSeq t n := by
    ext i; exact congrArg (fun x ↦ (ofLex x i).1) hr_eq_lex
  have hr1 : 1 < r := by
    rcases eq_or_lt_of_le hr_Icc.1 with rfl | hlt
    · exfalso; rw [quasiGreedyExp_one, upperBaseSeq_apply ht.ne_nil n] at hr_eq
      have h0 := congrFun hr_eq 0
      rw [Pi.zero_apply, prependWord_of_lt _ _ (by rw [gtmPrefix_length]; exact hN_pos)] at h0
      have hgp0 : (gtmPrefix t n)[0]'(by rw [gtmPrefix_length]; exact hN_pos) = gtmLimit t 0 :=
        (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n 0 hN_pos).symm
      have hlt0 := gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht
      rw [Fin.lt_def, Fin.val_rev, ← hgp0, ← h0, Fin.val_zero] at hlt0; omega
    · exact hlt
  have hrM : r < (M : ℝ) + 1 := by
    rcases eq_or_lt_of_le hr_Icc.2 with rfl | hlt
    · exfalso; have hN := congrFun hr_eq (2 ^ n * t.length)
      rw [quasiGreedyExp_add_one hM] at hN; exact ne_of_lt (upperBaseSeq_at_N_lt_last ht hn) hN.symm
    · exact hlt
  have hmem : r ∈ univoqueBases M := by
    rw [mem_univoqueBases_iff_shift hM hr1 hrM, hr_eq]; exact hshift
  refine ⟨r, ⟨hmem, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
  have hr'_Icc := univoqueBases_subset_Ioc M hr'_mem
  exact (strictMonoOn_toLex_quasiGreedyExp hM).injOn ⟨hr'_Icc.1.le, hr'_Icc.2⟩ hr_Icc
    (by simp only [hr'_eq, hr_eq])

/-- The `n`-th upper approximating univoque base `r_n ∈ U(M)`, determined for `n ≥ 1` by
`quasiGreedyExp M r_n = upperBaseSeq t n` (and defaulting to `1` outside that domain). -/
noncomputable def upperBase (M : ℕ) (t : List (Fin (M + 1))) (n : ℕ) : ℝ := by
  classical
  exact if h : 0 < M ∧ IsAdmissibleBlock t ∧ 1 ≤ n then
    (existsUnique_mem_univoqueBases_upperBaseSeq h.1 h.2.1 h.2.2).choose else 1

/-- Definitional unfolding of `upperBase`. -/
lemma upperBase_def (M : ℕ) (t : List (Fin (M + 1))) (n : ℕ) :
    upperBase M t n = by
      classical
      exact if h : 0 < M ∧ IsAdmissibleBlock t ∧ 1 ≤ n then
        (existsUnique_mem_univoqueBases_upperBaseSeq h.1 h.2.1 h.2.2).choose else 1 := (rfl)

private lemma upperBase_spec {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    upperBase M t n ∈ univoqueBases M ∧ quasiGreedyExp M (upperBase M t n) = upperBaseSeq t n := by
  classical
  have h : 0 < M ∧ IsAdmissibleBlock t ∧ 1 ≤ n := ⟨hM, ht, hn⟩
  rw [upperBase_def]; simp only [h]
  exact (existsUnique_mem_univoqueBases_upperBaseSeq hM ht hn).choose_spec.1

/-- For `0 < M`, admissible `t`, and `n ≥ 1`, `upperBase M t n ∈ univoqueBases M`. -/
theorem upperBase_mem_univoqueBases {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) : upperBase M t n ∈ univoqueBases M :=
  (upperBase_spec hM ht hn).1

/-- For `0 < M`, admissible `t`, and `n ≥ 1`,
`quasiGreedyExp M (upperBase M t n) = upperBaseSeq t n`. -/
theorem upperBase_quasiGreedyExp {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    quasiGreedyExp M (upperBase M t n) = upperBaseSeq t n :=
  (upperBase_spec hM ht hn).2

/-- For `0 < M`, admissible `t`, and `n ≥ 1`,
`greedyExp M (upperBase M t n) = upperBaseSeq t n`. -/
theorem upperBase_greedyExp {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    greedyExp M (upperBase M t n) = upperBaseSeq t n := by
  rw [greedyExp_eq_quasiGreedyExp_of_mem_univoqueBases hM (upperBase_mem_univoqueBases hM ht hn),
    upperBase_quasiGreedyExp hM ht hn]

/-- For `0 < M`, admissible `t`, and `n ≥ 1`, `upperBase M t n < M + 1`. -/
theorem upperBase_lt_add_one {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) : upperBase M t n < (M : ℝ) + 1 := by
  refine lt_of_le_of_ne
    (univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hn)).2 fun heq ↦ ?_
  have hN := congrFun (upperBase_quasiGreedyExp hM ht hn) (2 ^ n * t.length)
  rw [heq, quasiGreedyExp_add_one hM] at hN
  exact ne_of_lt (upperBaseSeq_at_N_lt_last ht hn) hN.symm

/-- `upperBaseSeq t n` agrees with `gtmLimit t` on all indices `j < 2^{n+1} * t.length`. -/
theorem upperBaseSeq_agree_gtmLimit_two_mul {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) :
    ∀ j < 2 ^ (n + 1) * t.length, upperBaseSeq t n j = gtmLimit t j := by
  intro j hj
  set N := 2 ^ n * t.length
  have hv_len : (wordSucc (reflectWord (gtmPrefix t n))).length = N := by simp [gtmPrefix_length, N]
  rw [upperBaseSeq_apply ht.ne_nil n, gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) j hj]
  have hgp : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
  simp_rw [hgp, gtmPrefix_succ ht.ne_nil ht.getLast_lt n]
  by_cases hjN : j < N
  · rw [prependWord_of_lt _ _ (by rw [gtmPrefix_length]; exact hjN),
      List.getElem_append_left (by rw [gtmPrefix_length]; exact hjN)]
  · have h2N : 2 ^ (n + 1) * t.length = 2 * N := by ring
    rw [prependWord_of_le _ _ (by rw [gtmPrefix_length]; omega), gtmPrefix_length,
      periodicSeq_of_lt _ _ (by rw [hv_len]; omega),
      List.getElem_append_right (by rw [gtmPrefix_length]; omega)]
    simp [gtmPrefix_length]

private lemma gtmLimit_third_block_eq_reflect {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n * t.length) :
    gtmLimit t (2 ^ (n + 1) * t.length + k) =
      (reflectWord (gtmPrefix t n))[k]'(by
        rw [reflectWord_length, gtmPrefix_length]; exact hk) := by
  set N := 2 ^ n * t.length
  have h2N : 2 ^ (n + 1) * t.length = 2 * N := by ring
  have h4N : 2 ^ (n + 2) * t.length = 4 * N := by ring
  rw [h2N, gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 2) (2 * N + k) (by rw [h4N]; omega)]
  have hgp : wordSucc (gtmIter t (n + 2)) = gtmPrefix t (n + 2) := rfl
  simp_rw [hgp, gtmPrefix_succ ht.ne_nil ht.getLast_lt (n + 1)]
  rw [List.getElem_append_right (by rw [gtmPrefix_length, h2N]; omega)]
  have hsub : 2 * N + k - (gtmPrefix t (n + 1)).length = k := by rw [gtmPrefix_length, h2N]; omega
  simp_rw [hsub]
  rw [wordSucc_getElem_of_lt _ (by simp only [reflectWord_length, gtmPrefix_length, h2N]; omega),
    reflectWord_getElem]
  have hpref_k : (gtmPrefix t (n + 1))[k]'(by rw [gtmPrefix_length, h2N]; omega) =
      (gtmPrefix t n)[k]'(by rw [gtmPrefix_length]; exact hk) := by
    rw [List.getElem_of_eq (gtmPrefix_succ ht.ne_nil ht.getLast_lt n)
        (by rw [gtmPrefix_length, h2N]; omega),
      List.getElem_append_left (by rw [gtmPrefix_length]; exact hk)]
  rw [hpref_k, reflectWord_getElem]

private lemma toLex_lt_upperBaseSeq_of_agree_gtmLimit {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (n : ℕ) {α : ℕ → Fin (M + 1)}
    (hagree : ∀ j < 3 * (2 ^ n * t.length), α j = gtmLimit t j) :
    toLex α < toLex (upperBaseSeq t n) := by
  set N := 2 ^ n * t.length
  have hv_len : (wordSucc (reflectWord (gtmPrefix t n))).length = N := by simp [gtmPrefix_length, N]
  have href_ne : reflectWord (gtmPrefix t n) ≠ [] := by simpa using gtmPrefix_ne_nil ht.ne_nil n
  have href_last : (reflectWord (gtmPrefix t n)).getLast href_ne < Fin.last M :=
    reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt n
  have h2N : 2 ^ (n + 1) * t.length = 2 * N := by ring
  let w₁ := gtmPrefix t (n + 1) ++ reflectWord (gtmPrefix t n)
  let w₂ := gtmPrefix t (n + 1) ++ wordSucc (reflectWord (gtmPrefix t n))
  have hw₁_len : w₁.length = 3 * N := by
    simp only [w₁, List.length_append, reflectWord_length, gtmPrefix_length, h2N]; omega
  have hw₂_len : w₂.length = 3 * N := by
    simp only [w₂, List.length_append, hv_len, gtmPrefix_length, h2N]; omega
  have hlt_w : wordLt w₁ w₂ := wordLt_append_right (by simp [hv_len, gtmPrefix_length, N])
    (wordLt_wordSucc href_ne href_last)
  refine lexLt_of_prefix_wordLt (hw₁_len.trans hw₂_len.symm) hlt_w (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hj3N : j < 3 * N := hw₁_len ▸ hj
    rw [hagree j hj3N]
    by_cases hj2N : j < 2 * N
    · rw [List.getElem_append_left (by rw [gtmPrefix_length, h2N]; exact hj2N)]
      exact gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) j (by rw [h2N]; exact hj2N)
    · rw [List.getElem_append_right (by rw [gtmPrefix_length, h2N]; omega)]
      have heq := gtmLimit_third_block_eq_reflect ht n (k := j - 2 * N) (by omega)
      rw [h2N, Nat.add_sub_cancel' (by omega)] at heq
      have hidx : j - (gtmPrefix t (n + 1)).length = j - 2 * N := by rw [gtmPrefix_length, h2N]
      simp only [hidx]; exact heq
  · have hj3N : j < 3 * N := hw₂_len ▸ hj
    by_cases hj2N : j < 2 * N
    · rw [upperBaseSeq_agree_gtmLimit_two_mul ht n j (by rw [h2N]; exact hj2N),
        List.getElem_append_left (by rw [gtmPrefix_length, h2N]; exact hj2N)]
      exact gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) j (by rw [h2N]; exact hj2N)
    · rw [List.getElem_append_right (by rw [gtmPrefix_length, h2N]; omega),
        upperBaseSeq_apply ht.ne_nil n,
        prependWord_of_le _ _ (by rw [gtmPrefix_length]; omega)]
      simp only [periodicSeq_apply]
      have hmod : (j - (gtmPrefix t n).length) %
          (wordSucc (reflectWord (gtmPrefix t n))).length = j - (gtmPrefix t (n + 1)).length := by
        rw [gtmPrefix_length, gtmPrefix_length, hv_len, h2N,
          show j - N = 1 * N + (j - 2 * N) by omega, Nat.add_mod, Nat.mul_mod_left, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]

/-- For `0 < M`, admissible `t`, and `n ≥ 1`, `univoqueComponentRight M t < upperBase M t n`. -/
theorem univoqueComponentRight_lt_upperBase {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    univoqueComponentRight M t < upperBase M t n := by
  have hq0_Icc := univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht)
  have hr_Icc := univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hn)
  rw [← (strictMonoOn_toLex_quasiGreedyExp hM).lt_iff_lt ⟨hq0_Icc.1.le, hq0_Icc.2⟩
    ⟨hr_Icc.1.le, hr_Icc.2⟩, univoqueComponentRight_quasiGreedyExp hM ht,
    upperBase_quasiGreedyExp hM ht hn]
  exact toLex_lt_upperBaseSeq_of_agree_gtmLimit ht n fun _ _ ↦ rfl

/-- For `0 < M`, admissible `t`, and `n ≥ 1`, `upperBase M t (n + 1) < upperBase M t n`. -/
theorem upperBase_succ_lt {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {n : ℕ} (hn : 1 ≤ n) : upperBase M t (n + 1) < upperBase M t n := by
  have hr1_Icc := univoqueBases_subset_Ioc M
    (upperBase_mem_univoqueBases hM ht (n := n + 1) (by omega))
  have hr_Icc := univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hn)
  rw [← (strictMonoOn_toLex_quasiGreedyExp hM).lt_iff_lt ⟨hr1_Icc.1.le, hr1_Icc.2⟩
    ⟨hr_Icc.1.le, hr_Icc.2⟩, upperBase_quasiGreedyExp hM ht (n := n + 1) (by omega),
    upperBase_quasiGreedyExp hM ht hn]
  refine toLex_lt_upperBaseSeq_of_agree_gtmLimit ht n fun j hj ↦ ?_
  have hj_4N : j < 2 ^ (n + 2) * t.length := by
    have hpow : 2 ^ (n + 2) * t.length = 4 * (2 ^ n * t.length) := by ring
    omega
  exact upperBaseSeq_agree_gtmLimit_two_mul ht (n + 1) j hj_4N

/-- The sequence `n ↦ upperBase M t (n + 1)` is strictly decreasing. -/
theorem strictAnti_upperBase {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) : StrictAnti (fun n : ℕ ↦ upperBase M t (n + 1)) :=
  strictAnti_nat_of_succ_lt fun n ↦ upperBase_succ_lt hM ht (Nat.succ_pos n)

/-- As `n → ∞`, `upperBase M t n` converges to `univoqueComponentRight M t`. -/
theorem tendsto_upperBase {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) :
    Tendsto (fun n ↦ upperBase M t n) atTop (𝓝 (univoqueComponentRight M t)) := by
  have hIcc : ∀ n, upperBase M t n ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hnot : ¬ (0 < M ∧ IsAdmissibleBlock t ∧ 1 ≤ 0) := by omega
      rw [upperBase_def]; simp only [hnot, ↓reduceDIte]
      exact ⟨le_rfl, by exact_mod_cast Nat.succ_le_succ hM.le⟩
    · have h := univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hn)
      exact ⟨h.1.le, h.2⟩
  refine tendsto_of_tendsto_quasiGreedyExp hM hIcc
    (univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht)) ?_
  rw [univoqueComponentRight_quasiGreedyExp hM ht]
  refine tendsto_pi_of_prefix_agree fun K ↦ ⟨K + 1, fun n hn i hi ↦ ?_⟩
  rw [upperBase_quasiGreedyExp hM ht (by omega)]
  have hi_pow : i < 2 ^ (n + 1) * t.length := by
    have hpow : K < 2 ^ (n + 1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right zero_lt_two (by omega : K ≤ n + 1))
    have htp : 1 ≤ t.length := ht.length_pos; nlinarith
  exact upperBaseSeq_agree_gtmLimit_two_mul ht n i hi_pow

/-- For `0 < M` and admissible `t`, `upperBase M t n` (`n ≥ 1`) is a strictly decreasing sequence
in `univoqueBases M` satisfying `α(r_n) = β(r_n) = upperBaseSeq t n`, `q_0^* < r_n`, and
`r_n → univoqueComponentRight M t` as `n → ∞`. -/
theorem lemma31_upperBase {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) :
    (∀ n ≥ 1, upperBase M t n ∈ univoqueBases M ∧
      quasiGreedyExp M (upperBase M t n) = upperBaseSeq t n ∧
      greedyExp M (upperBase M t n) = upperBaseSeq t n ∧
      univoqueComponentRight M t < upperBase M t n) ∧
      StrictAnti (fun n : ℕ ↦ upperBase M t (n + 1)) ∧
      Tendsto (fun n ↦ upperBase M t n) atTop (𝓝 (univoqueComponentRight M t)) :=
  ⟨fun _ hn ↦ ⟨upperBase_mem_univoqueBases hM ht hn, upperBase_quasiGreedyExp hM ht hn,
    upperBase_greedyExp hM ht hn, univoqueComponentRight_lt_upperBase hM ht hn⟩,
    strictAnti_upperBase hM ht, tendsto_upperBase hM ht⟩

end Lemma31

end Papers.arxiv_1606_03791
