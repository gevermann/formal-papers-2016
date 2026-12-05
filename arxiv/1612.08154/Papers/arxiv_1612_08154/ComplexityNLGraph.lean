module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.ComplexityEnc
public import CslibFrontier.Computability.Complexity.Problems.STCON

/-!
# Reachability Graph Reduction for FDFA Non-Emptiness

This file defines the FDFA non-emptiness problem `fdfaNonEmptiness` and the graph reduction
`nonEmptyToSTCON : FinFDFA → STCONInstance`, proves its semantic correctness
(`nonEmptyToSTCON_mem_iff`), and proves the row-major binary encoding decomposition
(`encode_nonEmptyToSTCON_decomp`) used by the logspace writer in `ComplexityNLMem.lean`.

## Main definitions

- `Papers.arxiv_1612_08154.fdfaNonEmptiness`: the FDFA non-emptiness problem.
- `Papers.arxiv_1612_08154.nonEmptyV`: vertex count `2 + n + n * k + n * n * k`.
- `Papers.arxiv_1612_08154.nonEmptyToSTCON`: reduction from `fdfaNonEmptiness` to `STCON`.

## Main results

- `Papers.arxiv_1612_08154.nonEmptyToSTCON_mem_iff`:
  `nonEmptyToSTCON F ∈ STCON ↔ F ∈ fdfaNonEmptiness`.
- `Papers.arxiv_1612_08154.encode_nonEmptyToSTCON_decomp`: row-major decomposition of
  `(nonEmptyToSTCON F).encode`.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.Complexity

public section

/-- **FDFA non-emptiness problem (`thm:non-emptiness`, `main.tex:460-471`)**:
`F ∈ fdfaNonEmptiness` iff `L(F)` is nonempty. -/
@[expose] public def fdfaNonEmptiness : Set FinFDFA :=
  { F | F.toFDFA.language.Nonempty }

/-- Membership characterization for `fdfaNonEmptiness`. -/
public theorem mem_fdfaNonEmptiness_iff (F : FinFDFA) :
    F ∈ fdfaNonEmptiness ↔ F.toFDFA.language.Nonempty :=
  Iff.rfl

/-- Number of vertices in the reachability graph for `F` of size `(n, k)`. -/
@[expose] public def nonEmptyV (n k : ℕ) : ℕ :=
  2 + n + n * k + n * n * k

/-- Closed-form sum for `nonEmptyV`. -/
public theorem nonEmptyV_eq_closed (n k : ℕ) :
    nonEmptyV n k = n * n * k + n * k + n + 2 := by
  simp [nonEmptyV]; omega

private theorem div_lt_of_lt_mul_left' {a m n : ℕ} (h : a < m * n) : a / n < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ h)

private theorem div_mod_eq {m₂ i j : ℕ} (hj : j < m₂) :
    (i * m₂ + j) / m₂ = i ∧ (i * m₂ + j) % m₂ = j := by
  have hm₂ : 0 < m₂ := lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm i m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

private def neP1 (q : ℕ) : ℕ := 2 + q
private def neP20 (n k qc p : ℕ) : ℕ := 2 + n + (qc * k + p)
private def neP21 (n k qc q p : ℕ) : ℕ := 2 + n + n * k + ((qc * n + q) * k + p)

/-- Natural-number adjacency function of `nonEmptyToSTCON F`. -/
private def nonEmptyAdjNat (F : FinFDFA) (u v : ℕ) : Bool :=
  let n := F.n
  let k := F.k
  if u = 0 then
    if h : 2 ≤ v ∧ v < 2 + n then decide (F.initQ = ⟨v - 2, by omega⟩) else false
  else if u = 1 then
    false
  else if hu1 : 2 ≤ u ∧ u < 2 + n then
    let q : Fin n := ⟨u - 2, by omega⟩
    if hv1 : 2 ≤ v ∧ v < 2 + n then
      decide (∃ a : Fin F.alpha, F.trQ q a = ⟨v - 2, by omega⟩)
    else if hv20 : 2 + n ≤ v ∧ v < 2 + n + n * k then
      let idx := v - (2 + n)
      let qc' := idx / k
      let p' := idx % k
      decide (qc' = q.val) && decide (F.initP q = ⟨p', Nat.mod_lt _ F.hk⟩)
    else false
  else if hu20 : 2 + n ≤ u ∧ u < 2 + n + n * k then
    let idx := u - (2 + n)
    let qc : Fin n := ⟨idx / k, div_lt_of_lt_mul_left' (by omega)⟩
    let p : Fin k := ⟨idx % k, Nat.mod_lt _ F.hk⟩
    if hv21 : 2 + n + n * k ≤ v ∧ v < nonEmptyV n k then
      let jdx := v - (2 + n + n * k)
      let jqp := jdx / k
      let p' : Fin k := ⟨jdx % k, Nat.mod_lt _ F.hk⟩
      let hlt : jqp < n * n := div_lt_of_lt_mul_left' (by
        have : jdx < (n * n) * k := by simp only [nonEmptyV] at hv21; omega
        exact this)
      let qc' := jqp / n
      let q' : Fin n := ⟨jqp % n, Nat.mod_lt _ F.hn⟩
      decide (qc' = qc.val) &&
        decide (∃ a : Fin F.alpha, F.trQ qc a = q' ∧ F.trP qc p a = p')
    else false
  else if hu21 : 2 + n + n * k ≤ u ∧ u < nonEmptyV n k then
    let idx := u - (2 + n + n * k)
    let iqp := idx / k
    let p : Fin k := ⟨idx % k, Nat.mod_lt _ F.hk⟩
    let hlti : iqp < n * n := div_lt_of_lt_mul_left' (by
      have : idx < (n * n) * k := by simp only [nonEmptyV] at hu21; omega
      exact this)
    let qc : Fin n := ⟨iqp / n, div_lt_of_lt_mul_left' hlti⟩
    let q : Fin n := ⟨iqp % n, Nat.mod_lt _ F.hn⟩
    if v = 1 then
      decide (q.val = qc.val) && F.accP qc p
    else if hv21 : 2 + n + n * k ≤ v ∧ v < nonEmptyV n k then
      let jdx := v - (2 + n + n * k)
      let jqp := jdx / k
      let p' : Fin k := ⟨jdx % k, Nat.mod_lt _ F.hk⟩
      let hltj : jqp < n * n := div_lt_of_lt_mul_left' (by
        have : jdx < (n * n) * k := by simp only [nonEmptyV] at hv21; omega
        exact this)
      let qc' := jqp / n
      let q' : Fin n := ⟨jqp % n, Nat.mod_lt _ F.hn⟩
      decide (qc' = qc.val) &&
        decide (∃ a : Fin F.alpha, F.trQ q a = q' ∧ F.trP qc p a = p')
    else false
  else false

/-- Reduction from concrete FDFA non-emptiness to directed `s`–`t` connectivity (`STCON`). -/
public def nonEmptyToSTCON (F : FinFDFA) : STCONInstance where
  n := nonEmptyV F.n F.k
  adj u v := nonEmptyAdjNat F u.val v.val
  s := ⟨0, by simp only [nonEmptyV]; omega⟩
  t := ⟨1, by simp only [nonEmptyV]; omega⟩

/-! ### Correctness of `nonEmptyToSTCON` -/

private theorem neP1_lt (F : FinFDFA) (q : Fin F.n) : neP1 q.val < nonEmptyV F.n F.k := by
  simp only [neP1, nonEmptyV]; omega

private theorem neP20_lt (F : FinFDFA) (qc : Fin F.n) (p : Fin F.k) :
    neP20 F.n F.k qc.val p.val < nonEmptyV F.n F.k := by
  have := mul_add_lt_mul qc.isLt p.isLt
  simp only [neP20, nonEmptyV]; omega

private theorem neP21_lt (F : FinFDFA) (qc q : Fin F.n) (p : Fin F.k) :
    neP21 F.n F.k qc.val q.val p.val < nonEmptyV F.n F.k := by
  have := mul_add_lt_mul (mul_add_lt_mul qc.isLt q.isLt) p.isLt
  simp only [neP21, nonEmptyV]; omega

private theorem adj_src_P1 (F : FinFDFA) (q : Fin F.n) :
    nonEmptyAdjNat F 0 (neP1 q.val) = decide (F.initQ = q) := by
  simp only [nonEmptyAdjNat, ↓reduceIte, neP1]
  have h : 2 ≤ 2 + q.val ∧ 2 + q.val < 2 + F.n := by omega
  simp [h]

private theorem adj_P1_P1 (F : FinFDFA) (q q' : Fin F.n) :
    nonEmptyAdjNat F (neP1 q.val) (neP1 q'.val) =
      decide (∃ a : Fin F.alpha, F.trQ q a = q') := by
  simp only [nonEmptyAdjNat, neP1]
  have hu1 : 2 + q.val ≠ 1 := by omega
  have hu : 2 ≤ 2 + q.val ∧ 2 + q.val < 2 + F.n := by omega
  have hv : 2 ≤ 2 + q'.val ∧ 2 + q'.val < 2 + F.n := by omega
  simp [hu1, hu, hv]

private theorem adj_P1_P20 (F : FinFDFA) (q qc' : Fin F.n) (p' : Fin F.k) :
    nonEmptyAdjNat F (neP1 q.val) (neP20 F.n F.k qc'.val p'.val) =
      (decide (qc'.val = q.val) && decide (F.initP q = p')) := by
  have hlt := mul_add_lt_mul qc'.isLt p'.isLt
  obtain ⟨hd, hm⟩ := div_mod_eq p'.isLt (i := qc'.val)
  simp only [nonEmptyAdjNat, neP1, neP20]
  have hu1 : 2 + q.val ≠ 1 := by omega
  have hu : 2 ≤ 2 + q.val ∧ 2 + q.val < 2 + F.n := by omega
  have hv20 : 2 + F.n ≤ 2 + F.n + (qc'.val * F.k + p'.val) ∧
      2 + F.n + (qc'.val * F.k + p'.val) < 2 + F.n + F.n * F.k := by omega
  simp [hu1, hu, hv20, hd, hm]

private theorem adj_P20_P21 (F : FinFDFA) (qc : Fin F.n) (p : Fin F.k)
    (qc' q' : Fin F.n) (p' : Fin F.k) :
    nonEmptyAdjNat F (neP20 F.n F.k qc.val p.val) (neP21 F.n F.k qc'.val q'.val p'.val) =
      (decide (qc'.val = qc.val) &&
        decide (∃ a : Fin F.alpha, F.trQ qc a = q' ∧ F.trP qc p a = p')) := by
  have hlt1 := mul_add_lt_mul qc.isLt p.isLt
  have hlt2 := mul_add_lt_mul (mul_add_lt_mul qc'.isLt q'.isLt) p'.isLt
  obtain ⟨hd1, hm1⟩ := div_mod_eq p.isLt (i := qc.val)
  obtain ⟨hd2, hm2⟩ := div_mod_eq p'.isLt (i := qc'.val * F.n + q'.val)
  obtain ⟨hd3, hm3⟩ := div_mod_eq q'.isLt (i := qc'.val)
  simp only [nonEmptyAdjNat, neP20, neP21, nonEmptyV]
  have hu1 : 2 + F.n + (qc.val * F.k + p.val) ≠ 1 := by omega
  have hu20 : 2 + F.n ≤ 2 + F.n + (qc.val * F.k + p.val) ∧
      2 + F.n + (qc.val * F.k + p.val) < 2 + F.n + F.n * F.k := by omega
  have hv21 : 2 + F.n + F.n * F.k ≤
        2 + F.n + F.n * F.k + ((qc'.val * F.n + q'.val) * F.k + p'.val) ∧
      2 + F.n + F.n * F.k + ((qc'.val * F.n + q'.val) * F.k + p'.val) <
        2 + F.n + F.n * F.k + F.n * F.n * F.k := by omega
  simp [hu1, hu20, hv21, hd1, hm1, hd2, hm2, hd3, hm3]

private theorem adj_P21_dst (F : FinFDFA) (qc q : Fin F.n) (p : Fin F.k) :
    nonEmptyAdjNat F (neP21 F.n F.k qc.val q.val p.val) 1 =
      (decide (q.val = qc.val) && F.accP qc p) := by
  have hlt := mul_add_lt_mul (mul_add_lt_mul qc.isLt q.isLt) p.isLt
  obtain ⟨hd2, hm2⟩ := div_mod_eq p.isLt (i := qc.val * F.n + q.val)
  obtain ⟨hd3, hm3⟩ := div_mod_eq q.isLt (i := qc.val)
  simp only [nonEmptyAdjNat, neP21, nonEmptyV]
  have hu1 : 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ≠ 1 := by omega
  have hun1 : ¬ (2 ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
      2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) < 2 + F.n) := by omega
  have hu21 : 2 + F.n + F.n * F.k ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
      2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) <
        2 + F.n + F.n * F.k + F.n * F.n * F.k := by omega
  simp [hu1, hun1, hu21, hd2, hm2, hd3, hm3]

private theorem adj_P21_P21 (F : FinFDFA) (qc q : Fin F.n) (p : Fin F.k)
    (qc' q' : Fin F.n) (p' : Fin F.k) :
    nonEmptyAdjNat F (neP21 F.n F.k qc.val q.val p.val) (neP21 F.n F.k qc'.val q'.val p'.val) =
      (decide (qc'.val = qc.val) &&
        decide (∃ a : Fin F.alpha, F.trQ q a = q' ∧ F.trP qc p a = p')) := by
  have hlt1 := mul_add_lt_mul (mul_add_lt_mul qc.isLt q.isLt) p.isLt
  have hlt2 := mul_add_lt_mul (mul_add_lt_mul qc'.isLt q'.isLt) p'.isLt
  obtain ⟨hd1, hm1⟩ := div_mod_eq p.isLt (i := qc.val * F.n + q.val)
  obtain ⟨hd1', hm1'⟩ := div_mod_eq q.isLt (i := qc.val)
  obtain ⟨hd2, hm2⟩ := div_mod_eq p'.isLt (i := qc'.val * F.n + q'.val)
  obtain ⟨hd2', hm2'⟩ := div_mod_eq q'.isLt (i := qc'.val)
  simp only [nonEmptyAdjNat, neP21, nonEmptyV]
  have hu1 : 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ≠ 1 := by omega
  have hv1 : 2 + F.n + F.n * F.k + ((qc'.val * F.n + q'.val) * F.k + p'.val) ≠ 1 := by omega
  have hun1 : ¬ (2 ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
      2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) < 2 + F.n) := by omega
  have hu21 : 2 + F.n + F.n * F.k ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
      2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) <
        2 + F.n + F.n * F.k + F.n * F.n * F.k := by omega
  have hv21 : 2 + F.n + F.n * F.k ≤
        2 + F.n + F.n * F.k + ((qc'.val * F.n + q'.val) * F.k + p'.val) ∧
      2 + F.n + F.n * F.k + ((qc'.val * F.n + q'.val) * F.k + p'.val) <
        2 + F.n + F.n * F.k + F.n * F.n * F.k := by omega
  simp [hu1, hv1, hun1, hu21, hv21, hd1, hm1, hd1', hm1', hd2, hm2, hd2', hm2']

/-- Correctness of `nonEmptyToSTCON`: `nonEmptyToSTCON F ∈ STCON` iff `F` is nonempty. -/
public theorem nonEmptyToSTCON_mem_iff (F : FinFDFA) :
    nonEmptyToSTCON F ∈ STCON ↔ F ∈ fdfaNonEmptiness := by
  set I := nonEmptyToSTCON F
  have hstcon : I ∈ STCON ↔ Relation.ReflTransGen I.Adj I.s I.t := Iff.rfl
  rw [hstcon, fdfaNonEmptiness, Set.mem_ofPred_eq, FDFA.nonempty_iff]
  constructor
  · intro hpath
    let ReachInv (v : Fin I.n) : Prop :=
      v.val = 0 ∨
      (∃ (q : Fin F.n), v.val = neP1 q.val ∧ ∃ x, F.toFDFA.leading.mtr F.initQ x = q) ∨
      (∃ (qc : Fin F.n) (p : Fin F.k), v.val = neP20 F.n F.k qc.val p.val ∧
        (∃ x, F.toFDFA.leading.mtr F.initQ x = qc) ∧ p = F.initP qc) ∨
      (∃ (qc q : Fin F.n) (p : Fin F.k), v.val = neP21 F.n F.k qc.val q.val p.val ∧
        (∃ x, F.toFDFA.leading.mtr F.initQ x = qc) ∧
        ∃ y : List (Fin F.alpha), y ≠ [] ∧ F.toFDFA.leading.mtr qc y = q ∧
          (F.toFDFA.progress qc).mtr (F.initP qc) y = p) ∨
      (v.val = 1 ∧ ∃ (q : Fin F.n) (x y : List (Fin F.alpha)), y ≠ [] ∧
        F.toFDFA.leading.mtr F.initQ x = q ∧
        F.toFDFA.leading.mtr q y = q ∧
        Acceptor.Accepts (F.toFDFA.progress q) y)
    have hinv : ∀ v, Relation.ReflTransGen I.Adj I.s v → ReachInv v := by
      intro v hv
      induction hv with
      | refl => exact Or.inl rfl
      | @tail a b _ hab iha =>
        have hadj : nonEmptyAdjNat F a.val b.val = true := hab
        rcases iha with ha0 | ⟨q, ha, x, hx⟩ | ⟨qc, p, ha, ⟨x, hx⟩, rfl⟩ |
            ⟨qc, q, p, ha, ⟨x, hx⟩, y, hy, hyq, hyp⟩ | ⟨ha1, _⟩
        · rw [ha0] at hadj
          simp only [nonEmptyAdjNat, ↓reduceIte] at hadj
          split_ifs at hadj with hb
          simp only [decide_eq_true_eq] at hadj
          refine Or.inr (Or.inl ⟨⟨b.val - 2, by omega⟩, by simp [neP1]; omega, [], ?_⟩)
          rw [FLTS.mtr_nil_eq, hadj]
        · rw [ha] at hadj
          simp only [nonEmptyAdjNat, neP1] at hadj
          have h0 : 2 + q.val ≠ 0 := by omega
          have h1 : 2 + q.val ≠ 1 := by omega
          have h2 : 2 ≤ 2 + q.val ∧ 2 + q.val < 2 + F.n := by omega
          simp only [h0, h1, h2, and_self, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left] at hadj
          split_ifs at hadj with hb1 hb20
          · simp only [decide_eq_true_eq] at hadj
            obtain ⟨c, hc⟩ := hadj
            refine Or.inr (Or.inl ⟨⟨b.val - 2, by omega⟩, by simp [neP1]; omega, x ++ [c], ?_⟩)
            rw [FLTS.mtr_append_eq, hx]
            exact hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            obtain ⟨hqc, hp⟩ := hadj
            refine Or.inr (Or.inr (Or.inl ⟨q, F.initP q, ?_, ⟨x, hx⟩, rfl⟩))
            simp only [neP20, ← hqc, hp]
            have hdm := Nat.div_add_mod (b.val - (2 + F.n)) F.k
            rw [Nat.mul_comm] at hdm
            omega
        · rw [ha] at hadj
          have hlt := mul_add_lt_mul qc.isLt (F.initP qc).isLt
          obtain ⟨hd, hm⟩ := div_mod_eq (F.initP qc).isLt (i := qc.val)
          simp only [nonEmptyAdjNat, neP20] at hadj
          have h0 : 2 + F.n + (qc.val * F.k + (F.initP qc).val) ≠ 0 := by omega
          have h1 : 2 + F.n + (qc.val * F.k + (F.initP qc).val) ≠ 1 := by omega
          have hn1 : ¬ (2 ≤ 2 + F.n + (qc.val * F.k + (F.initP qc).val) ∧
              2 + F.n + (qc.val * F.k + (F.initP qc).val) < 2 + F.n) := by omega
          have h20 : 2 + F.n ≤ 2 + F.n + (qc.val * F.k + (F.initP qc).val) ∧
              2 + F.n + (qc.val * F.k + (F.initP qc).val) < 2 + F.n + F.n * F.k := by omega
          simp only [h0, h1, hn1, h20, and_self, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left,
            hd, hm] at hadj
          split_ifs at hadj with hb21
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
          obtain ⟨hqc', c, hq', hp'⟩ := hadj
          set jdx := b.val - (2 + F.n + F.n * F.k)
          set q' : Fin F.n := ⟨(jdx / F.k) % F.n, Nat.mod_lt _ F.hn⟩
          set p' : Fin F.k := ⟨jdx % F.k, Nat.mod_lt _ F.hk⟩
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨qc, q', p', ?_, ⟨x, hx⟩, [c], by simp, ?_, ?_⟩)))
          · simp only [neP21, q', p', ← hqc']
            have h1' := Nat.div_add_mod jdx F.k
            have h2' := Nat.div_add_mod (jdx / F.k) F.n
            rw [Nat.mul_comm F.k] at h1'
            rw [Nat.mul_comm F.n] at h2'
            rw [h2', h1']
            omega
          · exact hq'
          · exact hp'
        · rw [ha] at hadj
          have hlt := mul_add_lt_mul (mul_add_lt_mul qc.isLt q.isLt) p.isLt
          obtain ⟨hd1, hm1⟩ := div_mod_eq p.isLt (i := qc.val * F.n + q.val)
          obtain ⟨hd2, hm2⟩ := div_mod_eq q.isLt (i := qc.val)
          simp only [nonEmptyAdjNat, neP21] at hadj
          have h0 : 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ≠ 0 := by omega
          have h1 : 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ≠ 1 := by omega
          have hn1 : ¬ (2 ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
              2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) < 2 + F.n) := by omega
          have hn20 : ¬ (2 + F.n ≤ 2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
              2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) <
                2 + F.n + F.n * F.k) := by omega
          have h21 : 2 + F.n + F.n * F.k ≤
                2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) ∧
              2 + F.n + F.n * F.k + ((qc.val * F.n + q.val) * F.k + p.val) <
                nonEmptyV F.n F.k := by simp only [nonEmptyV]; omega
          simp only [h0, h1, hn1, hn20, h21, and_self, ↓reduceIte, ↓reduceDIte,
            Nat.add_sub_cancel_left, hd1, hm1, hd2, hm2] at hadj
          split_ifs at hadj with hb1 hb21
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            obtain ⟨hqeq, hacc⟩ := hadj
            have hqeq' : q = qc := Fin.ext hqeq
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1, qc, x, y, hy, hx, ?_, ?_⟩)))
            · rw [hyq, hqeq']
            · change F.accP qc ((F.toFDFA.progress qc).mtr (F.initP qc) y) = true
              rw [hyp]; exact hacc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            obtain ⟨hqc', c, hq', hp'⟩ := hadj
            set jdx := b.val - (2 + F.n + F.n * F.k)
            set q' : Fin F.n := ⟨(jdx / F.k) % F.n, Nat.mod_lt _ F.hn⟩
            set p' : Fin F.k := ⟨jdx % F.k, Nat.mod_lt _ F.hk⟩
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨qc, q', p', ?_, ⟨x, hx⟩, y ++ [c],
              by simp, ?_, ?_⟩)))
            · simp only [neP21, q', p', ← hqc']
              have h1' := Nat.div_add_mod jdx F.k
              have h2' := Nat.div_add_mod (jdx / F.k) F.n
              rw [Nat.mul_comm F.k] at h1'
              rw [Nat.mul_comm F.n] at h2'
              rw [h2', h1']
              omega
            · rw [FLTS.mtr_append_eq, hyq]; exact hq'
            · rw [FLTS.mtr_append_eq, hyp]; exact hp'
        · rw [ha1] at hadj
          simp [nonEmptyAdjNat] at hadj
    have ht := hinv I.t hpath
    have ht1 : I.t.val = 1 := rfl
    rcases ht with h0 | ⟨q, h1, _⟩ | ⟨qc, p, h1, _⟩ | ⟨qc, q, p, h1, _⟩ |
        ⟨-, qc, x, y, hy, hqx, hqy, hacc⟩
    · omega
    · simp only [neP1] at h1; omega
    · simp only [neP20] at h1; omega
    · simp only [neP21] at h1; omega
    · exact ⟨qc, x, y, hy, hqx, hqy, hacc⟩
  · rintro ⟨qc, x, y, hy, hqx, hqy, hacc⟩
    have hstep0 : I.Adj I.s ⟨neP1 F.initQ.val, neP1_lt F F.initQ⟩ := by
      change nonEmptyAdjNat F 0 (neP1 F.initQ.val) = true
      rw [adj_src_P1]; simp
    have hwalk1 : ∀ (w : List (Fin F.alpha)) (s : Fin F.n),
        Relation.ReflTransGen I.Adj ⟨neP1 s.val, neP1_lt F s⟩
          ⟨neP1 (F.toFDFA.leading.mtr s w).val, neP1_lt F _⟩ := by
      intro w
      induction w with
      | nil => intro s; simp only [FLTS.mtr_nil_eq]; exact .refl
      | cons a w ih =>
        intro s
        have hedge : I.Adj ⟨neP1 s.val, neP1_lt F s⟩
            ⟨neP1 (F.trQ s a).val, neP1_lt F (F.trQ s a)⟩ := by
          change nonEmptyAdjNat F (neP1 s.val) (neP1 (F.trQ s a).val) = true
          rw [adj_P1_P1]; simp only [decide_eq_true_eq]; exact ⟨a, rfl⟩
        exact Relation.ReflTransGen.head hedge (ih (F.trQ s a))
    have hstep2 : I.Adj ⟨neP1 qc.val, neP1_lt F qc⟩
        ⟨neP20 F.n F.k qc.val (F.initP qc).val, neP20_lt F qc (F.initP qc)⟩ := by
      change nonEmptyAdjNat F (neP1 qc.val) (neP20 F.n F.k qc.val (F.initP qc).val) = true
      rw [adj_P1_P20]; simp
    cases y with
    | nil => exact absurd rfl hy
    | cons a₀ y' =>
      set q1 := F.trQ qc a₀
      set p1 := F.trP qc (F.initP qc) a₀
      have hstep3 : I.Adj ⟨neP20 F.n F.k qc.val (F.initP qc).val, neP20_lt F qc (F.initP qc)⟩
          ⟨neP21 F.n F.k qc.val q1.val p1.val, neP21_lt F qc q1 p1⟩ := by
        change nonEmptyAdjNat F (neP20 F.n F.k qc.val (F.initP qc).val)
          (neP21 F.n F.k qc.val q1.val p1.val) = true
        rw [adj_P20_P21]
        simp only [decide_true, Bool.true_and, decide_eq_true_eq]
        exact ⟨a₀, rfl, rfl⟩
      have hwalk2 : ∀ (w : List (Fin F.alpha)) (q : Fin F.n) (p : Fin F.k),
          Relation.ReflTransGen I.Adj ⟨neP21 F.n F.k qc.val q.val p.val, neP21_lt F qc q p⟩
            ⟨neP21 F.n F.k qc.val (F.toFDFA.leading.mtr q w).val
              ((F.toFDFA.progress qc).mtr p w).val, neP21_lt F qc _ _⟩ := by
        intro w
        induction w with
        | nil => intro q p; simp only [FLTS.mtr_nil_eq]; exact .refl
        | cons a w ih =>
          intro q p
          have hedge : I.Adj ⟨neP21 F.n F.k qc.val q.val p.val, neP21_lt F qc q p⟩
              ⟨neP21 F.n F.k qc.val (F.trQ q a).val (F.trP qc p a).val,
                neP21_lt F qc (F.trQ q a) (F.trP qc p a)⟩ := by
            change nonEmptyAdjNat F (neP21 F.n F.k qc.val q.val p.val)
              (neP21 F.n F.k qc.val (F.trQ q a).val (F.trP qc p a).val) = true
            rw [adj_P21_P21]
            simp only [decide_true, Bool.true_and, decide_eq_true_eq]
            exact ⟨a, rfl, rfl⟩
          exact Relation.ReflTransGen.head hedge (ih (F.trQ q a) (F.trP qc p a))
      have hqfin : F.toFDFA.leading.mtr q1 y' = qc := hqy
      set pfin : Fin F.k := (F.toFDFA.progress qc).mtr p1 y'
      have hpacc : F.accP qc pfin = true := hacc
      have hstep4 : I.Adj ⟨neP21 F.n F.k qc.val (F.toFDFA.leading.mtr q1 y').val pfin.val,
          neP21_lt F qc _ pfin⟩ I.t := by
        change nonEmptyAdjNat F
          (neP21 F.n F.k qc.val (F.toFDFA.leading.mtr q1 y').val pfin.val) 1 = true
        rw [adj_P21_dst, hqfin, hpacc]; simp
      have hqx' : F.toFDFA.leading.mtr F.initQ x = qc := hqx
      have hwalk1' : Relation.ReflTransGen I.Adj ⟨neP1 F.initQ.val, neP1_lt F F.initQ⟩
          ⟨neP1 qc.val, neP1_lt F qc⟩ := by
        simpa [hqx'] using hwalk1 x F.initQ
      exact (Relation.ReflTransGen.head hstep0 hwalk1').trans
        (Relation.ReflTransGen.head hstep2
          (Relation.ReflTransGen.head hstep3
            ((hwalk2 y' q1 p1).trans (Relation.ReflTransGen.single hstep4))))

/-! ### Row-major decomposition of `(nonEmptyToSTCON F).encode` -/

private theorem range_add_flatMap {α : Type*} (a b : ℕ) (f : ℕ → List α) :
    (List.range (a + b)).flatMap f =
      (List.range a).flatMap f ++ (List.range b).flatMap (fun i => f (a + i)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

private theorem range_mul_flatMap {α : Type*} (m n : ℕ) (f : ℕ → List α) :
    (List.range (m * n)).flatMap f =
      (List.range m).flatMap fun i => (List.range n).flatMap fun j => f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, range_add_flatMap, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

private theorem flatMap_range_neV {α : Type*} (n k : ℕ) (f : ℕ → List α) :
    (List.range (nonEmptyV n k)).flatMap f =
      f 0 ++ f 1 ++
      (List.range n).flatMap (fun q => f (neP1 q)) ++
      (List.range n).flatMap (fun qc => (List.range k).flatMap fun p => f (neP20 n k qc p)) ++
      (List.range n).flatMap (fun qc => (List.range n).flatMap fun q =>
        (List.range k).flatMap fun p => f (neP21 n k qc q p)) := by
  unfold nonEmptyV
  rw [range_add_flatMap, range_add_flatMap, range_add_flatMap]
  have h2 : (List.range 2).flatMap f = f 0 ++ f 1 := by simp [List.range_succ]
  rw [h2, range_mul_flatMap, range_mul_flatMap, range_mul_flatMap]
  simp only [neP1, neP20, neP21]

private theorem map_range_eq_flatMap {α : Type*} (m : ℕ) (g : ℕ → α) :
    (List.range m).map g = (List.range m).flatMap fun i => [g i] := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.flatMap_append, ih]; simp

private theorem flatMap_const_false (m : ℕ) :
    (List.range m).flatMap (fun _ => [false]) = List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp

/-- Row 0 (`src`) of the adjacency matrix of `nonEmptyToSTCON F`. -/
@[expose] public def neRow0Out (F : FinFDFA) : List Bool :=
  [false, false] ++
  ((List.range F.n).flatMap fun q' =>
    if h : q' < F.n then [decide (F.initQ = ⟨q', h⟩)] else []) ++
  List.replicate (F.n * F.k + F.n * F.n * F.k) false

/-- Phase-1 rows of the adjacency matrix of `nonEmptyToSTCON F`. -/
@[expose] public def neRowP1Out (F : FinFDFA) : List Bool :=
  (List.range F.n).flatMap fun q =>
    [false, false] ++
    ((List.range F.n).flatMap fun q' =>
      if h : q < F.n ∧ q' < F.n then
        [decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.1⟩ a = ⟨q', h.2⟩)]
      else []) ++
    ((List.range F.n).flatMap fun qc' => (List.range F.k).flatMap fun p' =>
      if h : q < F.n ∧ p' < F.k then
        [decide (qc' = q) && decide (F.initP ⟨q, h.1⟩ = ⟨p', h.2⟩)]
      else []) ++
    List.replicate (F.n * F.n * F.k) false

/-- Phase-2 entry rows of the adjacency matrix of `nonEmptyToSTCON F`. -/
@[expose] public def neRowP20Out (F : FinFDFA) : List Bool :=
  (List.range F.n).flatMap fun qc => (List.range F.k).flatMap fun p =>
    List.replicate (2 + F.n + F.n * F.k) false ++
    ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
      (List.range F.k).flatMap fun p' =>
        if h : qc < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
          [decide (qc' = qc) &&
            decide (∃ a : Fin F.alpha, F.trQ ⟨qc, h.1⟩ a = ⟨q', h.2.2.1⟩ ∧
              F.trP ⟨qc, h.1⟩ ⟨p, h.2.1⟩ a = ⟨p', h.2.2.2⟩)]
        else [])

/-- Phase-2 active rows of the adjacency matrix of `nonEmptyToSTCON F`. -/
@[expose] public def neRowP21Out (F : FinFDFA) : List Bool :=
  (List.range F.n).flatMap fun qc => (List.range F.n).flatMap fun q =>
    (List.range F.k).flatMap fun p =>
      [false] ++
      (if h : qc < F.n ∧ p < F.k then [decide (q = qc) && F.accP ⟨qc, h.1⟩ ⟨p, h.2⟩] else []) ++
      List.replicate (F.n + F.n * F.k) false ++
      ((List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' =>
          if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
            [decide (qc' = qc) &&
              decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)]
          else [])

/-- Row-major decomposition of `(nonEmptyToSTCON F).encode`. -/
public theorem encode_nonEmptyToSTCON_decomp (F : FinFDFA) :
    (nonEmptyToSTCON F).encode =
      (List.replicate (nonEmptyV F.n F.k) true ++ [false]) ++ [false, true, false] ++
      ([false, false] ++
        ((List.range F.n).flatMap fun q' =>
          if h : q' < F.n then [decide (F.initQ = ⟨q', h⟩)] else []) ++
        List.replicate (F.n * F.k + F.n * F.n * F.k) false) ++
      List.replicate (nonEmptyV F.n F.k) false ++
      neRowP1Out F ++ neRowP20Out F ++ neRowP21Out F := by
  have hmat : (nonEmptyToSTCON F).matrix =
      (List.range (nonEmptyV F.n F.k)).flatMap fun u =>
        (List.range (nonEmptyV F.n F.k)).flatMap fun v => [nonEmptyAdjNat F u v] := by
    rw [(nonEmptyToSTCON F).matrix_eq_flatMap (nonEmptyAdjNat F) (fun _ _ => rfl)]
    exact List.flatMap_congr fun u _ => map_range_eq_flatMap _ _
  have hrow0 : (List.range (nonEmptyV F.n F.k)).flatMap (fun v => [nonEmptyAdjNat F 0 v]) =
      neRow0Out F := by
    rw [flatMap_range_neV]
    have h00 : nonEmptyAdjNat F 0 0 = false := by simp [nonEmptyAdjNat]
    have h01 : nonEmptyAdjNat F 0 1 = false := by simp [nonEmptyAdjNat]
    have h0p1 : (List.range F.n).flatMap (fun q' => [nonEmptyAdjNat F 0 (neP1 q')]) =
        (List.range F.n).flatMap fun q' =>
          if h : q' < F.n then [decide (F.initQ = ⟨q', h⟩)] else [] := by
      refine List.flatMap_congr fun q' hq' => ?_
      rw [List.mem_range] at hq'
      simp only [hq', ↓reduceDIte]
      exact congrArg (fun b => [b]) (adj_src_P1 F ⟨q', hq'⟩)
    have h0z1 : (List.range F.n).flatMap (fun qc' => (List.range F.k).flatMap fun p' =>
        [nonEmptyAdjNat F 0 (neP20 F.n F.k qc' p')]) = List.replicate (F.n * F.k) false := by
      rw [← flatMap_const_false, range_mul_flatMap]
      refine List.flatMap_congr fun qc' _ => List.flatMap_congr fun p' _ => ?_
      have hnot : ¬ (2 ≤ neP20 F.n F.k qc' p' ∧ neP20 F.n F.k qc' p' < 2 + F.n) := by
        simp only [neP20]; omega
      simp [nonEmptyAdjNat, hnot]
    have h0z2 : (List.range F.n).flatMap (fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' => [nonEmptyAdjNat F 0 (neP21 F.n F.k qc' q' p')]) =
        List.replicate (F.n * F.n * F.k) false := by
      rw [← flatMap_const_false, range_mul_flatMap, range_mul_flatMap]
      refine List.flatMap_congr fun qc' _ => List.flatMap_congr fun q' _ =>
        List.flatMap_congr fun p' _ => ?_
      have hnot : ¬ (2 ≤ neP21 F.n F.k qc' q' p' ∧ neP21 F.n F.k qc' q' p' < 2 + F.n) := by
        simp only [neP21]; omega
      simp [nonEmptyAdjNat, hnot]
    rw [h00, h01, h0p1, h0z1, h0z2, neRow0Out, List.replicate_add]
    simp [List.append_assoc]
  have hrow1 : (List.range (nonEmptyV F.n F.k)).flatMap (fun v => [nonEmptyAdjNat F 1 v]) =
      List.replicate (nonEmptyV F.n F.k) false := by
    rw [← flatMap_const_false]
    exact List.flatMap_congr fun v _ => by simp [nonEmptyAdjNat]
  have hrowP1 : (List.range F.n).flatMap (fun q =>
      (List.range (nonEmptyV F.n F.k)).flatMap fun v => [nonEmptyAdjNat F (neP1 q) v]) =
      neRowP1Out F := by
    refine List.flatMap_congr fun q hq => ?_
    rw [List.mem_range] at hq
    rw [flatMap_range_neV]
    have h0 : nonEmptyAdjNat F (neP1 q) 0 = false := by
      simp only [nonEmptyAdjNat, neP1]
      split_ifs <;> first | rfl | omega
    have h1 : nonEmptyAdjNat F (neP1 q) 1 = false := by
      simp only [nonEmptyAdjNat, neP1]
      split_ifs <;> first | rfl | omega
    have hp1 : (List.range F.n).flatMap (fun q' => [nonEmptyAdjNat F (neP1 q) (neP1 q')]) =
        (List.range F.n).flatMap fun q' =>
          if h : q < F.n ∧ q' < F.n then
            [decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.1⟩ a = ⟨q', h.2⟩)] else [] := by
      refine List.flatMap_congr fun q' hq' => ?_
      rw [List.mem_range] at hq'
      simp only [hq, hq', and_self, ↓reduceDIte]
      exact congrArg (fun b => [b]) (adj_P1_P1 F ⟨q, hq⟩ ⟨q', hq'⟩)
    have hp20 : (List.range F.n).flatMap (fun qc' => (List.range F.k).flatMap fun p' =>
        [nonEmptyAdjNat F (neP1 q) (neP20 F.n F.k qc' p')]) =
        (List.range F.n).flatMap fun qc' => (List.range F.k).flatMap fun p' =>
          if h : q < F.n ∧ p' < F.k then
            [decide (qc' = q) && decide (F.initP ⟨q, h.1⟩ = ⟨p', h.2⟩)] else [] := by
      refine List.flatMap_congr fun qc' hqc' => List.flatMap_congr fun p' hp' => ?_
      rw [List.mem_range] at hqc' hp'
      simp only [hq, hp', and_self, ↓reduceDIte]
      exact congrArg (fun b => [b]) (adj_P1_P20 F ⟨q, hq⟩ ⟨qc', hqc'⟩ ⟨p', hp'⟩)
    have hp21 : (List.range F.n).flatMap (fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' => [nonEmptyAdjNat F (neP1 q) (neP21 F.n F.k qc' q' p')]) =
        List.replicate (F.n * F.n * F.k) false := by
      rw [← flatMap_const_false, range_mul_flatMap, range_mul_flatMap]
      refine List.flatMap_congr fun qc' _ => List.flatMap_congr fun q' _ =>
        List.flatMap_congr fun p' _ => ?_
      have hu1 : 2 + q ≠ 1 := by omega
      have hu : 2 ≤ 2 + q ∧ 2 + q < 2 + F.n := by omega
      have hv1 : ¬ (2 ≤ neP21 F.n F.k qc' q' p' ∧ neP21 F.n F.k qc' q' p' < 2 + F.n) := by
        simp only [neP21]; omega
      have hv20 : ¬ (2 + F.n ≤ neP21 F.n F.k qc' q' p' ∧
          neP21 F.n F.k qc' q' p' < 2 + F.n + F.n * F.k) := by
        simp only [neP21]; omega
      simp [nonEmptyAdjNat, neP1, hu1, hu, hv1, hv20]
    rw [h0, h1, hp1, hp20, hp21]
    simp [List.append_assoc]
  have hrowP20 : (List.range F.n).flatMap (fun qc => (List.range F.k).flatMap fun p =>
      (List.range (nonEmptyV F.n F.k)).flatMap fun v => [nonEmptyAdjNat F (neP20 F.n F.k qc p) v]) =
      neRowP20Out F := by
    refine List.flatMap_congr fun qc hqc => List.flatMap_congr fun p hp => ?_
    rw [List.mem_range] at hqc hp
    have hlt := mul_add_lt_mul hqc hp
    unfold nonEmptyV
    rw [range_add_flatMap, range_mul_flatMap, range_mul_flatMap]
    have hpre : (List.range (2 + F.n + F.n * F.k)).flatMap
        (fun v => [nonEmptyAdjNat F (neP20 F.n F.k qc p) v]) =
        List.replicate (2 + F.n + F.n * F.k) false := by
      rw [← flatMap_const_false]
      refine List.flatMap_congr fun v hv => ?_
      rw [List.mem_range] at hv
      simp only [nonEmptyAdjNat, neP20]; split_ifs <;> first | rfl | omega
    rw [hpre]
    congr 1
    refine List.flatMap_congr fun qc' hqc' => List.flatMap_congr fun q' hq' =>
      List.flatMap_congr fun p' hp' => ?_
    rw [List.mem_range] at hqc' hq' hp'
    simp only [hqc, hp, hq', hp', and_self, ↓reduceDIte]
    exact congrArg (fun b => [b]) (adj_P20_P21 F ⟨qc, hqc⟩ ⟨p, hp⟩ ⟨qc', hqc'⟩ ⟨q', hq'⟩ ⟨p', hp'⟩)
  have hrowP21 : (List.range F.n).flatMap (fun qc => (List.range F.n).flatMap fun q =>
      (List.range F.k).flatMap fun p =>
        (List.range (nonEmptyV F.n F.k)).flatMap fun v =>
          [nonEmptyAdjNat F (neP21 F.n F.k qc q p) v]) = neRowP21Out F := by
    refine List.flatMap_congr fun qc hqc => List.flatMap_congr fun q hq =>
      List.flatMap_congr fun p hp => ?_
    rw [List.mem_range] at hqc hq hp
    have hlt := mul_add_lt_mul (mul_add_lt_mul hqc hq) hp
    unfold nonEmptyV
    rw [range_add_flatMap, show 2 + F.n + F.n * F.k = 2 + (F.n + F.n * F.k) by omega,
      range_add_flatMap, range_mul_flatMap, range_mul_flatMap]
    have h2 : (List.range 2).flatMap (fun v => [nonEmptyAdjNat F (neP21 F.n F.k qc q p) v]) =
        [false] ++ [decide (q = qc) && F.accP ⟨qc, hqc⟩ ⟨p, hp⟩] := by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
        List.flatMap_singleton, List.nil_append]
      have h0 : nonEmptyAdjNat F (neP21 F.n F.k qc q p) 0 = false := by
        have hu1 : neP21 F.n F.k qc q p ≠ 1 := by simp only [neP21]; omega
        have hun1 : ¬ (2 ≤ neP21 F.n F.k qc q p ∧ neP21 F.n F.k qc q p < 2 + F.n) := by
          simp only [neP21]; omega
        have hu21 : 2 + F.n + F.n * F.k ≤ neP21 F.n F.k qc q p ∧
            neP21 F.n F.k qc q p < nonEmptyV F.n F.k := by
          simp only [neP21, nonEmptyV]; omega
        simp [nonEmptyAdjNat, hu1, hun1, hu21]
      rw [h0, adj_P21_dst F ⟨qc, hqc⟩ ⟨q, hq⟩ ⟨p, hp⟩]
    have hmid : (List.range (F.n + F.n * F.k)).flatMap
        (fun i => [nonEmptyAdjNat F (neP21 F.n F.k qc q p) (2 + i)]) =
        List.replicate (F.n + F.n * F.k) false := by
      rw [← flatMap_const_false]
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      have hu0 : neP21 F.n F.k qc q p ≠ 0 := by simp only [neP21]; omega
      have hu1 : neP21 F.n F.k qc q p ≠ 1 := by simp only [neP21]; omega
      have hun1 : ¬ (2 ≤ neP21 F.n F.k qc q p ∧ neP21 F.n F.k qc q p < 2 + F.n) := by
        simp only [neP21]; omega
      have hu21 : 2 + F.n + F.n * F.k ≤ neP21 F.n F.k qc q p ∧
          neP21 F.n F.k qc q p < nonEmptyV F.n F.k := by
        simp only [neP21, nonEmptyV]; omega
      have hv1 : 2 + i ≠ 1 := by omega
      have hv21 : ¬ (2 + F.n + F.n * F.k ≤ 2 + i ∧ 2 + i < nonEmptyV F.n F.k) := by omega
      simp [nonEmptyAdjNat, hu0, hu1, hun1, hu21, hv1, hv21]
    have htail : (List.range F.n).flatMap (fun qc' => (List.range F.n).flatMap fun q' =>
        (List.range F.k).flatMap fun p' =>
          [nonEmptyAdjNat F (neP21 F.n F.k qc q p)
            (2 + (F.n + F.n * F.k) + ((qc' * F.n + q') * F.k + p'))]) =
        (List.range F.n).flatMap fun qc' => (List.range F.n).flatMap fun q' =>
          (List.range F.k).flatMap fun p' =>
            if h : qc < F.n ∧ q < F.n ∧ p < F.k ∧ q' < F.n ∧ p' < F.k then
              [decide (qc' = qc) &&
                decide (∃ a : Fin F.alpha, F.trQ ⟨q, h.2.1⟩ a = ⟨q', h.2.2.2.1⟩ ∧
                  F.trP ⟨qc, h.1⟩ ⟨p, h.2.2.1⟩ a = ⟨p', h.2.2.2.2⟩)] else [] := by
      refine List.flatMap_congr fun qc' hqc' => List.flatMap_congr fun q' hq' =>
        List.flatMap_congr fun p' hp' => ?_
      rw [List.mem_range] at hqc' hq' hp'
      simp only [hqc, hq, hp, hq', hp', and_self, ↓reduceDIte]
      have hadd : 2 + (F.n + F.n * F.k) + ((qc' * F.n + q') * F.k + p') =
          neP21 F.n F.k qc' q' p' := by simp only [neP21]; omega
      rw [hadd]
      exact congrArg (fun b => [b])
        (adj_P21_P21 F ⟨qc, hqc⟩ ⟨q, hq⟩ ⟨p, hp⟩ ⟨qc', hqc'⟩ ⟨q', hq'⟩ ⟨p', hp'⟩)
    rw [h2, hmid, htail]
    simp [hqc, hp]
  rw [STCONInstance.encode, hmat, flatMap_range_neV, hrow0, hrow1, hrowP1, hrowP20, hrowP21]
  simp [nonEmptyToSTCON, neRow0Out, List.append_assoc]

end

end Papers.arxiv_1612_08154
