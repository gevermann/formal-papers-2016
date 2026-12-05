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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Proposition 1: FDFA Membership in Deterministic Logarithmic Space

This file formalizes **Proposition 1 (`prop:Membership`, `main.tex:451-453`)** of Angluin, Boker,
and Fisman (`arXiv:1612.08154`): given a concrete finite FDFA `F` and an ultimately periodic word
`(u, v) ∈ Σ* × Σ+`, deciding whether `(u, v) ∈ L(F)` is in deterministic logarithmic space
`Cslib.Complexity.L encFinFDFAWord`.

## Main definitions

- `Papers.arxiv_1612_08154.FinFDFAWord`: concrete membership instance `(F, u, v)` with `v ≠ []`.
- `Papers.arxiv_1612_08154.encFinWord`: unary-length + 1-hot encoding of a finite word over
  `Fin alpha`.
- `Papers.arxiv_1612_08154.encFinFDFAWord`: injective binary encoding of `FinFDFAWord`.
- `Papers.arxiv_1612_08154.fdfaMembership`: the FDFA membership decision problem.

## Main results

- `Papers.arxiv_1612_08154.fdfaMembership_mem_L`: **Proposition 1**, `fdfaMembership ∈ L`.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Turing Turing.MultiTapeTM Turing.CounterProgram
open Turing.CounterProgram.Instr Turing.CounterProgram.Expr

public section

/-! ### Finite word and membership-instance encodings -/

/-- Unary-length plus 1-hot letter encoding of a finite word over `Fin alpha`. -/
@[expose] public def encFinWord {alpha : ℕ} (w : List (Fin alpha)) : List Bool :=
  List.replicate w.length true ++ false ::
    (w.flatMap fun a => List.ofFn fun j : Fin alpha => decide (a = j))

/-- Length of `encFinWord w`. -/
public theorem length_encFinWord {alpha : ℕ} (w : List (Fin alpha)) :
    (encFinWord w).length = w.length + 1 + w.length * alpha := by
  simp only [encFinWord, List.length_append, List.length_replicate, List.length_cons]
  rw [length_flatMap_const w _ alpha (fun _ _ => List.length_ofFn)]
  omega

/-- Lookup in the unary length header of `encFinWord w`. -/
public theorem getElem?_encFinWord_len {alpha : ℕ} (w : List (Fin alpha)) {j : ℕ}
    (hj : j ≤ w.length) : (encFinWord w)[j]? = some (decide (j < w.length)) := by
  unfold encFinWord
  by_cases hlt : j < w.length
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate_of_lt hlt]
    simp [hlt]
  · have heq : j = w.length := by omega
    subst heq
    rw [List.getElem?_append_right (by simp)]
    simp

/-- Lookup of the 1-hot indicator for letter `w[i]` at symbol index `j`. -/
public theorem getElem?_encFinWord_letter {alpha : ℕ} (w : List (Fin alpha)) {i j : ℕ}
    (hi : i < w.length) (hj : j < alpha) :
    (encFinWord w)[w.length + 1 + (i * alpha + j)]? = some (decide (w[i] = ⟨j, hj⟩)) := by
  unfold encFinWord
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
    show w.length + 1 + (i * alpha + j) - w.length = (i * alpha + j) + 1 by omega,
    List.getElem?_cons_succ,
    getElem?_flatMap_const w _ alpha (fun _ _ => List.length_ofFn) hi hj,
    List.getElem?_ofFn]
  simp [hj]

/-- `encFinWord` is injective for a fixed alphabet size `alpha`. -/
public theorem encFinWord_injective {alpha : ℕ} : Function.Injective (@encFinWord alpha) := by
  intro w₁ w₂ h
  have hlen : w₁.length = w₂.length := (replicate_true_false_inj h).1
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hget := congrArg (fun l => l[w₁.length + 1 + (i * alpha + (w₁[i]'hi₁).val)]?) h
  rw [getElem?_encFinWord_letter w₁ hi₁ (w₁[i]'hi₁).isLt] at hget
  rw [hlen, getElem?_encFinWord_letter w₂ hi₂ (w₁[i]'hi₁).isLt] at hget
  simp only [Fin.eta, decide_true, Option.some.injEq, eq_comm] at hget
  exact of_decide_eq_true hget.symm

/-- Concrete membership instance `(F, u, v)` with `v ≠ []`. -/
@[ext]
public structure FinFDFAWord : Type where
  /-- Concrete finite FDFA. -/
  F : FinFDFA
  /-- Prefix word `u ∈ Σ*`. -/
  u : List (Fin F.alpha)
  /-- Nonempty period word `v ∈ Σ+`. -/
  v : List (Fin F.alpha)
  /-- Nonemptiness of the period word. -/
  hv : v ≠ []

namespace FinFDFAWord

/-- Binary encoding of `(F, u, v)` as `frame F.encode ++ frame (encFinWord u) ++ encFinWord v`. -/
@[expose] public def encode (x : FinFDFAWord) : List Bool :=
  frame x.F.encode ++ (frame (encFinWord x.u) ++ encFinWord x.v)

/-- The encoding `FinFDFAWord.encode` is injective. -/
public theorem encode_injective : Function.Injective FinFDFAWord.encode := by
  intro x y h
  obtain ⟨hFenc, hrest⟩ := frame_append_inj h
  have hF : x.F = y.F := FinFDFA.encode_injective hFenc
  rcases x with ⟨F₁, u₁, v₁, hv₁⟩
  rcases y with ⟨F₂, u₂, v₂, hv₂⟩
  dsimp only at hF hrest
  subst hF
  obtain ⟨huenc, hvenc⟩ := frame_append_inj hrest
  obtain rfl := encFinWord_injective huenc
  obtain rfl := encFinWord_injective hvenc
  rfl

end FinFDFAWord

/-- Injective binary encoding of concrete FDFA membership instances. -/
@[expose] public def encFinFDFAWord : FinFDFAWord ↪ List Bool :=
  ⟨FinFDFAWord.encode, FinFDFAWord.encode_injective⟩

/-- **FDFA membership problem (`prop:Membership`, `main.tex:451-453`)**:
`x = (F, u, v)` belongs to `fdfaMembership` iff `(u, v) ∈ L(F)`. -/
@[expose] public def fdfaMembership : Set FinFDFAWord :=
  { x | UpPair.mk x.u x.v x.hv ∈ x.F.toFDFA.language }

/-! ### Pigeonhole bound on `daNormalize` and register-set helpers -/

private theorem normPrefixIdx_lt_and_normPeriodIdx_le {n : ℕ} {α : Type*}
    (da : DA (Fin n) α) (p : UpPair α) :
    normPrefixIdx da p < n ∧ normPeriodIdx da p ≤ n := by
  let f : Fin (n + 1) → Fin n := fun m => daStepIter da p m.val
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hpair : ∃ r d, r < n ∧ 1 ≤ d ∧ d ≤ n ∧ daStepIter da p r = daStepIter da p (r + d) := by
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with h | h
    · exact ⟨a.val, b.val - a.val, by omega, by omega, by omega, by
        simpa only [f, Nat.add_sub_cancel' h.le] using hab⟩
    · exact ⟨b.val, a.val - b.val, by omega, by omega, by omega, by
        simpa only [f, Nat.add_sub_cancel' h.le] using hab.symm⟩
  obtain ⟨r, d, hr, hd1, hdn, heq⟩ := hpair
  obtain ⟨hpre, hdvd⟩ := (daStepIter_eq_iff_norm da p hd1).mp heq
  exact ⟨by omega, (Nat.le_of_dvd (by omega) hdvd).trans hdn⟩

private theorem getD_set_self_lt (l : List ℕ) {r : ℕ} (hr : r < l.length) (v : ℕ) :
    (l.set r v).getD r 0 = v := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem getD_set_ne_idx (l : List ℕ) {r i : ℕ} (hne : i ≠ r) (v : ℕ) :
    (l.set r v).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

private theorem forall_mem_set_le_B {B r v : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x ≤ B) (hv : v ≤ B) :
    ∀ x ∈ l.set r v, x ≤ B := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact hl x hmem
  · exact hv

private theorem list_set_set_self (l : List ℕ) (r a b : ℕ) :
    (l.set r a).set r b = l.set r b := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  by_cases h : i = r
  · subst h; simp
  · simp [List.getElem_set_ne (Ne.symm h)]

/-! ### Bit-access lemmas for `encFinFDFAWord` -/

private theorem getElem?_frame_odd {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (frame w)[2 * i + 1]? = w[i]? := by
  unfold frame
  rw [List.getElem?_append_left (by rw [length_flatMap_const w _ 2 (fun _ _ => rfl)]; omega),
    show 2 * i + 1 = i * 2 + 1 by omega,
    getElem?_flatMap_const w _ 2 (fun _ _ => rfl) hi (by omega)]
  simp [hi]

private theorem getElem?_word_F_struct (x : FinFDFAWord) {i : ℕ}
    (hi : i < FinFDFA.structLen x.F.alpha x.F.n x.F.k) :
    (encFinFDFAWord x)[4 * i + 3]? = x.F.structBits[i]? := by
  have h1 : 2 * i + 1 < x.F.encode.length := by
    rw [FinFDFA.length_encode, FinFDFA.encLen_eq_closed]; omega
  simp only [encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode]
  rw [List.getElem?_append_left (by rw [length_frame]; omega),
    show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega, getElem?_frame_odd h1,
    x.F.getElem?_encode_struct hi]

private theorem getElem?_word_F_acc (x : FinFDFAWord) {q p : ℕ}
    (hq : q < x.F.n) (hp : p < x.F.k) :
    (encFinFDFAWord x)[4 * FinFDFA.structLen x.F.alpha x.F.n x.F.k +
        2 * (q * x.F.k + p) + 3]? = some (x.F.accP ⟨q, hq⟩ ⟨p, hp⟩) := by
  have hqp := mul_add_lt_mul hq hp
  have h1 : 2 * FinFDFA.structLen x.F.alpha x.F.n x.F.k + 1 + (q * x.F.k + p) <
      x.F.encode.length := by
    rw [FinFDFA.length_encode, FinFDFA.encLen_eq_closed]; omega
  simp only [encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode]
  rw [List.getElem?_append_left (by rw [length_frame]; omega),
    show 4 * FinFDFA.structLen x.F.alpha x.F.n x.F.k + 2 * (q * x.F.k + p) + 3 =
      2 * (2 * FinFDFA.structLen x.F.alpha x.F.n x.F.k + 1 + (q * x.F.k + p)) + 1 by omega,
    getElem?_frame_odd h1, x.F.getElem?_encode_accP hq hp]

private theorem getElem?_word_u (x : FinFDFAWord) {i : ℕ} (hi : i < (encFinWord x.u).length) :
    (encFinFDFAWord x)[2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 + 2 * i + 1]? =
      (encFinWord x.u)[i]? := by
  simp only [encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode]
  rw [List.getElem?_append_right (by rw [length_frame, FinFDFA.length_encode]; omega),
    length_frame, FinFDFA.length_encode,
    show 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 + 2 * i + 1 -
      (2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1) = 2 * i + 1 by omega,
    List.getElem?_append_left (by rw [length_frame]; omega),
    getElem?_frame_odd hi]

private theorem getElem?_word_v (x : FinFDFAWord) {i : ℕ} :
    (encFinFDFAWord x)[2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 +
        2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1 + i]? = (encFinWord x.v)[i]? := by
  simp only [encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode]
  rw [List.getElem?_append_right (by rw [length_frame, FinFDFA.length_encode]; omega),
    length_frame, FinFDFA.length_encode,
    show 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 +
        2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1 + i -
      (2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1) =
      2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1 + i by omega,
    List.getElem?_append_right (by rw [length_frame, length_encFinWord]; omega),
    length_frame, length_encFinWord,
    show 2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1 + i -
      (2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1) = i by omega]

/-! ### Reusable 1-hot lookup and DFA word-traversal counter-program gadgets -/

/-- Scan register `r = 0, 1, ...` until `w[addrExpr] = true`, then jump to `nextLabel`
(3 instructions). -/
private def findOneHotCode (b r : ℕ) (addrExpr : Expr) (nextLabel : ℕ) : List Instr :=
  [assign r (const 0) (b + 1),
   read addrExpr nextLabel (b + 2) (b + 2),
   assign r (add (reg r) (const 1)) (b + 1)]

private theorem reachesOut_findOneHotCode {P : CounterProgram} {w : List Bool}
    {B b r nextLabel v : ℕ} {addrExpr : Expr}
    (hcode : P.CodeAt b (findOneHotCode b r addrExpr nextLabel))
    {regs : List ℕ} (hr : r < regs.length) (hvB : v ≤ B) (hB : ∀ x ∈ regs, x ≤ B)
    (hread : ∀ j ≤ v, w[addrExpr.eval (regs.set r j)]? = some (decide (j = v))) :
    P.ReachesOut w (P.Active B) (b, regs) (nextLabel, regs.set r v) [] := by
  have hi (i : ℕ) (h : i < 3) := hcode i (by simpa [findOneHotCode] using h)
  have hloop : ∀ j ≤ v,
      P.ReachesOut w (P.Active B) (b + 1, regs.set r j) (nextLabel, regs.set r v) [] := by
    intro j hj
    refine Nat.decreasingInduction
      (motive := fun k _ =>
        P.ReachesOut w (P.Active B) (b + 1, regs.set r k) (nextLabel, regs.set r v) [])
      (fun k hk ih => ?_) ?_ hj
    · have hkB : ∀ x ∈ regs.set r k, x ≤ B := forall_mem_set_le_B hB (by omega)
      have hrd := hread k (le_of_lt hk)
      have hne : decide (k = v) = false := by simp [Nat.ne_of_lt hk]
      rw [hne] at hrd
      refine ReachesOut.read (hi 1 (by omega)) hkB ?_
      rw [hrd, readLabel]
      refine ReachesOut.assign (hi 2 (by omega)) hkB ?_
      simp only [eval_add, eval_reg, eval_const, getD_set_self_lt regs hr, list_set_set_self]
      exact ih
    · have hvB' : ∀ x ∈ regs.set r v, x ≤ B := forall_mem_set_le_B hB hvB
      have hrd := hread v le_rfl
      simp only [decide_true] at hrd
      refine ReachesOut.read (hi 1 (by omega)) hvB' ?_
      rw [hrd, readLabel]
      exact .refl _
  refine ReachesOut.assign (hi 0 (by omega)) hB ?_
  simp only [eval_const]
  exact hloop 0 (Nat.zero_le v)

/-- Execute a finite word of length `lenExpr` on a DFA encoded via 1-hot letter and transition
tables, updating `stateReg` and jumping to `exitLabel` (10 instructions). -/
private def runWordCode (b idxReg aReg tmpReg stateReg : ℕ)
    (lenExpr letterAddr trAddr : Expr) (exitLabel : ℕ) : List Instr :=
  [assign idxReg (const 0) (b + 1),
   lt (reg idxReg) lenExpr (b + 2) exitLabel] ++
  findOneHotCode (b + 2) aReg letterAddr (b + 5) ++
  findOneHotCode (b + 5) tmpReg trAddr (b + 8) ++
  [assign stateReg (reg tmpReg) (b + 9),
   assign idxReg (add (reg idxReg) (const 1)) (b + 1)]

private theorem reachesOut_runWordCode {P : CounterProgram} {w : List Bool}
    {B b idxReg aReg tmpReg stateReg m alpha : ℕ}
    {lenExpr letterAddr trAddr : Expr} {exitLabel : ℕ}
    (hcode : P.CodeAt b (runWordCode b idxReg aReg tmpReg stateReg lenExpr letterAddr trAddr
      exitLabel))
    (hdist : idxReg ≠ aReg ∧ idxReg ≠ tmpReg ∧ idxReg ≠ stateReg ∧
      aReg ≠ tmpReg ∧ aReg ≠ stateReg ∧ tmpReg ≠ stateReg)
    (da : DA (Fin m) (Fin alpha)) (word : List (Fin alpha)) (s₀ : Fin m)
    (hB_bounds : word.length ≤ B ∧ alpha ≤ B ∧ m ≤ B)
    {regs : List ℕ}
    (hlen : idxReg < regs.length ∧ aReg < regs.length ∧ tmpReg < regs.length ∧
      stateReg < regs.length)
    (hs₀ : regs.getD stateReg 0 = s₀.val) (hB : ∀ x ∈ regs, x ≤ B)
    (hwordLen : ∀ rg, rg.length = regs.length →
      (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg → rg.getD i 0 = regs.getD i 0) →
      lenExpr.eval rg = word.length)
    (hletter : ∀ rg (k : ℕ) (hk : k < word.length) (a : ℕ), a ≤ (word[k]'hk).val →
      rg.length = regs.length →
      (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg → rg.getD i 0 = regs.getD i 0) →
      rg.getD idxReg 0 = k → rg.getD aReg 0 = a → (∀ x ∈ rg, x ≤ B) →
      w[letterAddr.eval rg]? = some (decide (a = (word[k]'hk).val)))
    (htr : ∀ rg (s : Fin m) (a : Fin alpha) (t : ℕ), t ≤ (da.tr s a).val →
      rg.length = regs.length →
      (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg → rg.getD i 0 = regs.getD i 0) →
      rg.getD stateReg 0 = s.val → rg.getD aReg 0 = a.val → rg.getD tmpReg 0 = t →
      (∀ x ∈ rg, x ≤ B) →
      w[trAddr.eval rg]? = some (decide (t = (da.tr s a).val))) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs) (exitLabel, regs') [] ∧
      regs'.length = regs.length ∧
      (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg → regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD stateReg 0 = (da.mtr s₀ word).val ∧
      ∀ x ∈ regs', x ≤ B := by
  have hi (i : ℕ) (h : i < 10) :=
    hcode i (by simpa [runWordCode, findOneHotCode] using h)
  have hfindA : P.CodeAt (b + 2) (findOneHotCode (b + 2) aReg letterAddr (b + 5)) :=
    fun j hj => by
      have hlt : j < 3 := by simpa [findOneHotCode] using hj
      have h := hi (2 + j) (by omega)
      rw [show b + (2 + j) = (b + 2) + j by omega] at h
      rcases j with _ | _ | _ | j <;> [exact h; exact h; exact h; omega]
  have hfindT : P.CodeAt (b + 5) (findOneHotCode (b + 5) tmpReg trAddr (b + 8)) :=
    fun j hj => by
      have hlt : j < 3 := by simpa [findOneHotCode] using hj
      have h := hi (5 + j) (by omega)
      rw [show b + (5 + j) = (b + 5) + j by omega] at h
      rcases j with _ | _ | _ | j <;> [exact h; exact h; exact h; omega]
  have hstep : ∀ k (hk : k ≤ word.length) (rg : List ℕ),
      rg.length = regs.length →
      (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg → rg.getD i 0 = regs.getD i 0) →
      rg.getD idxReg 0 = k →
      rg.getD stateReg 0 = (da.mtr s₀ (word.take k)).val →
      (∀ x ∈ rg, x ≤ B) →
      ∃ regs', P.ReachesOut w (P.Active B) (b + 1, rg) (exitLabel, regs') [] ∧
        regs'.length = regs.length ∧
        (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg →
          regs'.getD i 0 = regs.getD i 0) ∧
        regs'.getD stateReg 0 = (da.mtr s₀ word).val ∧
        ∀ x ∈ regs', x ≤ B := by
    intro k hk
    refine Nat.decreasingInduction
      (motive := fun k _ => ∀ rg : List ℕ, rg.length = regs.length →
        (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg →
          rg.getD i 0 = regs.getD i 0) →
        rg.getD idxReg 0 = k →
        rg.getD stateReg 0 = (da.mtr s₀ (word.take k)).val →
        (∀ x ∈ rg, x ≤ B) →
        ∃ regs', P.ReachesOut w (P.Active B) (b + 1, rg) (exitLabel, regs') [] ∧
          regs'.length = regs.length ∧
          (∀ i, i ≠ idxReg → i ≠ aReg → i ≠ tmpReg → i ≠ stateReg →
            regs'.getD i 0 = regs.getD i 0) ∧
          regs'.getD stateReg 0 = (da.mtr s₀ word).val ∧
          ∀ x ∈ regs', x ≤ B)
      (fun k hk ih rg hrg_len hrg_pres hrg_idx hrg_st hrg_B => ?_) ?_ hk
    · set a : Fin alpha := word[k]'hk
      set s : Fin m := da.mtr s₀ (word.take k)
      set s' : Fin m := da.tr s a
      have haB : a.val ≤ B := le_trans (le_of_lt a.isLt) hB_bounds.2.1
      have hs'B : s'.val ≤ B := le_trans (le_of_lt s'.isLt) hB_bounds.2.2
      have hrg1 := reachesOut_findOneHotCode (w := w) hfindA (hrg_len ▸ hlen.2.1) haB hrg_B
        (fun j hj => hletter (rg.set aReg j) k hk j hj (by simp [hrg_len])
          (fun i h1 h2 h3 h4 => by rw [getD_set_ne_idx rg h2]; exact hrg_pres i h1 h2 h3 h4)
          (by rw [getD_set_ne_idx rg hdist.1]; exact hrg_idx)
          (getD_set_self_lt rg (hrg_len ▸ hlen.2.1) j)
          (forall_mem_set_le_B hrg_B (by omega)))
      let rg1 := rg.set aReg a.val
      have hrg1_len : rg1.length = regs.length := by simp [rg1, hrg_len]
      have hrg1_B : ∀ x ∈ rg1, x ≤ B := forall_mem_set_le_B hrg_B haB
      have hrg2 := reachesOut_findOneHotCode (w := w) hfindT (hrg1_len ▸ hlen.2.2.1) hs'B hrg1_B
        (fun t ht => htr (rg1.set tmpReg t) s a t ht (by simp [hrg1_len])
          (fun i h1 h2 h3 h4 => by
            rw [getD_set_ne_idx rg1 h3, getD_set_ne_idx rg h2]
            exact hrg_pres i h1 h2 h3 h4)
          (by
            rw [getD_set_ne_idx rg1 (Ne.symm hdist.2.2.2.2.2),
              getD_set_ne_idx rg (Ne.symm hdist.2.2.2.2.1)]
            exact hrg_st)
          (by
            rw [getD_set_ne_idx rg1 hdist.2.2.2.1]
            exact getD_set_self_lt rg (hrg_len ▸ hlen.2.1) a.val)
          (getD_set_self_lt rg1 (hrg1_len ▸ hlen.2.2.1) t)
          (forall_mem_set_le_B hrg1_B (by omega)))
      let rg2 := rg1.set tmpReg s'.val
      have hrg2_len : rg2.length = regs.length := by simp [rg2, hrg1_len]
      have hrg2_B : ∀ x ∈ rg2, x ≤ B := forall_mem_set_le_B hrg1_B hs'B
      let rg3 := rg2.set stateReg s'.val
      have hrg3_len : rg3.length = regs.length := by simp [rg3, hrg2_len]
      have hrg3_B : ∀ x ∈ rg3, x ≤ B := forall_mem_set_le_B hrg2_B hs'B
      let rg4 := rg3.set idxReg (k + 1)
      have htake : word.take (k + 1) = word.take k ++ [a] := List.take_succ_eq_append_getElem hk
      have hmtr_step : da.mtr s₀ (word.take (k + 1)) = s' := by
        rw [htake, FLTS.mtr_append_eq]
        rfl
      obtain ⟨regs', hr', hl', hp', hst', hB'⟩ := ih rg4 (by simp [rg4, hrg3_len])
        (fun i h1 h2 h3 h4 => by
          rw [getD_set_ne_idx rg3 h1, getD_set_ne_idx rg2 h4, getD_set_ne_idx rg1 h3,
            getD_set_ne_idx rg h2]
          exact hrg_pres i h1 h2 h3 h4)
        (getD_set_self_lt rg3 (hrg3_len ▸ hlen.1) (k + 1))
        (by
          rw [getD_set_ne_idx rg3 (Ne.symm hdist.2.2.1),
            getD_set_self_lt rg2 (hrg2_len ▸ hlen.2.2.2), hmtr_step])
        (forall_mem_set_le_B hrg3_B (by omega))
      refine ⟨regs', ?_, hl', hp', hst', hB'⟩
      have hlt : P.ReachesOut w (P.Active B) (b + 1, rg) (b + 2, rg) [] := by
        refine ReachesOut.lt (hi 1 (by omega)) hrg_B ?_
        simp only [eval_reg, hrg_idx, hwordLen rg hrg_len hrg_pres, hk, ↓reduceIte]
        exact .refl _
      have hass1 : P.ReachesOut w (P.Active B) (b + 8, rg2) (b + 9, rg3) [] := by
        refine ReachesOut.assign (hi 8 (by omega)) hrg2_B ?_
        simp only [eval_reg, rg2, getD_set_self_lt rg1 (hrg1_len ▸ hlen.2.2.1)]
        exact .refl _
      have hass2 : P.ReachesOut w (P.Active B) (b + 9, rg3) (b + 1, rg4) [] := by
        refine ReachesOut.assign (hi 9 (by omega)) hrg3_B ?_
        simp only [eval_add, eval_reg, eval_const, rg3, rg2, rg1,
          getD_set_ne_idx _ hdist.2.2.1, getD_set_ne_idx _ hdist.2.1,
          getD_set_ne_idx _ hdist.1, hrg_idx]
        exact .refl _
      exact (hlt.trans (hrg1.trans (hrg2.trans (hass1.trans (hass2.trans hr'))))).of_eq rfl
    · intro rg hrg_len hrg_pres hrg_idx hrg_st hrg_B
      refine ⟨rg, ?_, hrg_len, hrg_pres, ?_, hrg_B⟩
      · refine ReachesOut.lt (hi 1 (by omega)) hrg_B ?_
        simp only [eval_reg, hrg_idx, hwordLen rg hrg_len hrg_pres, lt_irrefl, ↓reduceIte]
        exact .refl _
      · simpa only [List.take_length] using hrg_st
  let rg0 := regs.set idxReg 0
  obtain ⟨regs', hr', hl', hp', hst', hB'⟩ := hstep 0 (Nat.zero_le _) rg0 (by simp [rg0])
    (fun i h1 _ _ _ => getD_set_ne_idx regs h1 0)
    (getD_set_self_lt regs hlen.1 0)
    (by
      rw [getD_set_ne_idx regs (Ne.symm hdist.2.2.1), hs₀]
      simp [FLTS.mtr_nil_eq])
    (forall_mem_set_le_B hB (Nat.zero_le _))
  refine ⟨regs', ?_, hl', hp', hst', hB'⟩
  refine ReachesOut.assign (hi 0 (by omega)) hB ?_
  simp only [eval_const]
  exact hr'

/-! ### Deterministic logspace membership program -/

private def exprMemStruct (e : Expr) : Expr := add (mul (const 4) e) (const 3)

private def exprMemAcc (idx : Expr) : Expr :=
  add (add (mul (const 4) (exprStructLen (reg 0) (reg 1) (reg 2))) (mul (const 2) idx)) (const 3)

private def exprMemU (e : Expr) : Expr := add (add (reg 3) (mul (const 2) e)) (const 1)

private def exprMemV (e : Expr) : Expr := add (reg 5) e

private def exprMemLetterU : Expr :=
  exprMemU (add (add (reg 4) (const 1)) (add (mul (reg 10) (reg 0)) (reg 11)))

private def exprMemLetterV : Expr :=
  exprMemV (add (add (reg 6) (const 1)) (add (mul (reg 10) (reg 0)) (reg 11)))

private def exprMemTrQ (sReg : ℕ) : Expr :=
  exprMemStruct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
    (add (mul (add (mul (reg sReg) (reg 0)) (reg 11)) (reg 1)) (reg 12)))

private def exprMemTrP : Expr :=
  exprMemStruct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
    (add (mul (add (mul (add (mul (reg 7) (reg 2)) (reg 8)) (reg 0)) (reg 11)) (reg 2))
      (reg 12)))

/-- Deterministic logarithmic-space counter program deciding `fdfaMembership`
(14 registers `0..13`: `alpha, n, k, offU, lenU, offV, lenV, q, q2/p, j, idx, a, tmp, rep`). -/
private def membershipProg : CounterProgram where
  code := List.flatten [
    -- 0..11: read header (alpha, n, k, offU, lenU, offV, lenV)
    [read (exprMemStruct (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0,
     read (exprMemStruct (add (add (reg 0) (const 1)) (reg 1))) 3 4 4,
     assign 1 (add (reg 1) (const 1)) 2,
     read (exprMemStruct (add (add (add (add (reg 0) (const 1)) (reg 1)) (const 1)) (reg 2)))
       5 6 6,
     assign 2 (add (reg 2) (const 1)) 4,
     assign 3 (add (mul (const 2) (exprEncLen (reg 0) (reg 1) (reg 2))) (const 1)) 7,
     read (exprMemU (reg 4)) 8 9 9,
     assign 4 (add (reg 4) (const 1)) 7,
     assign 5 (add (add (reg 3)
       (mul (const 2) (add (add (reg 4) (const 1)) (mul (reg 4) (reg 0))))) (const 1)) 10,
     read (exprMemV (reg 6)) 11 12 12,
     assign 6 (add (reg 6) (const 1)) 10],
    -- 12..14: q := F.initQ
    findOneHotCode 12 7 (exprMemStruct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 7))) 15,
    -- 15..24: q := Q(u)
    runWordCode 15 10 11 12 7 (reg 4) exprMemLetterU (exprMemTrQ 7) 25,
    -- 25..27: outer loop header (q2 := q; j := 0; while j < n)
    [assign 8 (reg 7) 26,
     assign 9 (const 0) 27,
     lt (reg 9) (reg 1) 28 41],
    -- 28..37: q2 := Q.mtr q2 v
    runWordCode 28 10 11 12 8 (reg 6) exprMemLetterV (exprMemTrQ 8) 38,
    -- 38..40: j := j + 1; if q2 = q then goto 51 else goto 27
    [assign 9 (add (reg 9) (const 1)) 39,
     lt (reg 8) (reg 7) 27 40,
     lt (reg 7) (reg 8) 27 51],
    -- 41..50: q := Q.mtr q v; goto 25
    runWordCode 41 10 11 12 7 (reg 6) exprMemLetterV (exprMemTrQ 7) 25,
    -- 51..53: p := F.initP q
    findOneHotCode 51 8 (exprMemStruct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
      (add (mul (reg 7) (reg 2)) (reg 8)))) 54,
    -- 54..55: rep := 0; while rep < j
    [assign 13 (const 0) 55,
     lt (reg 13) (reg 9) 56 67],
    -- 56..65: p := P_q.mtr p v
    runWordCode 56 10 11 12 8 (reg 6) exprMemLetterV exprMemTrP 66,
    -- 66..69: rep := rep + 1; loop; check accP q p
    [assign 13 (add (reg 13) (const 1)) 55,
     read (exprMemAcc (add (mul (reg 7) (reg 2)) (reg 8))) 68 69 69,
     accept,
     reject]]
  registers := 14

/-- Header invariant for `membershipProg` registers `0..6`. -/
private structure MemHdr (x : FinFDFAWord) (B : ℕ) (regs : List ℕ) : Prop where
  len : regs.length = 14
  r0 : regs.getD 0 0 = x.F.alpha
  r1 : regs.getD 1 0 = x.F.n
  r2 : regs.getD 2 0 = x.F.k
  r3 : regs.getD 3 0 = 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1
  r4 : regs.getD 4 0 = x.u.length
  r5 : regs.getD 5 0 = 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 +
    2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1
  r6 : regs.getD 6 0 = x.v.length
  bdd : ∀ r ∈ regs, r ≤ B

private theorem memHdr_of_pres {x : FinFDFAWord} {B : ℕ} {regs regs' : List ℕ}
    (h : MemHdr x B regs) (hlen : regs'.length = 14)
    (hpres : ∀ i < 7, regs'.getD i 0 = regs.getD i 0) (hB : ∀ r ∈ regs', r ≤ B) :
    MemHdr x B regs' where
  len := hlen
  r0 := (hpres 0 (by omega)).trans h.r0
  r1 := (hpres 1 (by omega)).trans h.r1
  r2 := (hpres 2 (by omega)).trans h.r2
  r3 := (hpres 3 (by omega)).trans h.r3
  r4 := (hpres 4 (by omega)).trans h.r4
  r5 := (hpres 5 (by omega)).trans h.r5
  r6 := (hpres 6 (by omega)).trans h.r6
  bdd := hB

private theorem eval_letterV (x : FinFDFAWord) {B : ℕ} {rg : List ℕ}
    (hh : MemHdr x B rg) {k : ℕ} (hk : k < x.v.length) {a : ℕ} (ha : a ≤ (x.v[k]'hk).val)
    (hidx : rg.getD 10 0 = k) (haR : rg.getD 11 0 = a) :
    (encFinFDFAWord x)[exprMemLetterV.eval rg]? = some (decide (a = (x.v[k]'hk).val)) := by
  have halt : a < x.F.alpha := lt_of_le_of_lt ha (x.v[k]'hk).isLt
  simp only [exprMemLetterV, exprMemV, eval_add, eval_mul, eval_const, eval_reg,
    hh.r0, hh.r5, hh.r6, hidx, haR]
  rw [getElem?_word_v x, getElem?_encFinWord_letter x.v hk halt]
  simp [Fin.ext_iff, eq_comm]

private theorem eval_trQ (x : FinFDFAWord) {B sReg : ℕ} {rg : List ℕ}
    (hh : MemHdr x B rg) (s : Fin x.F.n) (a : Fin x.F.alpha) {t : ℕ}
    (ht : t ≤ (x.F.trQ s a).val)
    (hsR : rg.getD sReg 0 = s.val) (haR : rg.getD 11 0 = a.val) (htR : rg.getD 12 0 = t) :
    (encFinFDFAWord x)[(exprMemTrQ sReg).eval rg]? = some (decide (t = (x.F.trQ s a).val)) := by
  have htlt : t < x.F.n := lt_of_le_of_lt ht (x.F.trQ s a).isLt
  simp only [exprMemTrQ, exprMemStruct, eval_add, eval_mul, eval_const, eval_reg,
    eval_exprOffTrQ, hh.r0, hh.r1, hh.r2, hsR, haR, htR]
  rw [getElem?_word_F_struct x (FinFDFA.offTrQ_add_lt_structLen s.isLt a.isLt htlt)]
  simpa [Fin.ext_iff, eq_comm] using x.F.getElem?_structBits_trQ s.isLt a.isLt htlt

private theorem reachesOut_mem_header (x : FinFDFAWord) {B : ℕ}
    (hB : (encFinFDFAWord x).length ≤ B) :
    let offU := 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1
    let offV := offU + 2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1
    let r0 := [x.F.alpha, x.F.n, x.F.k, offU, x.u.length, offV, x.v.length, 0, 0, 0, 0, 0, 0, 0]
    membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
      membershipProg.init (12, r0) [] ∧ MemHdr x B r0 := by
  set w := encFinFDFAWord x
  set offU := 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1
  set offV := offU + 2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1
  have hwlen : w.length = offV + (x.v.length + 1 + x.v.length * x.F.alpha) := by
    simp only [w, encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode,
      List.length_append, length_frame, FinFDFA.length_encode, length_encFinWord, offV, offU]
    omega
  have henc : x.F.alpha + x.F.n + x.F.k + 3 ≤ FinFDFA.encLen x.F.alpha x.F.n x.F.k := by
    simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
  have hbd : ∀ {a0 a1 a2 a3 a4 a5 a6 : ℕ},
      a0 ≤ B → a1 ≤ B → a2 ≤ B → a3 ≤ B → a4 ≤ B → a5 ≤ B → a6 ≤ B →
      ∀ r ∈ [a0, a1, a2, a3, a4, a5, a6, 0, 0, 0, 0, 0, 0, 0], r ≤ B := by
    intro a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> omega
  have hα := reachesOut_count (P := membershipProg) (w := w) (B := B) (c := 0) (u := 0)
    (exit := 2) (n := x.F.alpha) (fun j => [j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rfl rfl (fun _ _ => by simp)
    (fun j hj => hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
      rw [getElem?_word_F_struct x (by simp only [FinFDFA.structLen_eq_closed]; omega),
        x.F.getElem?_structBits_alpha (le_of_lt hj)]
      simp [hj])
    (by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
      rw [getElem?_word_F_struct x (by
        simp only [FinFDFA.structLen_eq_closed]; omega), x.F.getElem?_structBits_alpha le_rfl]
      simp) 0 (Nat.zero_le _)
  have hn := reachesOut_count (P := membershipProg) (w := w) (B := B) (c := 2) (u := 1)
    (exit := 4) (n := x.F.n) (fun j => [x.F.alpha, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rfl rfl (fun _ _ => by simp)
    (fun j hj => hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_F_struct x (by
        simp only [FinFDFA.structLen_eq_closed]; omega), x.F.getElem?_structBits_n (le_of_lt hj)]
      simp [hj])
    (by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_F_struct x (by
        simp only [FinFDFA.structLen_eq_closed]; omega), x.F.getElem?_structBits_n le_rfl]
      simp) 0 (Nat.zero_le _)
  have hk := reachesOut_count (P := membershipProg) (w := w) (B := B) (c := 4) (u := 2)
    (exit := 6) (n := x.F.k) (fun j => [x.F.alpha, x.F.n, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rfl rfl (fun _ _ => by simp)
    (fun j hj => hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_F_struct x (by
        simp only [FinFDFA.structLen_eq_closed]; omega), x.F.getElem?_structBits_k (le_of_lt hj)]
      simp [hj])
    (by
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_F_struct x (by
        simp only [FinFDFA.structLen_eq_closed]; omega), x.F.getElem?_structBits_k le_rfl]
      simp) 0 (Nat.zero_le _)
  have hoffU : membershipProg.ReachesOut w (membershipProg.Active B)
      (6, [x.F.alpha, x.F.n, x.F.k, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (7, [x.F.alpha, x.F.n, x.F.k, offU, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) [] := by
    refine ReachesOut.assign rfl
      (hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [eval_add, eval_mul, eval_const, eval_exprEncLen, eval_reg, List.getD_cons_zero,
      List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    exact .refl _
  have hlenU := reachesOut_count (P := membershipProg) (w := w) (B := B) (c := 7) (u := 4)
    (exit := 9) (n := x.u.length)
    (fun j => [x.F.alpha, x.F.n, x.F.k, offU, j, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rfl rfl (fun _ _ => by simp)
    (fun j hj => hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      simp only [exprMemU, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_u x (by rw [length_encFinWord]; omega),
        getElem?_encFinWord_len x.u (le_of_lt hj)]
      simp [hj])
    (by
      simp only [exprMemU, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [getElem?_word_u x (by rw [length_encFinWord]; omega),
        getElem?_encFinWord_len x.u le_rfl]
      simp) 0 (Nat.zero_le _)
  have hoffV : membershipProg.ReachesOut w (membershipProg.Active B)
      (9, [x.F.alpha, x.F.n, x.F.k, offU, x.u.length, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (10, [x.F.alpha, x.F.n, x.F.k, offU, x.u.length, offV, 0, 0, 0, 0, 0, 0, 0, 0]) [] := by
    refine ReachesOut.assign rfl
      (hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
      List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    exact .refl _
  have hlenV := reachesOut_count (P := membershipProg) (w := w) (B := B) (c := 10) (u := 6)
    (exit := 12) (n := x.v.length)
    (fun j => [x.F.alpha, x.F.n, x.F.k, offU, x.u.length, offV, j, 0, 0, 0, 0, 0, 0, 0])
    rfl rfl (fun _ _ => by simp)
    (fun j hj => hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      simp only [exprMemV, eval_add, eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      rw [getElem?_word_v x, getElem?_encFinWord_len x.v (le_of_lt hj)]
      simp [hj])
    (by
      simp only [exprMemV, eval_add, eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      rw [getElem?_word_v x, getElem?_encFinWord_len x.v le_rfl]
      simp) 0 (Nat.zero_le _)
  refine ⟨(hα.trans (hn.trans (hk.trans (hoffU.trans (hlenU.trans (hoffV.trans hlenV)))))).of_eq
    rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hbd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩

private theorem reachesOut_mem_inner (x : FinFDFAWord) {B : ℕ}
    (hB_sz : x.v.length ≤ B ∧ x.F.alpha ≤ B ∧ x.F.n ≤ B)
    (i : ℕ) {regs : List ℕ} (hhdr : MemHdr x B regs)
    (hq : regs.getD 7 0 = (daStepIter x.F.toFDFA.leading ⟨x.u, x.v, x.hv⟩ i).val) :
    let xy : UpPair (Fin x.F.alpha) := ⟨x.u, x.v, x.hv⟩
    let Q := x.F.toFDFA.leading
    (i < normPrefixIdx Q xy →
      ∃ regs', membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
          (25, regs) (41, regs') [] ∧
        MemHdr x B regs' ∧ regs'.getD 7 0 = (daStepIter Q xy i).val) ∧
    (i = normPrefixIdx Q xy →
      ∃ regs', membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
          (25, regs) (51, regs') [] ∧
        MemHdr x B regs' ∧ regs'.getD 7 0 = (daStepIter Q xy i).val ∧
        regs'.getD 9 0 = normPeriodIdx Q xy) := by
  set xy : UpPair (Fin x.F.alpha) := ⟨x.u, x.v, x.hv⟩
  set Q := x.F.toFDFA.leading
  have hc28 : membershipProg.CodeAt 28
      (runWordCode 28 10 11 12 8 (reg 6) exprMemLetterV (exprMemTrQ 8) 38) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hstep1 : ∀ (j : ℕ) (hj : j < x.F.n) (rg : List ℕ) (hh : MemHdr x B rg),
      rg.getD 7 0 = (daStepIter Q xy i).val →
      rg.getD 8 0 = (daStepIter Q xy (i + j)).val →
      rg.getD 9 0 = j →
      ∃ rg', membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
          (27, rg) (39, rg') [] ∧
        MemHdr x B rg' ∧ rg'.getD 7 0 = (daStepIter Q xy i).val ∧
        rg'.getD 8 0 = (daStepIter Q xy (i + (j + 1))).val ∧ rg'.getD 9 0 = j + 1 := by
    intro j hj rg hh h7 h8 h9
    have hlt27 : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (27, rg) (28, rg) [] := by
      refine ReachesOut.lt rfl hh.bdd ?_
      simp only [eval_reg, h9, hh.r1, hj, ↓reduceIte]
      exact .refl _
    obtain ⟨rg1, hr1, hl1, hp1, hst1, hB1⟩ := reachesOut_runWordCode (w := encFinFDFAWord x) hc28
      (by omega) Q x.v (daStepIter Q xy (i + j)) hB_sz (by have := hh.len; omega) h8 hh.bdd
      (fun r _ hp => (hp 6 (by omega) (by omega) (by omega) (by omega)).trans hh.r6)
      (fun r k hk a ha hl hp hi' ha' hBr =>
        eval_letterV x (memHdr_of_pres hh (hl.trans hh.len)
          (fun t ht => hp t (by omega) (by omega) (by omega) (by omega)) hBr)
          hk ha hi' ha')
      (fun r s a t ht hl hp hs' ha' ht' hBr =>
        eval_trQ x (memHdr_of_pres hh (hl.trans hh.len)
          (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr)
          s a ht hs' ha' ht')
    have hh1 := memHdr_of_pres hh (hl1.trans hh.len)
      (fun u hu => hp1 u (by omega) (by omega) (by omega) (by omega)) hB1
    have h7_1 : rg1.getD 7 0 = (daStepIter Q xy i).val :=
      (hp1 7 (by omega) (by omega) (by omega) (by omega)).trans h7
    have h9_1 : rg1.getD 9 0 = j :=
      (hp1 9 (by omega) (by omega) (by omega) (by omega)).trans h9
    have hst1' : rg1.getD 8 0 = (daStepIter Q xy (i + (j + 1))).val := by
      simpa only [← Nat.add_assoc, daStepIter_succ] using hst1
    let rg2 := rg1.set 9 (j + 1)
    have h38 : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (38, rg1) (39, rg2) [] := by
      refine ReachesOut.assign rfl hB1 ?_
      simp only [eval_add, eval_reg, eval_const, h9_1]
      exact .refl _
    refine ⟨rg2, (hlt27.trans (hr1.trans h38)).of_eq rfl,
      memHdr_of_pres hh1 (by simp [rg2, hh1.len])
        (fun u hu => getD_set_ne_idx rg1 (by omega) (j + 1))
        (forall_mem_set_le_B hB1 (by omega)),
      by rw [getD_set_ne_idx rg1 (by omega)]; exact h7_1,
      by rw [getD_set_ne_idx rg1 (by omega)]; exact hst1',
      getD_set_self_lt rg1 (by have := hh1.len; omega) (j + 1)⟩
  have h25 : ∃ r0, membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
      (25, regs) (27, r0) [] ∧ MemHdr x B r0 ∧
      r0.getD 7 0 = (daStepIter Q xy i).val ∧ r0.getD 8 0 = (daStepIter Q xy (i + 0)).val ∧
      r0.getD 9 0 = 0 := by
    let ra := regs.set 8 (daStepIter Q xy i).val
    have hra_B : ∀ r ∈ ra, r ≤ B :=
      forall_mem_set_le_B hhdr.bdd (le_trans (le_of_lt (daStepIter Q xy i).isLt) hB_sz.2.2)
    let rb := ra.set 9 0
    have hrb_B : ∀ r ∈ rb, r ≤ B := forall_mem_set_le_B hra_B (Nat.zero_le _)
    have h1 : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (25, regs) (26, ra) [] := by
      refine ReachesOut.assign rfl hhdr.bdd ?_
      simp only [eval_reg, hq]; exact .refl _
    have h2 : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (26, ra) (27, rb) [] := by
      refine ReachesOut.assign rfl hra_B ?_
      simp only [eval_const]; exact .refl _
    have hl := hhdr.len
    refine ⟨rb, (h1.trans h2).of_eq rfl,
      memHdr_of_pres hhdr (by simp [rb, ra, hl])
        (fun u hu => by rw [getD_set_ne_idx ra (by omega), getD_set_ne_idx regs (by omega)]) hrb_B,
      by rw [getD_set_ne_idx ra (by omega), getD_set_ne_idx regs (by omega)]; exact hq,
      by rw [getD_set_ne_idx ra (by omega), getD_set_self_lt regs (by omega)]; simp,
      getD_set_self_lt ra (by simp [ra, hl]) 0⟩
  have hne_branch : ∀ (rg : List ℕ) (hh : MemHdr x B rg) {a b : ℕ},
      rg.getD 8 0 = a → rg.getD 7 0 = b → a ≠ b →
      membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (39, rg) (27, rg) [] := by
    intro rg hh a b h8 h7 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ReachesOut.lt rfl hh.bdd ?_
      simp only [eval_reg, h8, h7, hlt, ↓reduceIte]; exact .refl _
    · refine ReachesOut.lt rfl hh.bdd ?_
      simp only [eval_reg, h8, h7, Nat.not_lt.mpr (le_of_lt hgt), ↓reduceIte]
      refine ReachesOut.lt rfl hh.bdd ?_
      simp only [eval_reg, h8, h7, hgt, ↓reduceIte]; exact .refl _
  obtain ⟨r0, hr0, hh0, h0_7, h0_8, h0_9⟩ := h25
  constructor
  · intro hi_lt
    have hall : ∀ k ≤ x.F.n, ∃ rg,
        membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
          (25, regs) (27, rg) [] ∧ MemHdr x B rg ∧
        rg.getD 7 0 = (daStepIter Q xy i).val ∧
        rg.getD 8 0 = (daStepIter Q xy (i + k)).val ∧ rg.getD 9 0 = k := by
      intro k hk
      induction k with
      | zero => exact ⟨r0, hr0, hh0, h0_7, h0_8, h0_9⟩
      | succ k ih =>
        obtain ⟨rg, hr, hh, h7, h8, h9⟩ := ih (by omega)
        obtain ⟨rg', hr', hh', h7', h8', h9'⟩ := hstep1 k (by omega) rg hh h7 h8 h9
        have hne : (daStepIter Q xy (i + (k + 1))).val ≠ (daStepIter Q xy i).val := by
          intro heq
          have heq' : daStepIter Q xy i = daStepIter Q xy (i + (k + 1)) :=
            (Fin.ext heq).symm
          have hle := normPrefixIdx_le Q xy (by omega) heq'
          omega
        exact ⟨rg', (hr.trans (hr'.trans (hne_branch rg' hh' h8' h7' hne))).of_eq rfl,
          hh', h7', h8', h9'⟩
    obtain ⟨rg, hr, hh, h7, -, h9⟩ := hall x.F.n le_rfl
    have hexit : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (27, rg) (41, rg) [] := by
      refine ReachesOut.lt rfl hh.bdd ?_
      simp only [eval_reg, h9, hh.r1, lt_irrefl, ↓reduceIte]; exact .refl _
    exact ⟨rg, (hr.trans hexit).of_eq rfl, hh, h7⟩
  · intro hi_eq
    have hp_pos : 1 ≤ normPeriodIdx Q xy := normPeriodIdx_pos Q xy
    have hp_le : normPeriodIdx Q xy ≤ x.F.n := (normPrefixIdx_lt_and_normPeriodIdx_le Q xy).2
    have hpre : ∀ k < normPeriodIdx Q xy, ∃ rg,
        membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
          (25, regs) (27, rg) [] ∧ MemHdr x B rg ∧
        rg.getD 7 0 = (daStepIter Q xy i).val ∧
        rg.getD 8 0 = (daStepIter Q xy (i + k)).val ∧ rg.getD 9 0 = k := by
      intro k hk
      induction k with
      | zero => exact ⟨r0, hr0, hh0, h0_7, h0_8, h0_9⟩
      | succ k ih =>
        obtain ⟨rg, hr, hh, h7, h8, h9⟩ := ih (by omega)
        obtain ⟨rg', hr', hh', h7', h8', h9'⟩ := hstep1 k (by omega) rg hh h7 h8 h9
        have hne : (daStepIter Q xy (i + (k + 1))).val ≠ (daStepIter Q xy i).val := by
          intro heq
          have heq' : daStepIter Q xy i = daStepIter Q xy (i + (k + 1)) := (Fin.ext heq).symm
          have hdvd := ((daStepIter_eq_iff_norm Q xy (by omega)).mp heq').2
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact ⟨rg', (hr.trans (hr'.trans (hne_branch rg' hh' h8' h7' hne))).of_eq rfl,
          hh', h7', h8', h9'⟩
    obtain ⟨rg, hr, hh, h7, h8, h9⟩ := hpre (normPeriodIdx Q xy - 1) (by omega)
    obtain ⟨rg', hr', hh', h7', h8', h9'⟩ := hstep1 (normPeriodIdx Q xy - 1) (by omega) rg hh
      h7 h8 h9
    have hsucc : normPeriodIdx Q xy - 1 + 1 = normPeriodIdx Q xy := by omega
    rw [hsucc] at h8' h9'
    have heq : (daStepIter Q xy (i + normPeriodIdx Q xy)).val = (daStepIter Q xy i).val := by
      rw [hi_eq, ← daStepIter_norm_eq Q xy]
    have hfound : membershipProg.ReachesOut (encFinFDFAWord x) (membershipProg.Active B)
        (39, rg') (51, rg') [] := by
      refine ReachesOut.lt rfl hh'.bdd ?_
      simp only [eval_reg, h8', h7', heq, lt_irrefl, ↓reduceIte]
      refine ReachesOut.lt rfl hh'.bdd ?_
      simp only [eval_reg, h8', h7', heq, lt_irrefl, ↓reduceIte]
      exact .refl _
    exact ⟨rg', (hr.trans (hr'.trans hfound)).of_eq rfl, hh', h7', h9'⟩

private noncomputable def decideMem (x : FinFDFAWord) : Bool :=
  let xy : UpPair (Fin x.F.alpha) := ⟨x.u, x.v, x.hv⟩
  let Q := x.F.toFDFA.leading
  let qN := daStepIter Q xy (normPrefixIdx Q xy)
  let jN := normPeriodIdx Q xy
  x.F.accP qN ((x.F.toFDFA.progress qN).mtr (x.F.initP qN) (repeatWord x.v jN))

private theorem mem_fdfaMembership_iff_decideMem (x : FinFDFAWord) :
    x ∈ fdfaMembership ↔ decideMem x = true := by
  simp only [fdfaMembership, Set.mem_ofPred_eq, FDFA.mem_language, FDFA.accepts_iff, decideMem,
    daNormalize_pre, daNormalize_per, daStepIter_eq]
  rfl

private theorem computableInLogSpace_decideMem :
    ComputableInLogSpace decideMem encFinFDFAWord encBool := by
  refine membershipProg.computableInLogSpace_of_reachesOut 1 fun x => ?_
  set w := encFinFDFAWord x
  set B := (w.length + 1) ^ 1
  set xy : UpPair (Fin x.F.alpha) := ⟨x.u, x.v, x.hv⟩
  set Q := x.F.toFDFA.leading
  have hL_le : w.length ≤ B := by simp [B]
  have hB_bounds : x.u.length ≤ B ∧ x.v.length ≤ B ∧ x.F.alpha ≤ B ∧ x.F.n ≤ B ∧ x.F.k ≤ B := by
    have hw : w.length = 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1 +
        (2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1 +
          (x.v.length + 1 + x.v.length * x.F.alpha)) := by
      simp only [w, encFinFDFAWord, Function.Embedding.coeFn_mk, FinFDFAWord.encode,
        List.length_append, length_frame, FinFDFA.length_encode, length_encFinWord]
    have he : x.F.alpha + x.F.n + x.F.k + 3 ≤ FinFDFA.encLen x.F.alpha x.F.n x.F.k := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  -- Stage 1: Header (`0..12`)
  let offU := 2 * FinFDFA.encLen x.F.alpha x.F.n x.F.k + 1
  let offV := offU + 2 * (x.u.length + 1 + x.u.length * x.F.alpha) + 1
  let r_hdr : List ℕ :=
    [x.F.alpha, x.F.n, x.F.k, offU, x.u.length, offV, x.v.length, 0, 0, 0, 0, 0, 0, 0]
  obtain ⟨hr_hdr, hh_hdr⟩ := reachesOut_mem_header x hL_le
  have hr_hdr_len : r_hdr.length = 14 := rfl
  -- Stage 2: initQ (`12..15`)
  have hc12 : membershipProg.CodeAt 12
      (findOneHotCode 12 7 (exprMemStruct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 7)))
        15) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hinitQ_B : x.F.initQ.val ≤ B := le_trans (le_of_lt x.F.initQ.isLt) hB_bounds.2.2.2.1
  have hr_initQ := reachesOut_findOneHotCode (w := w) hc12 (regs := r_hdr) (by omega) hinitQ_B
    hh_hdr.bdd (fun j hj => by
      have hjlt : j < x.F.n := lt_of_le_of_lt hj x.F.initQ.isLt
      have hh' : MemHdr x B (r_hdr.set 7 j) := memHdr_of_pres hh_hdr (by simp [r_hdr])
        (fun u hu => getD_set_ne_idx r_hdr (r := 7) (by omega) j)
        (forall_mem_set_le_B hh_hdr.bdd (by omega))
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitQ,
        hh'.r0, hh'.r1, hh'.r2, getD_set_self_lt r_hdr (r := 7) (by omega)]
      rw [getElem?_word_F_struct x (FinFDFA.offInitQ_add_lt_structLen hjlt),
        x.F.getElem?_structBits_initQ hjlt]
      simp [Fin.ext_iff, eq_comm])
  let r_q0 : List ℕ := r_hdr.set 7 x.F.initQ.val
  have hh_q0 : MemHdr x B r_q0 := memHdr_of_pres hh_hdr (by simp [r_q0, r_hdr])
    (fun u hu => getD_set_ne_idx r_hdr (by omega) _) (forall_mem_set_le_B hh_hdr.bdd hinitQ_B)
  have hq0 : r_q0.getD 7 0 = Q.start.val :=
    getD_set_self_lt r_hdr (by omega) _
  -- Stage 3: run u on Q (`15..25`)
  have hc15 : membershipProg.CodeAt 15
      (runWordCode 15 10 11 12 7 (reg 4) exprMemLetterU (exprMemTrQ 7) 25) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r_qu, hr_qu, hl_qu, hp_qu, hst_qu, hB_qu⟩ := reachesOut_runWordCode (w := w) hc15
    (by omega) Q x.u Q.start ⟨hB_bounds.1, hB_bounds.2.2.1, hB_bounds.2.2.2.1⟩
    (by have := hh_q0.len; omega) hq0 hh_q0.bdd
    (fun r _ hp => (hp 4 (by omega) (by omega) (by omega) (by omega)).trans hh_q0.r4)
    (fun r k hk a ha hl hp hi' ha' hBr => by
      have hh' := memHdr_of_pres hh_q0 (hl.trans hh_q0.len)
        (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr
      have halt : a < x.F.alpha := lt_of_le_of_lt ha (x.u[k]'hk).isLt
      have hidxlt := mul_add_lt_mul hk halt
      simp only [exprMemLetterU, exprMemU, eval_add, eval_mul, eval_const, eval_reg,
        hh'.r0, hh'.r3, hh'.r4, hi', ha']
      rw [getElem?_word_u x (by rw [length_encFinWord]; omega),
        getElem?_encFinWord_letter x.u hk halt]
      simp [Fin.ext_iff, eq_comm])
    (fun r s a t ht hl hp hs' ha' ht' hBr =>
      eval_trQ x (memHdr_of_pres hh_q0 (hl.trans hh_q0.len)
        (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr)
        s a ht hs' ha' ht')
  have hh_qu := memHdr_of_pres hh_q0 (hl_qu.trans hh_q0.len)
    (fun u hu => hp_qu u (by omega) (by omega) (by omega) (by omega)) hB_qu
  -- Stage 4: outer normalization search (`25..51`)
  have hc41 : membershipProg.CodeAt 41
      (runWordCode 41 10 11 12 7 (reg 6) exprMemLetterV (exprMemTrQ 7) 25) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have houter : ∀ i ≤ normPrefixIdx Q xy, ∃ rg,
      membershipProg.ReachesOut w (membershipProg.Active B) (25, r_qu) (25, rg) [] ∧
      MemHdr x B rg ∧ rg.getD 7 0 = (daStepIter Q xy i).val := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨r_qu, .refl _, hh_qu, by rw [daStepIter_zero]; exact hst_qu⟩
    | succ i ih =>
      obtain ⟨rg, hr, hh, h7⟩ := ih (by omega)
      obtain ⟨rg1, hr1, hh1, h7_1⟩ := (reachesOut_mem_inner x
        ⟨hB_bounds.2.1, hB_bounds.2.2.1, hB_bounds.2.2.2.1⟩ i hh h7).1
        (show i < normPrefixIdx Q xy by omega)
      obtain ⟨rg2, hr2, hl2, hp2, hst2, hB2⟩ := reachesOut_runWordCode (w := w) hc41
        (by omega) Q x.v (daStepIter Q xy i)
        ⟨hB_bounds.2.1, hB_bounds.2.2.1, hB_bounds.2.2.2.1⟩
        (by have := hh1.len; omega) h7_1 hh1.bdd
        (fun r _ hp => (hp 6 (by omega) (by omega) (by omega) (by omega)).trans hh1.r6)
        (fun r k hk a ha hl hp hi' ha' hBr =>
          eval_letterV x (memHdr_of_pres hh1 (hl.trans hh1.len)
            (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr)
            hk ha hi' ha')
        (fun r s a t ht hl hp hs' ha' ht' hBr =>
          eval_trQ x (memHdr_of_pres hh1 (hl.trans hh1.len)
            (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr)
            s a ht hs' ha' ht')
      exact ⟨rg2, (hr.trans (hr1.trans hr2)).of_eq rfl,
        memHdr_of_pres hh1 (hl2.trans hh1.len)
          (fun u hu => hp2 u (by omega) (by omega) (by omega) (by omega)) hB2,
        by simpa only [daStepIter_succ] using hst2⟩
  obtain ⟨r_pre, hr_pre, hh_pre, h7_pre⟩ := houter (normPrefixIdx Q xy) le_rfl
  obtain ⟨r_fnd, hr_fnd, hh_fnd, h7_fnd, h9_fnd⟩ := (reachesOut_mem_inner x
    ⟨hB_bounds.2.1, hB_bounds.2.2.1, hB_bounds.2.2.2.1⟩ (normPrefixIdx Q xy) hh_pre h7_pre).2 rfl
  -- Stage 5: initP (`51..54`)
  set qN : Fin x.F.n := daStepIter Q xy (normPrefixIdx Q xy)
  set jN : ℕ := normPeriodIdx Q xy
  have hjN_le : jN ≤ B :=
    le_trans (normPrefixIdx_lt_and_normPeriodIdx_le Q xy).2 hB_bounds.2.2.2.1
  have hc51 : membershipProg.CodeAt 51
      (findOneHotCode 51 8 (exprMemStruct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
        (add (mul (reg 7) (reg 2)) (reg 8)))) 54) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hinitP_B : (x.F.initP qN).val ≤ B :=
    le_trans (le_of_lt (x.F.initP qN).isLt) hB_bounds.2.2.2.2
  have hfnd_len : r_fnd.length = 14 := hh_fnd.len
  have hr_initP := reachesOut_findOneHotCode (w := w) hc51 (by omega) hinitP_B
    hh_fnd.bdd (fun t ht => by
      have htlt : t < x.F.k := lt_of_le_of_lt ht (x.F.initP qN).isLt
      have hh' : MemHdr x B (r_fnd.set 8 t) := memHdr_of_pres hh_fnd (by simp [hfnd_len])
        (fun u hu => getD_set_ne_idx r_fnd (r := 8) (by omega) t)
        (forall_mem_set_le_B hh_fnd.bdd (by omega))
      have h7' : (r_fnd.set 8 t).getD 7 0 = qN.val := by
        rw [getD_set_ne_idx r_fnd (r := 8) (by omega)]; exact h7_fnd
      simp only [exprMemStruct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitP,
        hh'.r0, hh'.r1, hh'.r2, h7', getD_set_self_lt r_fnd (r := 8) (by omega)]
      rw [getElem?_word_F_struct x (FinFDFA.offInitP_add_lt_structLen qN.isLt htlt),
        x.F.getElem?_structBits_initP qN.isLt htlt]
      simp [Fin.ext_iff, eq_comm])
  let r_p0 := r_fnd.set 8 (x.F.initP qN).val
  have hh_p0 : MemHdr x B r_p0 := memHdr_of_pres hh_fnd (by simp [r_p0, hfnd_len])
    (fun u hu => getD_set_ne_idx _ (by omega) _) (forall_mem_set_le_B hh_fnd.bdd hinitP_B)
  have h7_p0 : r_p0.getD 7 0 = qN.val := by rw [getD_set_ne_idx _ (by omega)]; exact h7_fnd
  have h8_p0 : r_p0.getD 8 0 = (x.F.initP qN).val :=
    getD_set_self_lt r_fnd (by omega) _
  have h9_p0 : r_p0.getD 9 0 = jN := by rw [getD_set_ne_idx _ (by omega)]; exact h9_fnd
  -- Stage 6: repeat v jN times on P_{qN} (`54..67`)
  let Pq := x.F.toFDFA.progress qN
  have hc56 : membershipProg.CodeAt 56
      (runWordCode 56 10 11 12 8 (reg 6) exprMemLetterV exprMemTrP 66) :=
    codeAt_of_prefix ⟨_, rfl⟩
  let r_rep0 := r_p0.set 13 0
  have hr_54 :
      membershipProg.ReachesOut w (membershipProg.Active B) (54, r_p0) (55, r_rep0) [] := by
    refine ReachesOut.assign rfl hh_p0.bdd ?_
    simp only [eval_const]; exact .refl _
  have hrep : ∀ c ≤ jN, ∃ rg,
      membershipProg.ReachesOut w (membershipProg.Active B) (54, r_p0) (55, rg) [] ∧
      MemHdr x B rg ∧ rg.getD 7 0 = qN.val ∧
      rg.getD 8 0 = (Pq.mtr Pq.start (repeatWord x.v c)).val ∧
      rg.getD 9 0 = jN ∧ rg.getD 13 0 = c := by
    intro c hc
    induction c with
    | zero =>
      refine ⟨r_rep0, hr_54,
        memHdr_of_pres hh_p0 (by simp [r_rep0, hh_p0.len])
          (fun u hu => getD_set_ne_idx _ (by omega) 0)
          (forall_mem_set_le_B hh_p0.bdd (Nat.zero_le _)),
        by rw [getD_set_ne_idx _ (by omega)]; exact h7_p0,
        by rw [getD_set_ne_idx _ (by omega), h8_p0, repeatWord_zero, FLTS.mtr_nil_eq]; rfl,
        by rw [getD_set_ne_idx _ (by omega)]; exact h9_p0,
        getD_set_self_lt _ (by have := hh_p0.len; omega) 0⟩
    | succ c ih =>
      obtain ⟨rg, hr, hh, h7, h8, h9, h13⟩ := ih (by omega)
      have hlt55 : membershipProg.ReachesOut w (membershipProg.Active B) (55, rg) (56, rg) [] := by
        refine ReachesOut.lt rfl hh.bdd ?_
        simp only [eval_reg, h13, h9, show c < jN by omega, ↓reduceIte]; exact .refl _
      obtain ⟨rg1, hr1, hl1, hp1, hst1, hB1⟩ := reachesOut_runWordCode (w := w) hc56
        (by omega) Pq.toDA x.v (Pq.mtr Pq.start (repeatWord x.v c))
        ⟨hB_bounds.2.1, hB_bounds.2.2.1, hB_bounds.2.2.2.2⟩
        (by have := hh.len; omega) h8 hh.bdd
        (fun r _ hp => (hp 6 (by omega) (by omega) (by omega) (by omega)).trans hh.r6)
        (fun r k hk a ha hl hp hi' ha' hBr =>
          eval_letterV x (memHdr_of_pres hh (hl.trans hh.len)
            (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr)
            hk ha hi' ha')
        (fun r s a t ht hl hp hs' ha' ht' hBr => by
          have hh' := memHdr_of_pres hh (hl.trans hh.len)
            (fun u hu => hp u (by omega) (by omega) (by omega) (by omega)) hBr
          have h7' : r.getD 7 0 = qN.val :=
            (hp 7 (by omega) (by omega) (by omega) (by omega)).trans h7
          have htlt : t < x.F.k := lt_of_le_of_lt ht (x.F.trP qN s a).isLt
          simp only [exprMemTrP, exprMemStruct, eval_add, eval_mul, eval_const, eval_reg,
            eval_exprOffTrP, hh'.r0, hh'.r1, hh'.r2, h7', hs', ha', ht']
          rw [getElem?_word_F_struct x
              (FinFDFA.offTrP_add_lt_structLen qN.isLt s.isLt a.isLt htlt),
            x.F.getElem?_structBits_trP qN.isLt s.isLt a.isLt htlt]
          change some (decide (x.F.trP qN s a = ⟨t, htlt⟩)) =
            some (decide (t = (x.F.trP qN s a).val))
          simp [Fin.ext_iff, eq_comm])
      have hh1 := memHdr_of_pres hh (hl1.trans hh.len)
        (fun u hu => hp1 u (by omega) (by omega) (by omega) (by omega)) hB1
      have h7_1 : rg1.getD 7 0 = qN.val :=
        (hp1 7 (by omega) (by omega) (by omega) (by omega)).trans h7
      have h9_1 : rg1.getD 9 0 = jN :=
        (hp1 9 (by omega) (by omega) (by omega) (by omega)).trans h9
      have h13_1 : rg1.getD 13 0 = c :=
        (hp1 13 (by omega) (by omega) (by omega) (by omega)).trans h13
      have hst1' : rg1.getD 8 0 = (Pq.mtr Pq.start (repeatWord x.v (c + 1))).val := by
        rw [repeatWord_succ_right, FLTS.mtr_append_eq]; exact hst1
      let rg2 := rg1.set 13 (c + 1)
      have h66 : membershipProg.ReachesOut w (membershipProg.Active B) (66, rg1) (55, rg2) [] := by
        refine ReachesOut.assign rfl hB1 ?_
        simp only [eval_add, eval_reg, eval_const, h13_1]; exact .refl _
      refine ⟨rg2, (hr.trans (hlt55.trans (hr1.trans h66))).of_eq rfl,
        memHdr_of_pres hh1 (by simp [rg2, hh1.len])
          (fun u hu => getD_set_ne_idx rg1 (by omega) (c + 1))
          (forall_mem_set_le_B hB1 (by omega)),
        by rw [getD_set_ne_idx rg1 (by omega)]; exact h7_1,
        by rw [getD_set_ne_idx rg1 (by omega)]; exact hst1',
        by rw [getD_set_ne_idx rg1 (by omega)]; exact h9_1,
        getD_set_self_lt rg1 (by have := hh1.len; omega) (c + 1)⟩
  obtain ⟨r_fin, hr_fin, hh_fin, h7_fin, h8_fin, h9_fin, h13_fin⟩ := hrep jN le_rfl
  have hexit55 : membershipProg.ReachesOut w (membershipProg.Active B)
      (55, r_fin) (67, r_fin) [] := by
    refine ReachesOut.lt rfl hh_fin.bdd ?_
    simp only [eval_reg, h13_fin, h9_fin, lt_irrefl, ↓reduceIte]; exact .refl _
  -- Stage 7: check accP qN pFin (`67..69`)
  set pFin : Fin x.F.k := Pq.mtr Pq.start (repeatWord x.v jN)
  have hread67 : w[(exprMemAcc (add (mul (reg 7) (reg 2)) (reg 8))).eval r_fin]? =
      some (x.F.accP qN pFin) := by
    simp only [exprMemAcc, eval_add, eval_mul, eval_const, eval_exprStructLen, eval_reg,
      hh_fin.r0, hh_fin.r1, hh_fin.r2, h7_fin, h8_fin]
    exact getElem?_word_F_acc x qN.isLt pFin.isLt
  have hbase := hr_hdr.trans (hr_initQ.trans (hr_qu.trans
    (hr_pre.trans (hr_fnd.trans (hr_initP.trans (hr_fin.trans hexit55))))))
  cases hval : x.F.accP qN pFin with
  | true =>
    have h67 : membershipProg.ReachesOut w (membershipProg.Active B)
        (67, r_fin) (68, r_fin) [] := by
      refine ReachesOut.read rfl hh_fin.bdd ?_
      rw [hread67, hval, readLabel]; exact .refl _
    refine ⟨(68, r_fin), [], [true], (hbase.trans h67).of_eq rfl, rfl, ?_, hh_fin.bdd⟩
    exact congrArg encBool (show decideMem x = true from hval)
  | false =>
    have h67 : membershipProg.ReachesOut w (membershipProg.Active B)
        (67, r_fin) (69, r_fin) [] := by
      refine ReachesOut.read rfl hh_fin.bdd ?_
      rw [hread67, hval, readLabel]; exact .refl _
    refine ⟨(69, r_fin), [], [false], (hbase.trans h67).of_eq rfl, rfl, ?_, hh_fin.bdd⟩
    exact congrArg encBool (show decideMem x = false from hval)

/-- **Proposition 1 (`prop:Membership`, `main.tex:451-453`)**:
Deciding whether an ultimately periodic word `(u, v)` belongs to the language of an FDFA `F` is in
deterministic logarithmic space (`Cslib.Complexity.L`). -/
public theorem fdfaMembership_mem_L : fdfaMembership ∈ Cslib.Complexity.L encFinFDFAWord :=
  ⟨decideMem, computableInLogSpace_decideMem, mem_fdfaMembership_iff_decideMem⟩

end

end Papers.arxiv_1612_08154
