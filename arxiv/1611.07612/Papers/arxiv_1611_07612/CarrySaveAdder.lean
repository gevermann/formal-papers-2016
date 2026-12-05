module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Muła, Nathan Kurz, Daniel Lemire,
   "Faster Population Counts Using AVX2 Instructions", arXiv:1611.07612,
   https://arxiv.org/abs/1611.07612, DOI: https://doi.org/10.1093/comjnl/bxx046. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07612.CircuitOptimality
public import Papers.arxiv_1611_07612.Defs
public import Papers.arxiv_1611_07612.ScalarAlgorithms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.BitVec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bitwise Parallel CSA, Harley–Seal Trees, and AVX-512 `vpternlog` (`arXiv:1611.07612`, §2 & App. A)

Formalization of:

- General `w`-bit bitwise parallel carry-save adder (`Fig. 6`, `fig:csa`, `main.tex:385-405`;
  `Fig. 11`, `fig:avxcsa`, `main.tex:712-723`), with both whole-word and arbitrary-slice
  population-count invariants.
- 4-word Harley–Seal aggregation (`Fig. 7`, `fig:hsillustration`, `main.tex:440-519`).
- 8-word Harley–Seal (`main.tex:521-535`).
- General recursive $2^n$-word Harley–Seal CSA tree (`main.tex:536-537`), proving exact
  population-count conservation across arbitrary bit slices and exact CSA call count $2^n - 1$.
- Full 16-word 64-bit scalar Harley–Seal algorithm (`Fig. 8`, `fig:harleyseal16`,
  `main.tex:539-578`), wired directly to `wwg64` (`Fig. 3`), with both unconditional modular
  correctness and overflow-free exactness.
- Appendix A AVX-512 ternary logic `vpternlog` (`main.tex:949-984`, `Fig. 14`, `fig:avx512csa`),
  proving universality for all ternary Boolean functions, exactness of immediates `0x96` and
  `0xe8`, 2-instruction 512-bit CSA equivalence, and 512-bit Harley–Seal correctness.

## Main definitions

- `Papers.arxiv_1611_07612.csa`: `w`-bit bitwise parallel carry-save adder (`Fig. 6`, `Fig. 11`).
- `Papers.arxiv_1611_07612.harleySeal4Step`: 4-input Harley–Seal aggregation (`Fig. 7`).
- `Papers.arxiv_1611_07612.harleySealTree`, `Papers.arxiv_1611_07612.harleySealTreeCSACount`:
  general $2^n$-word Harley–Seal CSA tree and call count (`main.tex:536-537`).
- `Papers.arxiv_1611_07612.harleySeal8`, `Papers.arxiv_1611_07612.harleySeal16Block`,
  `Papers.arxiv_1611_07612.harleySeal16`: 8-word and 16-word Harley–Seal algorithms (`Fig. 8`).
- `Papers.arxiv_1611_07612.vpternlogBit`, `Papers.arxiv_1611_07612.vpternlog`,
  `Papers.arxiv_1611_07612.avx512CSA`, `Papers.arxiv_1611_07612.avx512HarleySeal`:
  AVX-512 ternary logic and 512-bit CSA / Harley–Seal (`App. A`, `Fig. 14`).

## Main results

- `Papers.arxiv_1611_07612.csa_popcount`, `Papers.arxiv_1611_07612.csa_extractLsb'_popcount`
- `Papers.arxiv_1611_07612.harleySeal4Step_popcount`
- `Papers.arxiv_1611_07612.harleySealTree_csaCalls`,
  `Papers.arxiv_1611_07612.harleySealTree_extractLsb'_popcount`,
  `Papers.arxiv_1611_07612.harleySealTree_popcount`
- `Papers.arxiv_1611_07612.harleySeal8_eq_popcount`
- `Papers.arxiv_1611_07612.harleySeal16Block_extractLsb'_popcount`,
  `Papers.arxiv_1611_07612.harleySeal16Block_eq_tree`,
  `Papers.arxiv_1611_07612.harleySeal16_mod`,
  `Papers.arxiv_1611_07612.harleySeal16_eq_popcount`
- `Papers.arxiv_1611_07612.vpternlog_universal`,
  `Papers.arxiv_1611_07612.vpternlog_0x96_eq_csaLow`,
  `Papers.arxiv_1611_07612.vpternlog_0xe8_eq_csaHigh`,
  `Papers.arxiv_1611_07612.avx512CSA_eq_csa`,
  `Papers.arxiv_1611_07612.avx512HarleySeal_eq_popcount`
-/

public section

namespace Papers.arxiv_1611_07612

/-! ### 1. General `w`-Bit Bitwise Parallel Carry-Save Adder (`Fig. 6`, `Fig. 11`) -/

/-- Bitwise parallel carry-save adder on `w`-bit words (`Fig. 6` for `w = 64`, `Fig. 11` for
`w = 256`): returns `(h, l)` where `u = a ^^^ b`, `h = (a &&& b) ||| (u &&& c)`, and
`l = u ^^^ c`. -/
def csa {w : ℕ} (a b c : BitVec w) : BitVec w × BitVec w :=
  let u := a ^^^ b
  ((a &&& b) ||| (u &&& c), u ^^^ c)

private theorem csaBitHigh_eq_formula (a b c : Bool) :
    csaBitHigh a b c = ((a && b) || ((a ^^ b) && c)) := by
  rw [csaBitHigh_eq_maj3]
  cases a <;> cases b <;> cases c <;> rfl

private theorem csaBitLow_eq_formula (a b c : Bool) :
    csaBitLow a b c = ((a ^^ b) ^^ c) := by
  have h1 := csaBit_spec a b c
  rw [csaBitHigh_eq_maj3] at h1
  cases hL : csaBitLow a b c <;> cases a <;> cases b <;> cases c <;>
    simp_all [Cslib.Circuits.Boolean.maj3]

/-- Bitwise characterization of `csa`: bit `i` of `(h, l)` is `(csaBitHigh, csaBitLow)` of bit `i`
of `(a, b, c)`. -/
theorem csa_getLsbD {w : ℕ} (a b c : BitVec w) (i : ℕ) :
    (csa a b c).1.getLsbD i = csaBitHigh (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) ∧
      (csa a b c).2.getLsbD i = csaBitLow (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  unfold csa
  rw [csaBitHigh_eq_formula, csaBitLow_eq_formula]
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]

/-- Slice-wise CSA population-count invariant: for every bit slice `extractLsb' start len`,
`2 * popcount h_slice + popcount l_slice = popcount a_slice + popcount b_slice + popcount c_slice`.
Specializing to `start = 0, len = w` gives the whole-word invariant, and specializing to 64-bit
lanes (`len = 64, start = 64 * q`) gives the per-lane invariant for AVX2 Harley–Seal (`Fig. 12`). -/
theorem csa_extractLsb'_popcount {w : ℕ} (start len : ℕ) (a b c : BitVec w) :
    2 * popcount (BitVec.extractLsb' start len (csa a b c).1) +
        popcount (BitVec.extractLsb' start len (csa a b c).2) =
      popcount (BitVec.extractLsb' start len a) +
        popcount (BitVec.extractLsb' start len b) +
        popcount (BitVec.extractLsb' start len c) := by
  simp only [popcount_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  rw [(csa_getLsbD a b c (start + i)).1, (csa_getLsbD a b c (start + i)).2]
  exact csaBit_spec _ _ _

/-- Whole-word CSA population-count invariant (`Fig. 6`, `main.tex:385-405`):
`2 * popcount h + popcount l = popcount a + popcount b + popcount c`. -/
theorem csa_popcount {w : ℕ} (a b c : BitVec w) :
    2 * popcount (csa a b c).1 + popcount (csa a b c).2 =
      popcount a + popcount b + popcount c := by
  have hex : ∀ x : BitVec w, BitVec.extractLsb' 0 w x = x := fun x ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simpa [hex] using csa_extractLsb'_popcount 0 w a b c

/-! ### 2. 4-Word Harley–Seal Step (`Fig. 7`, `main.tex:440-519`) -/

/-- Harley–Seal 4-input aggregation (`Fig. 7`, `fig:hsillustration`, `main.tex:440-519`):
aggregates `d0, d1, d2, d3` into `(ones, twos)` via 3 CSA calls, returning
`(ones', twos', fours)`. -/
def harleySeal4Step {w : ℕ} (ones twos d0 d1 d2 d3 : BitVec w) :
    BitVec w × BitVec w × BitVec w :=
  let (twosA, ones1) := csa ones d0 d1
  let (twosB, ones2) := csa ones1 d2 d3
  let (fours, twos1) := csa twos twosA twosB
  (ones2, twos1, fours)

/-- Slice-wise population-count invariant for `harleySeal4Step` (`Fig. 7`). -/
theorem harleySeal4Step_extractLsb'_popcount {w : ℕ} (start len : ℕ)
    (ones twos d0 d1 d2 d3 : BitVec w) :
    let (ones', twos', fours) := harleySeal4Step ones twos d0 d1 d2 d3
    4 * popcount (BitVec.extractLsb' start len fours) +
        2 * popcount (BitVec.extractLsb' start len twos') +
        popcount (BitVec.extractLsb' start len ones') =
      2 * popcount (BitVec.extractLsb' start len twos) +
        popcount (BitVec.extractLsb' start len ones) +
        popcount (BitVec.extractLsb' start len d0) +
        popcount (BitVec.extractLsb' start len d1) +
        popcount (BitVec.extractLsb' start len d2) +
        popcount (BitVec.extractLsb' start len d3) := by
  unfold harleySeal4Step
  dsimp only
  have h1 := csa_extractLsb'_popcount start len ones d0 d1
  have h2 := csa_extractLsb'_popcount start len (csa ones d0 d1).2 d2 d3
  have h3 := csa_extractLsb'_popcount start len twos (csa ones d0 d1).1
    (csa (csa ones d0 d1).2 d2 d3).1
  linarith

/-- Whole-word population-count invariant for `harleySeal4Step` (`Fig. 7`, `main.tex:440-519`). -/
theorem harleySeal4Step_popcount {w : ℕ} (ones twos d0 d1 d2 d3 : BitVec w) :
    let (ones', twos', fours) := harleySeal4Step ones twos d0 d1 d2 d3
    4 * popcount fours + 2 * popcount twos' + popcount ones' =
      2 * popcount twos + popcount ones +
        popcount d0 + popcount d1 + popcount d2 + popcount d3 := by
  have hex : ∀ x : BitVec w, BitVec.extractLsb' 0 w x = x := fun x ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simpa [hex] using harleySeal4Step_extractLsb'_popcount 0 w ones twos d0 d1 d2 d3

/-! ### 3. General Recursive $2^n$-Word Harley–Seal Tree (`main.tex:536-537`) -/

/-- General recursive Harley–Seal CSA tree processing a block of `2 ^ n` words of width `w`
against `n` weighted accumulators `acc k` (each carrying weight `2 ^ k`), returning updated
accumulators and a carry-out register of weight `2 ^ n` (`main.tex:536-537`). -/
def harleySealTree {w : ℕ} :
    (n : ℕ) → (Fin n → BitVec w) → (Fin (2 ^ n) → BitVec w) → (Fin n → BitVec w) × BitVec w
  | 0, acc, block => (acc, block ⟨0, by norm_num⟩)
  | n + 1, acc, block =>
    let leftBlock : Fin (2 ^ n) → BitVec w := fun j ↦
      block ⟨j.val, lt_of_lt_of_le j.isLt (by rw [pow_succ]; omega)⟩
    let rightBlock : Fin (2 ^ n) → BitVec w := fun j ↦
      block ⟨2 ^ n + j.val, by rw [pow_succ]; omega⟩
    let (acc1, carryA) := harleySealTree n (fun k ↦ acc k.castSucc) leftBlock
    let (acc2, carryB) := harleySealTree n acc1 rightBlock
    let (outCarry, accLast') := csa (acc (Fin.last n)) carryA carryB
    (Fin.snoc acc2 accLast', outCarry)

/-- Number of CSA calls made by `harleySealTree n`. -/
def harleySealTreeCSACount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * harleySealTreeCSACount n + 1

/-- General Harley–Seal CSA call count (`main.tex:537`): processing `2 ^ n` words requires
exactly `2 ^ n - 1` CSA calls. -/
theorem harleySealTree_csaCalls (n : ℕ) : harleySealTreeCSACount n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold harleySealTreeCSACount
    rw [ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Slice-wise population-count conservation for the general $2^n$-word Harley–Seal tree
(`main.tex:536-537`). -/
theorem harleySealTree_extractLsb'_popcount {w : ℕ} (start len : ℕ) :
    ∀ (n : ℕ) (acc : Fin n → BitVec w) (block : Fin (2 ^ n) → BitVec w),
      let (acc', outCarry) := harleySealTree n acc block
      2 ^ n * popcount (BitVec.extractLsb' start len outCarry) +
          ∑ k : Fin n, 2 ^ k.val * popcount (BitVec.extractLsb' start len (acc' k)) =
        (∑ k : Fin n, 2 ^ k.val * popcount (BitVec.extractLsb' start len (acc k))) +
          ∑ j : Fin (2 ^ n), popcount (BitVec.extractLsb' start len (block j)) := by
  intro n
  induction n with
  | zero =>
    intro acc block
    simp [harleySealTree]
  | succ n ih =>
    intro acc block
    unfold harleySealTree
    dsimp only
    let leftBlock : Fin (2 ^ n) → BitVec w := fun j ↦
      block ⟨j.val, lt_of_lt_of_le j.isLt (by rw [pow_succ]; omega)⟩
    let rightBlock : Fin (2 ^ n) → BitVec w := fun j ↦
      block ⟨2 ^ n + j.val, by rw [pow_succ]; omega⟩
    have hL := ih (fun k ↦ acc k.castSucc) leftBlock
    have hR := ih (harleySealTree n (fun k ↦ acc k.castSucc) leftBlock).1 rightBlock
    dsimp only at hL hR
    set acc1 := (harleySealTree n (fun k ↦ acc k.castSucc) leftBlock).1
    set carryA := (harleySealTree n (fun k ↦ acc k.castSucc) leftBlock).2
    set acc2 := (harleySealTree n acc1 rightBlock).1
    set carryB := (harleySealTree n acc1 rightBlock).2
    have hcsa := csa_extractLsb'_popcount start len (acc (Fin.last n)) carryA carryB
    have hblock_split :
        ∑ j : Fin (2 ^ (n + 1)), popcount (BitVec.extractLsb' start len (block j)) =
          (∑ j : Fin (2 ^ n), popcount (BitVec.extractLsb' start len (leftBlock j))) +
            ∑ j : Fin (2 ^ n), popcount (BitVec.extractLsb' start len (rightBlock j)) := by
      let f : ℕ → ℕ := fun m ↦
        if hm : m < 2 ^ (n + 1) then popcount (BitVec.extractLsb' start len (block ⟨m, hm⟩)) else 0
      have htot :
          ∑ j : Fin (2 ^ (n + 1)), popcount (BitVec.extractLsb' start len (block j)) =
            ∑ m ∈ Finset.range (2 ^ (n + 1)), f m := by
        rw [← Fin.sum_univ_eq_sum_range f (2 ^ (n + 1))]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [f, j.isLt]
      have hleft :
          ∑ j : Fin (2 ^ n), popcount (BitVec.extractLsb' start len (leftBlock j)) =
            ∑ m ∈ Finset.range (2 ^ n), f m := by
        rw [← Fin.sum_univ_eq_sum_range f (2 ^ n)]
        refine Finset.sum_congr rfl fun j _ ↦ by
          have hj : j.val < 2 ^ (n + 1) := lt_of_lt_of_le j.isLt (by rw [pow_succ]; omega)
          simp [f, leftBlock, hj]
      have hright :
          ∑ j : Fin (2 ^ n), popcount (BitVec.extractLsb' start len (rightBlock j)) =
            ∑ m ∈ Finset.range (2 ^ n), f (2 ^ n + m) := by
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦ f (2 ^ n + m)) (2 ^ n)]
        refine Finset.sum_congr rfl fun j _ ↦ by
          have hj : 2 ^ n + j.val < 2 ^ (n + 1) := by rw [pow_succ]; omega
          simp [f, rightBlock, hj]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      rw [htot, hleft, hright, hpow, Finset.sum_range_add]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hblock_split]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have hcsa_scaled :
        2 ^ n *
            (2 * popcount (BitVec.extractLsb' start len (csa (acc (Fin.last n)) carryA carryB).1) +
              popcount (BitVec.extractLsb' start len (csa (acc (Fin.last n)) carryA carryB).2)) =
          2 ^ n * (popcount (BitVec.extractLsb' start len (acc (Fin.last n))) +
            popcount (BitVec.extractLsb' start len carryA) +
            popcount (BitVec.extractLsb' start len carryB)) :=
      congrArg (2 ^ n * ·) hcsa
    rw [hpow]
    linarith

/-- Whole-word population-count conservation for the general $2^n$-word Harley–Seal tree
(`main.tex:536-537`). -/
theorem harleySealTree_popcount {w : ℕ} (n : ℕ) (acc : Fin n → BitVec w)
    (block : Fin (2 ^ n) → BitVec w) :
    let (acc', outCarry) := harleySealTree n acc block
    2 ^ n * popcount outCarry + ∑ k : Fin n, 2 ^ k.val * popcount (acc' k) =
      (∑ k : Fin n, 2 ^ k.val * popcount (acc k)) + ∑ j : Fin (2 ^ n), popcount (block j) := by
  have hex : ∀ x : BitVec w, BitVec.extractLsb' 0 w x = x := fun x ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simpa [hex] using harleySealTree_extractLsb'_popcount 0 w n acc block

/-! ### 4. 8-Word Harley–Seal Algorithm (`main.tex:521-535`) -/

/-- One 8-word Harley–Seal iteration (`main.tex:526-532`, 7 CSA calls):
updates `(ones, twos, fours)` and outputs carry word `eights`. -/
def harleySeal8Block {w : ℕ} (ones twos fours : BitVec w) (d : Fin 8 → BitVec w) :
    BitVec w × BitVec w × BitVec w × BitVec w :=
  let (ones1, twos1, foursA) := harleySeal4Step ones twos (d 0) (d 1) (d 2) (d 3)
  let (ones2, twos2, foursB) := harleySeal4Step ones1 twos1 (d 4) (d 5) (d 6) (d 7)
  let (eights, fours1) := csa fours foursA foursB
  (ones2, twos2, fours1, eights)

private def harleySeal8Loop :
    List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → ℕ →
      BitVec 64 × BitVec 64 × BitVec 64 × ℕ × List (BitVec 64)
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest, ones, twos, fours, c =>
    let d : Fin 8 → BitVec 64 := ![d0, d1, d2, d3, d4, d5, d6, d7]
    let (ones', twos', fours', eights) := harleySeal8Block ones twos fours d
    harleySeal8Loop rest ones' twos' fours' (c + (wwg64 eights).toNat)
  | rem, ones, twos, fours, c => (ones, twos, fours, c, rem)

/-- 8-word Harley–Seal population count over an array of 64-bit words (`main.tex:521-535`),
using `wwg64` as the auxiliary word population-count function and handling leftover words. -/
def harleySeal8 (d : List (BitVec 64)) : ℕ :=
  let (ones, twos, fours, c, rem) := harleySeal8Loop d 0#64 0#64 0#64 0
  8 * c + 4 * (wwg64 fours).toNat + 2 * (wwg64 twos).toNat + (wwg64 ones).toNat +
    (rem.map (fun x ↦ (wwg64 x).toNat)).sum

/-- Correctness of the 8-word Harley–Seal algorithm (`main.tex:521-535`). -/
theorem harleySeal8_eq_popcount (d : List (BitVec 64)) :
    harleySeal8 d = bitsetPopcount d := by
  have hloop : ∀ (n : ℕ) (xs : List (BitVec 64)), xs.length = n →
      ∀ (ones twos fours : BitVec 64) (c : ℕ),
        let (ones', twos', fours', c', rem) := harleySeal8Loop xs ones twos fours c
        8 * c' + 4 * popcount fours' + 2 * popcount twos' + popcount ones' + bitsetPopcount rem =
          8 * c + 4 * popcount fours + 2 * popcount twos + popcount ones + bitsetPopcount xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro xs hlen ones twos fours c
      match xs with
      | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest =>
        unfold harleySeal8Loop
        dsimp only
        have hlt : rest.length < n := by simp only [List.length_cons] at hlen; omega
        let v : Fin 8 → BitVec 64 := ![d0, d1, d2, d3, d4, d5, d6, d7]
        set blk := harleySeal8Block ones twos fours v
        have hrec := ih rest.length hlt rest rfl blk.1 blk.2.1 blk.2.2.1
          (c + (wwg64 blk.2.2.2).toNat)
        dsimp only at hrec
        rw [hrec, wwg64_eq_popcount]
        have hstep1 := harleySeal4Step_popcount ones twos (v 0) (v 1) (v 2) (v 3)
        have hstep2 := harleySeal4Step_popcount
          (harleySeal4Step ones twos (v 0) (v 1) (v 2) (v 3)).1
          (harleySeal4Step ones twos (v 0) (v 1) (v 2) (v 3)).2.1 (v 4) (v 5) (v 6) (v 7)
        have hcsa := csa_popcount fours
          (harleySeal4Step ones twos (v 0) (v 1) (v 2) (v 3)).2.2
          (harleySeal4Step (harleySeal4Step ones twos (v 0) (v 1) (v 2) (v 3)).1
            (harleySeal4Step ones twos (v 0) (v 1) (v 2) (v 3)).2.1 (v 4) (v 5) (v 6) (v 7)).2.2
        have hv0 : v 0 = d0 := rfl
        have hv1 : v 1 = d1 := rfl
        have hv2 : v 2 = d2 := rfl
        have hv3 : v 3 = d3 := rfl
        have hv4 : v 4 = d4 := rfl
        have hv5 : v 5 = d5 := rfl
        have hv6 : v 6 = d6 := rfl
        have hv7 : v 7 = d7 := rfl
        dsimp only [blk, harleySeal8Block] at *
        simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7,
          bitsetPopcount_cons] at hstep1 hstep2 hcsa ⊢
        linarith
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] |
        [_, _, _, _, _, _, _] => rfl
  unfold harleySeal8
  have h := hloop d.length d rfl 0#64 0#64 0#64 0
  dsimp only at h ⊢
  rw [wwg64_eq_popcount, wwg64_eq_popcount, wwg64_eq_popcount]
  have hrem : ((harleySeal8Loop d 0#64 0#64 0#64 0).2.2.2.2.map (fun x ↦ (wwg64 x).toNat)).sum =
      bitsetPopcount (harleySeal8Loop d 0#64 0#64 0#64 0).2.2.2.2 := by
    have hmap : ∀ l : List (BitVec 64),
        (l.map (fun x ↦ (wwg64 x).toNat)).sum = bitsetPopcount l := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihl =>
        rw [List.map_cons, List.sum_cons, wwg64_eq_popcount, bitsetPopcount_cons, ihl]
    exact hmap _
  rw [hrem, h]
  simp

/-! ### 5. 16-Word Scalar Harley–Seal Algorithm (`Fig. 8`, `main.tex:539-578`) -/

/-- Exact 15-CSA-call loop body of 16-word Harley–Seal (`Fig. 8`, `main.tex:549-565`, and
`Fig. 12`, `main.tex:741-755`), parameterized by word width `w` so both 64-bit scalar (`w = 64`),
256-bit AVX2 (`w = 256`), and 512-bit AVX-512 (`w = 512`) share the identical CSA network.
Returns `(ones', twos', fours', eights', sixteens)`. -/
def harleySeal16Block {w : ℕ} (ones twos fours eights : BitVec w) (d : Fin 16 → BitVec w) :
    BitVec w × BitVec w × BitVec w × BitVec w × BitVec w :=
  let (twosA0, ones0) := csa ones (d 0) (d 1)
  let (twosB0, ones1) := csa ones0 (d 2) (d 3)
  let (foursA0, twos0) := csa twos twosA0 twosB0
  let (twosA1, ones2) := csa ones1 (d 4) (d 5)
  let (twosB1, ones3) := csa ones2 (d 6) (d 7)
  let (foursB0, twos1) := csa twos0 twosA1 twosB1
  let (eightsA, fours0) := csa fours foursA0 foursB0
  let (twosA2, ones4) := csa ones3 (d 8) (d 9)
  let (twosB2, ones5) := csa ones4 (d 10) (d 11)
  let (foursA1, twos2) := csa twos1 twosA2 twosB2
  let (twosA3, ones6) := csa ones5 (d 12) (d 13)
  let (twosB3, ones7) := csa ones6 (d 14) (d 15)
  let (foursB1, twos3) := csa twos2 twosA3 twosB3
  let (eightsB, fours1) := csa fours0 foursA1 foursB1
  let (sixteens, eights1) := csa eights eightsA eightsB
  (ones7, twos3, fours1, eights1, sixteens)

/-- Exact equivalence between the unrolled 15-CSA imperative loop body `harleySeal16Block`
(`Fig. 8` / `Fig. 12`) and the general recursive `harleySealTree 4`. -/
theorem harleySeal16Block_eq_tree {w : ℕ} (ones twos fours eights : BitVec w)
    (d : Fin 16 → BitVec w) :
    let (acc', sixteens) := harleySealTree 4 ![ones, twos, fours, eights] d
    harleySeal16Block ones twos fours eights d =
      (acc' 0, acc' 1, acc' 2, acc' 3, sixteens) := by
  rfl

/-- Slice-wise population-count invariant for the 15-CSA 16-word Harley–Seal block (`Fig. 8` and
`Fig. 12`), derived directly from `harleySealTree_extractLsb'_popcount`. -/
theorem harleySeal16Block_extractLsb'_popcount {w : ℕ} (start len : ℕ)
    (ones twos fours eights : BitVec w) (d : Fin 16 → BitVec w) :
    let (ones', twos', fours', eights', sixteens) := harleySeal16Block ones twos fours eights d
    16 * popcount (BitVec.extractLsb' start len sixteens) +
        8 * popcount (BitVec.extractLsb' start len eights') +
        4 * popcount (BitVec.extractLsb' start len fours') +
        2 * popcount (BitVec.extractLsb' start len twos') +
        popcount (BitVec.extractLsb' start len ones') =
      8 * popcount (BitVec.extractLsb' start len eights) +
        4 * popcount (BitVec.extractLsb' start len fours) +
        2 * popcount (BitVec.extractLsb' start len twos) +
        popcount (BitVec.extractLsb' start len ones) +
        ∑ j : Fin 16, popcount (BitVec.extractLsb' start len (d j)) := by
  have htree := harleySealTree_extractLsb'_popcount start len 4 ![ones, twos, fours, eights] d
  have heq := harleySeal16Block_eq_tree ones twos fours eights d
  generalize harleySealTree 4 ![ones, twos, fours, eights] d = t at htree heq
  rw [heq]
  dsimp only at htree ⊢
  simp only [Fin.sum_univ_four] at htree
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at htree
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3] at htree
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at htree
  linarith

/-- Whole-word population-count invariant for the 16-word Harley–Seal block. -/
theorem harleySeal16Block_popcount {w : ℕ} (ones twos fours eights : BitVec w)
    (d : Fin 16 → BitVec w) :
    let (ones', twos', fours', eights', sixteens) := harleySeal16Block ones twos fours eights d
    16 * popcount sixteens + 8 * popcount eights' + 4 * popcount fours' +
        2 * popcount twos' + popcount ones' =
      8 * popcount eights + 4 * popcount fours + 2 * popcount twos + popcount ones +
        ∑ j : Fin 16, popcount (d j) := by
  have hex : ∀ x : BitVec w, BitVec.extractLsb' 0 w x = x := fun x ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simpa [hex] using harleySeal16Block_extractLsb'_popcount 0 w ones twos fours eights d

private def harleySeal16Loop :
    List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64)
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
    d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest,
    ones, twos, fours, eights, total =>
    let blk : Fin 16 → BitVec 64 :=
      ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
    let (ones', twos', fours', eights', sixteens) := harleySeal16Block ones twos fours eights blk
    harleySeal16Loop rest ones' twos' fours' eights' (total + wwg64 sixteens)
  | rem, ones, twos, fours, eights, total => (ones, twos, fours, eights, total, rem)

/-- Exact translation of the 16-word 64-bit scalar Harley–Seal function (`Fig. 8`,
`fig:harleyseal16`, `main.tex:542-574`) using `wwg64` as `count`, processing 16-word blocks,
finalizing `16 * total + 8 * count(eights) + 4 * count(fours) + 2 * count(twos) + count(ones)`,
and adding the leftover `size % 16` words in `uint64_t` (`BitVec 64`) arithmetic. -/
def harleySeal16 (d : List (BitVec 64)) : BitVec 64 :=
  let (ones, twos, fours, eights, total, rem) :=
    harleySeal16Loop d 0#64 0#64 0#64 0#64 0#64
  let acc := 16#64 * total + 8#64 * wwg64 eights + 4#64 * wwg64 fours +
    2#64 * wwg64 twos + wwg64 ones
  rem.foldl (fun s x ↦ s + wwg64 x) acc

private theorem sum_fin16_vec {α : Type*} (f : α → ℕ)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : α) :
    ∑ j : Fin 16, f (![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] j) =
      f d0 + f d1 + f d2 + f d3 + f d4 + f d5 + f d6 + f d7 +
      f d8 + f d9 + f d10 + f d11 + f d12 + f d13 + f d14 + f d15 := by
  let v : Fin 16 → α := ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
  let g : ℕ → ℕ := fun k ↦ f (v ⟨k % 16, Nat.mod_lt k (by omega)⟩)
  have hlhs : ∑ j : Fin 16, f (v j) = ∑ k ∈ Finset.range 16, g k := by
    rw [← Fin.sum_univ_eq_sum_range g 16]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, Nat.mod_eq_of_lt i.isLt]
  rw [hlhs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, g, v]
  rfl

private theorem foldl_add_wwg64_toNat (rem : List (BitVec 64)) (init : BitVec 64) :
    (rem.foldl (fun s x ↦ s + wwg64 x) init).toNat =
      (init.toNat + bitsetPopcount rem) % 2 ^ 64 := by
  induction rem generalizing init with
  | nil => simp [Nat.mod_eq_of_lt init.isLt]
  | cons x xs ih =>
    simp only [List.foldl_cons, bitsetPopcount_cons, ih, BitVec.toNat_add, wwg64_eq_popcount]
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Unconditional modular correctness of `Fig. 8` (`harleySeal16`): its `uint64_t` output equals
`bitsetPopcount d % 2 ^ 64` for every input list `d`. -/
theorem harleySeal16_mod (d : List (BitVec 64)) :
    (harleySeal16 d).toNat = bitsetPopcount d % 2 ^ 64 := by
  have hloop : ∀ (n : ℕ) (xs : List (BitVec 64)), xs.length = n →
      ∀ (ones twos fours eights total : BitVec 64),
        let (ones', twos', fours', eights', total', rem) :=
          harleySeal16Loop xs ones twos fours eights total
        (16 * total'.toNat + 8 * popcount eights' + 4 * popcount fours' +
            2 * popcount twos' + popcount ones' + bitsetPopcount rem) % 2 ^ 64 =
          (16 * total.toNat + 8 * popcount eights + 4 * popcount fours +
            2 * popcount twos + popcount ones + bitsetPopcount xs) % 2 ^ 64 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro xs hlen ones twos fours eights total
      match xs with
      | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
        d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest =>
        unfold harleySeal16Loop
        dsimp only
        have hlt : rest.length < n := by simp only [List.length_cons] at hlen; omega
        let v : Fin 16 → BitVec 64 :=
          ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
        set blk := harleySeal16Block ones twos fours eights v
        have hrec := ih rest.length hlt rest rfl blk.1 blk.2.1 blk.2.2.1 blk.2.2.2.1
          (total + wwg64 blk.2.2.2.2)
        dsimp only at hrec
        rw [hrec]
        have hstep := harleySeal16Block_popcount ones twos fours eights v
        dsimp only at hstep
        rw [sum_fin16_vec popcount] at hstep
        have htot : (total + wwg64 blk.2.2.2.2).toNat =
            (total.toNat + popcount blk.2.2.2.2) % 2 ^ 64 := by
          rw [BitVec.toNat_add, wwg64_eq_popcount]
        rw [htot]
        have hmod :
            (16 * ((total.toNat + popcount blk.2.2.2.2) % 2 ^ 64) +
                8 * popcount blk.2.2.2.1 + 4 * popcount blk.2.2.1 +
                2 * popcount blk.2.1 + popcount blk.1 + bitsetPopcount rest) % 2 ^ 64 =
            (16 * (total.toNat + popcount blk.2.2.2.2) +
                8 * popcount blk.2.2.2.1 + 4 * popcount blk.2.2.1 +
                2 * popcount blk.2.1 + popcount blk.1 + bitsetPopcount rest) % 2 ^ 64 := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [hmod]
        congr 1
        simp only [bitsetPopcount_cons]
        linarith
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] |
        [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => rfl
  unfold harleySeal16
  dsimp only
  rw [foldl_add_wwg64_toNat]
  set res := harleySeal16Loop d 0#64 0#64 0#64 0#64 0#64
  have hacc :
      (16#64 * res.2.2.2.2.1 + 8#64 * wwg64 res.2.2.2.1 + 4#64 * wwg64 res.2.2.1 +
          2#64 * wwg64 res.2.1 + wwg64 res.1).toNat % 2 ^ 64 =
        (16 * res.2.2.2.2.1.toNat + 8 * popcount res.2.2.2.1 + 4 * popcount res.2.2.1 +
          2 * popcount res.2.1 + popcount res.1) % 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, wwg64_eq_popcount]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    rw [h16, h8, h4, h2]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [Nat.add_mod, hacc, ← Nat.add_mod]
  have h := hloop d.length d rfl 0#64 0#64 0#64 0#64 0#64
  dsimp only [res] at h ⊢
  rw [h]
  simp

/-- Exact overflow-free correctness of the 16-word scalar Harley–Seal algorithm (`Fig. 8`,
`main.tex:539-578`): whenever `64 * d.length < 2 ^ 64` (no `uint64_t` overflow),
`(harleySeal16 d).toNat = bitsetPopcount d`. -/
theorem harleySeal16_eq_popcount (d : List (BitVec 64)) (hlen : 64 * d.length < 2 ^ 64) :
    (harleySeal16 d).toNat = bitsetPopcount d := by
  rw [harleySeal16_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (bitsetPopcount_le d) hlen)]

/-! ### 6. Appendix A: AVX-512 `vpternlog` and 2-Instruction CSA (`main.tex:949-984`, `Fig. 14`) -/

/-- Single-bit `vpternlog` lookup (`main.tex:967`): given input bits `x, y, z` and 8-bit truth
table `imm8`, returns bit `x + 2 * y + 4 * z` of `imm8`. -/
def vpternlogBit (x y z : Bool) (imm8 : BitVec 8) : Bool :=
  imm8.getLsbD (x.toNat + 2 * y.toNat + 4 * z.toNat)

/-- Universality of `vpternlog` (`main.tex:961-967`): every ternary Boolean function
`f : Bool → Bool → Bool → Bool` is uniquely represented by an 8-bit immediate `imm8`. -/
theorem vpternlog_universal (f : Bool → Bool → Bool → Bool) :
    ∃! imm8 : BitVec 8, ∀ x y z : Bool, vpternlogBit x y z imm8 = f x y z := by
  let imm8 : BitVec 8 := Cslib.BitString.equivBitVec fun idx : Fin 8 ↦
    f (idx.val.testBit 0) (idx.val.testBit 1) (idx.val.testBit 2)
  refine ⟨imm8, ?_, ?_⟩
  · intro x y z
    unfold vpternlogBit imm8
    have hlt : x.toNat + 2 * y.toNat + 4 * z.toNat < 8 := by
      cases x <;> cases y <;> cases z <;> decide
    have hget := Cslib.BitString.getLsbD_equivBitVec
      (fun idx : Fin 8 ↦ f (idx.val.testBit 0) (idx.val.testBit 1) (idx.val.testBit 2))
      ⟨x.toNat + 2 * y.toNat + 4 * z.toNat, hlt⟩
    rw [hget]
    cases x <;> cases y <;> cases z <;> (dsimp only; congr 1)
  · intro imm8' h'
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit : ∀ x y z : Bool,
        imm8'.getLsbD (x.toNat + 2 * y.toNat + 4 * z.toNat) =
          imm8.getLsbD (x.toNat + 2 * y.toNat + 4 * z.toNat) := fun x y z ↦ by
      have h1 := h' x y z
      unfold vpternlogBit at h1
      rw [h1]
      unfold imm8
      have hlt : x.toNat + 2 * y.toNat + 4 * z.toNat < 8 := by
        cases x <;> cases y <;> cases z <;> decide
      have hget := Cslib.BitString.getLsbD_equivBitVec
        (fun idx : Fin 8 ↦ f (idx.val.testBit 0) (idx.val.testBit 1) (idx.val.testBit 2))
        ⟨x.toNat + 2 * y.toNat + 4 * z.toNat, hlt⟩
      rw [hget]
      cases x <;> cases y <;> cases z <;> (dsimp only; congr 1)
    interval_cases i
    · exact hbit false false false
    · exact hbit true false false
    · exact hbit false true false
    · exact hbit true true false
    · exact hbit false false true
    · exact hbit true false true
    · exact hbit false true true
    · exact hbit true true true

/-- Bitwise `vpternlog` instruction on `w`-bit vectors (`App. A`, `Fig. 14`, `main.tex:967-976`).
Follows the Intel `_mm512_ternarylogic_epi32(z, y, x, imm8)` operand order so that calling
`vpternlog c b a imm8` evaluates bit `a + 2 * b + 4 * c` of `imm8` at every bit position. -/
def vpternlog {w : ℕ} (z y x : BitVec w) (imm8 : BitVec 8) : BitVec w :=
  Cslib.BitString.equivBitVec fun i : Fin w ↦
    vpternlogBit (x.getLsbD i.val) (y.getLsbD i.val) (z.getLsbD i.val) imm8

/-- Exactness of `imm8 = 0x96` (`= 2^1 + 2^2 + 2^4 + 2^7 = 150`, `main.tex:967, 974`):
`vpternlog c b a 0x96#8` computes the CSA low (XOR) word `(a ^^^ b) ^^^ c`. -/
theorem vpternlog_0x96_eq_csaLow {w : ℕ} (a b c : BitVec w) :
    vpternlog c b a 0x96#8 = (csa a b c).2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold vpternlog
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun j : Fin w ↦ vpternlogBit (a.getLsbD j.val) (b.getLsbD j.val) (c.getLsbD j.val) 0x96#8)
    ⟨i, hi⟩
  rw [hget, (csa_getLsbD a b c i).2, csaBitLow_eq_formula]
  unfold vpternlogBit
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- Exactness of `imm8 = 0xe8` (`= 2^3 + 2^5 + 2^6 + 2^7 = 232`, `main.tex:967, 975`):
`vpternlog c b a 0xe8#8` computes the CSA high (carry) word `(a &&& b) ||| ((a ^^^ b) &&& c)`. -/
theorem vpternlog_0xe8_eq_csaHigh {w : ℕ} (a b c : BitVec w) :
    vpternlog c b a 0xe8#8 = (csa a b c).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold vpternlog
  have hget := Cslib.BitString.getLsbD_equivBitVec
    (fun j : Fin w ↦ vpternlogBit (a.getLsbD j.val) (b.getLsbD j.val) (c.getLsbD j.val) 0xe8#8)
    ⟨i, hi⟩
  rw [hget, (csa_getLsbD a b c i).1, csaBitHigh_eq_formula]
  unfold vpternlogBit
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- AVX-512 2-instruction carry-save adder (`App. A`, `Fig. 14`, `fig:avx512csa`,
`main.tex:973-976`), replacing the 5 logical instructions of AVX2 with 2 `vpternlog`
instructions. -/
def avx512CSA (a b c : BitVec 512) : BitVec 512 × BitVec 512 :=
  (vpternlog c b a 0xe8#8, vpternlog c b a 0x96#8)

/-- `avx512CSA` is bit-for-bit identical to the standard 512-bit CSA (`Fig. 14`). -/
theorem avx512CSA_eq_csa (a b c : BitVec 512) : avx512CSA a b c = csa a b c := by
  unfold avx512CSA
  rw [vpternlog_0xe8_eq_csaHigh, vpternlog_0x96_eq_csaLow]

/-- Population-count conservation for the 2-instruction AVX-512 CSA (`Fig. 14`). -/
theorem avx512CSA_popcount (a b c : BitVec 512) :
    2 * popcount (avx512CSA a b c).1 + popcount (avx512CSA a b c).2 =
      popcount a + popcount b + popcount c := by
  rw [avx512CSA_eq_csa]
  exact csa_popcount a b c

/-- Exact 512-bit AVX-512 Harley–Seal loop using 16-vector blocks (`App. A`, `main.tex:957`). -/
private def avx512HarleySealLoop :
    List (BitVec 512) → BitVec 512 → BitVec 512 → BitVec 512 → BitVec 512 → ℕ →
      BitVec 512 × BitVec 512 × BitVec 512 × BitVec 512 × ℕ × List (BitVec 512)
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
    d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest,
    ones, twos, fours, eights, total =>
    let blk : Fin 16 → BitVec 512 :=
      ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
    let (ones', twos', fours', eights', sixteens) := harleySeal16Block ones twos fours eights blk
    avx512HarleySealLoop rest ones' twos' fours' eights' (total + popcount sixteens)
  | rem, ones, twos, fours, eights, total => (ones, twos, fours, eights, total, rem)

/-- 512-bit AVX-512 Harley–Seal population count (`App. A`, `main.tex:957`), aggregating 16-vector
blocks via the 512-bit CSA tree (realizable in 30 `vpternlog` instructions per 16 vectors). -/
def avx512HarleySeal (d : List (BitVec 512)) : ℕ :=
  let (ones, twos, fours, eights, total, rem) :=
    avx512HarleySealLoop d 0#512 0#512 0#512 0#512 0
  16 * total + 8 * popcount eights + 4 * popcount fours + 2 * popcount twos + popcount ones +
    bitsetPopcount rem

/-- Correctness of the 512-bit AVX-512 Harley–Seal algorithm (`App. A`, `main.tex:957`). -/
theorem avx512HarleySeal_eq_popcount (d : List (BitVec 512)) :
    avx512HarleySeal d = bitsetPopcount d := by
  have hloop : ∀ (n : ℕ) (xs : List (BitVec 512)), xs.length = n →
      ∀ (ones twos fours eights : BitVec 512) (total : ℕ),
        let (ones', twos', fours', eights', total', rem) :=
          avx512HarleySealLoop xs ones twos fours eights total
        16 * total' + 8 * popcount eights' + 4 * popcount fours' +
            2 * popcount twos' + popcount ones' + bitsetPopcount rem =
          16 * total + 8 * popcount eights + 4 * popcount fours +
            2 * popcount twos + popcount ones + bitsetPopcount xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro xs hlen ones twos fours eights total
      match xs with
      | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
        d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest =>
        unfold avx512HarleySealLoop
        dsimp only
        have hlt : rest.length < n := by simp only [List.length_cons] at hlen; omega
        let v : Fin 16 → BitVec 512 :=
          ![d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
        set blk := harleySeal16Block ones twos fours eights v
        have hrec := ih rest.length hlt rest rfl blk.1 blk.2.1 blk.2.2.1 blk.2.2.2.1
          (total + popcount blk.2.2.2.2)
        dsimp only at hrec
        rw [hrec]
        have hstep := harleySeal16Block_popcount ones twos fours eights v
        dsimp only at hstep
        rw [sum_fin16_vec popcount] at hstep
        simp only [bitsetPopcount_cons]
        linarith
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] |
        [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _] |
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => rfl
  unfold avx512HarleySeal
  have h := hloop d.length d rfl 0#512 0#512 0#512 0#512 0
  dsimp only at h ⊢
  rw [h]
  simp

end Papers.arxiv_1611_07612
