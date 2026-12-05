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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Savitch Configuration Graph and Polynomial-Time Edge Test for FDFA Unsaturation

This module defines the implicit Savitch configuration graph used in **Theorem 4
(`thm:SaturationIsInPspace`, `main.tex:483-500`)** of Angluin, Boker, and Fisman
(`arXiv:1612.08154`), proves polynomial-time computability of the Savitch argument map and edge
predicate (`computableInPolyTime_satArgs`, `computableInPolyTime_satEdge`), and provides semantic
characterization lemmas for each graph phase.

## Main definitions

- `Papers.arxiv_1612_08154.SatPar`, `Papers.arxiv_1612_08154.satPar`:
  parameter tuple `(alpha, n, k, structBits, accPBits)` passed to the Savitch edge test.
- `Papers.arxiv_1612_08154.satWidth`, `Papers.arxiv_1612_08154.satDepth`,
  `Papers.arxiv_1612_08154.satSrc`, `Papers.arxiv_1612_08154.satDst`:
  configuration width, recursion depth, source configuration, and target configuration.
- `Papers.arxiv_1612_08154.satEdge`: Boolean adjacency predicate for the three-phase
  unsaturation search graph.
- `Papers.arxiv_1612_08154.HasOneHot`, `Papers.arxiv_1612_08154.HasTable`,
  `Papers.arxiv_1612_08154.AllZero`: slice invariants on configuration bit vectors.

## Main results

- `Papers.arxiv_1612_08154.computableInPolyTime_satArgs`: polynomial-time argument map.
- `Papers.arxiv_1612_08154.computableInPolyTime_satEdge`: polynomial-time edge predicate.
- `Papers.arxiv_1612_08154.satEdge_eq_true_iff`: semantic disjunction over the 7 edge phases.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.Complexity Cslib.Reachability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Encodings

public section

/-! ### Savitch parameter, configuration width, depth, and edge test -/

/-- Parameter tuple passed to the Savitch edge relation:
`((alpha, n, k), (structBits, accPBits))`. -/
public abbrev SatPar := (ℕ × ℕ × ℕ) × (List Bool × List Bool)

/-- Bit-string encoding of `SatPar` using unary sizes and raw bit strings. -/
public abbrev encSatPar : SatPar ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encBits encBits)

/-- Extract the Savitch parameter tuple from a concrete finite FDFA `F`. -/
public def satPar (F : FinFDFA) : SatPar :=
  ((F.alpha, F.n, F.k), (F.structBits, F.accPBits))

/-- Bit-width of a Savitch configuration for `n` leading states and `k` progress states. -/
public def satWidth (n k : ℕ) : ℕ :=
  3 + 3 * n + 3 * k * k

/-- Recursion depth parameter for Savitch reachability (`2 ^ satDepth ≥ 4 + n + 2 * n * k^(2k)`). -/
public def satDepth (n k : ℕ) : ℕ :=
  n + 2 * k * k + 4

/-- Initial all-zero Savitch configuration of width `satWidth n k`. -/
public def satSrc (n k : ℕ) : List Bool :=
  List.replicate (satWidth n k) false

/-- Accepting target Savitch configuration (`[true, true]` followed by zeros). -/
public def satDst (n k : ℕ) : List Bool :=
  [true, true] ++ List.replicate (1 + 3 * n + 3 * k * k) false

/-- Closed-form identity for `satWidth`. -/
public theorem satWidth_eq_closed (n k : ℕ) : satWidth n k = 3 * k * k + 3 * n + 3 := by
  simp [satWidth]; omega

/-- Closed-form identity for `satDepth`. -/
public theorem satDepth_eq_closed (n k : ℕ) : satDepth n k = 4 + (n + 2 * k * k) := by
  simp [satDepth]; omega

/-- `satSrc n k` has exact length `satWidth n k`. -/
public theorem length_satSrc (n k : ℕ) : (satSrc n k).length = satWidth n k := by
  simp [satSrc]

/-- `satDst n k` has exact length `satWidth n k`. -/
public theorem length_satDst (n k : ℕ) : (satDst n k).length = satWidth n k := by
  simp [satDst, satWidth]; omega

/-- Every bit of `satSrc n k` is `false`. -/
public theorem getD_satSrc (n k i : ℕ) : (satSrc n k).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, satSrc, List.getElem?_replicate]
  split_ifs <;> rfl

/-- Bit `0` of `satDst n k` is `true`. -/
public theorem getD_satDst_zero (n k : ℕ) : (satDst n k).getD 0 false = true := by
  simp [satDst]

/-- Bit `1` of `satDst n k` is `true`. -/
public theorem getD_satDst_one (n k : ℕ) : (satDst n k).getD 1 false = true := by
  simp [satDst]

/-- Bits at index `2 + i` of `satDst n k` are `false`. -/
public theorem getD_satDst_add_two (n k i : ℕ) : (satDst n k).getD (2 + i) false = false := by
  rw [satDst, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp : ([true, true] : List Bool).length ≤ 2 + i)]
  simp only [List.length_cons, List.length_nil, show 2 + i - 2 = i by omega,
    List.getElem?_replicate]
  split_ifs <;> rfl

private def findSliceIdx (c : List Bool) (off len : ℕ) : ℕ :=
  ((List.range len).find? fun i => c.getD (off + i) false).getD 0

private def isAllFalseSlice (c : List Bool) (off len : ℕ) : Bool :=
  (List.range len).all fun i => !(c.getD (off + i) false)

private def isOneHotSlice (c : List Bool) (off len : ℕ) : Bool :=
  ((List.range len).any fun i => c.getD (off + i) false) &&
  ((List.range len).all fun i => (List.range len).all fun j =>
    !(c.getD (off + i) false) || !(c.getD (off + j) false) || (i == j))

private def isEqOffSlice (u v : List Bool) (off1 off2 len : ℕ) : Bool :=
  (List.range len).all fun i => (u.getD (off1 + i) false == v.getD (off2 + i) false)

private def isIdTable (c : List Bool) (off k : ℕ) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    (c.getD (off + i * k + j) false == (i == j))

private def isFuncTable (c : List Bool) (off k : ℕ) : Bool :=
  (List.range k).all fun i => isOneHotSlice c (off + i * k) k

private def isValidCfg (n k : ℕ) (c : List Bool) : Bool :=
  isOneHotSlice c 3 n &&
  isOneHotSlice c (3 + n) n &&
  isOneHotSlice c (3 + 2 * n) n &&
  isFuncTable c (3 + 3 * n) k &&
  isFuncTable c (3 + 3 * n + k * k) k &&
  isFuncTable c (3 + 3 * n + 2 * k * k) k

private def isTrQPar (p : SatPar) (q a q' : ℕ) : Bool :=
  p.2.1.getD (FinFDFA.offTrQ p.1.1 p.1.2.1 p.1.2.2 + ((q * p.1.1 + a) * p.1.2.1 + q')) false

private def isTrPPar (p : SatPar) (q r a r' : ℕ) : Bool :=
  p.2.1.getD
    (FinFDFA.offTrP p.1.1 p.1.2.1 p.1.2.2 + (((q * p.1.2.2 + r) * p.1.1 + a) * p.1.2.2 + r'))
    false

private def isStepCur (p : SatPar) (u v : List Bool) (a : ℕ) : Bool :=
  let n := p.1.2.1
  (List.range n).all fun r' =>
    (v.getD (3 + r') false ==
      ((List.range n).any fun r => u.getD (3 + r) false && isTrQPar p r a r'))

private def isStepTable (p : SatPar) (qOff tU tV : ℕ) (u v : List Bool) (a : ℕ) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  (List.range k).all fun i => (List.range k).all fun j' =>
    (v.getD (tV + i * k + j') false ==
      ((List.range n).any fun q => u.getD (qOff + q) false &&
        ((List.range k).any fun j => u.getD (tU + i * k + j) false && isTrPPar p q j a j')))

private def findInitPPar (p : SatPar) (qVal : ℕ) : ℕ :=
  findSliceIdx p.2.1 (FinFDFA.offInitP p.1.1 p.1.2.1 p.1.2.2 + qVal * p.1.2.2) p.1.2.2

private def existsPowAccStep (par : (SatPar × List Bool) × ℕ) (st : ℕ × Bool) : ℕ × Bool :=
  let p := par.1.1
  let u := par.1.2
  let qVal := par.2
  let n := p.1.2.1
  let k := p.1.2.2
  let s' := findSliceIdx u (3 + 3 * n + st.1 * k) k
  let acc := p.2.2.getD (qVal * k + s') false
  (s', st.2 || acc)

private def existsPowAcc (p : SatPar) (u : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  let qVal := findSliceIdx u (3 + n) n
  ((existsPowAccStep ((p, u), qVal))^[k] (findInitPPar p qVal, false)).2

private def existsPowRejStep (par : (SatPar × List Bool) × ℕ) (st : ℕ × Bool) : ℕ × Bool :=
  let p := par.1.1
  let u := par.1.2
  let q'Val := par.2
  let n := p.1.2.1
  let k := p.1.2.2
  let sMid := findSliceIdx u (3 + 3 * n + 2 * k * k + st.1 * k) k
  let s' := findSliceIdx u (3 + 3 * n + k * k + sMid * k) k
  let rej := !(p.2.2.getD (q'Val * k + s') false)
  (s', st.2 || rej)

private def existsPowRej (p : SatPar) (u : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  let q'Val := findSliceIdx u (3 + 2 * n) n
  ((existsPowRejStep ((p, u), q'Val))^[k] (findInitPPar p q'Val, false)).2

private def satEdgeInit (p : SatPar) (u v : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  isAllFalseSlice u 0 (satWidth n k) &&
  !(v.getD 0 false) && !(v.getD 1 false) && !(v.getD 2 false) &&
  isEqOffSlice v p.2.1 3 (FinFDFA.offInitQ p.1.1 n k) n &&
  isAllFalseSlice v (3 + n) (2 * n + 3 * k * k)

private def satEdgeP0Step (p : SatPar) (u v : List Bool) : Bool :=
  let alpha := p.1.1
  let n := p.1.2.1
  let k := p.1.2.2
  !(u.getD 0 false) && !(u.getD 1 false) && !(u.getD 2 false) &&
  isOneHotSlice u 3 n && isAllFalseSlice u (3 + n) (2 * n + 3 * k * k) &&
  !(v.getD 0 false) && !(v.getD 1 false) && !(v.getD 2 false) &&
  isAllFalseSlice v (3 + n) (2 * n + 3 * k * k) &&
  ((List.range alpha).any fun a => isStepCur p u v a)

private def satEdgeP0ToP1 (p : SatPar) (u v : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  !(u.getD 0 false) && !(u.getD 1 false) && !(u.getD 2 false) &&
  isOneHotSlice u 3 n && isAllFalseSlice u (3 + n) (2 * n + 3 * k * k) &&
  !(v.getD 0 false) && (v.getD 1 false) && !(v.getD 2 false) &&
  isEqOffSlice u v 3 3 n &&
  isEqOffSlice u v 3 (3 + n) n &&
  isOneHotSlice v (3 + 2 * n) n &&
  isIdTable v (3 + 3 * n) k &&
  isIdTable v (3 + 3 * n + k * k) k &&
  isIdTable v (3 + 3 * n + 2 * k * k) k

private def satEdgeP1Step (p : SatPar) (u v : List Bool) : Bool :=
  let alpha := p.1.1
  let n := p.1.2.1
  let k := p.1.2.2
  !(u.getD 0 false) && (u.getD 1 false) && isValidCfg n k u &&
  !(v.getD 0 false) && (v.getD 1 false) && (v.getD 2 false) &&
  isEqOffSlice u v (3 + n) (3 + n) (2 * n) &&
  isEqOffSlice u v (3 + 3 * n + 2 * k * k) (3 + 3 * n + 2 * k * k) (k * k) &&
  ((List.range alpha).any fun a =>
    isStepCur p u v a &&
    isStepTable p (3 + n) (3 + 3 * n) (3 + 3 * n) u v a &&
    isStepTable p (3 + 2 * n) (3 + 3 * n + k * k) (3 + 3 * n + k * k) u v a)

private def satEdgeP1ToP2 (p : SatPar) (u v : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  !(u.getD 0 false) && (u.getD 1 false) && isValidCfg n k u &&
  isEqOffSlice u u 3 (3 + 2 * n) n &&
  (v.getD 0 false) && !(v.getD 1 false) && (v.getD 2 false == u.getD 2 false) &&
  isEqOffSlice u v 3 3 (3 * n + 3 * k * k)

private def satEdgeP2Step (p : SatPar) (u v : List Bool) : Bool :=
  let alpha := p.1.1
  let n := p.1.2.1
  let k := p.1.2.2
  (u.getD 0 false) && !(u.getD 1 false) && isValidCfg n k u &&
  (v.getD 0 false) && !(v.getD 1 false) && (v.getD 2 false) &&
  isEqOffSlice u v (3 + n) (3 + n) (2 * n) &&
  isEqOffSlice u v (3 + 3 * n + k * k) (3 + 3 * n + k * k) (k * k) &&
  ((List.range alpha).any fun a =>
    isStepCur p u v a &&
    isStepTable p (3 + n) (3 + 3 * n) (3 + 3 * n) u v a &&
    isStepTable p (3 + 2 * n) (3 + 3 * n + 2 * k * k) (3 + 3 * n + 2 * k * k) u v a)

private def satEdgeP2ToDst (p : SatPar) (u v : List Bool) : Bool :=
  let n := p.1.2.1
  let k := p.1.2.2
  (u.getD 0 false) && !(u.getD 1 false) && (u.getD 2 false) && isValidCfg n k u &&
  isEqOffSlice u u 3 (3 + n) n &&
  (v.getD 0 false) && (v.getD 1 false) && isAllFalseSlice v 2 (1 + 3 * n + 3 * k * k) &&
  existsPowAcc p u && existsPowRej p u

/-- Combined adjacency predicate for the FDFA unsaturation Savitch configuration graph. -/
public def satEdge (p : SatPar) (u v : List Bool) : Bool :=
  satEdgeInit p u v || satEdgeP0Step p u v || satEdgeP0ToP1 p u v ||
  satEdgeP1Step p u v || satEdgeP1ToP2 p u v || satEdgeP2Step p u v || satEdgeP2ToDst p u v

/-! ### Semantic slice invariants and edge characterizations -/

/-- Slice `c[off .. off + n)` is the one-hot encoding of `x : Fin n`. -/
@[expose] public def HasOneHot (c : List Bool) (off n : ℕ) (x : Fin n) : Prop :=
  ∀ i < n, c.getD (off + i) false = decide (x.val = i)

/-- Slice `c[off .. off + k * k)` is the row-major one-hot encoding of `f : Fin k → Fin k`. -/
@[expose] public def HasTable (c : List Bool) (off k : ℕ) (f : Fin k → Fin k) : Prop :=
  ∀ (i : ℕ) (hi : i < k) (j : ℕ), j < k →
    c.getD (off + i * k + j) false = decide ((f ⟨i, hi⟩).val = j)

/-- Slice `c[off .. off + len)` is identically `false`. -/
@[expose] public def AllZero (c : List Bool) (off len : ℕ) : Prop :=
  ∀ i < len, c.getD (off + i) false = false

/-- Uniqueness of the state encoded in a one-hot slice. -/
public theorem hasOneHot_unique {c : List Bool} {off n : ℕ} {x y : Fin n}
    (hx : HasOneHot c off n x) (hy : HasOneHot c off n y) : x = y := by
  have h1 := hx x.val x.isLt
  have h2 := hy x.val x.isLt
  simp only [decide_true] at h1
  rw [h1] at h2
  exact Fin.ext (of_decide_eq_true h2.symm).symm

private theorem isAllFalseSlice_iff {c : List Bool} {off len : ℕ} :
    isAllFalseSlice c off len = true ↔ AllZero c off len := by
  simp only [isAllFalseSlice, List.all_eq_true, List.mem_range, Bool.not_eq_true', AllZero]

private theorem isEqOffSlice_iff {u v : List Bool} {off1 off2 len : ℕ} :
    isEqOffSlice u v off1 off2 len = true ↔
      ∀ i < len, u.getD (off1 + i) false = v.getD (off2 + i) false := by
  simp only [isEqOffSlice, List.all_eq_true, List.mem_range, beq_iff_eq]

private theorem isOneHotSlice_iff {c : List Bool} {off n : ℕ} :
    isOneHotSlice c off n = true ↔ ∃ x : Fin n, HasOneHot c off n x := by
  simp only [isOneHotSlice, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨x, hxn, hxt⟩, huniq⟩
    refine ⟨⟨x, hxn⟩, fun i hi => ?_⟩
    by_cases hxi : x = i
    · subst hxi; simpa using hxt
    · simp only [hxi, decide_false]
      rcases huniq x hxn i hi with (hf | hf) | heq
      · exact absurd hxt (by rw [hf]; decide)
      · exact hf
      · exact absurd heq hxi
  · rintro ⟨x, hx⟩
    refine ⟨⟨x.val, x.isLt, by simpa using hx x.val x.isLt⟩, fun i hi j hj => ?_⟩
    by_cases hij : i = j
    · exact Or.inr hij
    · by_cases hxi : x.val = i
      · have hxj : x.val ≠ j := by omega
        exact Or.inl (Or.inr (by simpa [hxj] using hx j hj))
      · exact Or.inl (Or.inl (by simpa [hxi] using hx i hi))

private theorem isFuncTable_iff {c : List Bool} {off k : ℕ} :
    isFuncTable c off k = true ↔ ∃ f : Fin k → Fin k, HasTable c off k f := by
  simp only [isFuncTable, List.all_eq_true, List.mem_range, isOneHotSlice_iff]
  constructor
  · intro h
    classical
    refine ⟨fun i => Classical.choose (h i.val i.isLt), fun i hi j hj => ?_⟩
    have := Classical.choose_spec (h i hi) j hj
    simpa [Nat.add_assoc] using this
  · rintro ⟨f, hf⟩ i hi
    exact ⟨f ⟨i, hi⟩, fun j hj => by simpa [Nat.add_assoc] using hf i hi j hj⟩

private theorem isIdTable_iff {c : List Bool} {off k : ℕ} :
    isIdTable c off k = true ↔ HasTable c off k id := by
  have hbeq : ∀ i j : ℕ, (i == j) = decide (i = j) := fun i j => by
    apply Bool.eq_iff_iff.mpr; simp
  simp only [isIdTable, List.all_eq_true, List.mem_range, beq_iff_eq, hbeq, HasTable, id_eq]

private theorem findSliceIdx_of_hasOneHot {c : List Bool} {off n : ℕ} {x : Fin n}
    (hx : HasOneHot c off n x) : findSliceIdx c off n = x.val := by
  have hfind : ((List.range n).find? fun i => c.getD (off + i) false) = some x.val := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using hx x.val x.isLt, List.range x.val,
      (List.range (n - (x.val + 1))).map (· + (x.val + 1)), ?_, ?_⟩
    · refine List.ext_getElem (by simp; have := x.isLt; omega) fun i hi _ => ?_
      simp only [List.length_range] at hi
      by_cases hlt : i < x.val
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = x.val
        · subst heq; simp
        · simp only [List.length_range]
          have hlen : i - x.val < (x.val :: (List.range (n - (x.val + 1))).map
              (· + (x.val + 1))).length := by
            simp only [List.length_cons, List.length_map, List.length_range]
            have := x.isLt; omega
          rw [List.getElem_cons hlen]
          split_ifs with h0
          · omega
          · simp; omega
    · intro b hb
      rw [List.mem_range] at hb
      have hne : x.val ≠ b := by omega
      have hb' : b < n := lt_trans hb x.isLt
      rw [hx b hb']
      simp [hne]
  unfold findSliceIdx
  rw [hfind]
  rfl

private theorem findSliceIdx_le (c : List Bool) (off len : ℕ) :
    findSliceIdx c off len ≤ len := by
  unfold findSliceIdx
  cases h : ((List.range len).find? fun i => c.getD (off + i) false) with
  | none => simp
  | some a =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp; omega

private theorem getD_structBits_of_getElem? (F : FinFDFA) {idx : ℕ} {b : Bool}
    (h : F.structBits[idx]? = some b) : F.structBits.getD idx false = b := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

private theorem getD_accPBits_of_getElem? (F : FinFDFA) {idx : ℕ} {b : Bool}
    (h : F.accPBits[idx]? = some b) : F.accPBits.getD idx false = b := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

private theorem isTrQPar_satPar (F : FinFDFA) {q a q' : ℕ}
    (hq : q < F.n) (ha : a < F.alpha) (hq' : q' < F.n) :
    isTrQPar (satPar F) q a q' = decide (F.trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩) :=
  getD_structBits_of_getElem? F (F.getElem?_structBits_trQ hq ha hq')

private theorem isTrPPar_satPar (F : FinFDFA) {q r a r' : ℕ}
    (hq : q < F.n) (hr : r < F.k) (ha : a < F.alpha) (hr' : r' < F.k) :
    isTrPPar (satPar F) q r a r' = decide (F.trP ⟨q, hq⟩ ⟨r, hr⟩ ⟨a, ha⟩ = ⟨r', hr'⟩) :=
  getD_structBits_of_getElem? F (F.getElem?_structBits_trP hq hr ha hr')

private theorem hasOneHot_initQ_structBits (F : FinFDFA) :
    HasOneHot F.structBits (FinFDFA.offInitQ F.alpha F.n F.k) F.n F.initQ := by
  intro i hi
  rw [getD_structBits_of_getElem? F (F.getElem?_structBits_initQ hi)]
  exact decide_eq_decide.mpr Fin.ext_iff

private theorem hasOneHot_initP_structBits (F : FinFDFA) (q : Fin F.n) :
    HasOneHot F.structBits (FinFDFA.offInitP F.alpha F.n F.k + q.val * F.k) F.k (F.initP q) := by
  intro i hi
  rw [Nat.add_assoc, getD_structBits_of_getElem? F (F.getElem?_structBits_initP q.isLt hi)]
  exact decide_eq_decide.mpr Fin.ext_iff

private theorem isStepCur_iff (F : FinFDFA) {u v : List Bool} {cur : Fin F.n} {a : Fin F.alpha}
    (hcur : HasOneHot u 3 F.n cur) :
    isStepCur (satPar F) u v a.val = true ↔ HasOneHot v 3 F.n (F.trQ cur a) := by
  simp only [isStepCur, satPar, List.all_eq_true, List.mem_range, beq_iff_eq, HasOneHot]
  refine forall₂_congr fun r' hr' => ?_
  have hrhs : ((List.range F.n).any fun r =>
      u.getD (3 + r) false && isTrQPar (satPar F) r a.val r') =
      decide ((F.trQ cur a).val = r') := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, hur, htr⟩
      have heq : cur.val = r := of_decide_eq_true (hcur r hr ▸ hur)
      have hfin : (⟨r, hr⟩ : Fin F.n) = cur := Fin.ext heq.symm
      rw [isTrQPar_satPar F hr a.isLt hr', decide_eq_true_eq] at htr
      rw [hfin] at htr
      exact congrArg Fin.val htr
    · intro hval
      refine ⟨cur.val, cur.isLt, by simpa using hcur cur.val cur.isLt, ?_⟩
      rw [isTrQPar_satPar F cur.isLt a.isLt hr', decide_eq_true_eq]
      exact Fin.ext hval
  change v.getD (3 + r') false = ((List.range F.n).any fun r =>
      u.getD (3 + r) false && isTrQPar (satPar F) r a.val r') ↔ _
  rw [hrhs]

private theorem isStepTable_iff (F : FinFDFA) {qOff tU tV : ℕ} {u v : List Bool}
    {q : Fin F.n} {f : Fin F.k → Fin F.k} {a : Fin F.alpha}
    (hq : HasOneHot u qOff F.n q) (hf : HasTable u tU F.k f) :
    isStepTable (satPar F) qOff tU tV u v a.val = true ↔
      HasTable v tV F.k (fun p => F.trP q (f p) a) := by
  simp only [isStepTable, satPar, List.all_eq_true, List.mem_range, beq_iff_eq, HasTable]
  refine forall₂_congr fun i hi => forall₂_congr fun j' hj' => ?_
  have hrhs : ((List.range F.n).any fun qv => u.getD (qOff + qv) false &&
      ((List.range F.k).any fun j =>
        u.getD (tU + i * F.k + j) false && isTrPPar (satPar F) qv j a.val j')) =
      decide ((F.trP q (f ⟨i, hi⟩) a).val = j') := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨qv, hqv, huq, j, hj, huf, htr⟩
      have hqeq : (⟨qv, hqv⟩ : Fin F.n) = q :=
        Fin.ext (of_decide_eq_true (hq qv hqv ▸ huq)).symm
      have hjeq : (⟨j, hj⟩ : Fin F.k) = f ⟨i, hi⟩ :=
        Fin.ext (of_decide_eq_true (hf i hi j hj ▸ huf)).symm
      rw [isTrPPar_satPar F hqv hj a.isLt hj', decide_eq_true_eq] at htr
      rw [hqeq, hjeq] at htr
      exact congrArg Fin.val htr
    · intro hval
      refine ⟨q.val, q.isLt, by simpa using hq q.val q.isLt, (f ⟨i, hi⟩).val, (f ⟨i, hi⟩).isLt,
        by simpa using hf i hi (f ⟨i, hi⟩).val (f ⟨i, hi⟩).isLt, ?_⟩
      rw [isTrPPar_satPar F q.isLt (f ⟨i, hi⟩).isLt a.isLt hj', decide_eq_true_eq]
      exact Fin.ext hval
  change v.getD (tV + i * F.k + j') false =
      ((List.range F.n).any fun qv => u.getD (qOff + qv) false &&
        ((List.range F.k).any fun j =>
          u.getD (tU + i * F.k + j) false && isTrPPar (satPar F) qv j a.val j')) ↔ _
  rw [hrhs]

private theorem existsPowAcc_iff (F : FinFDFA) {u : List Bool} {q : Fin F.n}
    {t1 : Fin F.k → Fin F.k} (hq : HasOneHot u (3 + F.n) F.n q)
    (ht1 : HasTable u (3 + 3 * F.n) F.k t1) :
    existsPowAcc (satPar F) u = true ↔
      ∃ l, 1 ≤ l ∧ l ≤ F.k ∧ F.accP q (t1^[l] (F.initP q)) = true := by
  classical
  have hqVal : findSliceIdx u (3 + F.n) F.n = q.val := findSliceIdx_of_hasOneHot hq
  have hinit : findInitPPar (satPar F) q.val = (F.initP q).val :=
    findSliceIdx_of_hasOneHot (hasOneHot_initP_structBits F q)
  have hiter : ∀ m : ℕ,
      (existsPowAccStep ((satPar F, u), q.val))^[m] ((F.initP q).val, false) =
        ((t1^[m] (F.initP q)).val,
         decide (∃ l, 1 ≤ l ∧ l ≤ m ∧ F.accP q (t1^[l] (F.initP q)) = true)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [existsPowAccStep, satPar]
      set cur := t1^[m] (F.initP q)
      have hnext : findSliceIdx u (3 + 3 * F.n + cur.val * F.k) F.k = (t1 cur).val :=
        findSliceIdx_of_hasOneHot (fun j hj => ht1 cur.val cur.isLt j hj)
      have hacc : F.accPBits.getD (q.val * F.k + (t1 cur).val) false = F.accP q (t1 cur) :=
        getD_accPBits_of_getElem? F (F.getElem?_accPBits q.isLt (t1 cur).isLt)
      rw [hnext, hacc]
      have hsucc : t1 cur = t1^[m + 1] (F.initP q) := (Function.iterate_succ_apply' t1 m _).symm
      rw [hsucc]
      refine Prod.ext rfl ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨l, hl1, hlm, hlacc⟩ | hnew)
        · exact ⟨l, hl1, by omega, hlacc⟩
        · exact ⟨m + 1, by omega, le_rfl, hnew⟩
      · rintro ⟨l, hl1, hlm, hlacc⟩
        by_cases hlt : l ≤ m
        · exact Or.inl ⟨l, hl1, hlt, hlacc⟩
        · have : l = m + 1 := by omega
          subst this; exact Or.inr hlacc
  unfold existsPowAcc
  simp only [satPar, hqVal]
  change ((existsPowAccStep ((satPar F, u), q.val))^[F.k]
    (findInitPPar (satPar F) q.val, false)).2 = true ↔ _
  rw [hinit, hiter F.k]
  exact decide_eq_true_iff

private theorem existsPowRej_iff (F : FinFDFA) {u : List Bool} {q' : Fin F.n}
    {t2 t3 : Fin F.k → Fin F.k} (hq' : HasOneHot u (3 + 2 * F.n) F.n q')
    (ht2 : HasTable u (3 + 3 * F.n + F.k * F.k) F.k t2)
    (ht3 : HasTable u (3 + 3 * F.n + 2 * F.k * F.k) F.k t3) :
    existsPowRej (satPar F) u = true ↔
      ∃ r, 1 ≤ r ∧ r ≤ F.k ∧ F.accP q' ((t2 ∘ t3)^[r] (F.initP q')) = false := by
  classical
  have hq'Val : findSliceIdx u (3 + 2 * F.n) F.n = q'.val := findSliceIdx_of_hasOneHot hq'
  have hinit : findInitPPar (satPar F) q'.val = (F.initP q').val :=
    findSliceIdx_of_hasOneHot (hasOneHot_initP_structBits F q')
  have hiter : ∀ m : ℕ,
      (existsPowRejStep ((satPar F, u), q'.val))^[m] ((F.initP q').val, false) =
        (((t2 ∘ t3)^[m] (F.initP q')).val,
         decide (∃ r, 1 ≤ r ∧ r ≤ m ∧ F.accP q' ((t2 ∘ t3)^[r] (F.initP q')) = false)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [existsPowRejStep, satPar]
      set cur := (t2 ∘ t3)^[m] (F.initP q')
      have hmid : findSliceIdx u (3 + 3 * F.n + 2 * F.k * F.k + cur.val * F.k) F.k =
          (t3 cur).val :=
        findSliceIdx_of_hasOneHot (fun j hj => ht3 cur.val cur.isLt j hj)
      have hnext : findSliceIdx u (3 + 3 * F.n + F.k * F.k + (t3 cur).val * F.k) F.k =
          (t2 (t3 cur)).val :=
        findSliceIdx_of_hasOneHot (fun j hj => ht2 (t3 cur).val (t3 cur).isLt j hj)
      have hacc : F.accPBits.getD (q'.val * F.k + (t2 (t3 cur)).val) false =
          F.accP q' (t2 (t3 cur)) :=
        getD_accPBits_of_getElem? F (F.getElem?_accPBits q'.isLt (t2 (t3 cur)).isLt)
      rw [hmid, hnext, hacc]
      have hsucc : t2 (t3 cur) = (t2 ∘ t3)^[m + 1] (F.initP q') :=
        (Function.iterate_succ_apply' (t2 ∘ t3) m _).symm
      rw [hsucc]
      refine Prod.ext rfl ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro (⟨r, hr1, hrm, hracc⟩ | hnew)
        · exact ⟨r, hr1, by omega, hracc⟩
        · exact ⟨m + 1, by omega, le_rfl, hnew⟩
      · rintro ⟨r, hr1, hrm, hracc⟩
        by_cases hlt : r ≤ m
        · exact Or.inl ⟨r, hr1, hlt, hracc⟩
        · have : r = m + 1 := by omega
          subst this; exact Or.inr hracc
  unfold existsPowRej
  simp only [satPar, hq'Val]
  change ((existsPowRejStep ((satPar F, u), q'.val))^[F.k]
    (findInitPPar (satPar F) q'.val, false)).2 = true ↔ _
  rw [hinit, hiter F.k]
  exact decide_eq_true_iff

/-- Semantic characterization of all 7 edge transitions of `satEdge (satPar F) a b = true`. -/
public theorem satEdge_eq_true_iff (F : FinFDFA) (a b : List Bool) :
    satEdge (satPar F) a b = true ↔
      (AllZero a 0 (satWidth F.n F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = false ∧ b.getD 2 false = false ∧
        HasOneHot b 3 F.n F.initQ ∧ AllZero b (3 + F.n) (2 * F.n + 3 * F.k * F.k)) ∨
      (a.getD 0 false = false ∧ a.getD 1 false = false ∧ a.getD 2 false = false ∧
        AllZero a (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = false ∧ b.getD 2 false = false ∧
        AllZero b (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        ∃ (cur : Fin F.n) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot b 3 F.n (F.trQ cur c)) ∨
      (a.getD 0 false = false ∧ a.getD 1 false = false ∧ a.getD 2 false = false ∧
        AllZero a (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = true ∧ b.getD 2 false = false ∧
        HasTable b (3 + 3 * F.n) F.k id ∧ HasTable b (3 + 3 * F.n + F.k * F.k) F.k id ∧
        HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k id ∧
        ∃ (cur q' : Fin F.n), HasOneHot a 3 F.n cur ∧ HasOneHot b 3 F.n cur ∧
          HasOneHot b (3 + F.n) F.n cur ∧ HasOneHot b (3 + 2 * F.n) F.n q') ∨
      (a.getD 0 false = false ∧ a.getD 1 false = true ∧
        b.getD 0 false = false ∧ b.getD 1 false = true ∧ b.getD 2 false = true ∧
        (∀ i < 2 * F.n, a.getD (3 + F.n + i) false = b.getD (3 + F.n + i) false) ∧
        (∀ i < F.k * F.k,
          a.getD (3 + 3 * F.n + 2 * F.k * F.k + i) false =
            b.getD (3 + 3 * F.n + 2 * F.k * F.k + i) false) ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          HasOneHot b 3 F.n (F.trQ cur c) ∧
          HasTable b (3 + 3 * F.n) F.k (fun s => F.trP q (t1 s) c) ∧
          HasTable b (3 + 3 * F.n + F.k * F.k) F.k (fun s => F.trP q' (t2 s) c)) ∨
      (a.getD 0 false = false ∧ a.getD 1 false = true ∧
        b.getD 0 false = true ∧ b.getD 1 false = false ∧ b.getD 2 false = a.getD 2 false ∧
        (∀ i < 3 * F.n + 3 * F.k * F.k, a.getD (3 + i) false = b.getD (3 + i) false) ∧
        ∃ (cur q : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n cur ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3) ∨
      (a.getD 0 false = true ∧ a.getD 1 false = false ∧
        b.getD 0 false = true ∧ b.getD 1 false = false ∧ b.getD 2 false = true ∧
        (∀ i < 2 * F.n, a.getD (3 + F.n + i) false = b.getD (3 + F.n + i) false) ∧
        (∀ i < F.k * F.k,
          a.getD (3 + 3 * F.n + F.k * F.k + i) false =
            b.getD (3 + 3 * F.n + F.k * F.k + i) false) ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          HasOneHot b 3 F.n (F.trQ cur c) ∧
          HasTable b (3 + 3 * F.n) F.k (fun s => F.trP q (t1 s) c) ∧
          HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k (fun s => F.trP q' (t3 s) c)) ∨
      (a.getD 0 false = true ∧ a.getD 1 false = false ∧ a.getD 2 false = true ∧
        b.getD 0 false = true ∧ b.getD 1 false = true ∧ AllZero b 2 (1 + 3 * F.n + 3 * F.k * F.k) ∧
        ∃ (q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (l r : ℕ),
          HasOneHot a 3 F.n q ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          1 ≤ l ∧ l ≤ F.k ∧ F.accP q (t1^[l] (F.initP q)) = true ∧
          1 ≤ r ∧ r ≤ F.k ∧ F.accP q' ((t2 ∘ t3)^[r] (F.initP q')) = false) := by
  have h1 : satEdgeInit (satPar F) a b = true ↔
      AllZero a 0 (satWidth F.n F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = false ∧ b.getD 2 false = false ∧
        HasOneHot b 3 F.n F.initQ ∧ AllZero b (3 + F.n) (2 * F.n + 3 * F.k * F.k) := by
    simp only [satEdgeInit, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isAllFalseSlice_iff, isEqOffSlice_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha, hb0⟩, hb1⟩, hb2⟩, heq⟩, hbr⟩
      exact ⟨ha, hb0, hb1, hb2,
        fun i hi => (heq i hi).trans (hasOneHot_initQ_structBits F i hi), hbr⟩
    · rintro ⟨ha, hb0, hb1, hb2, hoh, hbr⟩
      exact ⟨⟨⟨⟨⟨ha, hb0⟩, hb1⟩, hb2⟩,
        fun i hi => (hoh i hi).trans (hasOneHot_initQ_structBits F i hi).symm⟩, hbr⟩
  have h2 : satEdgeP0Step (satPar F) a b = true ↔
      a.getD 0 false = false ∧ a.getD 1 false = false ∧ a.getD 2 false = false ∧
        AllZero a (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = false ∧ b.getD 2 false = false ∧
        AllZero b (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        ∃ (cur : Fin F.n) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot b 3 F.n (F.trQ cur c) := by
    simp only [satEdgeP0Step, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isAllFalseSlice_iff, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨cur, hcur⟩⟩, har⟩, hb0⟩, hb1⟩, hb2⟩, hbr⟩, c, hc, hst⟩
      exact ⟨ha0, ha1, ha2, har, hb0, hb1, hb2, hbr, cur, ⟨c, hc⟩, hcur,
        (isStepCur_iff F (a := ⟨c, hc⟩) hcur).mp hst⟩
    · rintro ⟨ha0, ha1, ha2, har, hb0, hb1, hb2, hbr, cur, c, hcur, hcur'⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨cur, hcur⟩⟩, har⟩, hb0⟩, hb1⟩, hb2⟩, hbr⟩,
        c.val, c.isLt, (isStepCur_iff F (a := c) hcur).mpr hcur'⟩
  have h3 : satEdgeP0ToP1 (satPar F) a b = true ↔
      a.getD 0 false = false ∧ a.getD 1 false = false ∧ a.getD 2 false = false ∧
        AllZero a (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        b.getD 0 false = false ∧ b.getD 1 false = true ∧ b.getD 2 false = false ∧
        HasTable b (3 + 3 * F.n) F.k id ∧ HasTable b (3 + 3 * F.n + F.k * F.k) F.k id ∧
        HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k id ∧
        ∃ (cur q' : Fin F.n), HasOneHot a 3 F.n cur ∧ HasOneHot b 3 F.n cur ∧
          HasOneHot b (3 + F.n) F.n cur ∧ HasOneHot b (3 + 2 * F.n) F.n q' := by
    simp only [satEdgeP0ToP1, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isAllFalseSlice_iff, isEqOffSlice_iff, isIdTable_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨cur, hcur⟩⟩, har⟩, hb0⟩, hb1⟩, hb2⟩,
        heq1⟩, heq2⟩, ⟨q', hq'⟩⟩, ht1⟩, ht2⟩, ht3⟩
      exact ⟨ha0, ha1, ha2, har, hb0, hb1, hb2, ht1, ht2, ht3, cur, q', hcur,
        fun i hi => (heq1 i hi).symm.trans (hcur i hi),
        fun i hi => (heq2 i hi).symm.trans (hcur i hi), hq'⟩
    · rintro ⟨ha0, ha1, ha2, har, hb0, hb1, hb2, ht1, ht2, ht3, cur, q', hcur, hcb, hqb, hq'⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨cur, hcur⟩⟩, har⟩, hb0⟩, hb1⟩, hb2⟩,
        fun i hi => (hcur i hi).trans (hcb i hi).symm⟩,
        fun i hi => (hcur i hi).trans (hqb i hi).symm⟩, ⟨q', hq'⟩⟩, ht1⟩, ht2⟩, ht3⟩
  have h4 : satEdgeP1Step (satPar F) a b = true ↔
      a.getD 0 false = false ∧ a.getD 1 false = true ∧
        b.getD 0 false = false ∧ b.getD 1 false = true ∧ b.getD 2 false = true ∧
        (∀ i < 2 * F.n, a.getD (3 + F.n + i) false = b.getD (3 + F.n + i) false) ∧
        (∀ i < F.k * F.k,
          a.getD (3 + 3 * F.n + 2 * F.k * F.k + i) false =
            b.getD (3 + 3 * F.n + 2 * F.k * F.k + i) false) ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          HasOneHot b 3 F.n (F.trQ cur c) ∧
          HasTable b (3 + 3 * F.n) F.k (fun s => F.trP q (t1 s) c) ∧
          HasTable b (3 + 3 * F.n + F.k * F.k) F.k (fun s => F.trP q' (t2 s) c) := by
    simp only [satEdgeP1Step, isValidCfg, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isFuncTable_iff, isEqOffSlice_iff, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hb0⟩, hb1⟩, hb2⟩, heq1⟩, heq2⟩, c, hc, ⟨hsC, hs1⟩, hs2⟩
      exact ⟨ha0, ha1, hb0, hb1, hb2, heq1, heq2, cur, q, q', t1, t2, t3, ⟨c, hc⟩,
        hcur, hq, hq', ht1, ht2, ht3,
        (isStepCur_iff F (a := ⟨c, hc⟩) hcur).mp hsC,
        (isStepTable_iff F (a := ⟨c, hc⟩) hq ht1).mp hs1,
        (isStepTable_iff F (a := ⟨c, hc⟩) hq' ht2).mp hs2⟩
    · rintro ⟨ha0, ha1, hb0, hb1, hb2, heq1, heq2, cur, q, q', t1, t2, t3, c,
        hcur, hq, hq', ht1, ht2, ht3, hsC, hs1, hs2⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hb0⟩, hb1⟩, hb2⟩, heq1⟩, heq2⟩, c.val, c.isLt,
        ⟨(isStepCur_iff F (a := c) hcur).mpr hsC,
         (isStepTable_iff F (a := c) hq ht1).mpr hs1⟩,
        (isStepTable_iff F (a := c) hq' ht2).mpr hs2⟩
  have h5 : satEdgeP1ToP2 (satPar F) a b = true ↔
      a.getD 0 false = false ∧ a.getD 1 false = true ∧
        b.getD 0 false = true ∧ b.getD 1 false = false ∧ b.getD 2 false = a.getD 2 false ∧
        (∀ i < 3 * F.n + 3 * F.k * F.k, a.getD (3 + i) false = b.getD (3 + i) false) ∧
        ∃ (cur q : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n cur ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 := by
    simp only [satEdgeP1ToP2, isValidCfg, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isFuncTable_iff, isEqOffSlice_iff, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hcq'⟩, hb0⟩, hb1⟩, hb2⟩, heq⟩
      have he : cur = q' := hasOneHot_unique hcur (fun i hi => (hcq' i hi).trans (hq' i hi))
      subst he
      exact ⟨ha0, ha1, hb0, hb1, hb2, heq, cur, q, t1, t2, t3, hcur, hq, hq', ht1, ht2, ht3⟩
    · rintro ⟨ha0, ha1, hb0, hb1, hb2, heq, cur, q, t1, t2, t3, hcur, hq, hq', ht1, ht2, ht3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨cur, hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, fun i hi => (hcur i hi).trans (hq' i hi).symm⟩,
        hb0⟩, hb1⟩, hb2⟩, heq⟩
  have h6 : satEdgeP2Step (satPar F) a b = true ↔
      a.getD 0 false = true ∧ a.getD 1 false = false ∧
        b.getD 0 false = true ∧ b.getD 1 false = false ∧ b.getD 2 false = true ∧
        (∀ i < 2 * F.n, a.getD (3 + F.n + i) false = b.getD (3 + F.n + i) false) ∧
        (∀ i < F.k * F.k,
          a.getD (3 + 3 * F.n + F.k * F.k + i) false =
            b.getD (3 + 3 * F.n + F.k * F.k + i) false) ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (c : Fin F.alpha),
          HasOneHot a 3 F.n cur ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          HasOneHot b 3 F.n (F.trQ cur c) ∧
          HasTable b (3 + 3 * F.n) F.k (fun s => F.trP q (t1 s) c) ∧
          HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k (fun s => F.trP q' (t3 s) c) := by
    simp only [satEdgeP2Step, isValidCfg, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isFuncTable_iff, isEqOffSlice_iff, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hb0⟩, hb1⟩, hb2⟩, heq1⟩, heq2⟩, c, hc, ⟨hsC, hs1⟩, hs3⟩
      exact ⟨ha0, ha1, hb0, hb1, hb2, heq1, heq2, cur, q, q', t1, t2, t3, ⟨c, hc⟩,
        hcur, hq, hq', ht1, ht2, ht3,
        (isStepCur_iff F (a := ⟨c, hc⟩) hcur).mp hsC,
        (isStepTable_iff F (a := ⟨c, hc⟩) hq ht1).mp hs1,
        (isStepTable_iff F (a := ⟨c, hc⟩) hq' ht3).mp hs3⟩
    · rintro ⟨ha0, ha1, hb0, hb1, hb2, heq1, heq2, cur, q, q', t1, t2, t3, c,
        hcur, hq, hq', ht1, ht2, ht3, hsC, hs1, hs3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hb0⟩, hb1⟩, hb2⟩, heq1⟩, heq2⟩, c.val, c.isLt,
        ⟨(isStepCur_iff F (a := c) hcur).mpr hsC,
         (isStepTable_iff F (a := c) hq ht1).mpr hs1⟩,
        (isStepTable_iff F (a := c) hq' ht3).mpr hs3⟩
  have h7 : satEdgeP2ToDst (satPar F) a b = true ↔
      a.getD 0 false = true ∧ a.getD 1 false = false ∧ a.getD 2 false = true ∧
        b.getD 0 false = true ∧ b.getD 1 false = true ∧ AllZero b 2 (1 + 3 * F.n + 3 * F.k * F.k) ∧
        ∃ (q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k) (l r : ℕ),
          HasOneHot a 3 F.n q ∧ HasOneHot a (3 + F.n) F.n q ∧
          HasOneHot a (3 + 2 * F.n) F.n q' ∧
          HasTable a (3 + 3 * F.n) F.k t1 ∧ HasTable a (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable a (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          1 ≤ l ∧ l ≤ F.k ∧ F.accP q (t1^[l] (F.initP q)) = true ∧
          1 ≤ r ∧ r ≤ F.k ∧ F.accP q' ((t2 ∘ t3)^[r] (F.initP q')) = false := by
    simp only [satEdgeP2ToDst, isValidCfg, satPar, Bool.and_eq_true, Bool.not_eq_true',
      isOneHotSlice_iff, isFuncTable_iff, isEqOffSlice_iff, isAllFalseSlice_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨⟨⟨⟨⟨⟨cur, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, hcq⟩, hb0⟩, hb1⟩, hbr⟩, hacc⟩, hrej⟩
      have he : cur = q := hasOneHot_unique hcur (fun i hi => (hcq i hi).trans (hq i hi))
      subst he
      obtain ⟨l, hl1, hlk, hlacc⟩ := (existsPowAcc_iff F hq ht1).mp hacc
      obtain ⟨r, hr1, hrk, hrrej⟩ := (existsPowRej_iff F hq' ht2 ht3).mp hrej
      exact ⟨ha0, ha1, ha2, hb0, hb1, hbr, cur, q', t1, t2, t3, l, r,
        hcur, hq, hq', ht1, ht2, ht3, hl1, hlk, hlacc, hr1, hrk, hrrej⟩
    · rintro ⟨ha0, ha1, ha2, hb0, hb1, hbr, q, q', t1, t2, t3, l, r,
        hcur, hq, hq', ht1, ht2, ht3, hl1, hlk, hlacc, hr1, hrk, hrrej⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ⟨⟨⟨⟨⟨⟨q, hcur⟩, ⟨q, hq⟩⟩, ⟨q', hq'⟩⟩, ⟨t1, ht1⟩⟩,
        ⟨t2, ht2⟩⟩, ⟨t3, ht3⟩⟩⟩, fun i hi => (hcur i hi).trans (hq i hi).symm⟩,
        hb0⟩, hb1⟩, hbr⟩, (existsPowAcc_iff F hq ht1).mpr ⟨l, hl1, hlk, hlacc⟩⟩,
        (existsPowRej_iff F hq' ht2 ht3).mpr ⟨r, hr1, hrk, hrrej⟩⟩
  simp only [satEdge, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, or_assoc]

/-! ### Polynomial-time combinators, header parsing, and Savitch certificates -/

private theorem ptCongr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have hfg : f = g := funext h
  rwa [← hfg]

private theorem ptAnd {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) (hg : ComputableInPolyTime g encA encBool) :
    ComputableInPolyTime (fun x => f x && g x) encA encBool := by
  fun_prop

private theorem ptOr {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) (hg : ComputableInPolyTime g encA encBool) :
    ComputableInPolyTime (fun x => f x || g x) encA encBool := by
  fun_prop

private theorem ptNot {α : Type} {encA : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) :
    ComputableInPolyTime (fun x => !(f x)) encA encBool := by
  fun_prop

private theorem ptBeq {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) (hg : ComputableInPolyTime g encA encBool) :
    ComputableInPolyTime (fun x => f x == g x) encA encBool := by
  fun_prop

private theorem ptGetD {α : Type} {encA : α ↪ List Bool} {c : α → List Bool} {i : α → ℕ}
    (hc : ComputableInPolyTime c encA encBits) (hi : ComputableInPolyTime i encA encUnary) :
    ComputableInPolyTime (fun x => (c x).getD (i x) false) encA encBool := by
  fun_prop

private def firstZeroIdx (s : List Bool) : ℕ :=
  ((List.range s.length).find? fun i => !(s.getD i false)).getD 0

private theorem firstZeroIdx_replicate_true_false (m : ℕ) (rest : List Bool) :
    firstZeroIdx (List.replicate m true ++ false :: rest) = m := by
  have hfind : ((List.range (List.replicate m true ++ false :: rest).length).find?
      fun i => !((List.replicate m true ++ false :: rest).getD i false)) = some m := by
    rw [List.find?_eq_some_iff_append]
    have hlen : (List.replicate m true ++ false :: rest).length = m + 1 + rest.length := by
      simp; omega
    refine ⟨by simp [List.getD_eq_getElem?_getD],
      List.range m, (List.range rest.length).map (· + (m + 1)), ?_, ?_⟩
    · refine List.ext_getElem (by simp [hlen]; omega) fun i hi _ => ?_
      simp only [List.length_range, hlen] at hi
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = m
        · subst heq; simp
        · simp only [List.length_range]
          have hcl : i - m < (m :: (List.range rest.length).map (· + (m + 1))).length := by
            simp only [List.length_cons, List.length_map, List.length_range]; omega
          rw [List.getElem_cons hcl]
          split_ifs with h0
          · omega
          · simp; omega
    · intro b hb
      rw [List.mem_range] at hb
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hb]
  unfold firstZeroIdx
  rw [hfind]
  rfl

private theorem computableInPolyTime_firstZeroIdx :
    ComputableInPolyTime firstZeroIdx encBits encUnary := by
  unfold firstZeroIdx
  fun_prop

private theorem computableInPolyTime_satPar :
    ComputableInPolyTime satPar encFinFDFA encSatPar := by
  have hsb : ComputableInPolyTime FinFDFA.structBits encFinFDFA encBits :=
    (ComputableInLogSpace.of_unframe (f := FinFDFA.structBits) (encIn := encFinFDFA)
      (encOut := encBits) fun F => by
        rw [FinFDFA.encFinFDFA_eq_frame_append, unframe_frame_append]; rfl).computableInPolyTime
  have hab : ComputableInPolyTime FinFDFA.accPBits encFinFDFA encBits :=
    (ComputableInLogSpace.of_dropFrame (f := FinFDFA.accPBits) (encIn := encFinFDFA)
      (encOut := encBits) fun F => by
        rw [FinFDFA.encFinFDFA_eq_frame_append, dropFrame_frame_append]; rfl).computableInPolyTime
  have hα_eq : ∀ F : FinFDFA, firstZeroIdx F.structBits = F.alpha := fun F => by
    rw [F.structBits_header_decomp]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact firstZeroIdx_replicate_true_false F.alpha _
  have hα : ComputableInPolyTime FinFDFA.alpha encFinFDFA encUnary :=
    ptCongr (computableInPolyTime_firstZeroIdx.comp hsb) hα_eq
  have hn_eq : ∀ F : FinFDFA, firstZeroIdx (F.structBits.drop (F.alpha + 1)) = F.n := fun F => by
    have hdrop : F.structBits.drop (F.alpha + 1) =
        List.replicate F.n true ++ false :: (List.replicate F.k true ++ [false] ++
          F.initQBits ++ F.trQBits ++ F.initPBits ++ F.trPBits) := by
      rw [F.structBits_header_decomp, List.append_assoc (List.replicate F.alpha true ++ [false]),
        List.append_assoc (List.replicate F.alpha true ++ [false]),
        List.drop_left' (by simp)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hdrop]
    exact firstZeroIdx_replicate_true_false F.n _
  have hdrop1 : ComputableInPolyTime (fun F : FinFDFA => F.structBits.drop (F.alpha + 1))
      encFinFDFA encBits := by
    fun_prop
  have hn : ComputableInPolyTime FinFDFA.n encFinFDFA encUnary :=
    ptCongr (computableInPolyTime_firstZeroIdx.comp hdrop1) hn_eq
  have hk_eq : ∀ F : FinFDFA,
      firstZeroIdx (F.structBits.drop (F.alpha + 1 + F.n + 1)) = F.k := fun F => by
    have hdrop : F.structBits.drop (F.alpha + 1 + F.n + 1) =
        List.replicate F.k true ++
          false :: (F.initQBits ++ F.trQBits ++ F.initPBits ++ F.trPBits) := by
      rw [F.structBits_header_decomp,
        List.append_assoc ((List.replicate F.alpha true ++ [false]) ++
          (List.replicate F.n true ++ [false])),
        List.drop_left' (by simp; omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hdrop]
    exact firstZeroIdx_replicate_true_false F.k _
  have hdrop2 : ComputableInPolyTime (fun F : FinFDFA => F.structBits.drop (F.alpha + 1 + F.n + 1))
      encFinFDFA encBits := by
    fun_prop
  have hk : ComputableInPolyTime FinFDFA.k encFinFDFA encUnary :=
    ptCongr (computableInPolyTime_firstZeroIdx.comp hdrop2) hk_eq
  unfold satPar
  fun_prop

/-- The Savitch argument map `(satPar, satWidth, satDepth, satSrc, satDst)` is computable in
polynomial time. -/
public theorem computableInPolyTime_satArgs :
    ComputableInPolyTime
      (fun F : FinFDFA =>
        (satPar F, satWidth F.n F.k, satDepth F.n F.k, satSrc F.n F.k, satDst F.n F.k))
      encFinFDFA (encArgs encSatPar) := by
  have hpar := computableInPolyTime_satPar
  have hn : ComputableInPolyTime FinFDFA.n encFinFDFA encUnary := hpar.fst'.snd'.fst'
  have hk : ComputableInPolyTime FinFDFA.k encFinFDFA encUnary := hpar.fst'.snd'.snd'
  have hw : ComputableInPolyTime (fun F : FinFDFA => satWidth F.n F.k) encFinFDFA encUnary := by
    unfold satWidth; fun_prop
  have hd : ComputableInPolyTime (fun F : FinFDFA => satDepth F.n F.k) encFinFDFA encUnary := by
    unfold satDepth; fun_prop
  have hsrc : ComputableInPolyTime (fun F : FinFDFA => satSrc F.n F.k) encFinFDFA encBits := by
    unfold satSrc
    exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hw (.const false))
  have hdst : ComputableInPolyTime (fun F : FinFDFA => satDst F.n F.k) encFinFDFA encBits := by
    unfold satDst
    have hlen : ComputableInPolyTime (fun F : FinFDFA => 1 + 3 * F.n + 3 * F.k * F.k)
        encFinFDFA encUnary := by fun_prop
    have hrep : ComputableInPolyTime
        (fun F : FinFDFA => List.replicate (1 + 3 * F.n + 3 * F.k * F.k) false)
        encFinFDFA encBits :=
      ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hlen (.const false))
    exact ComputableInPolyTime.bitsAppend (.const [true, true]) hrep
  fun_prop

private theorem computableInPolyTime_findSliceIdx :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => findSliceIdx x.1 x.2.1 x.2.2)
      (encPair encBits (encPair encUnary encUnary)) encUnary := by
  unfold findSliceIdx
  fun_prop

private theorem ptFindSlice {α : Type} {encA : α ↪ List Bool}
    {c : α → List Bool} {off len : α → ℕ}
    (hc : ComputableInPolyTime c encA encBits)
    (hoff : ComputableInPolyTime off encA encUnary)
    (hlen : ComputableInPolyTime len encA encUnary) :
    ComputableInPolyTime (fun x => findSliceIdx (c x) (off x) (len x)) encA encUnary :=
  computableInPolyTime_findSliceIdx.comp
    (show ComputableInPolyTime (fun x => (c x, off x, len x)) encA
      (encPair encBits (encPair encUnary encUnary)) by fun_prop)

private theorem computableInPolyTime_isAllFalseSlice :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => isAllFalseSlice x.1 x.2.1 x.2.2)
      (encPair encBits (encPair encUnary encUnary)) encBool := by
  unfold isAllFalseSlice
  fun_prop

private theorem ptAllFalse {α : Type} {encA : α ↪ List Bool}
    {c : α → List Bool} {off len : α → ℕ}
    (hc : ComputableInPolyTime c encA encBits)
    (hoff : ComputableInPolyTime off encA encUnary)
    (hlen : ComputableInPolyTime len encA encUnary) :
    ComputableInPolyTime (fun x => isAllFalseSlice (c x) (off x) (len x)) encA encBool :=
  computableInPolyTime_isAllFalseSlice.comp
    (show ComputableInPolyTime (fun x => (c x, off x, len x)) encA
      (encPair encBits (encPair encUnary encUnary)) by fun_prop)

private theorem computableInPolyTime_isOneHotSlice :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => isOneHotSlice x.1 x.2.1 x.2.2)
      (encPair encBits (encPair encUnary encUnary)) encBool := by
  unfold isOneHotSlice
  fun_prop

private theorem ptOneHot {α : Type} {encA : α ↪ List Bool}
    {c : α → List Bool} {off len : α → ℕ}
    (hc : ComputableInPolyTime c encA encBits)
    (hoff : ComputableInPolyTime off encA encUnary)
    (hlen : ComputableInPolyTime len encA encUnary) :
    ComputableInPolyTime (fun x => isOneHotSlice (c x) (off x) (len x)) encA encBool :=
  computableInPolyTime_isOneHotSlice.comp
    (show ComputableInPolyTime (fun x => (c x, off x, len x)) encA
      (encPair encBits (encPair encUnary encUnary)) by fun_prop)

private theorem computableInPolyTime_isEqOffSlice :
    ComputableInPolyTime
      (fun x : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
        isEqOffSlice x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encBits encBits) (encPair encUnary (encPair encUnary encUnary)))
      encBool := by
  unfold isEqOffSlice
  fun_prop

private theorem ptEqOff {α : Type} {encA : α ↪ List Bool}
    {u v : α → List Bool} {off1 off2 len : α → ℕ}
    (hu : ComputableInPolyTime u encA encBits) (hv : ComputableInPolyTime v encA encBits)
    (h1 : ComputableInPolyTime off1 encA encUnary) (h2 : ComputableInPolyTime off2 encA encUnary)
    (hl : ComputableInPolyTime len encA encUnary) :
    ComputableInPolyTime (fun x => isEqOffSlice (u x) (v x) (off1 x) (off2 x) (len x))
      encA encBool :=
  computableInPolyTime_isEqOffSlice.comp
    (show ComputableInPolyTime (fun x => ((u x, v x), off1 x, off2 x, len x)) encA
      (encPair (encPair encBits encBits) (encPair encUnary (encPair encUnary encUnary))) by
      fun_prop)

private theorem computableInPolyTime_isIdTable :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => isIdTable x.1 x.2.1 x.2.2)
      (encPair encBits (encPair encUnary encUnary)) encBool := by
  unfold isIdTable
  fun_prop

private theorem ptIdTable {α : Type} {encA : α ↪ List Bool}
    {c : α → List Bool} {off k : α → ℕ}
    (hc : ComputableInPolyTime c encA encBits)
    (hoff : ComputableInPolyTime off encA encUnary)
    (hk : ComputableInPolyTime k encA encUnary) :
    ComputableInPolyTime (fun x => isIdTable (c x) (off x) (k x)) encA encBool :=
  computableInPolyTime_isIdTable.comp
    (show ComputableInPolyTime (fun x => (c x, off x, k x)) encA
      (encPair encBits (encPair encUnary encUnary)) by fun_prop)

private theorem computableInPolyTime_isFuncTable :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => isFuncTable x.1 x.2.1 x.2.2)
      (encPair encBits (encPair encUnary encUnary)) encBool := by
  unfold isFuncTable
  have hoh := computableInPolyTime_isOneHotSlice
  fun_prop

private theorem computableInPolyTime_isValidCfg :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => isValidCfg x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  unfold isValidCfg
  have hoh := computableInPolyTime_isOneHotSlice
  have hft := computableInPolyTime_isFuncTable
  fun_prop

private theorem ptValidCfg {α : Type} {encA : α ↪ List Bool}
    {n k : α → ℕ} {c : α → List Bool}
    (hn : ComputableInPolyTime n encA encUnary) (hk : ComputableInPolyTime k encA encUnary)
    (hc : ComputableInPolyTime c encA encBits) :
    ComputableInPolyTime (fun x => isValidCfg (n x) (k x) (c x)) encA encBool :=
  computableInPolyTime_isValidCfg.comp
    (show ComputableInPolyTime (fun x => ((n x, k x), c x)) encA
      (encPair (encPair encUnary encUnary) encBits) by fun_prop)

private theorem computableInPolyTime_isTrQPar :
    ComputableInPolyTime (fun x : SatPar × ℕ × ℕ × ℕ => isTrQPar x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encSatPar (encPair encUnary (encPair encUnary encUnary))) encBool :=
  ptCongr (f := fun x : SatPar × ℕ × ℕ × ℕ =>
      x.1.2.1.getD (3 + x.1.1.1 + 2 * x.1.1.2.1 + x.1.1.2.2 +
        ((x.2.1 * x.1.1.1 + x.2.2.1) * x.1.1.2.1 + x.2.2.2)) false)
    (by fun_prop)
    (fun x => by simp only [isTrQPar, FinFDFA.offTrQ_eq_closed])

private theorem computableInPolyTime_isTrPPar :
    ComputableInPolyTime
      (fun x : SatPar × ℕ × ℕ × ℕ × ℕ => isTrPPar x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encPair encSatPar (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encBool :=
  ptCongr (f := fun x : SatPar × ℕ × ℕ × ℕ × ℕ =>
      x.1.2.1.getD (3 + x.1.1.1 + 2 * x.1.1.2.1 + x.1.1.2.2 +
        x.1.1.2.1 * x.1.1.1 * x.1.1.2.1 + x.1.1.2.1 * x.1.1.2.2 +
        (((x.2.1 * x.1.1.2.2 + x.2.2.1) * x.1.1.1 + x.2.2.2.1) * x.1.1.2.2 + x.2.2.2.2)) false)
    (by fun_prop)
    (fun x => by simp only [isTrPPar, FinFDFA.offTrP_eq_closed])

private theorem computableInPolyTime_isStepCur :
    ComputableInPolyTime
      (fun x : (SatPar × List Bool × List Bool) × ℕ => isStepCur x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encPair (encEdgeArgs encSatPar) encUnary) encBool := by
  unfold isStepCur
  have htrQ := computableInPolyTime_isTrQPar
  fun_prop

private theorem computableInPolyTime_isStepTable :
    ComputableInPolyTime
      (fun x : ((SatPar × List Bool × List Bool) × ℕ × ℕ × ℕ) × ℕ =>
        isStepTable x.1.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.1.1.2.1 x.1.1.2.2 x.2)
      (encPair (encPair (encEdgeArgs encSatPar)
        (encPair encUnary (encPair encUnary encUnary))) encUnary)
      encBool := by
  unfold isStepTable
  have htrP := computableInPolyTime_isTrPPar
  fun_prop

private theorem ptStepTable {α : Type} {encA : α ↪ List Bool}
    {p : α → SatPar} {qOff tU tV a : α → ℕ} {u v : α → List Bool}
    (hp : ComputableInPolyTime p encA encSatPar)
    (hq : ComputableInPolyTime qOff encA encUnary)
    (htU : ComputableInPolyTime tU encA encUnary)
    (htV : ComputableInPolyTime tV encA encUnary)
    (hu : ComputableInPolyTime u encA encBits)
    (hv : ComputableInPolyTime v encA encBits)
    (ha : ComputableInPolyTime a encA encUnary) :
    ComputableInPolyTime (fun x => isStepTable (p x) (qOff x) (tU x) (tV x) (u x) (v x) (a x))
      encA encBool :=
  computableInPolyTime_isStepTable.comp
    (show ComputableInPolyTime
      (fun x => (((p x, u x, v x), qOff x, tU x, tV x), a x)) encA
      (encPair (encPair (encEdgeArgs encSatPar)
        (encPair encUnary (encPair encUnary encUnary))) encUnary) by fun_prop)

private theorem computableInPolyTime_findInitPPar :
    ComputableInPolyTime (fun x : SatPar × ℕ => findInitPPar x.1 x.2)
      (encPair encSatPar encUnary) encUnary :=
  ptCongr (f := fun x : SatPar × ℕ =>
      findSliceIdx x.1.2.1
        (3 + x.1.1.1 + 2 * x.1.1.2.1 + x.1.1.2.2 + x.1.1.2.1 * x.1.1.1 * x.1.1.2.1 +
          x.2 * x.1.1.2.2) x.1.1.2.2)
    (ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop))
    (fun x => by simp only [findInitPPar, FinFDFA.offInitP_eq_closed])

private theorem computableInPolyTime_existsPowAcc :
    ComputableInPolyTime (fun x : SatPar × List Bool => existsPowAcc x.1 x.2)
      (encPair encSatPar encBits) encBool := by
  have hq : ComputableInPolyTime
      (fun x : SatPar × List Bool => findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1)
      (encPair encSatPar encBits) encUnary :=
    ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop)
  have hpar : ComputableInPolyTime
      (fun x : SatPar × List Bool => ((x.1, x.2), findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1))
      (encPair encSatPar encBits) (encPair (encPair encSatPar encBits) encUnary) := by
    fun_prop
  have hinitP : ComputableInPolyTime
      (fun x : SatPar × List Bool =>
        findInitPPar x.1 (findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1))
      (encPair encSatPar encBits) encUnary :=
    computableInPolyTime_findInitPPar.comp
      (show ComputableInPolyTime
        (fun x : SatPar × List Bool => (x.1, findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1))
        (encPair encSatPar encBits) (encPair encSatPar encUnary) by fun_prop)
  have hinit : ComputableInPolyTime
      (fun x : SatPar × List Bool =>
        (findInitPPar x.1 (findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1), false))
      (encPair encSatPar encBits) (encPair encUnary encBool) := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) => existsPowAccStep q.1 q.2)
      (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
      (encPair encUnary encBool) := by
    have hs' : ComputableInPolyTime
        (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) =>
          findSliceIdx q.1.1.2 (3 + 3 * q.1.1.1.1.2.1 + q.2.1 * q.1.1.1.1.2.2) q.1.1.1.1.2.2)
        (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
        encUnary :=
      ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop)
    change ComputableInPolyTime
      (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) =>
        (findSliceIdx q.1.1.2 (3 + 3 * q.1.1.1.1.2.1 + q.2.1 * q.1.1.1.1.2.2) q.1.1.1.1.2.2,
         q.2.2 || q.1.1.1.2.2.getD
           (q.1.2 * q.1.1.1.1.2.2 +
             findSliceIdx q.1.1.2 (3 + 3 * q.1.1.1.1.2.1 + q.2.1 * q.1.1.1.1.2.2) q.1.1.1.1.2.2)
           false))
      (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
      (encPair encUnary encBool)
    fun_prop
  have hk_poly : ComputableInPolyTime (fun x : SatPar × List Bool => x.1.1.2.2)
      (encPair encSatPar encBits) encUnary := by fun_prop
  have hB : PolyBounded (fun x : SatPar × List Bool => (encPair encSatPar encBits x).length)
      (fun x : SatPar × List Bool => 2 * x.1.1.2.2 + 2) :=
    ((PolyBounded.const 2).mul hk_poly.polyBounded).add (.const 2)
  have hbl (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  have hiter := ComputableInPolyTime.iterateWith hpar hk_poly hinit hstep hB (by
    intro x i _
    have hle : ((existsPowAccStep ((x.1, x.2), findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1))^[i]
        (findInitPPar x.1 (findSliceIdx x.2 (3 + x.1.1.2.1) x.1.1.2.1), false)).1 ≤
        x.1.1.2.2 := by
      cases i with
      | zero => exact findSliceIdx_le ..
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact findSliceIdx_le ..
    simp only [length_encPair, encUnary_apply, List.length_replicate, hbl]
    omega)
  exact hiter.snd'

private theorem computableInPolyTime_existsPowRej :
    ComputableInPolyTime (fun x : SatPar × List Bool => existsPowRej x.1 x.2)
      (encPair encSatPar encBits) encBool := by
  have hq' : ComputableInPolyTime
      (fun x : SatPar × List Bool => findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1)
      (encPair encSatPar encBits) encUnary :=
    ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop)
  have hpar : ComputableInPolyTime
      (fun x : SatPar × List Bool => ((x.1, x.2), findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1))
      (encPair encSatPar encBits) (encPair (encPair encSatPar encBits) encUnary) := by
    fun_prop
  have hinitP : ComputableInPolyTime
      (fun x : SatPar × List Bool =>
        findInitPPar x.1 (findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1))
      (encPair encSatPar encBits) encUnary :=
    computableInPolyTime_findInitPPar.comp
      (show ComputableInPolyTime
        (fun x : SatPar × List Bool => (x.1, findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1))
        (encPair encSatPar encBits) (encPair encSatPar encUnary) by fun_prop)
  have hinit : ComputableInPolyTime
      (fun x : SatPar × List Bool =>
        (findInitPPar x.1 (findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1), false))
      (encPair encSatPar encBits) (encPair encUnary encBool) := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) => existsPowRejStep q.1 q.2)
      (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
      (encPair encUnary encBool) := by
    have hmid : ComputableInPolyTime
        (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) =>
          findSliceIdx q.1.1.2
            (3 + 3 * q.1.1.1.1.2.1 + 2 * q.1.1.1.1.2.2 * q.1.1.1.1.2.2 + q.2.1 * q.1.1.1.1.2.2)
            q.1.1.1.1.2.2)
        (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
        encUnary :=
      ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop)
    have hs' : ComputableInPolyTime
        (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) =>
          findSliceIdx q.1.1.2
            (3 + 3 * q.1.1.1.1.2.1 + q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
              findSliceIdx q.1.1.2
                (3 + 3 * q.1.1.1.1.2.1 + 2 * q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
                  q.2.1 * q.1.1.1.1.2.2)
                q.1.1.1.1.2.2 * q.1.1.1.1.2.2)
            q.1.1.1.1.2.2)
        (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
        encUnary :=
      ptFindSlice (by fun_prop) (by fun_prop) (by fun_prop)
    change ComputableInPolyTime
      (fun q : ((SatPar × List Bool) × ℕ) × (ℕ × Bool) =>
        (findSliceIdx q.1.1.2
          (3 + 3 * q.1.1.1.1.2.1 + q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
            findSliceIdx q.1.1.2
              (3 + 3 * q.1.1.1.1.2.1 + 2 * q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
                q.2.1 * q.1.1.1.1.2.2)
              q.1.1.1.1.2.2 * q.1.1.1.1.2.2)
          q.1.1.1.1.2.2,
         q.2.2 || !q.1.1.1.2.2.getD
           (q.1.2 * q.1.1.1.1.2.2 +
             findSliceIdx q.1.1.2
               (3 + 3 * q.1.1.1.1.2.1 + q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
                 findSliceIdx q.1.1.2
                   (3 + 3 * q.1.1.1.1.2.1 + 2 * q.1.1.1.1.2.2 * q.1.1.1.1.2.2 +
                     q.2.1 * q.1.1.1.1.2.2)
                   q.1.1.1.1.2.2 * q.1.1.1.1.2.2)
               q.1.1.1.1.2.2)
           false))
      (encPair (encPair (encPair encSatPar encBits) encUnary) (encPair encUnary encBool))
      (encPair encUnary encBool)
    fun_prop
  have hk_poly : ComputableInPolyTime (fun x : SatPar × List Bool => x.1.1.2.2)
      (encPair encSatPar encBits) encUnary := by fun_prop
  have hB : PolyBounded (fun x : SatPar × List Bool => (encPair encSatPar encBits x).length)
      (fun x : SatPar × List Bool => 2 * x.1.1.2.2 + 2) :=
    ((PolyBounded.const 2).mul hk_poly.polyBounded).add (.const 2)
  have hbl (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  have hiter := ComputableInPolyTime.iterateWith hpar hk_poly hinit hstep hB (by
    intro x i _
    have hle : ((existsPowRejStep ((x.1, x.2), findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1))^[i]
        (findInitPPar x.1 (findSliceIdx x.2 (3 + 2 * x.1.1.2.1) x.1.1.2.1), false)).1 ≤
        x.1.1.2.2 := by
      cases i with
      | zero => exact findSliceIdx_le ..
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact findSliceIdx_le ..
    simp only [length_encPair, encUnary_apply, List.length_replicate, hbl]
    omega)
  exact hiter.snd'

private abbrev EdgeArg := SatPar × List Bool × List Bool

private theorem computableInPolyTime_satEdgeInit :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeInit q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeInit satWidth
  have hoff : ComputableInPolyTime
      (fun q : EdgeArg => FinFDFA.offInitQ q.1.1.1 q.1.1.2.1 q.1.1.2.2)
      (encEdgeArgs encSatPar) encUnary :=
    ptCongr (f := fun q : EdgeArg => 3 + q.1.1.1 + q.1.1.2.1 + q.1.1.2.2) (by fun_prop)
      (fun q => (FinFDFA.offInitQ_eq_closed ..).symm)
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) hoff (by fun_prop)
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP0Step :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP0Step q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP0Step
  have hany : ComputableInPolyTime
      (fun q : EdgeArg => (List.range q.1.1.1).any fun a => isStepCur q.1 q.2.1 q.2.2 a)
      (encEdgeArgs encSatPar) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) computableInPolyTime_isStepCur
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) hany
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptOneHot (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP0ToP1 :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP0ToP1 q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP0ToP1
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd
    (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptOneHot (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptOneHot (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptIdTable (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptIdTable (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptIdTable (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP1Step :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP1Step q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP1Step
  have hbody : ComputableInPolyTime
      (fun x : EdgeArg × ℕ =>
        isStepCur x.1.1 x.1.2.1 x.1.2.2 x.2 &&
        isStepTable x.1.1 (3 + x.1.1.1.2.1) (3 + 3 * x.1.1.1.2.1) (3 + 3 * x.1.1.1.2.1)
          x.1.2.1 x.1.2.2 x.2 &&
        isStepTable x.1.1 (3 + 2 * x.1.1.1.2.1)
          (3 + 3 * x.1.1.1.2.1 + x.1.1.1.2.2 * x.1.1.1.2.2)
          (3 + 3 * x.1.1.1.2.1 + x.1.1.1.2.2 * x.1.1.1.2.2)
          x.1.2.1 x.1.2.2 x.2)
      (encPair (encEdgeArgs encSatPar) encUnary) encBool :=
    ptAnd (ptAnd computableInPolyTime_isStepCur
      (ptStepTable (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)))
      (ptStepTable (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop))
  have hany : ComputableInPolyTime
      (fun q : EdgeArg => (List.range q.1.1.1).any fun a =>
        isStepCur q.1 q.2.1 q.2.2 a &&
        isStepTable q.1 (3 + q.1.1.2.1) (3 + 3 * q.1.1.2.1) (3 + 3 * q.1.1.2.1) q.2.1 q.2.2 a &&
        isStepTable q.1 (3 + 2 * q.1.1.2.1)
          (3 + 3 * q.1.1.2.1 + q.1.1.2.2 * q.1.1.2.2)
          (3 + 3 * q.1.1.2.1 + q.1.1.2.2 * q.1.1.2.2) q.2.1 q.2.2 a)
      (encEdgeArgs encSatPar) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) hbody
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) hany
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptValidCfg (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP1ToP2 :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP1ToP2 q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP1ToP2
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptValidCfg (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptBeq (ptGetD (by fun_prop) (by fun_prop)) (ptGetD (by fun_prop) (by fun_prop))
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP2Step :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP2Step q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP2Step
  have hbody : ComputableInPolyTime
      (fun x : EdgeArg × ℕ =>
        isStepCur x.1.1 x.1.2.1 x.1.2.2 x.2 &&
        isStepTable x.1.1 (3 + x.1.1.1.2.1) (3 + 3 * x.1.1.1.2.1) (3 + 3 * x.1.1.1.2.1)
          x.1.2.1 x.1.2.2 x.2 &&
        isStepTable x.1.1 (3 + 2 * x.1.1.1.2.1)
          (3 + 3 * x.1.1.1.2.1 + 2 * x.1.1.1.2.2 * x.1.1.1.2.2)
          (3 + 3 * x.1.1.1.2.1 + 2 * x.1.1.1.2.2 * x.1.1.1.2.2)
          x.1.2.1 x.1.2.2 x.2)
      (encPair (encEdgeArgs encSatPar) encUnary) encBool :=
    ptAnd (ptAnd computableInPolyTime_isStepCur
      (ptStepTable (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)))
      (ptStepTable (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop))
  have hany : ComputableInPolyTime
      (fun q : EdgeArg => (List.range q.1.1.1).any fun a =>
        isStepCur q.1 q.2.1 q.2.2 a &&
        isStepTable q.1 (3 + q.1.1.2.1) (3 + 3 * q.1.1.2.1) (3 + 3 * q.1.1.2.1) q.2.1 q.2.2 a &&
        isStepTable q.1 (3 + 2 * q.1.1.2.1)
          (3 + 3 * q.1.1.2.1 + 2 * q.1.1.2.2 * q.1.1.2.2)
          (3 + 3 * q.1.1.2.1 + 2 * q.1.1.2.2 * q.1.1.2.2) q.2.1 q.2.2 a)
      (encEdgeArgs encSatPar) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) hbody
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) hany
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptValidCfg (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_satEdgeP2ToDst :
    ComputableInPolyTime (fun q : EdgeArg => satEdgeP2ToDst q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdgeP2ToDst
  have hpu : ComputableInPolyTime (fun q : EdgeArg => (q.1, q.2.1))
      (encEdgeArgs encSatPar) (encPair encSatPar encBits) := by
    fun_prop
  refine ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd (ptAnd ?_ ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) (computableInPolyTime_existsPowAcc.comp hpu)) (computableInPolyTime_existsPowRej.comp hpu)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptNot (ptGetD (by fun_prop) (by fun_prop))
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptValidCfg (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptEqOff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptGetD (by fun_prop) (by fun_prop)
  · exact ptAllFalse (by fun_prop) (by fun_prop) (by fun_prop)

/-- The Savitch edge predicate `satEdge` is computable in polynomial time. -/
public theorem computableInPolyTime_satEdge :
    ComputableInPolyTime
      (fun q : SatPar × List Bool × List Bool => satEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encSatPar) encBool := by
  unfold satEdge
  exact ptOr (ptOr (ptOr (ptOr (ptOr (ptOr computableInPolyTime_satEdgeInit
    computableInPolyTime_satEdgeP0Step) computableInPolyTime_satEdgeP0ToP1)
    computableInPolyTime_satEdgeP1Step) computableInPolyTime_satEdgeP1ToP2)
    computableInPolyTime_satEdgeP2Step) computableInPolyTime_satEdgeP2ToDst

end

end Papers.arxiv_1612_08154
