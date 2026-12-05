module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Simplified Cuckoo Filters

This module defines the mathematical carriers for David Eppstein's *"Cuckoo Filter: Simplification
and Analysis"* (`arXiv:1604.06067v1`, Sections 2–5): nonzero `f`-bit fingerprints, bitwise XOR
cell involution on `M * 2 ^ f` cells partitioned into `M` subtables of `2 ^ f` cells each, ordered
distinct cell pairs, blocked cuckoo placement validity, overfull subtables, the uniform independent
hash distribution, and the Kirsch–Mitzenmacher–Wieder block-size threshold
`1 + ln (1 / δ) / (1 - ln 2)`.

## Main definitions

* `Papers.arxiv_1604_06067.NonzeroFP`: nonzero `f`-bit fingerprints (`1 ≤ val < 2 ^ f`).
* `Papers.arxiv_1604_06067.DistinctPair`: ordered pairs of distinct cells in `Fin m`.
* `Papers.arxiv_1604_06067.xorCell`, `subtableOf`, `localCellOf`, `cellEquivSubtableLocal`:
  bitwise XOR partner cell and subtable/offset decomposition on `Fin (M * 2 ^ f)`.
* `Papers.arxiv_1604_06067.HasValidPlacement`, `SimplifiedCuckooSuccess`, `SubtableSuccess`:
  blocked cuckoo placement validity and its per-subtable decomposition.
* `Papers.arxiv_1604_06067.IsOverfullSubtable`, `HasOverfullSubtable`, `uniformFilterPMF`,
  `cuckooBlockThreshold`: overfull subtable predicates, uniform hash model, and block threshold.

## Main results

* `Papers.arxiv_1604_06067.xorCell_xorCell`, `xorCell_ne`, `subtableOf_xorCell`:
  involution, distinctness, and subtable-preservation of bitwise XOR with a nonzero fingerprint.
* `Papers.arxiv_1604_06067.localFPEquivDistinctPair`:
  bijection between `(localCell, nonzeroFP)` and ordered pairs of distinct cells in `Fin (2 ^ f)`.
* `Papers.arxiv_1604_06067.simplifiedCuckooSuccess_iff_forall_subtableSuccess`:
  global placement validity decomposes into independent placement validity on each subtable.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset

/-! ### Nonzero `f`-bit fingerprints -/

/-- A nonzero `f`-bit binary fingerprint (`1 ≤ val < 2 ^ f`), matching Section 2.5
(`main.tex:114`). -/
@[ext]
structure NonzeroFP (f : ℕ) where
  /-- The unsigned integer value of the fingerprint. -/
  val : ℕ
  /-- Nonzero condition (zero is reserved to mark an empty slot). -/
  pos : 0 < val
  /-- Bit-width bound (`val < 2 ^ f`). -/
  lt : val < 2 ^ f
  deriving DecidableEq

/-- Canonical equivalence between nonzero `f`-bit fingerprints and `Fin (2 ^ f - 1)`. -/
@[expose] def nonzeroFPEquivFin (f : ℕ) : NonzeroFP f ≃ Fin (2 ^ f - 1) where
  toFun φ := ⟨φ.val - 1, by have h := φ.pos; have hlt := φ.lt; omega⟩
  invFun i := ⟨i.val + 1, Nat.succ_pos _, by
    have h := i.isLt
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    omega⟩
  left_inv φ := by
    ext
    have h := φ.pos
    dsimp
    omega
  right_inv i := by
    ext
    dsimp

instance instFintypeNonzeroFP (f : ℕ) : Fintype (NonzeroFP f) :=
  Fintype.ofEquiv (Fin (2 ^ f - 1)) (nonzeroFPEquivFin f).symm

/-- There are exactly `2 ^ f - 1` nonzero `f`-bit fingerprints. -/
@[simp]
theorem card_nonzeroFP (f : ℕ) : Fintype.card (NonzeroFP f) = 2 ^ f - 1 := by
  rw [Fintype.card_congr (nonzeroFPEquivFin f), Fintype.card_fin]

/-- For `1 ≤ f`, there exists at least one nonzero `f`-bit fingerprint (`val = 1`). -/
theorem nonempty_nonzeroFP {f : ℕ} (hf : 1 ≤ f) : Nonempty (NonzeroFP f) :=
  ⟨⟨1, by omega, by
    have h : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
    omega⟩⟩

/-! ### Ordered pairs of distinct cells -/

/-- An ordered pair of distinct cells in `Fin m`. -/
@[ext]
structure DistinctPair (m : ℕ) where
  /-- First cell index. -/
  fst : Fin m
  /-- Second cell index. -/
  snd : Fin m
  /-- The two cell indices are distinct. -/
  ne : fst ≠ snd
  deriving DecidableEq

/-- Underlying pair of a `DistinctPair`. -/
@[expose] def DistinctPair.toProd {m : ℕ} (p : DistinctPair m) : Fin m × Fin m :=
  (p.fst, p.snd)

/-- First projection of `DistinctPair.toProd`. -/
@[simp]
theorem DistinctPair.toProd_fst {m : ℕ} (p : DistinctPair m) : p.toProd.1 = p.fst := rfl

/-- Second projection of `DistinctPair.toProd`. -/
@[simp]
theorem DistinctPair.toProd_snd {m : ℕ} (p : DistinctPair m) : p.toProd.2 = p.snd := rfl

/-- Equivalence between `DistinctPair m` and the off-diagonal subtype of `Fin m × Fin m`. -/
@[expose] def distinctPairEquivSubtype (m : ℕ) :
    DistinctPair m ≃ { p : Fin m × Fin m // p.1 ≠ p.2 } where
  toFun p := ⟨(p.fst, p.snd), p.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDistinctPair (m : ℕ) : Fintype (DistinctPair m) :=
  Fintype.ofEquiv _ (distinctPairEquivSubtype m).symm

/-- There are exactly `m * (m - 1)` ordered pairs of distinct cells in `Fin m`. -/
@[simp]
theorem card_distinctPair (m : ℕ) : Fintype.card (DistinctPair m) = m * (m - 1) := by
  rw [Fintype.card_congr (distinctPairEquivSubtype m), Fintype.card_subtype]
  have hpart :
      (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2).card +
      (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2).card =
      (Finset.univ : Finset (Fin m × Fin m)).card :=
    Finset.card_filter_add_card_filter_not (fun p : Fin m × Fin m => p.1 = p.2)
  have hdiag : (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2).card = m := by
    have hEq : (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2) =
        Finset.univ.image (fun x : Fin m => (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, rfl, h⟩
      · rintro ⟨x, rfl, rfl⟩; rfl
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).card = m * m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hdiag, huniv] at hpart
  cases m with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    rw [Nat.add_sub_cancel]
    omega

/-- For `2 ≤ m`, there exists at least one ordered pair of distinct cells in `Fin m`. -/
theorem nonempty_distinctPair {m : ℕ} (hm : 2 ≤ m) : Nonempty (DistinctPair m) :=
  ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩

/-! ### Bitwise XOR arithmetic on subtable-partitioned cells -/

private theorem nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  have := congrArg (a ^^^ ·) h
  rw [nat_xor_cancel_left, Nat.xor_zero] at this
  exact this.symm

private theorem testBit_xor_high {a b f i : ℕ} (hb : b < 2 ^ f) (hi : f ≤ i) :
    (a ^^^ b).testBit i = a.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by omega) hi)),
    Bool.xor_false]

private theorem xor_div_two_pow {a b f : ℕ} (hb : b < 2 ^ f) :
    (a ^^^ b) / 2 ^ f = a / 2 ^ f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  exact testBit_xor_high hb (Nat.le_add_left f i)

private theorem xor_mod_two_pow {a b f : ℕ} (hb : b < 2 ^ f) :
    (a ^^^ b) % 2 ^ f = (a % 2 ^ f) ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < f
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and, Bool.false_xor]
    exact (Nat.testBit_lt_two_pow
      (hb.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))).symm

/-- Bitwise XOR with an `f`-bit number stays inside `[0, M * 2 ^ f)`. -/
theorem xor_lt_mul_two_pow {M f a b : ℕ} (ha : a < M * 2 ^ f) (hb : b < 2 ^ f) :
    a ^^^ b < M * 2 ^ f := by
  have hdiv : (a ^^^ b) / 2 ^ f = a / 2 ^ f := xor_div_two_pow hb
  have hq : a / 2 ^ f < M := by
    rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos f)]
  have hmod : (a ^^^ b) % 2 ^ f < 2 ^ f := Nat.mod_lt _ (Nat.two_pow_pos f)
  have hdecomp : a ^^^ b = 2 ^ f * ((a ^^^ b) / 2 ^ f) + (a ^^^ b) % 2 ^ f :=
    (Nat.div_add_mod (a ^^^ b) (2 ^ f)).symm
  rw [hdecomp, hdiv]
  have hstep : 2 ^ f * (a / 2 ^ f + 1) ≤ M * 2 ^ f := by
    rw [Nat.mul_comm (2 ^ f)]
    exact Nat.mul_le_mul_right (2 ^ f) hq
  calc 2 ^ f * (a / 2 ^ f) + (a ^^^ b) % 2 ^ f
      < 2 ^ f * (a / 2 ^ f) + 2 ^ f := Nat.add_lt_add_left hmod _
    _ = 2 ^ f * (a / 2 ^ f + 1) := by ring
    _ ≤ M * 2 ^ f := hstep

/-- The alternate cell `u ⊕ φ` for cell `u` and nonzero fingerprint `φ` in the simplified cuckoo
filter (`main.tex:128`). -/
@[expose] def xorCell {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) : Fin (M * 2 ^ f) :=
  ⟨u.val ^^^ φ.val, xor_lt_mul_two_pow u.isLt φ.lt⟩

/-- Value projection of `xorCell`. -/
@[simp]
theorem xorCell_val {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    (xorCell u φ).val = u.val ^^^ φ.val := rfl

/-- Bitwise XOR with a fixed fingerprint is an involution on cells (`main.tex:111, 128`). -/
@[simp]
theorem xorCell_xorCell {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    xorCell (xorCell u φ) φ = u := by
  ext
  exact nat_xor_cancel_right u.val φ.val

/-- Every nonzero fingerprint maps a cell to a strictly distinct partner cell. -/
theorem xorCell_ne {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    xorCell u φ ≠ u := by
  intro h
  have hv : u.val ^^^ φ.val = u.val := congrArg Fin.val h
  have hzero : φ.val = 0 := by
    have := congrArg (u.val ^^^ ·) hv
    rw [nat_xor_cancel_left, Nat.xor_self] at this
    exact this
  have := φ.pos
  omega

/-- The subtable index `u / 2 ^ f` (high-order bits of `u`, `main.tex:152, 159`). -/
@[expose] def subtableOf {M f : ℕ} (u : Fin (M * 2 ^ f)) : Fin M :=
  ⟨u.val / 2 ^ f, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos f)).mpr u.isLt⟩

/-- The intra-subtable offset `u % 2 ^ f` (least significant `f` bits of `u`, `main.tex:152`). -/
@[expose] def localCellOf {M f : ℕ} (u : Fin (M * 2 ^ f)) : Fin (2 ^ f) :=
  ⟨u.val % 2 ^ f, Nat.mod_lt _ (Nat.two_pow_pos f)⟩

/-- Bitwise XOR with an `f`-bit fingerprint preserves the subtable index. -/
@[simp]
theorem subtableOf_xorCell {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    subtableOf (xorCell u φ) = subtableOf u := by
  ext
  exact xor_div_two_pow φ.lt

/-- Intra-subtable bitwise XOR `r ⊕ φ` on `Fin (2 ^ f)`. -/
@[expose] def xorLocal {f : ℕ} (r : Fin (2 ^ f)) (φ : NonzeroFP f) : Fin (2 ^ f) :=
  ⟨r.val ^^^ φ.val, Nat.xor_lt_two_pow r.isLt φ.lt⟩

/-- Value projection of `xorLocal`. -/
@[simp]
theorem xorLocal_val {f : ℕ} (r : Fin (2 ^ f)) (φ : NonzeroFP f) :
    (xorLocal r φ).val = r.val ^^^ φ.val := rfl

/-- Intra-subtable XOR is an involution. -/
@[simp]
theorem xorLocal_xorLocal {f : ℕ} (r : Fin (2 ^ f)) (φ : NonzeroFP f) :
    xorLocal (xorLocal r φ) φ = r := by
  ext
  exact nat_xor_cancel_right r.val φ.val

/-- Intra-subtable XOR with a nonzero fingerprint yields a distinct local cell. -/
theorem xorLocal_ne {f : ℕ} (r : Fin (2 ^ f)) (φ : NonzeroFP f) :
    xorLocal r φ ≠ r := by
  intro h
  have hv : r.val ^^^ φ.val = r.val := congrArg Fin.val h
  have hzero : φ.val = 0 := by
    have := congrArg (r.val ^^^ ·) hv
    rw [nat_xor_cancel_left, Nat.xor_self] at this
    exact this
  have := φ.pos
  omega

/-- Local offset of `xorCell u φ` equals `xorLocal (localCellOf u) φ`. -/
@[simp]
theorem localCellOf_xorCell {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    localCellOf (xorCell u φ) = xorLocal (localCellOf u) φ := by
  ext
  exact xor_mod_two_pow φ.lt

/-- Bijection splitting a global cell index `Fin (M * 2 ^ f)` into `(subtable, localCell)`. -/
@[expose] def cellEquivSubtableLocal (M f : ℕ) : Fin (M * 2 ^ f) ≃ Fin M × Fin (2 ^ f) where
  toFun u := (subtableOf u, localCellOf u)
  invFun p := ⟨p.1.val * 2 ^ f + p.2.val, by
    have h1 : p.1.val + 1 ≤ M := p.1.isLt
    have h2 : p.2.val < 2 ^ f := p.2.isLt
    calc p.1.val * 2 ^ f + p.2.val
        < p.1.val * 2 ^ f + 2 ^ f := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * 2 ^ f := by ring
      _ ≤ M * 2 ^ f := Nat.mul_le_mul_right _ h1⟩
  left_inv u := by
    ext
    dsimp [subtableOf, localCellOf]
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp [subtableOf]
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos f), Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp [localCellOf]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

/-- Bijection between `(localCell, nonzeroFP)` and ordered pairs of distinct local cells in
`Fin (2 ^ f)` (`main.tex:181`). -/
@[expose] def localFPEquivDistinctPair (f : ℕ) :
    Fin (2 ^ f) × NonzeroFP f ≃ DistinctPair (2 ^ f) where
  toFun p := ⟨p.1, xorLocal p.1 p.2, (xorLocal_ne p.1 p.2).symm⟩
  invFun d :=
    (d.fst, ⟨d.fst.val ^^^ d.snd.val, by
      by_contra h
      have h0 : d.fst.val ^^^ d.snd.val = 0 := by omega
      exact d.ne (Fin.ext (nat_eq_of_xor_eq_zero h0)),
      Nat.xor_lt_two_pow d.fst.isLt d.snd.isLt⟩)
  left_inv p := by
    rcases p with ⟨r, φ⟩
    ext
    · rfl
    · exact nat_xor_cancel_left r.val φ.val
  right_inv d := by
    ext
    · rfl
    · exact nat_xor_cancel_left d.fst.val d.snd.val

/-- Alternate cell `u ⊕ h₂(φ)` in the original cuckoo filter on `2 ^ k` cells (`main.tex:118`). -/
@[expose] def originalXorCell {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (u : Fin (2 ^ k)) (φ : NonzeroFP f) : Fin (2 ^ k) :=
  ⟨u.val ^^^ (h₂ φ).val, Nat.xor_lt_two_pow u.isLt (h₂ φ).isLt⟩

/-- Value projection of `originalXorCell`. -/
@[simp]
theorem originalXorCell_val {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (u : Fin (2 ^ k)) (φ : NonzeroFP f) :
    (originalXorCell h₂ u φ).val = u.val ^^^ (h₂ φ).val := rfl

/-- `originalXorCell` is an involution for fixed `φ`. -/
@[simp]
theorem originalXorCell_involution {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (u : Fin (2 ^ k)) (φ : NonzeroFP f) :
    originalXorCell h₂ (originalXorCell h₂ u φ) φ = u := by
  ext
  exact nat_xor_cancel_right u.val (h₂ φ).val

/-- `originalXorCell` maps `u` to a distinct cell whenever `h₂(φ) ≠ 0`. -/
theorem originalXorCell_ne {k f : ℕ} {h₂ : NonzeroFP f → Fin (2 ^ k)}
    (u : Fin (2 ^ k)) (φ : NonzeroFP f) (hφ : (h₂ φ).val ≠ 0) :
    originalXorCell h₂ u φ ≠ u := by
  intro h
  have hv : u.val ^^^ (h₂ φ).val = u.val := congrArg Fin.val h
  have hzero : (h₂ φ).val = 0 := by
    have := congrArg (u.val ^^^ ·) hv
    rw [nat_xor_cancel_left, Nat.xor_self] at this
    exact this
  exact hφ hzero

/-! ### Blocked cuckoo placement and per-subtable decomposition -/

/-- A blocked cuckoo hash table with `m` cells of block size `b` admits a valid placement for `r`
elements with cell pairs `loc` if every element can be assigned to one of its two cells so that no
cell receives more than `b` elements (`main.tex:92-94`). -/
def HasValidPlacement {m r : ℕ} (b : ℕ) (loc : Fin r → Fin m × Fin m) : Prop :=
  ∃ assign : Fin r → Fin m,
    (∀ i, assign i = (loc i).1 ∨ assign i = (loc i).2) ∧
    (∀ c : Fin m, (Finset.univ.filter fun i => assign i = c).card ≤ b)

/-- Characterization of `HasValidPlacement`. -/
theorem hasValidPlacement_iff {m r : ℕ} (b : ℕ) (loc : Fin r → Fin m × Fin m) :
    HasValidPlacement b loc ↔
      ∃ assign : Fin r → Fin m,
        (∀ i, assign i = (loc i).1 ∨ assign i = (loc i).2) ∧
        (∀ c : Fin m, (Finset.univ.filter fun i => assign i = c).card ≤ b) :=
  Iff.rfl

/-- Valid placement specialized to ordered pairs of distinct cells (`DistinctPair m`). -/
def HasValidDistinctPlacement {m r : ℕ} (b : ℕ) (loc : Fin r → DistinctPair m) : Prop :=
  HasValidPlacement b (fun i => (loc i).toProd)

/-- Characterization of `HasValidDistinctPlacement`. -/
theorem hasValidDistinctPlacement_iff {m r : ℕ} (b : ℕ) (loc : Fin r → DistinctPair m) :
    HasValidDistinctPlacement b loc ↔ HasValidPlacement b (fun i => (loc i).toProd) :=
  Iff.rfl

/-- Global success of a simplified cuckoo filter with `M * 2 ^ f` cells and block size `b` on `n`
elements with hashes `h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f`. -/
def SimplifiedCuckooSuccess {n M f : ℕ} (b : ℕ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) : Prop :=
  HasValidPlacement b (fun i => ((h i).1, xorCell (h i).1 (h i).2))

/-- Characterization of `SimplifiedCuckooSuccess`. -/
theorem simplifiedCuckooSuccess_iff {n M f : ℕ} (b : ℕ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) :
    SimplifiedCuckooSuccess b h ↔
      HasValidPlacement b (fun i => ((h i).1, xorCell (h i).1 (h i).2)) :=
  Iff.rfl

/-- The set of element indices mapped to subtable `s : Fin M`. -/
@[expose] def subtableElements {n M f : ℕ}
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i => subtableOf (h i).1 = s

/-- Filter characterization of `subtableElements`. -/
theorem subtableElements_eq_filter {n M f : ℕ}
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) :
    subtableElements h s = Finset.univ.filter fun i => subtableOf (h i).1 = s := rfl

/-- Membership characterization of `subtableElements`. -/
@[simp]
theorem mem_subtableElements_iff {n M f : ℕ}
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) (i : Fin n) :
    i ∈ subtableElements h s ↔ subtableOf (h i).1 = s := by
  simp only [subtableElements, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of elements mapped to subtable `s : Fin M`. -/
@[expose] def subtableLoad {n M f : ℕ}
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) : ℕ :=
  (subtableElements h s).card

/-- Cardinality characterization of `subtableLoad`. -/
theorem subtableLoad_eq_card {n M f : ℕ}
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) :
    subtableLoad h s = (subtableElements h s).card := rfl

/-- Local placement validity within a single subtable `s : Fin M` of `2 ^ f` cells. -/
def SubtableSuccess {n M f : ℕ} (b : ℕ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) : Prop :=
  ∃ assign : { i : Fin n // i ∈ subtableElements h s } → Fin (2 ^ f),
    (∀ i, assign i = localCellOf (h i.1).1 ∨
      assign i = xorLocal (localCellOf (h i.1).1) (h i.1).2) ∧
    (∀ c : Fin (2 ^ f), (Finset.univ.filter fun i => assign i = c).card ≤ b)

/-- Characterization of `SubtableSuccess`. -/
theorem subtableSuccess_iff {n M f : ℕ} (b : ℕ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) :
    SubtableSuccess b h s ↔
      ∃ assign : { i : Fin n // i ∈ subtableElements h s } → Fin (2 ^ f),
        (∀ i, assign i = localCellOf (h i.1).1 ∨
          assign i = xorLocal (localCellOf (h i.1).1) (h i.1).2) ∧
        (∀ c : Fin (2 ^ f), (Finset.univ.filter fun i => assign i = c).card ≤ b) :=
  Iff.rfl

private theorem assignL_congr {n M f : ℕ} {h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f}
    (assignL : (s : Fin M) → { j : Fin n // j ∈ subtableElements h s } → Fin (2 ^ f))
    {s₁ s₂ : Fin M} (hs : s₁ = s₂) {i : Fin n}
    (h₁ : i ∈ subtableElements h s₁) (h₂ : i ∈ subtableElements h s₂) :
    assignL s₁ ⟨i, h₁⟩ = assignL s₂ ⟨i, h₂⟩ := by
  subst hs
  rfl

/-- Global placement validity in a simplified cuckoo filter holds if and only if every subtable
independently admits a valid local placement (`main.tex:152, 181`). -/
theorem simplifiedCuckooSuccess_iff_forall_subtableSuccess {n M f : ℕ} (b : ℕ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) :
    SimplifiedCuckooSuccess b h ↔ ∀ s : Fin M, SubtableSuccess b h s := by
  constructor
  · rintro ⟨assign, hmem, hcap⟩ s
    refine ⟨fun i => localCellOf (assign i.1), ?_, ?_⟩
    · intro i
      dsimp only
      rcases hmem i.1 with ha | ha
      · exact Or.inl (congrArg localCellOf ha)
      · exact Or.inr (by dsimp only at ha; rw [ha, localCellOf_xorCell])
    · intro c
      let cell : Fin (M * 2 ^ f) := (cellEquivSubtableLocal M f).symm (s, c)
      have hcard :
          (Finset.univ.filter fun i : { i : Fin n // i ∈ subtableElements h s } =>
            localCellOf (assign i.1) = c).card ≤
          (Finset.univ.filter fun i : Fin n => assign i = cell).card := by
        refine Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hs_eq : subtableOf (assign i.1) = s := by
            have his : subtableOf (h i.1).1 = s := (Finset.mem_filter.mp i.2).2
            rcases hmem i.1 with ha | ha
            · dsimp only at ha; rw [ha, his]
            · dsimp only at ha; rw [ha, subtableOf_xorCell, his]
          apply (cellEquivSubtableLocal M f).injective
          simp only [cell, Equiv.apply_symm_apply]
          exact Prod.ext hs_eq hi
        · intro a _ b _ hab
          exact Subtype.ext hab
      exact hcard.trans (hcap cell)
  · intro hsub
    choose assignL hmemL hcapL using hsub
    let mkIdx : ∀ i : Fin n, { j : Fin n // j ∈ subtableElements h (subtableOf (h i).1) } :=
      fun i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    refine ⟨fun i =>
      (cellEquivSubtableLocal M f).symm
        (subtableOf (h i).1, assignL (subtableOf (h i).1) (mkIdx i)),
      ?_, ?_⟩
    · intro i
      dsimp only
      rcases hmemL (subtableOf (h i).1) (mkIdx i) with ha | ha
      · left
        rw [ha]
        exact (cellEquivSubtableLocal M f).symm_apply_apply (h i).1
      · right
        rw [ha, ← localCellOf_xorCell (h i).1 (h i).2, ← subtableOf_xorCell (h i).1 (h i).2]
        exact (cellEquivSubtableLocal M f).symm_apply_apply (xorCell (h i).1 (h i).2)
    · intro cell
      set s := subtableOf cell
      set c := localCellOf cell
      have hcard :
          (Finset.univ.filter fun i : Fin n =>
            (cellEquivSubtableLocal M f).symm
              (subtableOf (h i).1, assignL (subtableOf (h i).1) (mkIdx i)) = cell).card ≤
          (Finset.univ.filter fun i : { j : Fin n // j ∈ subtableElements h s } =>
            assignL s i = c).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hp := congrArg (cellEquivSubtableLocal M f) hi
        simp only [Equiv.apply_symm_apply] at hp
        have hpair := Prod.mk.inj hp
        have his : subtableOf (h i).1 = s := hpair.1
        have hmem_s : i ∈ subtableElements h s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, his⟩
        refine Finset.mem_image.mpr ⟨⟨i, hmem_s⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← assignL_congr assignL his (mkIdx i).2 hmem_s]
        exact hpair.2
      exact hcard.trans (hcapL s c)

/-! ### Overfull subtables, uniform hash distribution, and block-size threshold -/

/-- A subtable `s` is *overfull* when the number of elements mapped to it strictly exceeds
`(1 - δ) * 2 ^ f * b`, giving it a load factor strictly greater than `1 - δ` (`main.tex:161`). -/
def IsOverfullSubtable {n M f : ℕ} (b : ℕ) (δ : ℝ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) : Prop :=
  (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ) < (subtableLoad h s : ℝ)

/-- Characterization of `IsOverfullSubtable`. -/
theorem isOverfullSubtable_iff {n M f : ℕ} (b : ℕ) (δ : ℝ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) (s : Fin M) :
    IsOverfullSubtable b δ h s ↔ (1 - δ) * ((2 ^ f : ℕ) : ℝ) * (b : ℝ) < (subtableLoad h s : ℝ) :=
  Iff.rfl

/-- Event that at least one subtable of the simplified cuckoo filter is overfull
(`main.tex:172-177`). -/
def HasOverfullSubtable {n M f : ℕ} (b : ℕ) (δ : ℝ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) : Prop :=
  ∃ s : Fin M, IsOverfullSubtable b δ h s

/-- Characterization of `HasOverfullSubtable`. -/
theorem hasOverfullSubtable_iff {n M f : ℕ} (b : ℕ) (δ : ℝ)
    (h : Fin n → Fin (M * 2 ^ f) × NonzeroFP f) :
    HasOverfullSubtable b δ h ↔ ∃ s : Fin M, IsOverfullSubtable b δ h s :=
  Iff.rfl

/-- The uniform independent hash distribution for `n` elements mapped into `M * 2 ^ f` cells with
nonzero `f`-bit fingerprints (`main.tex:112-117, 159`). -/
noncomputable def uniformFilterPMF (n M f : ℕ) [NeZero M] (hf : 1 ≤ f) :
    PMF (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) := by
  have : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  exact Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (M * 2 ^ f) × NonzeroFP f)

/-- Equality expressing `uniformFilterPMF` as `Cslib.Probability.PMF.uniformOfFintype`. -/
theorem uniformFilterPMF_eq_uniformOfFintype (n M f : ℕ) [NeZero M] (hf : 1 ≤ f)
    [Nonempty (Fin (M * 2 ^ f))] [Nonempty (NonzeroFP f)] :
    uniformFilterPMF n M f hf =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) := by
  unfold uniformFilterPMF
  congr

/-- `uniformFilterPMF` equals the independent product `Cslib.Probability.PMF.pi` of uniform
per-element hash draws. -/
theorem uniformFilterPMF_eq_pi (n M f : ℕ) [NeZero M] (hf : 1 ≤ f) :
    uniformFilterPMF n M f hf =
      @Cslib.Probability.PMF.pi (Fin n) _ (fun _ => Fin (M * 2 ^ f) × NonzeroFP f) _
        (fun _ => by
          have : Nonempty (Fin (M * 2 ^ f)) :=
            ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
          have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
          exact Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f)) := by
  have : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  unfold uniformFilterPMF
  exact (Cslib.Probability.PMF.pi_uniformOfFintype (ι := Fin n)
    (α := fun _ => Fin (M * 2 ^ f) × NonzeroFP f)).symm

/-- The Kirsch–Mitzenmacher–Wieder block-size threshold `1 + ln (1 / δ) / (1 - ln 2)` for achieving
load factor `1 - δ` in blocked cuckoo hashing (`main.tex:96, 157, 185, 204`). -/
noncomputable def cuckooBlockThreshold (δ : ℝ) : ℝ :=
  1 + Real.log (1 / δ) / (1 - Real.log 2)

/-- Formula for `cuckooBlockThreshold`. -/
theorem cuckooBlockThreshold_eq (δ : ℝ) :
    cuckooBlockThreshold δ = 1 + Real.log (1 / δ) / (1 - Real.log 2) := by
  rfl

end Papers.arxiv_1604_06067
