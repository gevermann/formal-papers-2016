module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös and Thomas Watson, "Communication
   Complexity of Set-Disjointness for All Probabilities", toc-v012a009, DOI:
   https://doi.org/10.4086/toc.2016.v012a009. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.toc_v012a009.Defs
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v012a009.DirectSumInfo

/-!
# Linear Lower Bound for Unrestricted Small Bounded-Error Complexity of Set-Disjointness

This module formalizes Section 4 of *Communication Complexity of Set-Disjointness for All
Probabilities* by Mika Göös and Thomas Watson (`toc-v012a009`, DOI:
`10.4086/toc.2016.v012a009`), proving **Theorem 1.3** (`USBP(DISJ_n) = Θ(n)`), including the
stronger lower bound under the unique-intersection promise (`UDISJ_n`) needed in Section 5,
as well as the Figure 1 motivating example `Π*` for NAND.

## Main definitions

* `Papers.toc_v012a009.GadgetU`, `GadgetV`, `GadgetEdge`: domains `{0, 1, 2}`, `{1, 2}`,
  and edge labels `{A, B, C}` for Figure 2.
* `Papers.toc_v012a009.gadgetG`, `composedF`: the non-equality gadget `G` and composed
  function `F = AND_n ∘ G^n`.
* `Papers.toc_v012a009.edgeDist`, `gadgetDist`: the edge distributions `Q_A, Q_B, Q_C` and
  single-coordinate embedding distributions `D_{i, u, v, z}`.
* `Papers.toc_v012a009.condTranscript`, `condTranscriptDist`: the transcript distribution
  `T(x, y)` conditioned on acceptance and its mixture `T(D)`.
* `Papers.toc_v012a009.PrivSolvesUDISJ`: private-coin `(α, β)`-correctness under the
  unique-intersection promise.
* `Papers.toc_v012a009.protocolPiStar`: the Figure 1 USBP protocol for NAND whose
  conditioned-on-acceptance transcript is constant.

## Main results

* `Papers.toc_v012a009.lemma_4_1`: direct-sum statistical-distance bound (`n * γ^2 / 6 ≤ depth`).
* `Papers.toc_v012a009.claim_4_2`: algebraic inequality
  `t01 - |t21 - t01| - |t02 - t01| ≤ t21 * t02 / t01`.
* `Papers.toc_v012a009.usbp_uniqueComposedF_lower`: `(n : ℝ) / 2400 ≤ P.depth` for any
  `(α, α/4)` private-coin protocol on the unique-zero promise of `F = AND_n ∘ G^n`.
* `Papers.toc_v012a009.usbp_udisj_lower`: `(m : ℝ) / 15000 ≤ P.depth` for any `(α, α/2)`
  private-coin protocol on `UDISJ_m`.
* `Papers.toc_v012a009.theorem_1_3`: `USBP(DISJ_n) = Θ(n)` for all `n`.
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Figure 1: Motivating protocol `Π*` for NAND -/

/-- The 2-bit private-coin protocol `Π*` for `NAND` (Figure 1, Section 4) with `α = 2⁻¹^k`:
Alice sends `1` on `x = 0` and with probability `2⁻¹^k` on `x = 1`; if Alice sent `1`, Bob
accepts on `y = 0` and with probability `2⁻¹^k` on `y = 1`. -/
def protocolPiStar (k : ℕ) : PrivateCoin k k Bool Bool Bool :=
  Protocol.alice
    (fun xr => if xr.1 = false then true else decide (xr.2 = fun _ => false))
    (Protocol.output false)
    (Protocol.bob
      (fun yr => if yr.1 = false then true else decide (yr.2 = fun _ => false))
      (Protocol.output false)
      (Protocol.output true))

/-- Depth of `protocolPiStar k` is `2`. -/
@[simp] theorem depth_protocolPiStar (k : ℕ) : (protocolPiStar k).depth = 2 := by
  simp [protocolPiStar]

/-- Acceptance probabilities of `protocolPiStar k` on all four inputs (Figure 1):
`(0, 0) ↦ 1`, `(0, 1) ↦ 2⁻ᵏ`, `(1, 0) ↦ 2⁻ᵏ`, `(1, 1) ↦ 2⁻²ᵏ`. -/
theorem privAcceptProb_protocolPiStar (k : ℕ) (x y : Bool) :
    privAcceptProb (protocolPiStar k) x y =
      (if x then (1 / 2 : ℝ) ^ k else 1) * (if y then (1 / 2 : ℝ) ^ k else 1) := by
  rw [privAcceptProb_eq_card]
  have hrun (r : BitString k × BitString k) :
      (protocolPiStar k).run (x, r.1) (y, r.2) = true ↔
        (x = false ∨ r.1 = fun _ => false) ∧ (y = false ∨ r.2 = fun _ => false) := by
    cases x <;> cases y <;> simp [protocolPiStar]
  let S₁ : Finset (BitString k) :=
    Finset.univ.filter fun r : BitString k => x = false ∨ r = fun _ => false
  let S₂ : Finset (BitString k) :=
    Finset.univ.filter fun r : BitString k => y = false ∨ r = fun _ => false
  have hfilter : (Finset.univ.filter fun r : BitString k × BitString k =>
      (protocolPiStar k).run (x, r.1) (y, r.2) = true) = S₁ ×ˢ S₂ := by
    ext ⟨r₁, r₂⟩
    simp [S₁, S₂, hrun]
  have hcard1 : (S₁.card : ℝ) / (2 : ℝ) ^ k = if x then (1 / 2 : ℝ) ^ k else 1 := by
    cases x
    · have : S₁ = Finset.univ := by ext r; simp [S₁]
      rw [this, Finset.card_univ, BitString.card]
      push_cast
      rw [div_self (by positivity)]
    · have : S₁ = {fun _ => false} := by ext r; simp [S₁]
      rw [this, Finset.card_singleton, Nat.cast_one, one_div, ← inv_pow, ← one_div]
      rfl
  have hcard2 : (S₂.card : ℝ) / (2 : ℝ) ^ k = if y then (1 / 2 : ℝ) ^ k else 1 := by
    cases y
    · have : S₂ = Finset.univ := by ext r; simp [S₂]
      rw [this, Finset.card_univ, BitString.card]
      push_cast
      rw [div_self (by positivity)]
    · have : S₂ = {fun _ => false} := by ext r; simp [S₂]
      rw [this, Finset.card_singleton, Nat.cast_one, one_div, ← inv_pow, ← one_div]
      rfl
  rw [hfilter, Finset.card_product, Nat.cast_mul, mul_div_mul_comm, hcard1, hcard2]

/-- `protocolPiStar k` has a unique accepting leaf (namely `"11"`), so conditioned on acceptance
its transcript is constant regardless of the input (Figure 1, Section 4). -/
theorem protocolPiStar_unique_accepting_leaf (k : ℕ) :
    ∀ τ₁ τ₂ : Fin (protocolPiStar k).leafCount,
      (protocolPiStar k).leafOutput τ₁ = true →
      (protocolPiStar k).leafOutput τ₂ = true → τ₁ = τ₂ := by
  intro τ₁ τ₂ h₁ h₂
  have hout (τ : Fin (protocolPiStar k).leafCount) :
      (protocolPiStar k).leafOutput τ = true → τ.val = 2 := by
    dsimp only [protocolPiStar]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) τ
    · rw [Protocol.leafOutput_alice_castAdd, Protocol.leafOutput_output]; simp
    · rw [Protocol.leafOutput_alice_natAdd, Fin.val_natAdd, Protocol.leafCount_output]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [Protocol.leafOutput_bob_castAdd, Protocol.leafOutput_output]; simp
      · intro _
        rw [Fin.val_natAdd, Protocol.leafCount_output]
        have := l.isLt; simp only [Protocol.leafCount_output] at this; omega
  exact Fin.ext ((hout τ₁ h₁).trans (hout τ₂ h₂).symm)

/-- For `k ≥ 1`, `protocolPiStar k` is a USBP `(2⁻ᵏ, 2⁻ᵏ/2)` protocol for `NAND`. -/
theorem protocolPiStar_solves_nand {k : ℕ} (hk : 1 ≤ k) :
    PrivSolvesGap (protocolPiStar k) ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ k / 2)
      (fun x y => !(x && y)) := by
  have hle1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := by
    simpa [one_div, inv_pow] using
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) : (1 / 2 : ℝ) ^ k ≤ 1)
  have hle2 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    simpa [one_div, inv_pow] using
      ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk).trans_eq (pow_one _))
  constructor <;> intro x y hf <;> rw [privAcceptProb_protocolPiStar]
  · cases x <;> cases y <;> simp at hf ⊢; linarith
  · cases x <;> cases y <;> simp at hf ⊢
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
    nlinarith

/-! ### Figure 2: The non-equality gadget `G` and composed function `F = AND_n ∘ G^n` -/

/-- Alice's single-gadget input alphabet `{0, 1, 2}` (Figure 2a). -/
inductive GadgetU
  | zero
  | one
  | two
  deriving DecidableEq

/-- Bob's single-gadget input alphabet `{1, 2}` (Figure 2a). -/
inductive GadgetV
  | one
  | two
  deriving DecidableEq

/-- The three edges `{A, B, C}` in Figure 2b indexing the distributions `Q_A, Q_B, Q_C`. -/
inductive GadgetEdge
  | A
  | B
  | C
  deriving DecidableEq

instance : Fintype GadgetU where
  elems := {.zero, .one, .two}
  complete := fun u => by cases u <;> simp

instance : Fintype GadgetV where
  elems := {.one, .two}
  complete := fun v => by cases v <;> simp

instance : Fintype GadgetEdge where
  elems := {.A, .B, .C}
  complete := fun e => by cases e <;> simp

instance : Nonempty GadgetU := ⟨.zero⟩
instance : Nonempty GadgetV := ⟨.one⟩
instance : Nonempty GadgetEdge := ⟨.A⟩

@[simp] theorem card_gadgetU : Fintype.card GadgetU = 3 := rfl
@[simp] theorem card_gadgetV : Fintype.card GadgetV = 2 := rfl
@[simp] theorem card_gadgetEdge : Fintype.card GadgetEdge = 3 := rfl

/-- The non-equality gadget `G : {0, 1, 2} × {1, 2} → {0, 1}` (Figure 2a):
`G(1, 1) = G(2, 2) = false`, all other entries `true`. -/
@[expose] def gadgetG : GadgetU → GadgetV → Bool
  | .one, .one => false
  | .two, .two => false
  | _, _ => true

/-- The composed function `F = AND_n ∘ G^n : {0, 1, 2}^n × {1, 2}^n → {0, 1}` (Section 4.1). -/
@[expose] def composedF (n : ℕ) (x : Fin n → GadgetU) (y : Fin n → GadgetV) : Bool :=
  decide (∀ i : Fin n, gadgetG (x i) (y i) = true)

/-- 2-bit disjointness encoding of Alice's gadget input (`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`). -/
@[expose] def encodeGadgetU : GadgetU → BitString 2
  | .zero => ![false, false]
  | .one => ![false, true]
  | .two => ![true, false]

/-- 2-bit disjointness encoding of Bob's gadget input (`1 ↦ 01`, `2 ↦ 10`). -/
@[expose] def encodeGadgetV : GadgetV → BitString 2
  | .one => ![false, true]
  | .two => ![true, false]

/-- Coordinatewise 2-bit encoding of `Fin n → GadgetU` into `BitString (2 * n)`. -/
@[expose] def encodeVecU {n : ℕ} (x : Fin n → GadgetU) : BitString (2 * n) :=
  fun idx =>
    let p := (finProdFinEquiv (m := n) (n := 2)).symm (idx.cast (Nat.mul_comm 2 n))
    encodeGadgetU (x p.1) p.2

/-- Coordinatewise 2-bit encoding of `Fin n → GadgetV` into `BitString (2 * n)`. -/
@[expose] def encodeVecV {n : ℕ} (y : Fin n → GadgetV) : BitString (2 * n) :=
  fun idx =>
    let p := (finProdFinEquiv (m := n) (n := 2)).symm (idx.cast (Nat.mul_comm 2 n))
    encodeGadgetV (y p.1) p.2

/-- On a single gadget, the number of intersecting bits in `encodeGadgetU u` and `encodeGadgetV v`
is `0` when `gadgetG u v = true` and `1` when `gadgetG u v = false`. -/
theorem card_inter_encodeGadget (u : GadgetU) (v : GadgetV) :
    (Finset.univ.filter fun b : Fin 2 =>
        encodeGadgetU u b = true ∧ encodeGadgetV v b = true).card =
      if gadgetG u v = false then 1 else 0 := by
  cases u <;> cases v <;> decide

/-- The number of intersecting coordinates of `encodeVecU x` and `encodeVecV y` equals the number
of failing gadget coordinates `i` where `gadgetG (x i) (y i) = false`. -/
theorem card_inter_encodeVec {n : ℕ} (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
    (Finset.univ.filter fun j : Fin (2 * n) =>
        encodeVecU x j = true ∧ encodeVecV y j = true).card =
      (Finset.univ.filter fun i : Fin n => gadgetG (x i) (y i) = false).card := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    (finProdFinEquiv (m := n) (n := 2)).trans (finCongr (Nat.mul_comm n 2))
  have he_symm (j : Fin (2 * n)) :
      e.symm j = (finProdFinEquiv (m := n) (n := 2)).symm (j.cast (Nat.mul_comm 2 n)) := rfl
  have hbij : (Finset.univ.filter fun j : Fin (2 * n) =>
        encodeVecU x j = true ∧ encodeVecV y j = true).card =
      (Finset.univ.filter fun p : Fin n × Fin 2 =>
        encodeGadgetU (x p.1) p.2 = true ∧ encodeGadgetV (y p.1) p.2 = true).card := by
    refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      dsimp only [encodeVecU, encodeVecV] at hj
      rwa [he_symm]
    · intro j₁ _ j₂ _ h
      exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp only [encodeVecU, encodeVecV]
      rw [← he_symm, e.symm_apply_apply]
      exact hp
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  exact card_inter_encodeGadget (x i) (y i)

/-- The 2-bit encoding reduces `composedF n` to `disjointness` on `2 * n` bits (Section 4.1). -/
theorem disjointness_encodeVec {n : ℕ} (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
    disjointness (encodeVecU x) (encodeVecV y) = composedF n x y := by
  have hcard := card_inter_encodeVec x y
  unfold disjointness composedF
  refine decide_eq_decide.mpr ?_
  have h1 : (∀ j : Fin (2 * n), (encodeVecU x j && encodeVecV y j) = false) ↔
      (Finset.univ.filter fun j : Fin (2 * n) =>
        encodeVecU x j = true ∧ encodeVecV y j = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j _
      have hj := h j
      cases h1 : encodeVecU x j <;> cases h2 : encodeVecV y j <;> simp [h1, h2] at hj ⊢
    · intro h j
      have hj := h (Finset.mem_univ j)
      cases h1 : encodeVecU x j <;> cases h2 : encodeVecV y j <;> simp [h1, h2] at hj ⊢
  have h2 : (∀ i : Fin n, gadgetG (x i) (y i) = true) ↔
      (Finset.univ.filter fun i : Fin n => gadgetG (x i) (y i) = false).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor <;> intro h i
    · intro _; have hi := h i; rw [hi]; decide
    · have hi := h (Finset.mem_univ i); cases hgi : gadgetG (x i) (y i) <;> simp [hgi] at hi ⊢
  rw [h1, h2, hcard]

/-- Private-coin `(α, β)`-correctness under the unique-zero promise of `composedF n`:
accepts all `1`-inputs with probability `≥ α`, and all inputs with a unique failing coordinate
with probability `≤ β`. -/
@[expose] def PrivSolvesUniqueComposedF {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool) (α β : ℝ) : Prop :=
  (∀ x y, composedF n x y = true → α ≤ privAcceptProb P x y) ∧
    (∀ x y, (Finset.univ.filter fun i : Fin n => gadgetG (x i) (y i) = false).card = 1 →
      privAcceptProb P x y ≤ β)

/-- Private-coin `(α, β)`-correctness under the unique-disjointness promise `UDISJ_m`:
accepts every disjoint pair (`|x ∩ y| = 0`) with probability `≥ α` and every uniquely intersecting
pair (`|x ∩ y| = 1`) with probability `≤ β`. -/
@[expose] def PrivSolvesUDISJ {m a b : ℕ}
    (P : PrivateCoin a b (BitString m) (BitString m) Bool) (α β : ℝ) : Prop :=
  (∀ x y, (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = 0 →
    α ≤ privAcceptProb P x y) ∧
  (∀ x y, (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = 1 →
    privAcceptProb P x y ≤ β)

/-- Any protocol solving full `disjointness` also solves the unique-disjointness promise. -/
theorem PrivSolvesGap.toUDISJ {m a b : ℕ} {P : PrivateCoin a b (BitString m) (BitString m) Bool}
    {α β : ℝ} (hP : PrivSolvesGap P α β disjointness) : PrivSolvesUDISJ P α β := by
  constructor <;> intro x y hcard
  · apply hP.1 x y
    simp only [disjointness, decide_eq_true_eq]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    intro i
    have hi := hcard (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  · apply hP.2 x y
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    have hne : (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, by simp [hi.1, hi.2]⟩

/-- AND-amplification preserves `PrivSolvesUniqueComposedF` with thresholds raised to the `k`-th
power. -/
theorem PrivSolvesUniqueComposedF.andAmplify {n a b : ℕ}
    {P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool} {α β : ℝ}
    (hP : PrivSolvesUniqueComposedF P α β) (hα : 0 ≤ α) (k : ℕ) :
    PrivSolvesUniqueComposedF (privAndAmplify P k) (α ^ k) (β ^ k) := by
  constructor <;> intro x y h
  · rw [privAcceptProb_privAndAmplify]
    exact pow_le_pow_left₀ hα (hP.1 x y h) k
  · rw [privAcceptProb_privAndAmplify]
    exact pow_le_pow_left₀ (privAcceptProb_nonneg P x y) (hP.2 x y h) k

/-- Pulling back a `UDISJ_{2n}` protocol along `(encodeVecU, encodeVecV)` yields a
`PrivSolvesUniqueComposedF` protocol of the same depth. -/
theorem PrivSolvesUDISJ.toUniqueComposedF {n a b : ℕ}
    {P : PrivateCoin a b (BitString (2 * n)) (BitString (2 * n)) Bool} {α β : ℝ}
    (hP : PrivSolvesUDISJ P α β) :
    PrivSolvesUniqueComposedF
      (P.comap (fun xr => (encodeVecU xr.1, xr.2)) (fun yr => (encodeVecV yr.1, yr.2))) α β := by
  have hprob (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
      privAcceptProb
        (P.comap (fun xr => (encodeVecU xr.1, xr.2)) (fun yr => (encodeVecV yr.1, yr.2))) x y =
        privAcceptProb P (encodeVecU x) (encodeVecV y) :=
    privAcceptProb_comap P encodeVecU encodeVecV x y
  constructor <;> intro x y h
  · rw [hprob]
    apply hP.1
    rw [card_inter_encodeVec, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [composedF, decide_eq_true_eq] at h
    rw [h i]; decide
  · rw [hprob]
    apply hP.2
    rw [card_inter_encodeVec]
    exact h

/-! ### Edge distributions `Q_A, Q_B, Q_C` and `D_{i, u, v, z}` -/

/-- The two endpoints of each edge `e ∈ {A, B, C}` in Figure 2b. -/
@[expose] def edgeEndpoints : GadgetEdge → Bool → GadgetU × GadgetV
  | .A, false => (.zero, .one)
  | .A, true => (.zero, .two)
  | .B, false => (.zero, .one)
  | .B, true => (.two, .one)
  | .C, false => (.zero, .two)
  | .C, true => (.one, .two)

/-- `edgeEndpoints e` is injective for every edge `e`. -/
theorem edgeEndpoints_injective (e : GadgetEdge) : Function.Injective (edgeEndpoints e) := by
  intro b₁ b₂ h
  cases e <;> cases b₁ <;> cases b₂ <;> simp [edgeEndpoints] at h ⊢

/-- Every endpoint of an edge is a `1`-input of `gadgetG`. -/
theorem gadgetG_edgeEndpoints (e : GadgetEdge) (b : Bool) :
    gadgetG (edgeEndpoints e b).1 (edgeEndpoints e b).2 = true := by
  cases e <;> cases b <;> rfl

/-- Alice-side marginal distribution of `Q_e` (each `Q_e` is a product distribution). -/
@[expose] noncomputable def edgeDistX : GadgetEdge → PMF GadgetU
  | .A => PMF.pure .zero
  | .B => (PMF.uniformOfFintype Bool).map fun b => if b then .two else .zero
  | .C => (PMF.uniformOfFintype Bool).map fun b => if b then .one else .zero

/-- Bob-side marginal distribution of `Q_e`. -/
@[expose] noncomputable def edgeDistY : GadgetEdge → PMF GadgetV
  | .A => PMF.uniformOfFintype GadgetV
  | .B => PMF.pure .one
  | .C => PMF.pure .two

/-- The edge distribution `Q_e` over `GadgetU × GadgetV` (Figure 2b): uniform over the two
endpoints of edge `e`. -/
@[expose] noncomputable def edgeDist (e : GadgetEdge) : PMF (GadgetU × GadgetV) :=
  (PMF.uniformOfFintype Bool).map (edgeEndpoints e)

/-- Each edge distribution `Q_e` factors as the product of `edgeDistX e` and `edgeDistY e`. -/
theorem edgeDist_eq_prod (e : GadgetEdge) (u : GadgetU) (v : GadgetV) :
    edgeDist e (u, v) = edgeDistX e u * edgeDistY e v := by
  cases e <;> cases u <;> cases v <;>
    simp [edgeDist, edgeDistX, edgeDistY, edgeEndpoints, PMF.map_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, PMF.pure_apply]

/-- Every pair in the support of `edgeDist e` is a `1`-input of `gadgetG`. -/
theorem gadgetG_of_mem_support_edgeDist {e : GadgetEdge} {uv : GadgetU × GadgetV}
    (h : uv ∈ (edgeDist e).support) : gadgetG uv.1 uv.2 = true := by
  rw [edgeDist, PMF.mem_support_map_iff] at h
  obtain ⟨b, -, rfl⟩ := h
  exact gadgetG_edgeEndpoints e b

/-- Alice-side marginal of `D_{i, u, v, z}`: coordinate `i` fixed to `u`, coordinates `j ≠ i`
drawn independently from `edgeDistX (z j)`. -/
@[expose] noncomputable def gadgetDistX {n : ℕ} (i : Fin n) (u : GadgetU)
    (z : Fin n → GadgetEdge) : PMF (Fin n → GadgetU) :=
  PMF.pi fun j => if j = i then PMF.pure u else edgeDistX (z j)

/-- Bob-side marginal of `D_{i, u, v, z}`: coordinate `i` fixed to `v`, coordinates `j ≠ i`
drawn independently from `edgeDistY (z j)`. -/
@[expose] noncomputable def gadgetDistY {n : ℕ} (i : Fin n) (v : GadgetV)
    (z : Fin n → GadgetEdge) : PMF (Fin n → GadgetV) :=
  PMF.pi fun j => if j = i then PMF.pure v else edgeDistY (z j)

/-- The distribution `D_{i, u, v, z}` over `(Fin n → GadgetU) × (Fin n → GadgetV)` (Section 4.1):
coordinate `i` is fixed to `(u, v)` and all coordinates `j ≠ i` are drawn independently from
`Q_{z_j}`. Note that `D_{i, u, v, z}` is independent of `z i` and is a product distribution. -/
@[expose] noncomputable def gadgetDist {n : ℕ} (i : Fin n) (u : GadgetU) (v : GadgetV)
    (z : Fin n → GadgetEdge) : PMF ((Fin n → GadgetU) × (Fin n → GadgetV)) :=
  (gadgetDistX i u z).bind fun x => (gadgetDistY i v z).map (x, ·)

/-- Pointwise formula for `gadgetDist i u v z`. -/
theorem gadgetDist_apply {n : ℕ} (i : Fin n) (u : GadgetU) (v : GadgetV)
    (z : Fin n → GadgetEdge) (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
    gadgetDist i u v z (x, y) = gadgetDistX i u z x * gadgetDistY i v z y := by
  simp only [gadgetDist, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hx'
    rw [Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hx'], mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- `gadgetDist i u v z` does not depend on coordinate `i` of `z`. -/
theorem gadgetDist_update {n : ℕ} (i : Fin n) (u : GadgetU) (v : GadgetV)
    (z : Fin n → GadgetEdge) (e : GadgetEdge) :
    gadgetDist i u v (Function.update z i e) = gadgetDist i u v z := by
  have hX : gadgetDistX i u (Function.update z i e) = gadgetDistX i u z := by
    unfold gadgetDistX
    congr 1; funext j
    by_cases hji : j = i <;> simp [hji]
  have hY : gadgetDistY i v (Function.update z i e) = gadgetDistY i v z := by
    unfold gadgetDistY
    congr 1; funext j
    by_cases hji : j = i <;> simp [hji]
  simp [gadgetDist, hX, hY]

/-- Every `(x, y)` in the support of `gadgetDist i u v z` has `(x i, y i) = (u, v)` and
`gadgetG (x j) (y j) = true` for all `j ≠ i`. -/
theorem mem_support_gadgetDist {n : ℕ} {i : Fin n} {u : GadgetU} {v : GadgetV}
    {z : Fin n → GadgetEdge} {x : Fin n → GadgetU} {y : Fin n → GadgetV}
    (h : (x, y) ∈ (gadgetDist i u v z).support) :
    x i = u ∧ y i = v ∧ ∀ j : Fin n, j ≠ i → gadgetG (x j) (y j) = true := by
  rw [PMF.mem_support_iff, gadgetDist_apply, mul_ne_zero_iff] at h
  have hXmem : x ∈ (gadgetDistX i u z).support := (PMF.mem_support_iff _ _).mpr h.1
  have hYmem : y ∈ (gadgetDistY i v z).support := (PMF.mem_support_iff _ _).mpr h.2
  have hX := (PMF.mem_support_pi_iff _ x).mp hXmem
  have hY := (PMF.mem_support_pi_iff _ y).mp hYmem
  refine ⟨?_, ?_, ?_⟩
  · simpa [PMF.mem_support_iff, PMF.pure_apply] using hX i
  · simpa [PMF.mem_support_iff, PMF.pure_apply] using hY i
  · intro j hji
    have hx := hX j
    have hy := hY j
    simp only [hji, ↓reduceIte, PMF.mem_support_iff] at hx hy
    have hpair : (x j, y j) ∈ (edgeDist (z j)).support := by
      rw [PMF.mem_support_iff, edgeDist_eq_prod]
      exact mul_ne_zero hx hy
    exact gadgetG_of_mem_support_edgeDist hpair

/-- If `gadgetG u v = true`, then `support (gadgetDist i u v z) ⊆ (composedF n)⁻¹(1)`. -/
theorem composedF_eq_true_of_mem_support_gadgetDist {n : ℕ} {i : Fin n} {u : GadgetU} {v : GadgetV}
    {z : Fin n → GadgetEdge} {x : Fin n → GadgetU} {y : Fin n → GadgetV}
    (huv : gadgetG u v = true) (h : (x, y) ∈ (gadgetDist i u v z).support) :
    composedF n x y = true := by
  obtain ⟨hxi, hyi, hother⟩ := mem_support_gadgetDist h
  simp only [composedF, decide_eq_true_eq]
  intro j
  by_cases hji : j = i
  · subst hji; rw [hxi, hyi]; exact huv
  · exact hother j hji

/-- If `gadgetG u v = false`, then every `(x, y)` in `support (gadgetDist i u v z)` has `i` as
its unique failing coordinate. -/
theorem card_fail_eq_one_of_mem_support_gadgetDist {n : ℕ} {i : Fin n} {u : GadgetU} {v : GadgetV}
    {z : Fin n → GadgetEdge} {x : Fin n → GadgetU} {y : Fin n → GadgetV}
    (huv : gadgetG u v = false) (h : (x, y) ∈ (gadgetDist i u v z).support) :
    (Finset.univ.filter fun j : Fin n => gadgetG (x j) (y j) = false).card = 1 := by
  obtain ⟨hxi, hyi, hother⟩ := mem_support_gadgetDist h
  have hset : (Finset.univ.filter fun j : Fin n => gadgetG (x j) (y j) = false) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      rw [hother j hji] at hj
      exact Bool.noConfusion hj
    · rintro rfl
      rw [hxi, hyi]; exact huv
  rw [hset, Finset.card_singleton]

/-- Joint distribution of `(X, Y)` given edge vector `z : Fin n → GadgetEdge`: independent across
coordinates `j` with `(X_j, Y_j) ~ Q_{z_j}` (Section 4.2). -/
@[expose] noncomputable def pairDist {n : ℕ} (z : Fin n → GadgetEdge) :
    PMF ((Fin n → GadgetU) × (Fin n → GadgetV)) :=
  (PMF.pi fun j => edgeDist (z j)).map fun w => (fun j => (w j).1, fun j => (w j).2)

/-- Pointwise product formula for `pairDist z`. -/
theorem pairDist_apply {n : ℕ} (z : Fin n → GadgetEdge)
    (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
    pairDist z (x, y) = ∏ j : Fin n, edgeDist (z j) (x j, y j) := by
  rw [pairDist, PMF.map_apply, tsum_eq_single (fun j => (x j, y j))]
  · simp [PMF.pi_apply]
  · intro w hw
    have hne : (x, y) ≠ (fun j => (w j).1, fun j => (w j).2) := by
      intro h
      apply hw
      funext j
      have h1 := congrFun (congrArg Prod.fst h) j
      have h2 := congrFun (congrArg Prod.snd h) j
      exact Prod.ext h1.symm h2.symm
    simp [hne]

/-- Pointwise formula for `gadgetDist` in terms of `edgeDist`. -/
theorem gadgetDist_apply_eq_prod {n : ℕ} (i : Fin n) (u : GadgetU) (v : GadgetV)
    (z : Fin n → GadgetEdge) (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
    gadgetDist i u v z (x, y) =
      (if x i = u ∧ y i = v then (1 : ℝ≥0∞) else 0) *
        ∏ j ∈ Finset.univ.erase i, edgeDist (z j) (x j, y j) := by
  rw [gadgetDist_apply, gadgetDistX, gadgetDistY, PMF.pi_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · by_cases hx : x i = u <;> by_cases hy : y i = v <;>
      simp [hx, hy, PMF.pure_apply]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [hji, ↓reduceIte]
    exact (edgeDist_eq_prod (z j) (x j) (y j)).symm

/-- Conditioning `pairDist z` on coordinate `i` recovers `gadgetDist`:
`pairDist z = (edgeDist (z i)).bind fun uv => gadgetDist i uv.1 uv.2 z`. -/
theorem pairDist_eq_bind_gadgetDist {n : ℕ} (z : Fin n → GadgetEdge) (i : Fin n) :
    pairDist z = (edgeDist (z i)).bind fun uv => gadgetDist i uv.1 uv.2 z := by
  ext ⟨x, y⟩
  rw [pairDist_apply, PMF.bind_apply, tsum_eq_single (x i, y i)]
  · rw [gadgetDist_apply_eq_prod]
    simp only [and_self, ↓reduceIte, one_mul]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  · intro uv huv
    rw [gadgetDist_apply_eq_prod]
    have hnot : ¬(x i = uv.1 ∧ y i = uv.2) := fun ⟨h1, h2⟩ =>
      huv (Prod.ext h1.symm h2.symm)
    simp [hnot]

/-! ### Transcript distributions `Π(x, y)` and conditioned-on-acceptance `T(x, y)` -/

/-- The distribution over leaves (transcripts) of a private-coin protocol `P` on input `(x, y)`. -/
@[expose] noncomputable def leafPMF {X Y : Type*} {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (x : X) (y : Y) : PMF (Fin P.leafCount) :=
  (PMF.uniformOfFintype (BitString a × BitString b)).map fun r => P.leaf (x, r.1) (y, r.2)

/-- The set of accepting leaves of a Boolean protocol `P`. -/
@[expose] def accLeaves {X Y : Type*} (P : Protocol X Y Bool) : Set (Fin P.leafCount) :=
  {τ | P.leafOutput τ = true}

/-- The measure of `accLeaves P` under `leafPMF P x y` equals `privAcceptProb P x y`. -/
theorem leafPMF_accLeaves_toReal {X Y : Type*} {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (x : X) (y : Y) :
    ((leafPMF P x y).toOuterMeasure (accLeaves P)).toReal = privAcceptProb P x y := by
  rw [leafPMF, PMF.toOuterMeasure_map_apply, privAcceptProb_eq_toOuterMeasure]
  congr 2
  ext r
  simp only [Set.mem_preimage, accLeaves, Set.mem_ofPred_eq, ← Protocol.run_eq_leafOutput_leaf]

/-- If `0 < privAcceptProb P x y`, there exists an accepting leaf in the support of
`leafPMF P x y`. -/
theorem exists_accLeaf_mem_support {X Y : Type*} {a b : ℕ} {P : PrivateCoin a b X Y Bool}
    {x : X} {y : Y} (hpos : 0 < privAcceptProb P x y) :
    ∃ τ ∈ accLeaves P, τ ∈ (leafPMF P x y).support := by
  by_contra h
  push Not at h
  have hzero : (leafPMF P x y).toOuterMeasure (accLeaves P) = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : τ ∈ accLeaves P
    · rw [Set.indicator_of_mem hτ, (PMF.apply_eq_zero_iff _ _).mpr (h τ hτ)]
    · rw [Set.indicator_of_notMem hτ]
  have h0 : privAcceptProb P x y = 0 := by
    rw [← leafPMF_accLeaves_toReal, hzero, ENNReal.toReal_zero]
  linarith

/-- The transcript distribution `T(x, y)` conditioned on acceptance, extended arbitrarily off
`1`-inputs via a total kernel (Section 4.1). -/
@[expose] noncomputable def condTranscriptTotal {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y)
    (xy : (Fin n → GadgetU) × (Fin n → GadgetV)) : PMF (Fin P.leafCount) :=
  if h : composedF n xy.1 xy.2 = true then
    (leafPMF P xy.1 xy.2).filter (accLeaves P) (exists_accLeaf_mem_support (hacc xy.1 xy.2 h))
  else
    PMF.pure ⟨0, P.leafCount_pos⟩

/-- The mixture distribution `T(D)` obtained by drawing `(x, y) ~ D` and outputting `T(x, y)`. -/
@[expose] noncomputable def condTranscriptDist {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y)
    (D : PMF ((Fin n → GadgetU) × (Fin n → GadgetV))) : PMF (Fin P.leafCount) :=
  D.bind (condTranscriptTotal P hacc)

/-- The unconditional transcript distribution `Π(D)` on input distribution `D`. -/
@[expose] noncomputable def uncondTranscriptDist {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (D : PMF ((Fin n → GadgetU) × (Fin n → GadgetV))) : PMF (Fin P.leafCount) :=
  D.bind fun xy => leafPMF P xy.1 xy.2

/-! ### Section 4.2: Proof of Lemma 4.1 -/

/-- Averaging any function over `z : Fin n → GadgetEdge` is invariant under replacing coordinate `i`
by a uniform `e : GadgetEdge`. -/
private theorem sum_edge_update {n : ℕ} (i : Fin n) (g : (Fin n → GadgetEdge) → ℝ) :
    ∑ z : Fin n → GadgetEdge, ∑ e : GadgetEdge, g (Function.update z i e) =
      3 * ∑ z : Fin n → GadgetEdge, g z := by
  classical
  have hswap : ∑ z : Fin n → GadgetEdge, ∑ e : GadgetEdge, g (Function.update z i e) =
      ∑ e : GadgetEdge, ∑ z : Fin n → GadgetEdge, g (Function.update z i e) := Finset.sum_comm
  rw [hswap]
  have hinner (e : GadgetEdge) :
      ∑ z : Fin n → GadgetEdge, g (Function.update z i e) =
        3 * ∑ z : Fin n → GadgetEdge with z i = e, g z := by
    have hsplit : ∑ z : Fin n → GadgetEdge, g (Function.update z i e) =
        ∑ e' : GadgetEdge, ∑ z : Fin n → GadgetEdge with z i = e', g (Function.update z i e) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin n → GadgetEdge => z i)
        (fun _ _ => Finset.mem_univ _)]
    rw [hsplit]
    have hfiber (e' : GadgetEdge) :
        (∑ z : Fin n → GadgetEdge with z i = e', g (Function.update z i e)) =
          ∑ z : Fin n → GadgetEdge with z i = e, g z := by
      refine Finset.sum_bij (fun z _ => Function.update z i e) ?_ ?_ ?_ ?_
      · intro z _; simp
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        funext j
        by_cases hji : j = i
        · subst hji; rw [hz₁, hz₂]
        · have hj := congrFun heq j
          simpa [Function.update, hji] using hj
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨Function.update z i e', by simp, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [hz]
        · simp [Function.update, hji]
      · intro _ _; rfl
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, card_gadgetEdge]
    norm_num
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (g := fun z : Fin n → GadgetEdge => z i)
    (fun _ _ => Finset.mem_univ _)]

/-- **Lemma 4.1** (Section 4.1 & 4.2): if `γ > 0` is such that for every coordinate `i` and edge
string `z`, at least one of the three edge statistical distances between `T(D_{i, u, v, z})` is at
least `γ`, then `n * γ^2 / 6 ≤ P.depth`. -/
theorem lemma_4_1 {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hdist : ∀ (i : Fin n) (z : Fin n → GadgetEdge),
      γ ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
            (condTranscriptDist P hacc (gadgetDist i .zero .two z)) ∨
      γ ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
            (condTranscriptDist P hacc (gadgetDist i .two .one z)) ∨
      γ ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .two z))
            (condTranscriptDist P hacc (gadgetDist i .one .two z))) :
    (n : ℝ) * γ ^ 2 / 6 ≤ P.depth := by
  classical
  -- Joint distribution over `(Z, (X, Y), T)`.
  let unifZ : PMF (Fin n → GadgetEdge) := PMF.uniformOfFintype (Fin n → GadgetEdge)
  let kernelZ (z : Fin n → GadgetEdge) :
      PMF (((Fin n → GadgetU) × (Fin n → GadgetV)) × Fin P.leafCount) :=
    (pairDist z).bind fun xy => (condTranscriptTotal P hacc xy).map (xy, ·)
  let joint : PMF ((Fin n → GadgetEdge) ×
      ((Fin n → GadgetU) × (Fin n → GadgetV)) × Fin P.leafCount) :=
    unifZ.bind fun z => (kernelZ z).map (z, ·)
  -- Upper bound: `I(X, Y; T | Z) ≤ H(T | Z) ≤ log₂(leafCount) ≤ depth`.
  have hupper : condMutualInfo (joint.map fun ω => (ω.1, ω.2.1, ω.2.2)) ≤ P.depth := by
    have h1 := condMutualInfo_le_conditionalEntropy_snd
      (joint.map fun ω => (ω.1, ω.2.1, ω.2.2))
    have h2 := conditionalEntropy_le_log_card
      ((joint.map fun ω => (ω.1, ω.2.1, ω.2.2)).map (Prod.map id Prod.snd))
    have h3 : Real.logb 2 (Fintype.card (Fin P.leafCount) : ℝ) ≤ P.depth := by
      rw [Fintype.card_fin]
      have hlc : (P.leafCount : ℝ) ≤ (2 : ℝ) ^ P.depth := by
        exact_mod_cast P.leafCount_le_two_pow_depth
      have hpos : (0 : ℝ) < P.leafCount := by exact_mod_cast P.leafCount_pos
      have hlog := Real.logb_le_logb_of_le one_lt_two hpos hlc
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    linarith
  -- Decompose `I(X, Y; T | Z)` by conditioning on `Z = z`.
  have hcond_eq := condMutualInfo_eq_sum_mutualInfo joint
    (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2)
  have hmargZ : joint.map Prod.fst = unifZ := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    have : (fun z : Fin n → GadgetEdge => (kernelZ z).map (Prod.fst ∘ (z, ·))) = PMF.pure := by
      funext z
      exact PMF.map_const (kernelZ z) z
    rw [this, PMF.bind_pure]
  have hcond_slice (z : Fin n → GadgetEdge) :
      (conditionalSnd (joint.map fun ω => (ω.1, ω)) z).map (fun ω => (ω.2.1, ω.2.2)) =
        kernelZ z := by
    have hsupp : z ∈ unifZ.support := by simp [unifZ, PMF.mem_support_iff]
    have hcs := conditionalSnd_bind_pair unifZ kernelZ z hsupp
    -- Compare `(conditionalSnd (joint.map (ω.1, ω)) z).map Prod.snd` with `conditionalSnd joint z`.
    have hmap_eq : (joint.map fun ω => (ω.1, ω)) =
        unifZ.bind fun z' => (kernelZ z').map fun p => (z', (z', p)) := by
      simp only [joint, PMF.map_bind, PMF.map_comp]
      rfl
    have hcs2 : conditionalSnd (joint.map fun ω => (ω.1, ω)) z =
        (kernelZ z).map (z, ·) := by
      rw [hmap_eq]
      have : (unifZ.bind fun z' => (kernelZ z').map fun p => (z', (z', p))) =
          unifZ.bind fun z' => ((kernelZ z').map (z', ·)).map (z', ·) := by
        refine congrArg unifZ.bind (funext fun z' => ?_)
        rw [PMF.map_comp]; rfl
      rw [this]
      exact conditionalSnd_bind_pair unifZ (fun z' => (kernelZ z').map (z', ·)) z hsupp
    rw [hcs2, PMF.map_comp]
    exact PMF.map_id _
  -- For each fixed `z`, apply direct sum `mutualInfo_pi_ge_sum` across coordinates `i : Fin n`.
  have hdirect (z : Fin n → GadgetEdge) :
      ∑ i : Fin n,
        dist (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z))
          (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)) ^ 2 / 2 ≤
        mutualInfo (kernelZ z) := by
    let W : (((Fin n → GadgetU) × (Fin n → GadgetV)) × Fin P.leafCount) →
        (Fin n → GadgetU × GadgetV) :=
      fun ω j => (ω.1.1 j, ω.1.2 j)
    have hWlaw : (kernelZ z).map W = PMF.pi fun j => edgeDist (z j) := by
      simp only [kernelZ, PMF.map_bind, PMF.map_comp]
      have hconst : (fun xy : (Fin n → GadgetU) × (Fin n → GadgetV) =>
          (condTranscriptTotal P hacc xy).map (W ∘ (xy, ·))) =
          fun xy => PMF.pure (fun j => (xy.1 j, xy.2 j)) := by
        funext xy
        exact PMF.map_const (condTranscriptTotal P hacc xy) (fun j => (xy.1 j, xy.2 j))
      rw [hconst]
      change (pairDist z).map (fun xy j => (xy.1 j, xy.2 j)) = PMF.pi fun j => edgeDist (z j)
      rw [pairDist, PMF.map_comp]
      exact PMF.map_id _
    have hsum_mi := mutualInfo_pi_ge_sum (kernelZ z) W Prod.snd (fun j => edgeDist (z j)) hWlaw
    have hreenc : mutualInfo ((kernelZ z).map fun ω => (W ω, ω.2)) = mutualInfo (kernelZ z) := by
      let e : ((Fin n → GadgetU) × (Fin n → GadgetV)) ≃ (Fin n → GadgetU × GadgetV) :=
        { toFun := fun xy j => (xy.1 j, xy.2 j)
          invFun := fun w => (fun j => (w j).1, fun j => (w j).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      have h1 : (kernelZ z).map (fun ω => (W ω, ω.2)) =
          (kernelZ z).map (fun ω => (e ω.1, ω.2)) := rfl
      have h2 : kernelZ z = (kernelZ z).map fun ω => (ω.1, ω.2) := (PMF.map_id _).symm
      rw [h1, mutualInfo_map]
      conv_rhs => rw [h2, mutualInfo_map]
      rw [entropy_map_eq_of_comp (kernelZ z) (F := Prod.fst) (G := fun ω => e ω.1)
            (e := e) e.injective (fun _ _ => rfl),
          entropy_map_eq_of_comp (kernelZ z) (F := fun ω => (ω.1, ω.2))
            (G := fun ω => (e ω.1, ω.2))
            (e := Prod.map e id) (e.injective.prodMap Function.injective_id) (fun _ _ => rfl)]
    rw [hreenc] at hsum_mi
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum_mi
    -- Identify `(W ω i, T ω)` under `kernelZ z` as a binary channel on `edgeEndpoints`.
    have hmarg_i : (kernelZ z).map (fun ω => (W ω i, ω.2)) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) b).1 (edgeEndpoints (z i) b).2 z)).map
              (edgeEndpoints (z i) b, ·) := by
      have hstep1 : (kernelZ z).map (fun ω => (W ω i, ω.2)) =
          (pairDist z).bind fun xy =>
            (condTranscriptTotal P hacc xy).map ((xy.1 i, xy.2 i), ·) := by
        simp only [kernelZ, PMF.map_bind, PMF.map_comp]
        rfl
      rw [hstep1, pairDist_eq_bind_gadgetDist z i, PMF.bind_bind, edgeDist, PMF.bind_map]
      refine congrArg (PMF.uniformOfFintype Bool).bind (funext fun b => ?_)
      simp only [condTranscriptDist, PMF.map_bind]
      ext p
      simp only [PMF.bind_apply]
      refine tsum_congr fun xy => ?_
      by_cases hxy :
          xy ∈ (gadgetDist i (edgeEndpoints (z i) b).1 (edgeEndpoints (z i) b).2 z).support
      · obtain ⟨hxi, hyi, -⟩ := mem_support_gadgetDist hxy
        dsimp only
        rw [hxi, hyi]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hxy, zero_mul, zero_mul]
    let P₀ := condTranscriptDist P hacc
      (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z)
    let P₁ := condTranscriptDist P hacc
      (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)
    let binDist : PMF (Bool × Fin P.leafCount) :=
      (PMF.uniformOfFintype Bool).bind fun b => (if b then P₁ else P₀).map (b, ·)
    have hbin_eq : (kernelZ z).map (fun ω => (W ω i, ω.2)) =
        binDist.map (fun p => (edgeEndpoints (z i) p.1, p.2)) := by
      rw [hmarg_i]
      simp only [binDist, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.uniformOfFintype Bool).bind (funext fun b => ?_)
      cases b <;> rfl
    have hmi_eq : mutualInfo ((kernelZ z).map fun ω => (W ω i, ω.2)) = mutualInfo binDist := by
      rw [hbin_eq]
      have hcongr := mutualInfo_map_congr binDist (A := Prod.snd)
        (T := Prod.fst) (T' := fun p => edgeEndpoints (z i) p.1)
        (edgeEndpoints_injective (z i)) (fun _ _ => rfl)
      have hsw1 : (binDist.map fun p => (edgeEndpoints (z i) p.1, p.2)) =
          (binDist.map fun p => (p.2, edgeEndpoints (z i) p.1)).map Prod.swap := by
        rw [PMF.map_comp]; rfl
      have hsw2 : binDist = (binDist.map fun p => (p.2, p.1)).map Prod.swap := by
        rw [PMF.map_comp]; exact (PMF.map_id _).symm
      rw [hsw1, mutualInfo_map_swap, hcongr, ← mutualInfo_map_swap, ← hsw2]
    rw [hmi_eq]
    exact dist_sq_div_two_le_mutualInfo_bool P₀ P₁
  -- Average `hdirect z` over uniform `z : Fin n → GadgetEdge` and apply `sum_edge_update`.
  have hcardZ : (Fintype.card (Fin n → GadgetEdge) : ℝ) = 3 ^ n := by
    simp
  have hcardZ_pos : (0 : ℝ) < 3 ^ n := by positivity
  have hunif_toReal (z : Fin n → GadgetEdge) : (unifZ z).toReal = (3 ^ n : ℝ)⁻¹ := by
    simp [unifZ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hlower : (n : ℝ) * γ ^ 2 / 6 ≤ condMutualInfo (joint.map fun ω => (ω.1, ω.2.1, ω.2.2)) := by
    rw [hcond_eq, hmargZ]
    simp_rw [hcond_slice, hunif_toReal]
    rw [← Finset.mul_sum]
    have h1 : (3 ^ n : ℝ)⁻¹ * ∑ z : Fin n → GadgetEdge, ∑ i : Fin n,
        dist (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z))
          (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)) ^ 2 / 2 ≤
        (3 ^ n : ℝ)⁻¹ * ∑ z : Fin n → GadgetEdge, mutualInfo (kernelZ z) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hdirect z) (by positivity)
    refine le_trans ?_ h1
    rw [Finset.sum_comm]
    have hcoord (i : Fin n) :
        3 ^ n * (γ ^ 2 / 6) ≤ ∑ z : Fin n → GadgetEdge,
          dist (condTranscriptDist P hacc
              (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z))
            (condTranscriptDist P hacc
              (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)) ^ 2 /
            2 := by
      let g : (Fin n → GadgetEdge) → ℝ := fun z =>
        dist (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z))
          (condTranscriptDist P hacc
            (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)) ^ 2 / 2
      have hupd := sum_edge_update i g
      have hge_each (z : Fin n → GadgetEdge) :
          γ ^ 2 / 2 ≤ ∑ e : GadgetEdge, g (Function.update z i e) := by
        have hsum3 : ∑ e : GadgetEdge, g (Function.update z i e) =
            g (Function.update z i .A) + g (Function.update z i .B) +
              g (Function.update z i .C) := by
          have : (Finset.univ : Finset GadgetEdge) = {.A, .B, .C} := rfl
          rw [this]
          simp [add_assoc]
        rw [hsum3]
        simp only [g, Function.update_self, edgeEndpoints, gadgetDist_update]
        rcases hdist i z with hA | hB | hC
        · have hsq : γ ^ 2 ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .zero .two z)) ^ 2 :=
            pow_le_pow_left₀ hγ hA 2
          nlinarith [sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .two .one z))),
            sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .two z))
              (condTranscriptDist P hacc (gadgetDist i .one .two z)))]
        · have hsq : γ ^ 2 ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .two .one z)) ^ 2 :=
            pow_le_pow_left₀ hγ hB 2
          nlinarith [sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .zero .two z))),
            sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .two z))
              (condTranscriptDist P hacc (gadgetDist i .one .two z)))]
        · have hsq : γ ^ 2 ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .two z))
              (condTranscriptDist P hacc (gadgetDist i .one .two z)) ^ 2 :=
            pow_le_pow_left₀ hγ hC 2
          nlinarith [sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .zero .two z))),
            sq_nonneg (dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
              (condTranscriptDist P hacc (gadgetDist i .two .one z)))]
      have htot : (3 : ℝ) ^ n * (γ ^ 2 / 2) ≤
          ∑ z : Fin n → GadgetEdge, ∑ e : GadgetEdge, g (Function.update z i e) := by
        calc (3 : ℝ) ^ n * (γ ^ 2 / 2)
            = ∑ _z : Fin n → GadgetEdge, (γ ^ 2 / 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardZ]
          _ ≤ _ := Finset.sum_le_sum fun z _ => hge_each z
      linarith
    have hsum_all : (n : ℝ) * (3 ^ n * (γ ^ 2 / 6)) ≤
        ∑ i : Fin n, ∑ z : Fin n → GadgetEdge,
          dist (condTranscriptDist P hacc
              (gadgetDist i (edgeEndpoints (z i) false).1 (edgeEndpoints (z i) false).2 z))
            (condTranscriptDist P hacc
              (gadgetDist i (edgeEndpoints (z i) true).1 (edgeEndpoints (z i) true).2 z)) ^ 2 /
            2 := by
      calc (n : ℝ) * (3 ^ n * (γ ^ 2 / 6))
          = ∑ _i : Fin n, (3 ^ n * (γ ^ 2 / 6)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hcoord i
    calc (n : ℝ) * γ ^ 2 / 6
        = (3 ^ n : ℝ)⁻¹ * ((n : ℝ) * (3 ^ n * (γ ^ 2 / 6))) := by
          field_simp [hcardZ_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_all (by positivity)
  linarith

/-! ### Section 4.1: Claim 4.2, Rectangular Factorization, and Theorem 1.3 -/

/-- **Claim 4.2** (Section 4.1): for any nonnegative reals `t01, t21, t02` (with `0 / 0 = 0`),
`t01 - |t21 - t01| - |t02 - t01| ≤ t21 * t02 / t01`. -/
theorem claim_4_2 {t01 t21 t02 : ℝ} (h01 : 0 ≤ t01) (h21 : 0 ≤ t21) (h02 : 0 ≤ t02) :
    t01 - |t21 - t01| - |t02 - t01| ≤ t21 * t02 / t01 := by
  rcases h01.eq_or_lt with rfl | hpos
  · simp only [div_zero, sub_zero]
    linarith [abs_nonneg t21, abs_nonneg t02]
  · rw [le_div_iff₀ hpos]
    rcases le_total t01 t21 with h1 | h1 <;> rcases le_total t01 t02 with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; nlinarith

/-- Rectangular factorization of unconditional leaf probability under `D_{i, u, v, z}`:
`π_{u v}(τ) = α_u(τ) * β_v(τ)` where `α_u(τ)` depends only on `u` and `β_v(τ)` only on `v`. -/
private theorem uncondTranscriptDist_gadgetDist_eq_mul {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (i : Fin n) (u : GadgetU) (v : GadgetV) (z : Fin n → GadgetEdge) (τ : Fin P.leafCount) :
    (uncondTranscriptDist P (gadgetDist i u v z) τ).toReal =
      (((gadgetDistX i u z).bind fun x =>
          (PMF.uniformOfFintype (BitString a)).map (x, ·)).toOuterMeasure (P.leafAlice τ)).toReal *
      (((gadgetDistY i v z).bind fun y =>
          (PMF.uniformOfFintype (BitString b)).map (y, ·)).toOuterMeasure
        (P.leafBob τ)).toReal := by
  classical
  let μA : PMF ((Fin n → GadgetU) × BitString a) :=
    (gadgetDistX i u z).bind fun x => (PMF.uniformOfFintype (BitString a)).map (x, ·)
  let μB : PMF ((Fin n → GadgetV) × BitString b) :=
    (gadgetDistY i v z).bind fun y => (PMF.uniformOfFintype (BitString b)).map (y, ·)
  have hA (xr : (Fin n → GadgetU) × BitString a) :
      μA xr = gadgetDistX i u z xr.1 * PMF.uniformOfFintype (BitString a) xr.2 := by
    simp only [μA, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single xr.1]
    · rw [Finset.sum_eq_single xr.2]
      · simp
      · intro r' _ hr'
        have : xr ≠ (xr.1, r') := fun h => hr' (congrArg Prod.snd h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ xr.2) h
    · intro x' _ hx'
      rw [Finset.sum_eq_zero fun r' _ => by
        have : xr ≠ (x', r') := fun h => hx' (congrArg Prod.fst h).symm
        simp [this], mul_zero]
    · intro h; exact absurd (Finset.mem_univ xr.1) h
  have hB (yr : (Fin n → GadgetV) × BitString b) :
      μB yr = gadgetDistY i v z yr.1 * PMF.uniformOfFintype (BitString b) yr.2 := by
    simp only [μB, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single yr.1]
    · rw [Finset.sum_eq_single yr.2]
      · simp
      · intro r' _ hr'
        have : yr ≠ (yr.1, r') := fun h => hr' (congrArg Prod.snd h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ yr.2) h
    · intro y' _ hy'
      rw [Finset.sum_eq_zero fun r' _ => by
        have : yr ≠ (y', r') := fun h => hy' (congrArg Prod.fst h).symm
        simp [this], mul_zero]
    · intro h; exact absurd (Finset.mem_univ yr.1) h
  have hleaf (x : Fin n → GadgetU) (y : Fin n → GadgetV) :
      (leafPMF P x y τ).toReal =
        (∑ r₁ : BitString a, if (x, r₁) ∈ P.leafAlice τ then
          (PMF.uniformOfFintype (BitString a) r₁).toReal else 0) *
        (∑ r₂ : BitString b, if (y, r₂) ∈ P.leafBob τ then
          (PMF.uniformOfFintype (BitString b) r₂).toReal else 0) := by
    rw [leafPMF, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun _ _ => by split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    have hiff : τ = P.leaf (x, r₁) (y, r₂) ↔ (x, r₁) ∈ P.leafAlice τ ∧ (y, r₂) ∈ P.leafBob τ := by
      rw [eq_comm, Protocol.leaf_eq_iff]
    have hunif : (PMF.uniformOfFintype (BitString a × BitString b) (r₁, r₂)).toReal =
        (PMF.uniformOfFintype (BitString a) r₁).toReal *
          (PMF.uniformOfFintype (BitString b) r₂).toReal := by
      simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv, ENNReal.toReal_mul]
      ring
    by_cases h1 : (x, r₁) ∈ P.leafAlice τ <;> by_cases h2 : (y, r₂) ∈ P.leafBob τ
    · have ht : τ = P.leaf (x, r₁) (y, r₂) := hiff.mpr ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
      simp only [ht, ↓reduceIte]
      exact hunif
    · have hf : ¬τ = P.leaf (x, r₁) (y, r₂) := fun h => h2 (hiff.mp h).2
      simp [h1, h2, hf]
    · have hf : ¬τ = P.leaf (x, r₁) (y, r₂) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, hf]
    · have hf : ¬τ = P.leaf (x, r₁) (y, r₂) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, hf]
  rw [uncondTranscriptDist, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum
      (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, Fintype.sum_prod_type, gadgetDist_apply, ENNReal.toReal_mul, hleaf]
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsumA : (∑ x : Fin n → GadgetU, ∑ r₁ : BitString a,
      if (x, r₁) ∈ P.leafAlice τ then (μA (x, r₁)).toReal else 0) =
      ∑ x : Fin n → GadgetU, (gadgetDistX i u z x).toReal *
        ∑ r₁ : BitString a, if (x, r₁) ∈ P.leafAlice τ then
          (PMF.uniformOfFintype (BitString a) r₁).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [hA (x, r₁), ENNReal.toReal_mul]
    split_ifs <;> ring
  have hsumB : (∑ y : Fin n → GadgetV, ∑ r₂ : BitString b,
      if (y, r₂) ∈ P.leafBob τ then (μB (y, r₂)).toReal else 0) =
      ∑ y : Fin n → GadgetV, (gadgetDistY i v z y).toReal *
        ∑ r₂ : BitString b, if (y, r₂) ∈ P.leafBob τ then
          (PMF.uniformOfFintype (BitString b) r₂).toReal else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [hB (y, r₂), ENNReal.toReal_mul]
    split_ifs <;> ring
  change _ = (∑ x : Fin n → GadgetU, ∑ r₁ : BitString a,
      if (x, r₁) ∈ P.leafAlice τ then (μA (x, r₁)).toReal else 0) *
    (∑ y : Fin n → GadgetV, ∑ r₂ : BitString b,
      if (y, r₂) ∈ P.leafBob τ then (μB (y, r₂)).toReal else 0)
  rw [hsumA, hsumB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The rectangular identity `π_{u₁ v₁}(τ) * π_{u₀ v₀}(τ) = π_{u₁ v₀}(τ) * π_{u₀ v₁}(τ)`. -/
theorem rect_identity_gadgetDist {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (i : Fin n) (u₀ u₁ : GadgetU) (v₀ v₁ : GadgetV) (z : Fin n → GadgetEdge)
    (τ : Fin P.leafCount) :
    (uncondTranscriptDist P (gadgetDist i u₁ v₁ z) τ).toReal *
        (uncondTranscriptDist P (gadgetDist i u₀ v₀ z) τ).toReal =
      (uncondTranscriptDist P (gadgetDist i u₁ v₀ z) τ).toReal *
        (uncondTranscriptDist P (gadgetDist i u₀ v₁ z) τ).toReal := by
  simp only [uncondTranscriptDist_gadgetDist_eq_mul]
  ring

/-- On any `1`-input gadget `(u, v)` and accepting leaf `τ`, `α * t_{u v}(τ) ≤ π_{u v}(τ)`. -/
private theorem alpha_mul_cond_le_uncond {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    {α : ℝ} (hα : 0 < α)
    (h1 : ∀ x y, composedF n x y = true → α ≤ privAcceptProb P x y)
    {i : Fin n} {u : GadgetU} {v : GadgetV} (huv : gadgetG u v = true)
    (z : Fin n → GadgetEdge) {τ : Fin P.leafCount} (hτ : P.leafOutput τ = true) :
    let hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y :=
      fun x y h => hα.trans_le (h1 x y h)
    α * (condTranscriptDist P hacc (gadgetDist i u v z) τ).toReal ≤
      (uncondTranscriptDist P (gadgetDist i u v z) τ).toReal := by
  intro hacc
  rw [condTranscriptDist, uncondTranscriptDist, PMF.bind_apply, PMF.bind_apply, tsum_fintype,
    tsum_fintype,
    ENNReal.toReal_sum
      (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_sum
      (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun xy _ => ?_
  by_cases hsupp : xy ∈ (gadgetDist i u v z).support
  · have hF : composedF n xy.1 xy.2 = true :=
      composedF_eq_true_of_mem_support_gadgetDist huv hsupp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hct : (condTranscriptTotal P hacc xy τ).toReal =
        (leafPMF P xy.1 xy.2 τ).toReal / privAcceptProb P xy.1 xy.2 := by
      simp only [condTranscriptTotal, hF, ↓reduceDIte, PMF.filter_apply_toReal,
        leafPMF_accLeaves_toReal]
      simp [accLeaves, hτ]
    rw [hct]
    have hpos : 0 < privAcceptProb P xy.1 xy.2 := hacc xy.1 xy.2 hF
    have hge : α ≤ privAcceptProb P xy.1 xy.2 := h1 xy.1 xy.2 hF
    have hmul : α * ((leafPMF P xy.1 xy.2 τ).toReal / privAcceptProb P xy.1 xy.2) ≤
        (leafPMF P xy.1 xy.2 τ).toReal := by
      rw [mul_div_assoc', div_le_iff₀ hpos]
      exact (mul_le_mul_of_nonneg_right hge ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    calc α * ((gadgetDist i u v z xy).toReal *
          ((leafPMF P xy.1 xy.2 τ).toReal / privAcceptProb P xy.1 xy.2))
        = (gadgetDist i u v z xy).toReal *
          (α * ((leafPMF P xy.1 xy.2 τ).toReal / privAcceptProb P xy.1 xy.2)) := by ring
      _ ≤ (gadgetDist i u v z xy).toReal * (leafPMF P xy.1 xy.2 τ).toReal :=
          mul_le_mul_of_nonneg_left hmul ENNReal.toReal_nonneg
  · have h0 : gadgetDist i u v z xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
    simp [h0]

/-- Sum of `π_{u v}(τ)` over all accepting leaves `τ` equals the expected acceptance probability
under `D_{i, u, v, z}`. -/
private theorem sum_acc_uncond_eq_expected_accept {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    (i : Fin n) (u : GadgetU) (v : GadgetV) (z : Fin n → GadgetEdge) :
    ∑ τ : Fin P.leafCount with P.leafOutput τ = true,
      (uncondTranscriptDist P (gadgetDist i u v z) τ).toReal =
    ∑ xy : (Fin n → GadgetU) × (Fin n → GadgetV),
      (gadgetDist i u v z xy).toReal * privAcceptProb P xy.1 xy.2 := by
  have hpoint (τ : Fin P.leafCount) :
      (uncondTranscriptDist P (gadgetDist i u v z) τ).toReal =
        ∑ xy, (gadgetDist i u v z xy).toReal * (leafPMF P xy.1 xy.2 τ).toReal := by
    rw [uncondTranscriptDist, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp_rw [ENNReal.toReal_mul]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← leafPMF_accLeaves_toReal, PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : P.leafOutput τ = true <;> simp [accLeaves, hτ]

/-- Unified single-gadget contradiction for either the AB instance `(0,1)-(2,1)-(0,2)-(2,2)` or the
AC instance `(0,2)-(1,2)-(0,1)-(1,1)` (Section 4.1). -/
private theorem single_gadget_contradiction {n a b : ℕ}
    (P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool)
    {α : ℝ} (hα : 0 < α)
    (hP : PrivSolvesUniqueComposedF P α (α / 4))
    (i : Fin n) (z : Fin n → GadgetEdge)
    (u₀ u₁ : GadgetU) (v₀ v₁ : GadgetV)
    (hg00 : gadgetG u₀ v₀ = true) (hg10 : gadgetG u₁ v₀ = true)
    (hg11 : gadgetG u₁ v₁ = false)
    (S : Finset (Fin P.leafCount))
    (hS_acc : ∀ τ ∈ S, P.leafOutput τ = true)
    (hS_ratio : ∀ τ ∈ S,
      (uncondTranscriptDist P (gadgetDist i u₀ v₀ z) τ).toReal /
        (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
          (gadgetDist i u₀ v₀ z) τ).toReal ≤
      (uncondTranscriptDist P (gadgetDist i u₀ v₁ z) τ).toReal /
        (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
          (gadgetDist i u₀ v₁ z) τ).toReal)
    (hS_mass : (1 - (1 / 20 : ℝ)) / 2 ≤
      ∑ τ ∈ S, (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
        (gadgetDist i u₀ v₀ z) τ).toReal)
    (hd1 : dist (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
        (gadgetDist i u₀ v₀ z))
      (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
        (gadgetDist i u₁ v₀ z)) < 1 / 20)
    (hd2 : dist (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
        (gadgetDist i u₀ v₀ z))
      (condTranscriptDist P (fun x y h => hα.trans_le (hP.1 x y h))
        (gadgetDist i u₀ v₁ z)) < 1 / 20) : False := by
  let hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y :=
    fun x y h => hα.trans_le (hP.1 x y h)
  let π00 (τ : Fin P.leafCount) := (uncondTranscriptDist P (gadgetDist i u₀ v₀ z) τ).toReal
  let π10 (τ : Fin P.leafCount) := (uncondTranscriptDist P (gadgetDist i u₁ v₀ z) τ).toReal
  let π01 (τ : Fin P.leafCount) := (uncondTranscriptDist P (gadgetDist i u₀ v₁ z) τ).toReal
  let π11 (τ : Fin P.leafCount) := (uncondTranscriptDist P (gadgetDist i u₁ v₁ z) τ).toReal
  let t00 (τ : Fin P.leafCount) := (condTranscriptDist P hacc (gadgetDist i u₀ v₀ z) τ).toReal
  let t10 (τ : Fin P.leafCount) := (condTranscriptDist P hacc (gadgetDist i u₁ v₀ z) τ).toReal
  let t01 (τ : Fin P.leafCount) := (condTranscriptDist P hacc (gadgetDist i u₀ v₁ z) τ).toReal
  -- Pointwise lower bound on `π11 τ` for every `τ ∈ S`.
  have hpt (τ : Fin P.leafCount) (hτ : τ ∈ S) :
      α * (t00 τ - |t10 τ - t00 τ| - |t01 τ - t00 τ|) ≤ π11 τ := by
    have hτ_acc : P.leafOutput τ = true := hS_acc τ hτ
    have ht00_nn : 0 ≤ t00 τ := ENNReal.toReal_nonneg
    have ht10_nn : 0 ≤ t10 τ := ENNReal.toReal_nonneg
    have ht01_nn : 0 ≤ t01 τ := ENNReal.toReal_nonneg
    have hπ11_nn : 0 ≤ π11 τ := ENNReal.toReal_nonneg
    by_cases h0 : t00 τ = 0 ∨ t10 τ = 0 ∨ t01 τ = 0
    · have hnonpos : t00 τ - |t10 τ - t00 τ| - |t01 τ - t00 τ| ≤ 0 := by
        rcases h0 with h | h | h
        · rw [h]; linarith [abs_nonneg (t10 τ - 0), abs_nonneg (t01 τ - 0)]
        · rw [h, zero_sub, abs_neg, abs_of_nonneg ht00_nn]
          linarith [abs_nonneg (t01 τ - t00 τ)]
        · rw [h, zero_sub, abs_neg, abs_of_nonneg ht00_nn]
          linarith [abs_nonneg (t10 τ - t00 τ)]
      nlinarith
    · push Not at h0
      obtain ⟨ht00_ne, ht10_ne, ht01_ne⟩ := h0
      have ht00_pos : 0 < t00 τ := ht00_nn.lt_of_ne' ht00_ne
      have ht10_pos : 0 < t10 τ := ht10_nn.lt_of_ne' ht10_ne
      have ht01_pos : 0 < t01 τ := ht01_nn.lt_of_ne' ht01_ne
      have hge00 : α * t00 τ ≤ π00 τ := alpha_mul_cond_le_uncond P hα hP.1 hg00 z hτ_acc
      have hge10 : α * t10 τ ≤ π10 τ := alpha_mul_cond_le_uncond P hα hP.1 hg10 z hτ_acc
      have hπ00_pos : 0 < π00 τ := by nlinarith
      have hrect : π11 τ * π00 τ = π10 τ * π01 τ :=
        rect_identity_gadgetDist P i u₀ u₁ v₀ v₁ z τ
      have hπ11_eq : π11 τ = (π10 τ / t10 τ) * ((π01 τ / t01 τ) / (π00 τ / t00 τ)) *
          (t10 τ * t01 τ / t00 τ) := by
        have hπ00_ne : π00 τ ≠ 0 := hπ00_pos.ne'
        have hdiv : π11 τ = π10 τ * π01 τ / π00 τ := eq_div_of_mul_eq hπ00_ne hrect
        rw [hdiv]
        field_simp [ht00_pos.ne', ht10_pos.ne', ht01_pos.ne', hπ00_ne]
      have hrat1 : α ≤ π10 τ / t10 τ := (le_div_iff₀ ht10_pos).mpr hge10
      have hrat2 : 1 ≤ (π01 τ / t01 τ) / (π00 τ / t00 τ) := by
        rw [one_le_div (div_pos hπ00_pos ht00_pos)]
        exact hS_ratio τ hτ
      have hprod_ge : α ≤ (π10 τ / t10 τ) * ((π01 τ / t01 τ) / (π00 τ / t00 τ)) := by
        nlinarith
      have hfrac_nn : 0 ≤ t10 τ * t01 τ / t00 τ := by positivity
      have hclaim := claim_4_2 ht00_nn ht10_nn ht01_nn
      rw [hπ11_eq]
      calc α * (t00 τ - |t10 τ - t00 τ| - |t01 τ - t00 τ|)
          ≤ α * (t10 τ * t01 τ / t00 τ) := mul_le_mul_of_nonneg_left hclaim hα.le
        _ ≤ (π10 τ / t10 τ) * ((π01 τ / t01 τ) / (π00 τ / t00 τ)) *
              (t10 τ * t01 τ / t00 τ) := mul_le_mul_of_nonneg_right hprod_ge hfrac_nn
  -- Sum over `τ ∈ S`.
  have hsum_abs1 : ∑ τ ∈ S, |t10 τ - t00 τ| < 2 * (1 / 20 : ℝ) := by
    calc ∑ τ ∈ S, |t10 τ - t00 τ|
        ≤ ∑ τ : Fin P.leafCount, |t00 τ - t10 τ| := by
          refine (Finset.sum_le_sum fun τ _ => by rw [abs_sub_comm]).trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun τ => abs_nonneg _
      _ = 2 * dist (condTranscriptDist P hacc (gadgetDist i u₀ v₀ z))
            (condTranscriptDist P hacc (gadgetDist i u₁ v₀ z)) := by
          rw [dist_eq]; ring
      _ < 2 * (1 / 20) := by linarith
  have hsum_abs2 : ∑ τ ∈ S, |t01 τ - t00 τ| < 2 * (1 / 20 : ℝ) := by
    calc ∑ τ ∈ S, |t01 τ - t00 τ|
        ≤ ∑ τ : Fin P.leafCount, |t00 τ - t01 τ| := by
          refine (Finset.sum_le_sum fun τ _ => by rw [abs_sub_comm]).trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun τ => abs_nonneg _
      _ = 2 * dist (condTranscriptDist P hacc (gadgetDist i u₀ v₀ z))
            (condTranscriptDist P hacc (gadgetDist i u₀ v₁ z)) := by
          rw [dist_eq]; ring
      _ < 2 * (1 / 20) := by linarith
  have hsum_lower : α / 4 < ∑ τ ∈ S, π11 τ := by
    have h1 : α * ((∑ τ ∈ S, t00 τ) - (∑ τ ∈ S, |t10 τ - t00 τ|) - (∑ τ ∈ S, |t01 τ - t00 τ|)) ≤
        ∑ τ ∈ S, π11 τ := by
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun τ _ => by ring).trans_le (Finset.sum_le_sum hpt)
    have h2 : (1 / 4 : ℝ) <
        (∑ τ ∈ S, t00 τ) - (∑ τ ∈ S, |t10 τ - t00 τ|) - (∑ τ ∈ S, |t01 τ - t00 τ|) := by
      linarith
    nlinarith
  -- Compare with the upper bound `≤ α / 4` on `support (D_{i, u₁, v₁, z})`.
  have hS_sub : S ⊆ Finset.univ.filter fun τ : Fin P.leafCount => P.leafOutput τ = true :=
    fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_acc τ hτ⟩
  have hacc_le : ∑ τ ∈ S, π11 τ ≤
      ∑ xy : (Fin n → GadgetU) × (Fin n → GadgetV),
        (gadgetDist i u₁ v₁ z xy).toReal * privAcceptProb P xy.1 xy.2 := by
    rw [← sum_acc_uncond_eq_expected_accept]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => ENNReal.toReal_nonneg
  have hexp_le : ∑ xy : (Fin n → GadgetU) × (Fin n → GadgetV),
      (gadgetDist i u₁ v₁ z xy).toReal * privAcceptProb P xy.1 xy.2 ≤ α / 4 := by
    calc ∑ xy, (gadgetDist i u₁ v₁ z xy).toReal * privAcceptProb P xy.1 xy.2
        ≤ ∑ xy, (gadgetDist i u₁ v₁ z xy).toReal * (α / 4) := by
          refine Finset.sum_le_sum fun xy _ => ?_
          by_cases hsupp : xy ∈ (gadgetDist i u₁ v₁ z).support
          · exact mul_le_mul_of_nonneg_left
              (hP.2 xy.1 xy.2 (card_fail_eq_one_of_mem_support_gadgetDist hg11 hsupp))
              ENNReal.toReal_nonneg
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
      _ = (∑ xy, (gadgetDist i u₁ v₁ z xy).toReal) * (α / 4) := (Finset.sum_mul _ _ _).symm
      _ = α / 4 := by rw [PMF.sum_toReal, one_mul]
  linarith

/-- **Section 4.1 main lower bound**: any `(α, α / 4)` private-coin protocol for the unique-zero
promise of `F = AND_n ∘ G^n` has depth at least `n / 2400`. -/
theorem usbp_uniqueComposedF_lower {n a b : ℕ}
    {P : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool}
    {α : ℝ} (hα : 0 < α) (hP : PrivSolvesUniqueComposedF P α (α / 4)) :
    (n : ℝ) / 2400 ≤ P.depth := by
  classical
  by_contra hlt
  push Not at hlt
  let hacc : ∀ x y, composedF n x y = true → 0 < privAcceptProb P x y :=
    fun x y h => hα.trans_le (hP.1 x y h)
  -- Contrapositive of Lemma 4.1 with `γ = 1 / 20` (`(1 / 20)^2 / 6 = 1 / 2400`).
  have hex : ∃ (i : Fin n) (z : Fin n → GadgetEdge),
      dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
        (condTranscriptDist P hacc (gadgetDist i .zero .two z)) < 1 / 20 ∧
      dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
        (condTranscriptDist P hacc (gadgetDist i .two .one z)) < 1 / 20 ∧
      dist (condTranscriptDist P hacc (gadgetDist i .zero .two z))
        (condTranscriptDist P hacc (gadgetDist i .one .two z)) < 1 / 20 := by
    by_contra hall
    push Not at hall
    have hlem := lemma_4_1 P hacc (γ := 1 / 20) (by norm_num) fun i z => by
      by_cases h1 : 1 / 20 ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
          (condTranscriptDist P hacc (gadgetDist i .zero .two z))
      · exact Or.inl h1
      · by_cases h2 : 1 / 20 ≤ dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
            (condTranscriptDist P hacc (gadgetDist i .two .one z))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall i z (not_le.mp h1) (not_le.mp h2)))
    have h2400 : (n : ℝ) * (1 / 20 : ℝ) ^ 2 / 6 = (n : ℝ) / 2400 := by ring
    linarith
  obtain ⟨i, z, hdA, hdB, hdC⟩ := hex
  let accFin : Finset (Fin P.leafCount) :=
    Finset.univ.filter fun τ => P.leafOutput τ = true
  let S : Finset (Fin P.leafCount) := accFin.filter fun τ =>
    (uncondTranscriptDist P (gadgetDist i .zero .one z) τ).toReal /
      (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal ≤
    (uncondTranscriptDist P (gadgetDist i .zero .two z) τ).toReal /
      (condTranscriptDist P hacc (gadgetDist i .zero .two z) τ).toReal
  let Sbar : Finset (Fin P.leafCount) := accFin.filter fun τ =>
    ¬((uncondTranscriptDist P (gadgetDist i .zero .one z) τ).toReal /
        (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal ≤
      (uncondTranscriptDist P (gadgetDist i .zero .two z) τ).toReal /
        (condTranscriptDist P hacc (gadgetDist i .zero .two z) τ).toReal)
  -- `T(D_{i, 0, 1, z})` and `T(D_{i, 0, 2, z})` are supported on `accFin`.
  have hsum_acc (u : GadgetU) (v : GadgetV) (huv : gadgetG u v = true) :
      ∑ τ ∈ accFin, (condTranscriptDist P hacc (gadgetDist i u v z) τ).toReal = 1 := by
    rw [← PMF.sum_toReal (condTranscriptDist P hacc (gadgetDist i u v z))]
    refine Finset.sum_subset (Finset.subset_univ accFin) fun τ _ hτ => ?_
    have hnot : P.leafOutput τ ≠ true := by
      simpa [accFin] using hτ
    rw [condTranscriptDist, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_eq_zero fun xy _ => ?_
    by_cases hsupp : xy ∈ (gadgetDist i u v z).support
    · have hF := composedF_eq_true_of_mem_support_gadgetDist huv hsupp
      rw [ENNReal.toReal_mul]
      have h0 : (condTranscriptTotal P hacc xy τ).toReal = 0 := by
        simp [condTranscriptTotal, hF, accLeaves, hnot]
      rw [h0, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
  -- Either `Pr[T(D_{i, 0, 1, z}) ∈ S] ≥ (1 - 1/20)/2` or `Pr[T(D_{i, 0, 2, z}) ∈ Sbar] ≥ ...`.
  have hsplit : (1 - (1 / 20 : ℝ)) / 2 ≤
      ∑ τ ∈ S, (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal ∨
    (1 - (1 / 20 : ℝ)) / 2 ≤
      ∑ τ ∈ Sbar, (condTranscriptDist P hacc (gadgetDist i .zero .two z) τ).toReal := by
    have hdiff : (∑ τ ∈ Sbar, (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal) -
        (∑ τ ∈ Sbar, (condTranscriptDist P hacc (gadgetDist i .zero .two z) τ).toReal) ≤
        dist (condTranscriptDist P hacc (gadgetDist i .zero .one z))
          (condTranscriptDist P hacc (gadgetDist i .zero .two z)) := by
      let D₁ := condTranscriptDist P hacc (gadgetDist i .zero .one z)
      let D₂ := condTranscriptDist P hacc (gadgetDist i .zero .two z)
      have htot : ∑ τ : Fin P.leafCount, ((D₁ τ).toReal - (D₂ τ).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal, PMF.sum_toReal, sub_self]
      have hsplitS : ∑ τ ∈ Sbar, ((D₁ τ).toReal - (D₂ τ).toReal) +
          ∑ τ ∈ Sbarᶜ, ((D₁ τ).toReal - (D₂ τ).toReal) = 0 := by
        rwa [Finset.sum_add_sum_compl]
      have h2le : 2 * (∑ τ ∈ Sbar, (D₁ τ).toReal - ∑ τ ∈ Sbar, (D₂ τ).toReal) ≤
          ∑ τ : Fin P.leafCount, |(D₁ τ).toReal - (D₂ τ).toReal| := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl Sbar]
        have hA : ∑ τ ∈ Sbar, ((D₁ τ).toReal - (D₂ τ).toReal) ≤
            ∑ τ ∈ Sbar, |(D₁ τ).toReal - (D₂ τ).toReal| :=
          Finset.sum_le_sum fun τ _ => le_abs_self _
        have hB : -(∑ τ ∈ Sbarᶜ, ((D₁ τ).toReal - (D₂ τ).toReal)) ≤
            ∑ τ ∈ Sbarᶜ, |(D₁ τ).toReal - (D₂ τ).toReal| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun τ _ => neg_le_abs _
        linarith
      rw [dist_eq]
      linarith
    have hpart : (∑ τ ∈ S, (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal) +
        (∑ τ ∈ Sbar, (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not accFin, hsum_acc .zero .one rfl]
    by_cases hcase : (1 - (1 / 20 : ℝ)) / 2 ≤
        ∑ τ ∈ S, (condTranscriptDist P hacc (gadgetDist i .zero .one z) τ).toReal
    · exact Or.inl hcase
    · exact Or.inr (by linarith)
  rcases hsplit with hAB | hAC
  · exact single_gadget_contradiction P hα hP i z .zero .two .one .two rfl rfl rfl S
      (fun τ hτ => (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2)
      (fun τ hτ => (Finset.mem_filter.mp hτ).2) hAB hdB hdA
  · exact single_gadget_contradiction P hα hP i z .zero .one .two .one rfl rfl rfl Sbar
      (fun τ hτ => (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2)
      (fun τ hτ => le_of_lt (not_le.mp (Finset.mem_filter.mp hτ).2)) hAC hdC
      (by rwa [dist_comm])

/-- **Lower bound for unique-disjointness (`UDISJ_m`)**: any `(α, α / 2)` private-coin protocol
under the unique-intersection promise has depth at least `m / 15000`. -/
theorem usbp_udisj_lower {m a b : ℕ}
    {P : PrivateCoin a b (BitString m) (BitString m) Bool}
    {α : ℝ} (hα : 0 < α) (hP : PrivSolvesUDISJ P α (α / 2)) :
    (m : ℝ) / 15000 ≤ P.depth := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases hm2 : 2 ≤ m
  · set n := m / 2
    have h2n : 2 * n ≤ m := Nat.mul_div_le m 2
    let pad : BitString (2 * n) → BitString m := fun x j =>
      if hj : j.val < 2 * n then x ⟨j.val, hj⟩ else false
    have hcard_pad (x y : BitString (2 * n)) :
        (Finset.univ.filter fun j : Fin m => pad x j = true ∧ pad y j = true).card =
        (Finset.univ.filter fun j : Fin (2 * n) => x j = true ∧ y j = true).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad] at hj
        by_contra hge
        simp [hge] at hj⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad] at hj ⊢
        split_ifs at hj with hlt
        · exact hj
        · simp at hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨Fin.castLE h2n j, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pad, Fin.val_castLE, j.isLt,
          ↓reduceDIte] at hj ⊢
        exact hj
    let Psub : PrivateCoin a b (BitString (2 * n)) (BitString (2 * n)) Bool :=
      P.comap (fun xr => (pad xr.1, xr.2)) (fun yr => (pad yr.1, yr.2))
    have hPsub : PrivSolvesUDISJ Psub α (α / 2) := by
      constructor <;> intro x y hc
      · dsimp only [Psub]
        rw [privAcceptProb_comap P pad pad x y]
        exact hP.1 (pad x) (pad y) (by rw [hcard_pad, hc])
      · dsimp only [Psub]
        rw [privAcceptProb_comap P pad pad x y]
        exact hP.2 (pad x) (pad y) (by rw [hcard_pad, hc])
    let Q : PrivateCoin a b (Fin n → GadgetU) (Fin n → GadgetV) Bool :=
      Psub.comap (fun xr => (encodeVecU xr.1, xr.2)) (fun yr => (encodeVecV yr.1, yr.2))
    have hQ : PrivSolvesUniqueComposedF Q α (α / 2) := hPsub.toUniqueComposedF
    have hQ2 : PrivSolvesUniqueComposedF (privAndAmplify Q 2) (α ^ 2) (α ^ 2 / 4) := by
      simpa [show (α / 2) ^ 2 = α ^ 2 / 4 by ring] using hQ.andAmplify hα.le 2
    have hlow := usbp_uniqueComposedF_lower (pow_pos hα 2) hQ2
    have hdep : ((privAndAmplify Q 2).depth : ℝ) ≤ 2 * P.depth := by
      have h1 : (privAndAmplify Q 2).depth ≤ 2 * P.depth :=
        (depth_privAndAmplify_le Q 2).trans (by simp [Q, Psub])
      exact_mod_cast h1
    have hmn : m ≤ 3 * n := by omega
    have hmnR : (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hmn
    linarith
  · -- `m = 1`: `P` distinguishes `0` (`|x∩y|=0`) from `1` (`|x∩y|=1`), so `P.depth ≥ 1`.
    have hm1 : m = 1 := by omega
    subst hm1
    have hd1 : 1 ≤ P.depth := by
      by_contra h0
      have hd0 : P.depth = 0 := by omega
      cases P with
      | output z =>
        have h1 : α ≤ privAcceptProb (Protocol.output z : PrivateCoin a b (BitString 1) _ Bool)
            (fun _ => false) (fun _ => false) :=
          hP.1 (fun _ => false) (fun _ => false) (by decide)
        have h2 : privAcceptProb (Protocol.output z : PrivateCoin a b (BitString 1) _ Bool)
            (fun _ => true) (fun _ => true) ≤ α / 2 :=
          hP.2 (fun _ => true) (fun _ => true) (by decide)
        cases z <;> simp [privAcceptProb_output] at h1 h2 <;> linarith
      | alice _ _ _ => simp at hd0
      | bob _ _ _ => simp at hd0
    have hd1R : (1 : ℝ) ≤ P.depth := by exact_mod_cast hd1
    linarith

/-- **Theorem 1.3** (Section 1.3 & Section 4): `USBP(DISJ_n) = Θ(n)` for all `n : ℕ`,
with explicit universal constants `n / 15000 ≤ USBP(DISJ_n) ≤ n + 1`. -/
theorem theorem_1_3 (n : ℕ) :
    (n : ℝ) / 15000 ≤
        ((usbpComplexity (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ∧
      usbpComplexity (disjointness : BitString n → BitString n → Bool) ≤ n + 1 := by
  refine ⟨?_, usbpComplexity_le_succ _⟩
  have hne : usbpComplexity (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1)) (usbpComplexity_le_succ _)
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hu, ENat.toNat_natCast]
  have hle : (⌈(n : ℝ) / 15000⌉₊ : ℕ∞) ≤
      usbpComplexity (disjointness : BitString n → BitString n → Bool) := by
    refine le_usbpComplexity_iff.mpr fun α hα0 _ => ?_
    refine le_privGapComplexity_iff.mpr fun a b P hP => ?_
    have hlow := usbp_udisj_lower hα0 hP.toUDISJ
    exact_mod_cast Nat.ceil_le.mpr hlow
  rw [← hu] at hle
  have hnat : ⌈(n : ℝ) / 15000⌉₊ ≤ u := Nat.cast_le.mp hle
  exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)

end Papers.toc_v012a009
