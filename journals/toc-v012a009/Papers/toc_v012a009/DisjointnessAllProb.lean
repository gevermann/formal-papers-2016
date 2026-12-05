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
public import CslibFrontier.Computability.Communication.UnboundedError
public import Papers.toc_v012a009.Defs
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v012a009.CorruptionSBP
import Papers.toc_v012a009.DisjointnessProtocols
import Papers.toc_v012a009.USBPLowerBound

/-!
# Communication Complexity of Set-Disjointness for All Probabilities (Lower Bounds & Main Theorems)

This module formalizes Section 1.4 and Section 2.2 of *Communication Complexity of Set-Disjointness
for All Probabilities* by Mika Göös and Thomas Watson (`toc-v012a009`, DOI:
`10.4086/toc.2016.v012a009`):

* Private-coin `Ω(n(1 - β/α))` lower bound via AND-amplification + Theorem 1.3 (`theorem_1_3`),
  and `Ω(log₂ n)` lower bound via threshold-shifting to `UPP`, `IP_k → ¬ DISJ_{2^k}`, and Forster's
  theorem (`PrivateCoin.card_add_one_div_two_le_uppComplexityFun_dotProduct`), combined with the
  upper bounds of `DisjointnessProtocols` into **Theorem 1.4**.
* Public-coin `≥ 2` lower bound for any function containing a `2 × 2` identity submatrix
  (`two_le_pubGapComplexity_of_id2x2`) and `Ω(n(1 - β/α))` low-regime lower bound via
  AND-amplification + Corollary 1.2 (`corollary_1_2`, corruption only), combined into
  **Theorem 1.5** and the **Braverman–Moitra corollary** (`braverman_moitra_disjointness`).

## Main results

* `Papers.toc_v012a009.theorem_1_4`: `R^{priv}_{α, β}(DISJ_n) = Θ(n(1 - β/α) + log₂ n)`.
* `Papers.toc_v012a009.theorem_1_5_low_regime`: `R^{pub}_{α, β}(DISJ_n) = Θ(n(1 - β/α))`
  (and `≥ 2`) when `log₂(1/α) ≤ (1/40000) * n * (1 - β/α)`.
* `Papers.toc_v012a009.theorem_1_5_high_regime`: `R^{pub}_{α, β}(DISJ_n) = 2` for `n ≥ 2`
  when `⌈n(1 - β/α)⌉ ≤ log₂(1/α)`.
* `Papers.toc_v012a009.theorem_1_5`: combined statement of Theorem 1.5.
* `Papers.toc_v012a009.braverman_moitra_disjointness`:
  `R^{pub}_{1/2+ε, 1/2-ε}(DISJ_n) = Θ(ε n)` (and `≥ 2`) for all `n ≥ 2`, `0 < ε ≤ 1/2`.
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {X Y : Type*}

/-! ### Section 2.2: Threshold shift to `UPP`, `IP → ¬ DISJ`, and Forster `Ω(log n)` bound -/

/-- Private-coin affine mixing: Alice flips `c` fresh coins; with probability `m / 2 ^ c` she sends
`false` and immediately outputs `outConst`, otherwise she sends `true` and runs `P`. -/
noncomputable def privMixConst {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    (outConst : Bool) (c m : ℕ) : PrivateCoin (c + a) b X Y Bool :=
  let eC : BitString c ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq BitString.card
  let splitL : BitString (c + a) → BitString c := fun w i => w (Fin.castAdd a i)
  let splitR : BitString (c + a) → BitString a := fun w i => w (Fin.natAdd c i)
  Protocol.alice
    (fun xw => decide (m ≤ (eC (splitL xw.2)).val))
    (Protocol.output outConst)
    (P.comap (fun xw => (xw.1, splitR xw.2)) id)

/-- Depth of `privMixConst P outConst c m` is `P.depth + 1`. -/
theorem depth_privMixConst {a b : ℕ} (P : PrivateCoin a b X Y Bool) (outConst : Bool) (c m : ℕ) :
    (privMixConst P outConst c m).depth = P.depth + 1 := by
  simp [privMixConst]

/-- Acceptance probability of `privMixConst P true c m` (for `m ≤ 2 ^ c`) is
`(m / 2 ^ c) + (1 - m / 2 ^ c) * privAcceptProb P x y`. -/
theorem privAcceptProb_privMixConst_true {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    {c m : ℕ} (hm : m ≤ 2 ^ c) (x : X) (y : Y) :
    privAcceptProb (privMixConst P true c m) x y =
      ((m : ℝ) / (2 : ℝ) ^ c) + (1 - (m : ℝ) / (2 : ℝ) ^ c) * privAcceptProb P x y := by
  classical
  let eC : BitString c ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq BitString.card
  let eSplit : BitString (c + a) ≃ BitString c × BitString a :=
    { toFun := fun w => (fun i => w (Fin.castAdd a i), fun i => w (Fin.natAdd c i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun w => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ⟨w₁, w₂⟩ => Prod.ext
        (funext fun j => by simp [Fin.append_left])
        (funext fun j => by simp [Fin.append_right]) }
  rw [privAcceptProb_eq_card, privAcceptProb_eq_card]
  -- Count accepting pairs by splitting into `(eC w₁).val < m` and `m ≤ (eC w₁).val`.
  let S_lt := Finset.univ.filter fun w₁ : BitString c => (eC w₁).val < m
  let S_ge := Finset.univ.filter fun w₁ : BitString c => m ≤ (eC w₁).val
  let S_acc := Finset.univ.filter fun rw : BitString a × BitString b =>
    P.run (x, rw.1) (y, rw.2) = true
  have hcard_lt : S_lt.card = m := by
    have h1 : S_lt.card = (Finset.range m).card := by
      refine Finset.card_bij (fun w₁ _ => (eC w₁).val) ?_ ?_ ?_
      · intro w₁ hw₁; simpa [S_lt, Finset.mem_range] using hw₁
      · intro w₁ _ w₂ _ h; exact eC.injective (Fin.ext h)
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨eC.symm ⟨j, lt_of_lt_of_le hj hm⟩, by simp [S_lt, hj], by simp⟩
    rw [h1, Finset.card_range]
  have hcard_ge : S_ge.card = 2 ^ c - m := by
    have hadd : S_lt.card + S_ge.card = 2 ^ c := by
      have hdisj : Disjoint S_lt S_ge := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [S_lt, S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2; omega
      have hunion : S_lt ∪ S_ge = Finset.univ := by
        ext w; simp only [Finset.mem_union, S_lt, S_ge, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, BitString.card]
    omega
  have hcard_tot : (Finset.univ.filter fun rw : BitString (c + a) × BitString b =>
        (privMixConst P true c m).run (x, rw.1) (y, rw.2) = true).card =
      m * (2 ^ a * 2 ^ b) + (2 ^ c - m) * S_acc.card := by
    have hdisj_prod : Disjoint (S_lt ×ˢ (Finset.univ : Finset (BitString a × BitString b)))
        (S_ge ×ˢ S_acc) := by
      rw [Finset.disjoint_left]
      rintro ⟨w₁, w₂, wB⟩ h1 h2
      simp only [Finset.mem_product, S_lt, S_ge, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      omega
    have hbij : (Finset.univ.filter fun rw : BitString (c + a) × BitString b =>
          (privMixConst P true c m).run (x, rw.1) (y, rw.2) = true).card =
        ((S_lt ×ˢ (Finset.univ : Finset (BitString a × BitString b))) ∪ (S_ge ×ˢ S_acc)).card := by
      refine Finset.card_bij (fun rw _ => ((eSplit rw.1).1, ((eSplit rw.1).2, rw.2))) ?_ ?_ ?_
      · intro rw hrw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, S_lt, S_ge, S_acc] at hrw ⊢
        simp only [privMixConst, Protocol.run_alice, Protocol.run_output, Protocol.run_comap,
          id_eq] at hrw
        by_cases hge : m ≤ (eC (fun i => rw.1 (Fin.castAdd a i))).val
        · have hge' := hge
          dsimp only [eC] at hge'
          simp only [hge', decide_true, Bool.cond_true] at hrw
          exact Or.inr ⟨hge, hrw⟩
        · exact Or.inl ⟨not_le.mp hge, trivial⟩
      · intro rw₁ _ rw₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (eSplit.injective (Prod.ext h.1 h.2.1)) h.2.2
      · rintro ⟨w₁, w₂, wB⟩ h
        refine ⟨(eSplit.symm (w₁, w₂), wB), ?_, by simp⟩
        simp only [Finset.mem_union, Finset.mem_product, S_lt, S_ge, S_acc, Finset.mem_filter,
          Finset.mem_univ, true_and] at h ⊢
        have h1 : (fun i => eSplit.symm (w₁, w₂) (Fin.castAdd a i)) = w₁ :=
          congrArg Prod.fst (eSplit.apply_symm_apply (w₁, w₂))
        have h2 : (fun i => eSplit.symm (w₁, w₂) (Fin.natAdd c i)) = w₂ :=
          congrArg Prod.snd (eSplit.apply_symm_apply (w₁, w₂))
        simp only [privMixConst, Protocol.run_alice, Protocol.run_output, Protocol.run_comap,
          id_eq, h1, h2]
        rcases h with ⟨hlt, -⟩ | ⟨hge, hacc⟩
        · have hng : ¬m ≤ (eC w₁).val := not_le.mpr hlt
          dsimp only [eC] at hng
          simp [hng]
        · dsimp only [eC] at hge
          simp [hge, hacc]
    rw [hbij, Finset.card_union_of_disjoint hdisj_prod, Finset.card_product, Finset.card_product,
      hcard_lt, hcard_ge, Finset.card_univ, Fintype.card_prod, BitString.card, BitString.card]
  rw [hcard_tot, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm]
  push_cast
  have h2c_ne : (2 : ℝ) ^ c ≠ 0 := by positivity
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
  rw [pow_add]
  field_simp [h2c_ne, h2a_ne, h2b_ne]
  ring

/-- **Threshold shift to `UPP`** (Section 2.2): any `(α, β)` private-coin protocol (`0 ≤ β < α ≤ 1`)
converts to an unbounded-error (`UPP`) private-coin protocol with at most 1 additional bit of
communication: `UPP(f) ≤ R^{priv}_{α, β}(f) + 1`. -/
theorem uppComplexityFun_le_privGapComplexity_add_one {f : X → Y → Bool} {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1) :
    PrivateCoin.uppComplexityFun f ≤ privGapComplexity α β f + 1 := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  cases h : privGapComplexity α β f using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨a, b, P, hP, hd⟩ := privGapComplexity_le_iff.mp h.le
    -- Helper: strict `(> 1/2, < 1/2)` acceptance implies `SolvesUnbounded`.
    have hsolves_upp : ∀ {a' b' : ℕ} (Q : PrivateCoin a' b' X Y Bool),
        (∀ x y, f x y = true → (1 / 2 : ℝ) < privAcceptProb Q x y) →
        (∀ x y, f x y = false → privAcceptProb Q x y < 1 / 2) →
        Q.SolvesUnbounded (fun x y z => f x y = z) Set.univ Set.univ := fun Q h1 h0 x _ y _ => by
      cases hf : f x y
      · rw [← privAcceptProb_eq_errorProb_of_false Q hf]; exact h0 x y hf
      · have := privAcceptProb_eq_one_sub_errorProb_of_true Q hf; linarith [h1 x y hf]
    by_cases hmid : α + β ≤ 1
    · -- `β < 1 / 2`: mix with constant `true` with `p ∈ ((1/2 - α)/(1 - α), (1/2 - β)/(1 - β))`.
      have hβ_lt_half : β < 1 / 2 := by linarith
      have h1β : 0 < 1 - β := by linarith
      let u : ℝ := (1 / 2 - β) / (1 - β)
      have hu_pos : 0 < u := div_pos (by linarith) h1β
      have hu_le1 : u ≤ 1 := (div_le_one h1β).mpr (by linarith)
      by_cases hα_ge : 1 / 2 < α
      · -- `P` itself already satisfies `β < 1/2 < α`!
        have hupp := hsolves_upp P (fun x y hf => hα_ge.trans_le (hP.1 x y hf))
          (fun x y hf => (hP.2 x y hf).trans_lt hβ_lt_half)
        have h1 := PrivateCoin.uppComplexityFun_le_depth hupp
        exact h1.trans (by exact_mod_cast hd.trans (Nat.le_succ d))
      · push Not at hα_ge
        have h1α : 0 < 1 - α := by linarith
        let l : ℝ := (1 / 2 - α) / (1 - α)
        have hl0 : 0 ≤ l := div_nonneg (by linarith) h1α.le
        have hl_lt_u : l < u := by
          dsimp only [l, u]
          rw [div_lt_div_iff₀ h1α h1β]
          nlinarith
        -- Pick dyadic strictly inside `(l, u)` by taking `[(l + u)/2, u)`.
        obtain ⟨c, m, hm, hge, hlt⟩ :=
          exists_dyadic_in_Ico (by linarith : 0 ≤ (l + u) / 2) (by linarith : (l + u) / 2 ≤ 1)
            (by linarith : (l + u) / 2 < u)
        have hp_gt_l : l < (m : ℝ) / (2 : ℝ) ^ c := by linarith
        let Q := privMixConst P true c m
        have hupp : Q.SolvesUnbounded (fun x y z => f x y = z) Set.univ Set.univ := by
          refine hsolves_upp Q (fun x y hf => ?_) (fun x y hf => ?_)
          · rw [privAcceptProb_privMixConst_true P hm]
            have h1 : (1 / 2 - α) < ((m : ℝ) / (2 : ℝ) ^ c) * (1 - α) :=
              (div_lt_iff₀ h1α).mp hp_gt_l
            have hp_le1 : (m : ℝ) / (2 : ℝ) ^ c ≤ 1 :=
              (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
            have hgeα := hP.1 x y hf
            nlinarith
          · rw [privAcceptProb_privMixConst_true P hm]
            have h1 : ((m : ℝ) / (2 : ℝ) ^ c) * (1 - β) < 1 / 2 - β :=
              (lt_div_iff₀ h1β).mp hlt
            have hp_le1 : (m : ℝ) / (2 : ℝ) ^ c ≤ 1 :=
              (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
            have hleβ := hP.2 x y hf
            nlinarith
        have h1 := PrivateCoin.uppComplexityFun_le_depth hupp
        rw [depth_privMixConst] at h1
        exact h1.trans (by exact_mod_cast Nat.add_le_add_right hd 1)
    · -- `α + β > 1`, so `α > 1 / 2`: scale down by `p ∈ (1 / (2 α), min 1 (1 / (2 β)))`.
      push Not at hmid
      have hα_gt_half : 1 / 2 < α := by linarith
      let l : ℝ := 1 / (2 * α)
      have hl_pos : 0 < l := by positivity
      have hl_lt1 : l < 1 := by
        dsimp only [l]; rw [div_lt_one (by positivity)]; linarith
      by_cases hβ_lt : β < 1 / 2
      · have hupp := hsolves_upp P (fun x y hf => hα_gt_half.trans_le (hP.1 x y hf))
          (fun x y hf => (hP.2 x y hf).trans_lt hβ_lt)
        exact (PrivateCoin.uppComplexityFun_le_depth hupp).trans
          (by exact_mod_cast hd.trans (Nat.le_succ d))
      · push Not at hβ_lt
        have hβ_pos : 0 < β := by linarith
        let u : ℝ := 1 / (2 * β)
        have hl_lt_u : l < u := by
          dsimp only [l, u]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hu_le1 : u ≤ 1 := by
          dsimp only [u]; rw [div_le_one (by positivity)]; linarith
        obtain ⟨c, m, hm, hge, hlt⟩ :=
          exists_dyadic_in_Ico (by linarith : 0 ≤ (l + u) / 2) (by linarith : (l + u) / 2 ≤ 1)
            (by linarith : (l + u) / 2 < u)
        have hp_gt_l : l < (m : ℝ) / (2 : ℝ) ^ c := by linarith
        let Q := privScaleDyadic P c m
        have hupp : Q.SolvesUnbounded (fun x y z => f x y = z) Set.univ Set.univ := by
          refine hsolves_upp Q (fun x y hf => ?_) (fun x y hf => ?_)
          · rw [privAcceptProb_privScaleDyadic P hm]
            have h1 : 1 < ((m : ℝ) / (2 : ℝ) ^ c) * (2 * α) :=
              (div_lt_iff₀ (by positivity)).mp hp_gt_l
            have hgeα := hP.1 x y hf
            nlinarith [show (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ c by positivity]
          · rw [privAcceptProb_privScaleDyadic P hm]
            have h1 : ((m : ℝ) / (2 : ℝ) ^ c) * (2 * β) < 1 :=
              (lt_div_iff₀ (by positivity)).mp hlt
            have hleβ := hP.2 x y hf
            nlinarith [show (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ c by positivity]
        have h1 := PrivateCoin.uppComplexityFun_le_depth hupp
        rw [depth_privScaleDyadic] at h1
        exact h1.trans (by exact_mod_cast Nat.add_le_add_right hd 1)

/-- Negating the output of a Boolean function leaves `PrivateCoin.uppComplexityFun` unchanged. -/
theorem uppComplexityFun_not_le (f : X → Y → Bool) :
    PrivateCoin.uppComplexityFun (fun x y => !f x y) ≤ PrivateCoin.uppComplexityFun f := by
  refine PrivateCoin.le_uppComplexity_iff.mpr fun a b P hP => ?_
  let Q : PrivateCoin a b X Y Bool := P.map Bool.not
  have hQ : Q.SolvesUnbounded (fun x y z => (!f x y) = z) Set.univ Set.univ := by
    intro x _ y _
    have herr : Q.errorProb (fun x y z => (!f x y) = z) x y =
        P.errorProb (fun x y z => f x y = z) x y := by
      simp only [PrivateCoin.errorProb, Q, Protocol.run_map]
      congr 2
      ext r
      cases f x y <;> cases P.run (x, r.1) (y, r.2) <;> simp
    rw [herr]
    exact hP x trivial y trivial
  exact (PrivateCoin.uppComplexityFun_le_depth hQ).trans (by simp [Q])

/-- Reduction of inner product on `k` bits to negated `DISJ_n` for `2 ^ k ≤ n` (Section 2.2,
citing Sherstov): `a(x)(z) = x ⬝ᵥ z`, `b(y)(z) = [z = y]`. -/
theorem dotProduct_reduces_to_not_disjointness {k n : ℕ} (hkn : 2 ^ k ≤ n) :
    ∃ (a : BitString k → BitString n) (b : BitString k → BitString n),
      ∀ x y : BitString k, (!disjointness (a x) (b y)) = (x ⬝ᵥ y) := by
  let e : BitString k ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq BitString.card
  let a : BitString k → BitString n := fun x j =>
    if hj : j.val < 2 ^ k then x ⬝ᵥ e.symm ⟨j.val, hj⟩ else false
  let b : BitString k → BitString n := fun y j =>
    if hj : j.val < 2 ^ k then decide (e.symm ⟨j.val, hj⟩ = y) else false
  refine ⟨a, b, fun x y => ?_⟩
  rw [Bool.not_eq_eq_eq_not]
  by_cases hdot : x ⬝ᵥ y = true
  · rw [hdot, Bool.not_true]
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    let j₀ : Fin n := ⟨(e y).val, lt_of_lt_of_le (e y).isLt hkn⟩
    refine ⟨j₀, ?_⟩
    simp [j₀, a, b, (e y).isLt, hdot]
  · have hdotf : x ⬝ᵥ y = false := Bool.eq_false_iff.mpr hdot
    rw [hdotf, Bool.not_false]
    simp only [disjointness, decide_eq_true_eq]
    intro j
    dsimp only [a, b]
    split_ifs with hj
    · by_cases heq : e.symm ⟨j.val, hj⟩ = y
      · simp [heq, hdotf]
      · simp [heq]
    · rfl

/-! ### Section 2.2: `2 × 2` identity submatrix lower bound (`R^{pub}_{α, β} ≥ 2`) -/

/-- Every deterministic protocol of depth at most `1` depends either only on Alice's input `x` or
only on Bob's input `y`. -/
private theorem run_eq_alice_or_bob_of_depth_le_one {p : Protocol X Y Bool} (hp : p.depth ≤ 1) :
    (∃ g : X → Bool, ∀ x y, p.run x y = g x) ∨ (∃ h : Y → Bool, ∀ x y, p.run x y = h y) := by
  cases p with
  | output z => exact Or.inl ⟨fun _ => z, fun _ _ => rfl⟩
  | alice send p₀ p₁ =>
    simp only [Protocol.depth_alice] at hp
    have h0 : p₀.depth = 0 := by omega
    have h1 : p₁.depth = 0 := by omega
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ =>
        exact Or.inl ⟨fun x => cond (send x) z₁ z₀, fun x y => rfl⟩
      | alice _ _ _ => simp at h1
      | bob _ _ _ => simp at h1
    | alice _ _ _ => simp at h0
    | bob _ _ _ => simp at h0
  | bob send p₀ p₁ =>
    simp only [Protocol.depth_bob] at hp
    have h0 : p₀.depth = 0 := by omega
    have h1 : p₁.depth = 0 := by omega
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ =>
        exact Or.inr ⟨fun y => cond (send y) z₁ z₀, fun x y => rfl⟩
      | alice _ _ _ => simp at h1
      | bob _ _ _ => simp at h1
    | alice _ _ _ => simp at h0
    | bob _ _ _ => simp at h0

/-- For any public-coin protocol `μ` of depth at most `1`, the acceptance probability is additive
across `2 × 2` rectangles: `π(x, y) + π(x', y') = π(x, y') + π(x', y)`. -/
theorem pubAcceptProb_add_eq_of_depth_le_one {μ : PublicCoin X Y Bool}
    (hdepth : μ.depth ≤ 1) (x x' : X) (y y' : Y) :
    pubAcceptProb μ x y + pubAcceptProb μ x' y' =
      pubAcceptProb μ x y' + pubAcceptProb μ x' y := by
  classical
  have htsum (u : X) (v : Y) :
      pubAcceptProb μ u v =
        ∑' p : Protocol X Y Bool, if p.run u v = true then (μ p).toReal else 0 :=
    pubAcceptProb_eq_tsum μ u v
  have hsumm (u : X) (v : Y) :
      Summable fun p : Protocol X Y Bool => if p.run u v = true then (μ p).toReal else 0 :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (PMF.summable_toReal μ)
  rw [htsum x y, htsum x' y', htsum x y', htsum x' y,
    ← (hsumm x y).tsum_add (hsumm x' y'), ← (hsumm x y').tsum_add (hsumm x' y)]
  refine tsum_congr fun p => ?_
  by_cases hsupp : p ∈ μ.support
  · have hpd : p.depth ≤ 1 := Nat.cast_le.mp ((PublicCoin.depth_le_depth hsupp).trans hdepth)
    rcases run_eq_alice_or_bob_of_depth_le_one hpd with ⟨g, hg⟩ | ⟨h, hh⟩
    · simp only [hg]
    · simp only [hh]; ring
  · have h0 : (μ p).toReal = 0 := by rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero]
    simp [h0]

/-- **Section 2.2 `2 × 2` identity submatrix lower bound**: if `f` contains a `2 × 2` identity
submatrix, then `2 ≤ R^{pub}_{α, β}(f)` for every `β < α`. -/
theorem two_le_pubGapComplexity_of_id2x2 {f : X → Y → Bool} {α β : ℝ} (hβα : β < α)
    {x x' : X} {y y' : Y}
    (h11 : f x y = true) (h22 : f x' y' = true)
    (h12 : f x y' = false) (h21 : f x' y = false) :
    2 ≤ pubGapComplexity α β f := by
  refine le_pubGapComplexity_iff.mpr fun μ hμ => ?_
  by_contra hlt
  have hle1 : μ.depth ≤ 1 := by
    cases hd : μ.depth with
    | top => simp [hd] at hlt
    | coe d =>
      rw [hd] at hlt
      have hdlt : d < 2 := by exact_mod_cast not_le.mp hlt
      exact_mod_cast (by omega : d ≤ 1)
  have hadd := pubAcceptProb_add_eq_of_depth_le_one hle1 x x' y y'
  linarith [hμ.1 x y h11, hμ.1 x' y' h22, hμ.2 x y' h12, hμ.2 x' y h21]

/-- For every `n ≥ 2` and `β < α`, `2 ≤ R^{pub}_{α, β}(DISJ_n)`. -/
theorem two_le_pubGapComplexity_disjointness {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hβα : β < α) :
    2 ≤ pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) := by
  let x : BitString n := fun i => decide (i.val = 0)
  let x' : BitString n := fun i => decide (i.val = 1)
  let y : BitString n := fun i => decide (i.val = 1)
  let y' : BitString n := fun i => decide (i.val = 0)
  refine two_le_pubGapComplexity_of_id2x2 hβα (x := x) (x' := x') (y := y) (y' := y') ?_ ?_ ?_ ?_
  · simp only [disjointness, decide_eq_true_eq, x, y]
    intro i; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1]
  · simp only [disjointness, decide_eq_true_eq, x', y']
    intro i; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1]
  · simp only [disjointness, decide_eq_false_iff_not, not_forall, x, y']
    exact ⟨⟨0, by omega⟩, by simp⟩
  · simp only [disjointness, decide_eq_false_iff_not, not_forall, x', y]
    exact ⟨⟨1, by omega⟩, by simp⟩

/-! ### Main Characterizations: Theorem 1.4, Theorem 1.5, and Braverman–Moitra Corollary -/

/-- Helper for AND-amplification: for `0 ≤ β < α ≤ 1` and `ℓ = ⌈1 / (1 - β / α)⌉₊`,
`β ^ ℓ ≤ α ^ ℓ / 2` and `ℓ ≤ 2 / (1 - β / α)`. -/
private theorem andAmplify_threshold {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α) :
    let ℓ := ⌈1 / (1 - β / α)⌉₊
    0 < ℓ ∧ (ℓ : ℝ) ≤ 2 / (1 - β / α) ∧ β ^ ℓ ≤ α ^ ℓ / 2 := by
  intro ℓ
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  set Δ := 1 - β / α with hΔdef
  have hΔ_pos : 0 < Δ := by rw [hΔdef, sub_pos, div_lt_one hα0]; exact hβα
  have hΔ_le1 : Δ ≤ 1 := by rw [hΔdef]; linarith [div_nonneg hβ0 hα0.le]
  have hℓ_pos : 0 < ℓ := Nat.ceil_pos.mpr (by positivity)
  have hℓ_ge : 1 / Δ ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_le : (ℓ : ℝ) ≤ 2 / Δ := by
    have h1 : (ℓ : ℝ) ≤ 1 / Δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ 1 / Δ := (one_le_div hΔ_pos).mpr hΔ_le1
    linarith [show 1 / Δ + 1 / Δ = 2 / Δ by ring]
  have hratio_pow : (β / α) ^ ℓ ≤ 1 / 2 := by
    have hba : β / α = 1 - Δ := by rw [hΔdef]; ring
    rw [hba]
    have h1d : 0 ≤ 1 - Δ := by linarith [div_nonneg hβ0 hα0.le]
    have hΔℓ : 1 ≤ Δ * (ℓ : ℝ) := by rwa [div_le_iff₀ hΔ_pos, mul_comm] at hℓ_ge
    have hexp1 : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1 - Δ) ^ ℓ ≤ (Real.exp (-Δ)) ^ ℓ := pow_le_pow_left₀ h1d hexp1 ℓ
      _ = Real.exp (-(Δ * ℓ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hexp2
  refine ⟨hℓ_pos, hℓ_le, ?_⟩
  rw [div_pow, div_le_iff₀ (pow_pos hα0 ℓ)] at hratio_pow
  linarith

/-- **Theorem 1.4 (Private-coin characterization)** (Section 1.4 & Section 2):
for all `n ≥ 2` and `0 ≤ β < α ≤ 1`,
`R^{priv}_{α, β}(DISJ_n) = Θ(n * (1 - β / α) + log₂ n)`, with explicit universal constants
`(n * (1 - β / α) + log₂ n) / 60000 ≤ R^{priv}_{α, β}(DISJ_n)` and
`R^{priv}_{α, β}(DISJ_n) ≤ 4 * n * (1 - β / α) + 4 * log₂ n + 12`. -/
theorem theorem_1_4 {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1) :
    ((n : ℝ) * (1 - β / α) + Real.logb 2 n) / 60000 ≤
        ((privGapComplexity α β (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ∧
      ((privGapComplexity α β (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ≤
        4 * (n : ℝ) * (1 - β / α) + 4 * Real.logb 2 n + 12 := by
  refine ⟨?_, privGapComplexity_disjointness_le hn hβ0 hβα hα1⟩
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  have hne_top : privGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1))
      ((privGapComplexity_le_protocol hα1 hβ0).trans (Protocol.ecomplexityFun_le_succ _))
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hu, ENat.toNat_natCast]
  -- Lower bound 1: `n * (1 - β / α) / 30000 ≤ u` via AND-amplification + Theorem 1.3.
  have hlow1 : (n : ℝ) * (1 - β / α) / 30000 ≤ (u : ℝ) := by
    set ℓ := ⌈1 / (1 - β / α)⌉₊
    obtain ⟨_, hℓ_le, hβℓ⟩ := andAmplify_threshold hβ0 hβα
    have husbp_le : usbpComplexity (disjointness : BitString n → BitString n → Bool) ≤
        ((ℓ * u : ℕ) : ℕ∞) := by
      have h1 := usbpComplexity_le (f := (disjointness : BitString n → BitString n → Bool))
        (pow_pos hα0 ℓ) (pow_le_one₀ hα0.le hα1)
      have h2 := privGapComplexity_mono (f := (disjointness : BitString n → BitString n → Bool))
        (le_refl (α ^ ℓ)) hβℓ
      have h3 := privGapComplexity_pow_le (f := (disjointness : BitString n → BitString n → Bool))
        (β := β) hα0.le ℓ
      rw [← hu] at h3
      exact h1.trans (h2.trans (h3.trans (by simp)))
    have ht13 := (theorem_1_3 n).1
    have husbp_ne : usbpComplexity (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1)) (usbpComplexity_le_succ _)
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp husbp_ne
    rw [← hv] at husbp_le
    rw [← hv, ENat.toNat_natCast] at ht13
    have hv_le : (v : ℝ) ≤ (ℓ : ℝ) * (u : ℝ) := by exact_mod_cast Nat.cast_le.mp husbp_le
    have hΔ_pos : 0 < 1 - β / α := by rw [sub_pos, div_lt_one hα0]; exact hβα
    have hmul : (ℓ : ℝ) * (u : ℝ) ≤ (2 / (1 - β / α)) * (u : ℝ) :=
      mul_le_mul_of_nonneg_right hℓ_le (Nat.cast_nonneg u)
    have h15000 : (n : ℝ) / 15000 ≤ (2 / (1 - β / α)) * (u : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h15000 hΔ_pos.le
    have hsimp : (1 - β / α) * (2 / (1 - β / α) * (u : ℝ)) = 2 * (u : ℝ) := by
      field_simp [hΔ_pos.ne']
    linarith
  -- Lower bound 2: `log₂ n / 6 ≤ u` via `≥ 2` + Forster (`IP_k → ¬ DISJ_n`) + threshold shift.
  have hlow2 : Real.logb 2 n / 6 ≤ (u : ℝ) := by
    have hu2 : 2 ≤ u := by
      have h2 := (two_le_pubGapComplexity_disjointness hn hβα).trans
        (pubGapComplexity_le_privGapComplexity α β _)
      rw [← hu] at h2
      exact Nat.cast_le.mp h2
    set k := Nat.log 2 n
    have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    obtain ⟨a, b, hred⟩ := dotProduct_reduces_to_not_disjointness h2k_le
    have hforster : (((k + 1) / 2 : ℕ) : ℕ∞) ≤ ((u + 1 : ℕ) : ℕ∞) := by
      have h1 := PrivateCoin.card_add_one_div_two_le_uppComplexityFun_dotProduct (ι := Fin k)
      rw [Fintype.card_fin] at h1
      have h2 : PrivateCoin.uppComplexityFun (fun x y : BitString k => x ⬝ᵥ y) ≤
          PrivateCoin.uppComplexityFun (fun x y : BitString n => !disjointness x y) := by
        have hfun : (fun x y : BitString k => !disjointness (a x) (b y)) =
            (fun x y => x ⬝ᵥ y) := funext fun x => funext fun y => hred x y
        rw [← hfun]
        exact PrivateCoin.uppComplexityFun_comap_le (fun x y : BitString n => !disjointness x y) a b
      have h3 := uppComplexityFun_not_le (disjointness : BitString n → BitString n → Bool)
      have h4 := uppComplexityFun_le_privGapComplexity_add_one
        (f := (disjointness : BitString n → BitString n → Bool)) hβ0 hβα hα1
      rw [← hu] at h4
      exact h1.trans (h2.trans (h3.trans (h4.trans (by simp))))
    have hk_le_u : (k + 1) / 2 ≤ u + 1 := Nat.cast_le.mp hforster
    have hlog_le : Real.logb 2 n ≤ (k : ℝ) + 1 := by
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_lt.le
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hn_le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
        Nat.cast_one] at hlog
      exact hlog
    have hnat : k + 1 ≤ 6 * u := by omega
    have hnatR : (k : ℝ) + 1 ≤ 6 * (u : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-- **Theorem 1.5 (Public-coin low regime)** (Section 1.4 & Section 2):
using only Corollary 1.2 (Razborov's corruption lemma), whenever
`log₂(1 / α) ≤ (1 / 40000) * n * (1 - β / α)` (for `n ≥ 2`, `0 ≤ β < α ≤ 1`),
`max 2 (n * (1 - β / α) / 40000) ≤ R^{pub}_{α, β}(DISJ_n) ≤ ⌈n * (1 - β / α)⌉₊ + 1`. -/
theorem theorem_1_5_low_regime {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1)
    (hlow_alpha : Real.logb 2 (1 / α) ≤ (1 / 40000) * (n : ℝ) * (1 - β / α)) :
    max 2 ((n : ℝ) * (1 - β / α) / 40000) ≤
        ((pubGapComplexity α β (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ∧
      pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≤
        (⌈(n : ℝ) * (1 - β / α)⌉₊ + 1 : ℕ) := by
  have hn_pos : 0 < n := by omega
  have hup := pubGapComplexity_disjointness_le hn_pos hβ0 hβα hα1
  refine ⟨?_, hup⟩
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  have hne_top : pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hup
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hu, ENat.toNat_natCast]
  refine max_le ?_ ?_
  · have h2 := two_le_pubGapComplexity_disjointness hn hβα
    rw [← hu] at h2
    exact_mod_cast Nat.cast_le.mp h2
  · set ℓ := ⌈1 / (1 - β / α)⌉₊
    obtain ⟨_, hℓ_le, hβℓ⟩ := andAmplify_threshold hβ0 hβα
    have hamp : pubGapComplexity (α ^ ℓ) (α ^ ℓ / 2)
        (disjointness : BitString n → BitString n → Bool) ≤ ((ℓ * u : ℕ) : ℕ∞) := by
      have h1 := pubGapComplexity_mono (f := (disjointness : BitString n → BitString n → Bool))
        (le_refl (α ^ ℓ)) hβℓ
      have h2 := pubGapComplexity_pow_le (f := (disjointness : BitString n → BitString n → Bool))
        (β := β) hα0.le ℓ
      rw [← hu] at h2
      exact h1.trans (h2.trans (by simp))
    have hsbp_le := sbpComplexity_le (pow_pos hα0 ℓ) (pow_le_one₀ hα0.le hα1) hamp
    have hlogpow : Real.logb 2 (1 / α ^ ℓ) = (ℓ : ℝ) * Real.logb 2 (1 / α) := by
      rw [one_div, ← inv_pow, ← one_div, Real.logb_pow]
    rw [hlogpow, Nat.cast_mul] at hsbp_le
    have hcor12 := (corollary_1_2 n).1
    have hΔ_pos : 0 < 1 - β / α := by rw [sub_pos, div_lt_one hα0]; exact hβα
    have hlog_nn : 0 ≤ Real.logb 2 (1 / α) :=
      Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
    have hterm_log : (ℓ : ℝ) * Real.logb 2 (1 / α) ≤ (n : ℝ) / 20000 := by
      calc (ℓ : ℝ) * Real.logb 2 (1 / α)
          ≤ (2 / (1 - β / α)) * ((1 / 40000) * (n : ℝ) * (1 - β / α)) :=
            mul_le_mul hℓ_le hlow_alpha hlog_nn (by positivity)
        _ = (n : ℝ) / 20000 := by field_simp [hΔ_pos.ne']; ring
    have h20000 : (n : ℝ) / 20000 ≤ (ℓ : ℝ) * (u : ℝ) := by linarith
    have hmul : (ℓ : ℝ) * (u : ℝ) ≤ (2 / (1 - β / α)) * (u : ℝ) :=
      mul_le_mul_of_nonneg_right hℓ_le (Nat.cast_nonneg u)
    have hcomb := mul_le_mul_of_nonneg_left (h20000.trans hmul) hΔ_pos.le
    have hsimp : (1 - β / α) * (2 / (1 - β / α) * (u : ℝ)) = 2 * (u : ℝ) := by
      field_simp [hΔ_pos.ne']
    linarith

/-- **Theorem 1.5 (Public-coin high regime)** (Section 1.4 & Section 2):
for all `n ≥ 2` and `0 ≤ β < α ≤ 1`, if `⌈n * (1 - β / α)⌉₊ ≤ log₂(1 / α)`, then
`R^{pub}_{α, β}(DISJ_n) = 2`. -/
theorem theorem_1_5_high_regime {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α)
    (hhigh : (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) ≤ Real.logb 2 (1 / α)) :
    pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) = 2 :=
  le_antisymm (pubGapComplexity_disjointness_le_two (by omega) hβ0 hβα hhigh)
    (two_le_pubGapComplexity_disjointness hn hβα)

/-- **Theorem 1.5 (Combined public-coin characterization)** (Section 1.4): there exists a universal
constant `C > 0` (namely `C = 1 / 40000`) giving both the low-regime `Θ(n * (1 - β / α))`
characterization and the exact `= 2` high-regime characterization for all `n ≥ 2` and
`0 ≤ β < α ≤ 1`. -/
theorem theorem_1_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {α β : ℝ}, 0 ≤ β → β < α → α ≤ 1 →
      (Real.logb 2 (1 / α) ≤ C * (n : ℝ) * (1 - β / α) →
        max 2 ((n : ℝ) * (1 - β / α) / 40000) ≤
            ((pubGapComplexity α β (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ∧
          pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≤
            (⌈(n : ℝ) * (1 - β / α)⌉₊ + 1 : ℕ)) ∧
      ((⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) ≤ Real.logb 2 (1 / α) →
        pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) = 2) :=
  ⟨1 / 40000, by norm_num, fun {_} hn {_ _} hβ0 hβα hα1 =>
    ⟨fun h => theorem_1_5_low_regime hn hβ0 hβα hα1 h,
      fun h => theorem_1_5_high_regime hn hβ0 hβα h⟩⟩

/-- **Corollary (Braverman–Moitra [STOC 2013])** (Section 1.1 & Section 1.4): for all `n ≥ 2` and
`0 < ε ≤ 1 / 2`, `R^{pub}_{1/2 + ε, 1/2 - ε}(DISJ_n) = Θ(ε n)` (and `≥ 2`), proved purely via
AND-amplification and Razborov's corruption lemma (Theorem 1.5). -/
theorem braverman_moitra_disjointness {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    max 2 (ε * (n : ℝ) / 20000) ≤
        ((pubGapComplexity (1 / 2 + ε) (1 / 2 - ε)
          (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ∧
      pubGapComplexity (1 / 2 + ε) (1 / 2 - ε)
        (disjointness : BitString n → BitString n → Bool) ≤ (⌈4 * ε * (n : ℝ)⌉₊ + 1 : ℕ) := by
  have hβ0 : 0 ≤ (1 / 2 : ℝ) - ε := by linarith
  have hβα : (1 / 2 : ℝ) - ε < 1 / 2 + ε := by linarith
  have hα1 : (1 / 2 : ℝ) + ε ≤ 1 := by linarith
  have hα_pos : (0 : ℝ) < 1 / 2 + ε := by linarith
  have hΔ_eq : 1 - (1 / 2 - ε) / (1 / 2 + ε) = 2 * ε / (1 / 2 + ε) := by
    field_simp [hα_pos.ne']; ring
  have hΔ_ge : 2 * ε ≤ 1 - (1 / 2 - ε) / (1 / 2 + ε) := by
    rw [hΔ_eq, le_div_iff₀ hα_pos]; nlinarith
  have hΔ_le : 1 - (1 / 2 - ε) / (1 / 2 + ε) ≤ 4 * ε := by
    rw [hΔ_eq, div_le_iff₀ hα_pos]; nlinarith
  have hup_base := pubGapComplexity_disjointness_le (by omega : 0 < n) hβ0 hβα hα1
  have hup : pubGapComplexity (1 / 2 + ε) (1 / 2 - ε)
      (disjointness : BitString n → BitString n → Bool) ≤ (⌈4 * ε * (n : ℝ)⌉₊ + 1 : ℕ) := by
    refine hup_base.trans ?_
    have hceil_le : ⌈(n : ℝ) * (1 - (1 / 2 - ε) / (1 / 2 + ε))⌉₊ ≤ ⌈4 * ε * (n : ℝ)⌉₊ :=
      Nat.ceil_mono (by nlinarith)
    exact_mod_cast Nat.add_le_add_right hceil_le 1
  refine ⟨?_, hup⟩
  have hne_top : pubGapComplexity (1 / 2 + ε) (1 / 2 - ε)
      (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hup
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hu, ENat.toNat_natCast]
  have hu2 : (2 : ℝ) ≤ u := by
    have h2 := two_le_pubGapComplexity_disjointness hn hβα
    rw [← hu] at h2
    exact_mod_cast Nat.cast_le.mp h2
  by_cases hlarge : 20000 ≤ ε * (n : ℝ)
  · have hlog_le1 : Real.logb 2 (1 / (1 / 2 + ε)) ≤ 1 := by
      have hle2 : 1 / (1 / 2 + ε) ≤ 2 := by rw [div_le_iff₀ hα_pos]; linarith
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hle2
      rwa [Real.logb_self_eq_one one_lt_two] at h
    have hcond : Real.logb 2 (1 / (1 / 2 + ε)) ≤
        (1 / 40000) * (n : ℝ) * (1 - (1 / 2 - ε) / (1 / 2 + ε)) := by
      nlinarith
    have hlow := (theorem_1_5_low_regime hn hβ0 hβα hα1 hcond).1
    rw [← hu, ENat.toNat_natCast] at hlow
    have hge : ε * (n : ℝ) / 20000 ≤ (n : ℝ) * (1 - (1 / 2 - ε) / (1 / 2 + ε)) / 40000 := by
      nlinarith
    exact max_le hu2 (hge.trans ((le_max_right _ _).trans hlow))
  · push Not at hlarge
    exact max_le hu2 (by linarith)

end Papers.toc_v012a009
