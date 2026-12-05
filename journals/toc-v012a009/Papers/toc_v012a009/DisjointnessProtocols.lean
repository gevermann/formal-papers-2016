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
public import Papers.toc_v012a009.Defs
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Coin and Private-Coin Upper Bounds for Set-Disjointness

This module formalizes Section 2.1 of *Communication Complexity of Set-Disjointness for All
Probabilities* by Mika Göös and Thomas Watson (`toc-v012a009`, DOI:
`10.4086/toc.2016.v012a009`):

* Acceptance probability scaling (`pubScale`, `privScaleDyadic`, `exists_dyadic_in_Ico`,
  `exists_privSolvesGap_of_strict_ratio`).
* Basic, guessing, and interpolating public-coin protocols for `DISJ_n`:
  - `basicPubProtocol`: `R^{pub}_{α, β}(DISJ_n) ≤ ⌈n (1 - β / α)⌉₊ + 1`.
  - `pubInterpolateProtocol`: cost `≤ s - k + 2` with thresholds `(2^{-k}, 2^{-k}(1 - s/n))`,
    giving the 2-bit guessing protocol `pubGapComplexity_disjointness_le_two` when
    `⌈n (1 - β / α)⌉₊ ≤ log₂(1 / α)`.
* Private-coin upper bound (`privGapComplexity_disjointness_le`) via Hoeffding sparsification and
  dyadic acceptance scaling:
  `R^{priv}_{α, β}(DISJ_n) ≤ 4 n (1 - β / α) + 4 log₂ n + 12` for all `n ≥ 2`, `0 ≤ β < α ≤ 1`.

## Main results

* `Papers.toc_v012a009.pubGapComplexity_disjointness_le`:
  `R^{pub}_{α, β}(DISJ_n) ≤ ⌈n * (1 - β / α)⌉₊ + 1`.
* `Papers.toc_v012a009.pubGapComplexity_disjointness_le_two`:
  `R^{pub}_{α, β}(DISJ_n) ≤ 2` when `⌈n * (1 - β / α)⌉₊ ≤ log₂(1 / α)`.
* `Papers.toc_v012a009.privGapComplexity_disjointness_le`:
  `R^{priv}_{α, β}(DISJ_n) ≤ 4 * n * (1 - β / α) + 4 * log₂ n + 12`.
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {X Y : Type*}

/-! ### Scaling acceptance probabilities (public and private coins) -/

/-- Public-coin acceptance scaling: with probability `p ∈ [0, 1]` run `μ`, otherwise reject with
0 communication. -/
noncomputable def pubScale (μ : PublicCoin X Y Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PublicCoin X Y Bool :=
  (PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp)).bind fun b => if b then μ else PMF.pure (Protocol.output false)

/-- Depth of `pubScale μ p` is at most `μ.depth`. -/
theorem depth_pubScale_le (μ : PublicCoin X Y Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (pubScale μ hp0 hp1).depth ≤ μ.depth := by
  classical
  refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
  rw [pubScale, PMF.mem_support_bind_iff] at hq
  obtain ⟨b, -, hqb⟩ := hq
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hqb
    subst hqb
    simp
  · simp only [↓reduceIte] at hqb
    exact PublicCoin.depth_le_depth hqb

/-- Acceptance probability of `pubScale μ p` is `p * pubAcceptProb μ x y`. -/
theorem pubAcceptProb_pubScale (μ : PublicCoin X Y Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : X) (y : Y) :
    pubAcceptProb (pubScale μ hp0 hp1) x y = p * pubAcceptProb μ x y := by
  classical
  rw [pubAcceptProb_eq_map_true, pubAcceptProb_eq_map_true, pubScale, PMF.map_bind,
    PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have h0 : (PMF.map (fun p : Protocol X Y Bool => p.run x y)
      (PMF.pure (Protocol.output false))) true = 0 := by
    rw [PMF.map_apply]
    simp only [PMF.pure_apply, tsum_eq_zero_iff]
    intro p
    by_cases hp : p = Protocol.output false
    · subst hp; simp
    · simp [hp]
  simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, h0, mul_zero, add_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0]

/-- Scaling a public-coin `(α, β)`-protocol by `p ∈ [0, 1]` yields a `(p * α, p * β)`-protocol. -/
theorem PubSolvesGap.scale {μ : PublicCoin X Y Bool} {α β p : ℝ} {f : X → Y → Bool}
    (hμ : PubSolvesGap μ α β f) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PubSolvesGap (pubScale μ hp0 hp1) (p * α) (p * β) f := by
  constructor <;> intro x y hf <;> rw [pubAcceptProb_pubScale]
  · exact mul_le_mul_of_nonneg_left (hμ.1 x y hf) hp0
  · exact mul_le_mul_of_nonneg_left (hμ.2 x y hf) hp0

/-- Private-coin dyadic acceptance scaling: Alice flips `c` fresh coins, sends `true` iff the coin
index is `< m` (probability `m / 2 ^ c`) and then runs `P`, else sends `false` and outputs `false`.
-/
noncomputable def privScaleDyadic {a b : ℕ} (P : PrivateCoin a b X Y Bool) (c m : ℕ) :
    PrivateCoin (c + a) b X Y Bool :=
  let eC : BitString c ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq BitString.card
  let splitL : BitString (c + a) → BitString c := fun w i => w (Fin.castAdd a i)
  let splitR : BitString (c + a) → BitString a := fun w i => w (Fin.natAdd c i)
  Protocol.alice
    (fun xw => decide ((eC (splitL xw.2)).val < m))
    (Protocol.output false)
    (P.comap (fun xw => (xw.1, splitR xw.2)) id)

/-- Depth of `privScaleDyadic P c m` is `P.depth + 1`. -/
theorem depth_privScaleDyadic {a b : ℕ} (P : PrivateCoin a b X Y Bool) (c m : ℕ) :
    (privScaleDyadic P c m).depth = P.depth + 1 := by
  simp [privScaleDyadic]

/-- Acceptance probability of `privScaleDyadic P c m` for `m ≤ 2 ^ c` is
`(m / 2 ^ c) * privAcceptProb P x y`. -/
theorem privAcceptProb_privScaleDyadic {a b : ℕ} (P : PrivateCoin a b X Y Bool)
    {c m : ℕ} (hm : m ≤ 2 ^ c) (x : X) (y : Y) :
    privAcceptProb (privScaleDyadic P c m) x y =
      ((m : ℝ) / (2 : ℝ) ^ c) * privAcceptProb P x y := by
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
  have hcard_prod : (Finset.univ.filter fun rw : BitString (c + a) × BitString b =>
        (privScaleDyadic P c m).run (x, rw.1) (y, rw.2) = true).card =
      (Finset.univ.filter fun w₁ : BitString c => (eC w₁).val < m).card *
      (Finset.univ.filter fun rw : BitString a × BitString b =>
        P.run (x, rw.1) (y, rw.2) = true).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun rw _ => ((eSplit rw.1).1, ((eSplit rw.1).2, rw.2))) ?_ ?_ ?_
    · intro rw hrw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hrw ⊢
      simp only [privScaleDyadic, Protocol.run_alice, Protocol.run_output, Protocol.run_comap,
        id_eq] at hrw
      by_cases hlt : (eC (fun i => rw.1 (Fin.castAdd a i))).val < m
      · have hlt' := hlt
        dsimp only [eC] at hlt'
        simp only [hlt', decide_true, Bool.cond_true] at hrw
        exact ⟨hlt, hrw⟩
      · have hlt' := hlt
        dsimp only [eC] at hlt'
        simp only [hlt', decide_false, Bool.cond_false] at hrw
        exact Bool.noConfusion hrw
    · intro rw₁ _ rw₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (eSplit.injective (Prod.ext h.1 h.2.1)) h.2.2
    · rintro ⟨w₁, w₂, wB⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
      refine ⟨(eSplit.symm (w₁, w₂), wB), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (fun i => eSplit.symm (w₁, w₂) (Fin.castAdd a i)) = w₁ :=
        congrArg Prod.fst (eSplit.apply_symm_apply (w₁, w₂))
      have h2 : (fun i => eSplit.symm (w₁, w₂) (Fin.natAdd c i)) = w₂ :=
        congrArg Prod.snd (eSplit.apply_symm_apply (w₁, w₂))
      simp only [privScaleDyadic, Protocol.run_alice, Protocol.run_output, Protocol.run_comap,
        id_eq, h1, h2]
      dsimp only [eC] at h
      simp [h.1, h.2]
  have hcard_m : (Finset.univ.filter fun w₁ : BitString c => (eC w₁).val < m).card = m := by
    have h1 : (Finset.univ.filter fun w₁ : BitString c => (eC w₁).val < m).card =
        (Finset.range m).card := by
      refine Finset.card_bij (fun w₁ _ => (eC w₁).val) ?_ ?_ ?_
      · intro w₁ hw₁; simpa [Finset.mem_range] using hw₁
      · intro w₁ _ w₂ _ h; exact eC.injective (Fin.ext h)
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨eC.symm ⟨j, lt_of_lt_of_le hj hm⟩, by simp [hj], by simp⟩
    rw [h1, Finset.card_range]
  rw [hcard_prod, hcard_m, Nat.cast_mul, pow_add]
  ring

/-- Dyadic density: for any `0 ≤ l < u` with `l ≤ 1`, there exist `c m : ℕ` with `m ≤ 2 ^ c` and
`l ≤ m / 2 ^ c < u`. -/
theorem exists_dyadic_in_Ico {l u : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hlu : l < u) :
    ∃ c m : ℕ, m ≤ 2 ^ c ∧ l ≤ (m : ℝ) / (2 : ℝ) ^ c ∧ (m : ℝ) / (2 : ℝ) ^ c < u := by
  set c := Nat.clog 2 ⌈2 / (u - l)⌉₊
  have hc_ge : 2 / (u - l) ≤ (2 : ℝ) ^ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ c < u - l := by
    rw [div_lt_iff₀ h2c_pos]
    have h := (div_le_iff₀ (by linarith : 0 < u - l)).mp hc_ge
    linarith
  set m := ⌈l * (2 : ℝ) ^ c⌉₊
  refine ⟨c, m, ?_, ?_, ?_⟩
  · have hle : l * (2 : ℝ) ^ c ≤ ((2 ^ c : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact Nat.ceil_le.mpr hle
  · rw [le_div_iff₀ h2c_pos]
    exact Nat.le_ceil _
  · rw [div_lt_iff₀ h2c_pos]
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hl0 h2c_pos.le)
    have h1 := (div_lt_iff₀ h2c_pos).mp hinv_lt
    linarith

/-- Strict-gap private-coin scaling: if `P` has `1`-input acceptance `1` and `0`-input acceptance
`≤ γ < β / α` (for `0 ≤ β < α ≤ 1`), then there exists a private-coin `(α, β)`-protocol of depth
at most `P.depth + 1`. -/
theorem exists_privSolvesGap_of_strict_ratio {a b : ℕ} {P : PrivateCoin a b X Y Bool}
    {f : X → Y → Bool} {α β γ : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ : γ < β / α) (hP : PrivSolvesGap P 1 γ f) :
    ∃ (a' b' : ℕ) (Q : PrivateCoin a' b' X Y Bool),
      PrivSolvesGap Q α β f ∧ Q.depth ≤ P.depth + 1 := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · exact ⟨a, b, P, hP.mono hα1 hβ0, Nat.le_succ _⟩
  · have hlt : α < β / γ := by
      rw [lt_div_iff₀ hγ_pos]
      have := (lt_div_iff₀ hα0).mp hγ
      linarith
    obtain ⟨c, m, hm, hge, hlt'⟩ := exists_dyadic_in_Ico hα0.le hα1 hlt
    refine ⟨c + a, b, privScaleDyadic P c m, ?_, by rw [depth_privScaleDyadic]⟩
    constructor <;> intro x y hf <;> rw [privAcceptProb_privScaleDyadic P hm]
    · calc α ≤ (m : ℝ) / (2 : ℝ) ^ c := hge
        _ = (m : ℝ) / (2 : ℝ) ^ c * 1 := (mul_one _).symm
        _ ≤ (m : ℝ) / (2 : ℝ) ^ c * privAcceptProb P x y :=
            mul_le_mul_of_nonneg_left (hP.1 x y hf) (by positivity)
    · calc (m : ℝ) / (2 : ℝ) ^ c * privAcceptProb P x y
          ≤ (m : ℝ) / (2 : ℝ) ^ c * γ :=
            mul_le_mul_of_nonneg_left (hP.2 x y hf) (by positivity)
        _ ≤ (β / γ) * γ := mul_le_mul_of_nonneg_right hlt'.le hγ_pos.le
        _ = β := div_mul_cancel₀ β hγ_pos.ne'

/-! ### Section 2.1: Basic, guessing, and interpolating public-coin protocols for `DISJ_n` -/

/-- Double-counting binomial identity for subset sampling: for any `j : Fin n` and `s ≤ n`,
`n * |{S ∈ powersetCard s univ | j ∉ S}| = (n - s) * |powersetCard s univ|`. -/
private theorem card_powersetCard_erase_mul {n s : ℕ} (j : Fin n) :
    n * ((Finset.univ.erase j).powersetCard s).card =
      (n - s) * ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
  classical
  have hsame (i : Fin n) : ((Finset.univ.erase i).powersetCard s).card =
      ((Finset.univ.erase j).powersetCard s).card := by
    simp only [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ i : Fin n, ((Finset.univ.erase i).powersetCard s).card =
      n * ((Finset.univ.erase j).powersetCard s).card := by
    simp_rw [hsame]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ i : Fin n, ((Finset.univ.erase i).powersetCard s).card =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (Finset.univ \ S).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have hrew (i : Fin n) :
        ∑ _S ∈ (Finset.univ.erase i).powersetCard s, 1 =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, if i ∉ S then 1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and,
        Finset.subset_erase]
      tauto
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  have h3 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (Finset.univ \ S).card =
      (n - s) * ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
    have hcard (S : Finset (Fin n)) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s) :
        (Finset.univ \ S).card = n - s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Single-subset deterministic protocol for `DISJ_n`: Alice sends `x|_S` (`s` bits) and Bob
outputs `DISJ(x|_S, y|_S)` (1 bit). -/
noncomputable def subsetDisjProtocol {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Protocol (BitString n) (BitString n) Bool :=
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  Protocol.aliceSend s (fun x i => x (eS i).1) fun m =>
    Protocol.bob (fun y => decide (∀ i : Fin s, (m i && y (eS i).1) = false))
      (Protocol.output false) (Protocol.output true)

/-- Depth of `subsetDisjProtocol` is at most `s + 1`. -/
theorem depth_subsetDisjProtocol_le {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    (subsetDisjProtocol S hS).depth ≤ s + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp

/-- `subsetDisjProtocol S hS` accepts `(x, y)` iff `x` and `y` are disjoint on `S`. -/
theorem run_subsetDisjProtocol {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x y : BitString n) :
    (subsetDisjProtocol S hS).run x y = true ↔ ∀ j ∈ S, (x j && y j) = false := by
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  have hrun : (subsetDisjProtocol S hS).run x y =
      decide (∀ i : Fin s, (x (eS i).1 && y (eS i).1) = false) := by
    simp only [subsetDisjProtocol, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output]
    cases decide (∀ i : Fin s, (x (eS i).1 && y (eS i).1) = false) <;> rfl
  rw [hrun, decide_eq_true_eq]
  constructor
  · intro h j hj
    simpa [eS] using h (eS.symm ⟨j, hj⟩)
  · intro h i
    exact h (eS i).1 (eS i).2

/-- **Basic public-coin protocol `Π`** (Section 2.1): pick a uniformly random `s`-subset `S ⊆ [n]`
and run `subsetDisjProtocol S`. -/
noncomputable def basicPubProtocol (n s : ℕ) (hs : s ≤ n) :
    PublicCoin (BitString n) (BitString n) Bool :=
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hs
  (PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard s) hne).map fun S =>
    if hS : S.card = s then subsetDisjProtocol S hS else Protocol.output true

/-- Depth of `basicPubProtocol n s hs` is at most `s + 1`. -/
theorem depth_basicPubProtocol_le (n s : ℕ) (hs : s ≤ n) :
    (basicPubProtocol n s hs).depth ≤ ((s + 1 : ℕ) : ℕ∞) := by
  refine PMF.maxCost_map_le_of_le Protocol.depth _ _ fun S _ => ?_
  split_ifs with hS
  · exact_mod_cast depth_subsetDisjProtocol_le S hS
  · simp

/-- `basicPubProtocol n s hs` solves `DISJ_n` with thresholds `(1, 1 - s / n)` (for `0 < n`). -/
theorem basicPubProtocol_solves {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    PubSolvesGap (basicPubProtocol n s hs) 1 (1 - (s : ℝ) / n) disjointness := by
  classical
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hs
  set U := (Finset.univ : Finset (Fin n)).powersetCard s
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hprob (x y : BitString n) :
      pubAcceptProb (basicPubProtocol n s hs) x y =
        ((U.filter fun S => ∀ j ∈ S, (x j && y j) = false).card : ℝ) / (U.card : ℝ) := by
    rw [basicPubProtocol, pubAcceptProb_map_eq_sum, Finset.card_filter, Nat.cast_sum,
      Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hS' : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s := hS
      have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      simp only [hcard, ↓reduceDIte, run_subsetDisjProtocol, PMF.uniformOfFinset_apply, hS',
        ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      split_ifs <;> simp [U]
    · intro S _ hS
      have hS' : S ∉ (Finset.univ : Finset (Fin n)).powersetCard s := hS
      simp [PMF.uniformOfFinset_apply, hS']
  constructor
  · intro x y hxy
    rw [hprob]
    have hall : (U.filter fun S => ∀ j ∈ S, (x j && y j) = false) = U := by
      ext S
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _ j _
      simp only [disjointness, decide_eq_true_eq] at hxy
      exact hxy j
    rw [hall, div_self hU_pos.ne']
  · intro x y hxy
    rw [hprob]
    simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
    obtain ⟨j₀, hj₀⟩ := hxy
    have hsub : (U.filter fun S => ∀ j ∈ S, (x j && y j) = false) ⊆
        (Finset.univ.erase j₀).powersetCard s := by
      intro S hS
      simp only [Finset.mem_filter, U, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_erase] at hS ⊢
      exact ⟨fun hj0_mem => hj₀ (hS.2 j₀ hj0_mem), hS.1⟩
    have hcard_le : (U.filter fun S => ∀ j ∈ S, (x j && y j) = false).card ≤
        ((Finset.univ.erase j₀).powersetCard s).card := Finset.card_le_card hsub
    have hbinom := card_powersetCard_erase_mul (s := s) j₀
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hbinomR : (n : ℝ) * (((Finset.univ.erase j₀).powersetCard s).card : ℝ) =
        ((n : ℝ) - s) * (U.card : ℝ) := by
      have hsub_cast : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := Nat.cast_sub hs
      have h1 : ((n * ((Finset.univ.erase j₀).powersetCard s).card : ℕ) : ℝ) =
          (((n - s) * U.card : ℕ) : ℝ) := by exact_mod_cast hbinom
      simpa [Nat.cast_mul, hsub_cast] using h1
    have hleR : ((U.filter fun S => ∀ j ∈ S, (x j && y j) = false).card : ℝ) ≤
        (((Finset.univ.erase j₀).powersetCard s).card : ℝ) := by exact_mod_cast hcard_le
    calc ((U.filter fun S => ∀ j ∈ S, (x j && y j) = false).card : ℝ) / (U.card : ℝ)
        ≤ (((Finset.univ.erase j₀).powersetCard s).card : ℝ) / (U.card : ℝ) :=
          div_le_div_of_nonneg_right hleR hU_pos.le
      _ = ((n : ℝ) - s) / n := by
          rw [div_eq_div_iff hU_pos.ne' hn_pos.ne']
          linarith
      _ = 1 - (s : ℝ) / n := by field_simp [hn_pos.ne']

/-- **Section 2.1 public-coin upper bound**: for all `n ≥ 1`, `0 < α ≤ 1`, `0 ≤ β < α`,
`R^{pub}_{α, β}(DISJ_n) ≤ ⌈n * (1 - β / α)⌉₊ + 1`. -/
theorem pubGapComplexity_disjointness_le {n : ℕ} (hn : 0 < n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1) :
    pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≤
      (⌈(n : ℝ) * (1 - β / α)⌉₊ + 1 : ℕ) := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  set s := min n ⌈(n : ℝ) * (1 - β / α)⌉₊
  have hs_le_n : s ≤ n := min_le_left _ _
  have hs_le_ceil : s ≤ ⌈(n : ℝ) * (1 - β / α)⌉₊ := min_le_right _ _
  have hratio : 1 - (s : ℝ) / n ≤ β / α := by
    by_cases h : n ≤ ⌈(n : ℝ) * (1 - β / α)⌉₊
    · have hsn : s = n := min_eq_left h
      rw [hsn, div_self (by exact_mod_cast hn.ne'), sub_self]
      positivity
    · have hsc : s = ⌈(n : ℝ) * (1 - β / α)⌉₊ := min_eq_right (le_of_not_ge h)
      rw [hsc]
      have hge : (n : ℝ) * (1 - β / α) ≤ (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) := Nat.le_ceil _
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hdiv : 1 - β / α ≤ (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]; linarith
      linarith
  have hbase := (basicPubProtocol_solves hn hs_le_n).mono le_rfl hratio
  have hscaled := hbase.scale hα0.le hα1
  have hscaled' : PubSolvesGap (pubScale (basicPubProtocol n s hs_le_n) hα0.le hα1) α β
      disjointness := by
    simpa [mul_one, mul_div_cancel₀ β hα0.ne'] using hscaled
  refine (pubGapComplexity_le_depth hscaled').trans ?_
  have hadd : ((s + 1 : ℕ) : ℕ∞) ≤ ((⌈(n : ℝ) * (1 - β / α)⌉₊ + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right hs_le_ceil 1
  exact (depth_pubScale_le _ _ _).trans ((depth_basicPubProtocol_le n s hs_le_n).trans hadd)

/-- Canonical enumeration of a subset `S ⊆ Fin n` of cardinality `s`. -/
private noncomputable def equivOfCardEq {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Fin s ≃ S :=
  (Fintype.equivFinOfCardEq (by simp [hS])).symm

/-- Single-sample deterministic protocol used inside `pubInterpolateProtocol`: given `S` of size
`s` and a guessed `k`-bit prefix `g` for `x|_S`, Alice checks `g` (1 bit) and sends the remaining
`s - k` bits; Bob outputs `DISJ(x|_S, y|_S)` (1 bit). -/
private noncomputable def interpSampleProtocol {n s k : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (hks : k ≤ s) (g : BitString k) : Protocol (BitString n) (BitString n) Bool :=
  let eS := equivOfCardEq S hS
  Protocol.alice
    (fun x => decide (∀ i : Fin k, x (eS (Fin.castLE hks i)).1 = g i))
    (Protocol.output false)
    (Protocol.aliceSend (s - k)
      (fun x j => x (eS ⟨k + j.val, by omega⟩).1)
      fun rest =>
        Protocol.bob
          (fun y =>
            decide ((∀ i : Fin k, (g i && y (eS (Fin.castLE hks i)).1) = false) ∧
              (∀ j : Fin (s - k), (rest j && y (eS ⟨k + j.val, by omega⟩).1) = false)))
          (Protocol.output false)
          (Protocol.output true))

private theorem depth_interpSampleProtocol_le {n s k : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (hks : k ≤ s) (g : BitString k) :
    (interpSampleProtocol S hS hks g).depth ≤ s - k + 2 := by
  simp only [interpSampleProtocol, Protocol.depth_alice, Protocol.depth_output, Nat.zero_max]
  exact Nat.add_le_add_right (Protocol.depth_aliceSend_le (d := 1) fun _ => by simp) 1

private theorem run_interpSampleProtocol {n s k : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (hks : k ≤ s) (g : BitString k) (x y : BitString n) :
    (interpSampleProtocol S hS hks g).run x y = true ↔
      (g = fun i => x (equivOfCardEq S hS (Fin.castLE hks i)).1) ∧
        (subsetDisjProtocol S hS).run x y = true := by
  simp only [interpSampleProtocol, Protocol.run_alice, Protocol.run_output, Protocol.run_aliceSend,
    Protocol.run_bob]
  by_cases hg : ∀ i : Fin k, x (equivOfCardEq S hS (Fin.castLE hks i)).1 = g i
  · have hg_eq : g = fun i => x (equivOfCardEq S hS (Fin.castLE hks i)).1 :=
      funext fun i => (hg i).symm
    subst hg_eq
    simp only [implies_true, decide_true, Bool.cond_true, true_and]
    rw [run_subsetDisjProtocol S hS]
    have hbool : ∀ P : Prop, [Decidable P] → (cond (decide P) true false = true ↔ P) := by
      intro P _; by_cases hP : P <;> simp [hP]
    rw [hbool]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      set idx := (equivOfCardEq S hS).symm ⟨j, hj⟩
      have hidx : (equivOfCardEq S hS idx).1 = j := by simp [idx]
      rw [← hidx]
      by_cases hlt : idx.val < k
      · exact h1 ⟨idx.val, hlt⟩
      · have hge : k ≤ idx.val := not_lt.mp hlt
        have hsub : idx.val - k < s - k := by omega
        have heq : (⟨k + (idx.val - k), by omega⟩ : Fin s) = idx := Fin.ext (by dsimp; omega)
        simpa [heq] using h2 ⟨idx.val - k, hsub⟩
    · intro h
      exact ⟨fun i => h _ (equivOfCardEq S hS _).2, fun j => h _ (equivOfCardEq S hS _).2⟩
  · have hg_ne : g ≠ fun i => x (equivOfCardEq S hS (Fin.castLE hks i)).1 := fun h =>
      hg fun i => (congrFun h i).symm
    simp [hg, hg_ne]

/-- **Interpolating public-coin protocol** (Section 2.1): for `k ≤ s ≤ n`, sample `S` of size `s`
and publicly guess the first `k` bits of `x|_S`. Alice sends 1 bit indicating whether the guess is
correct and (if so) the remaining `s - k` bits; Bob sends 1 bit for `DISJ(x|_S, y|_S)`.
Cost is `≤ s - k + 2`, with acceptance `(1/2^k)` on `1`-inputs and `≤ (1/2^k)*(1 - s/n)` on
`0`-inputs. Setting `k = s` gives the 2-bit guessing protocol for Theorem 1.5. -/
noncomputable def pubInterpolateProtocol (n s k : ℕ) (hs : s ≤ n) (hks : k ≤ s) :
    PublicCoin (BitString n) (BitString n) Bool :=
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hs
  let U := (Finset.univ : Finset (Fin n)).powersetCard s
  ((PMF.uniformOfFinset U hne).bind fun S =>
    (PMF.uniformOfFintype (BitString k)).map (S, ·)).map fun Sg : Finset (Fin n) × BitString k =>
    if hS : Sg.1.card = s then interpSampleProtocol Sg.1 hS hks Sg.2 else Protocol.output false

/-- Depth of `pubInterpolateProtocol n s k hs hks` is at most `s - k + 2`. -/
theorem depth_pubInterpolateProtocol_le (n s k : ℕ) (hs : s ≤ n) (hks : k ≤ s) :
    (pubInterpolateProtocol n s k hs hks).depth ≤ ((s - k + 2 : ℕ) : ℕ∞) := by
  refine PMF.maxCost_map_le_of_le Protocol.depth _ _ fun Sg _ => ?_
  split_ifs with hS
  · exact_mod_cast depth_interpSampleProtocol_le Sg.1 hS hks Sg.2
  · simp

/-- `pubInterpolateProtocol n s k hs hks` solves `DISJ_n` with thresholds
`((1/2)^k, (1/2)^k * (1 - s/n))`. -/
theorem pubInterpolateProtocol_solves {n s k : ℕ} (hn : 0 < n) (hs : s ≤ n) (hks : k ≤ s) :
    PubSolvesGap (pubInterpolateProtocol n s k hs hks) ((1 / 2 : ℝ) ^ k)
      ((1 / 2 : ℝ) ^ k * (1 - (s : ℝ) / n)) disjointness := by
  classical
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hs
  set U := (Finset.univ : Finset (Fin n)).powersetCard s
  -- Relate acceptance probability directly to `basicPubProtocol`.
  have hprob (x y : BitString n) :
      pubAcceptProb (pubInterpolateProtocol n s k hs hks) x y =
        (1 / 2 : ℝ) ^ k * pubAcceptProb (basicPubProtocol n s hs) x y := by
    rw [pubInterpolateProtocol, pubAcceptProb_map_eq_sum, Fintype.sum_prod_type]
    have hpair (S : Finset (Fin n)) (g : BitString k) :
        (((PMF.uniformOfFinset U hne).bind fun S' =>
            (PMF.uniformOfFintype (BitString k)).map (S', ·)) (S, g)).toReal =
          ((PMF.uniformOfFinset U hne) S).toReal *
            ((PMF.uniformOfFintype (BitString k)) g).toReal := by
      simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single S]
      · rw [Finset.sum_eq_single g]
        · by_cases hSU : S ∈ U <;> simp [hSU, ENNReal.toReal_mul]
        · intro g' _ hg'; simp [Ne.symm hg']
        · intro h; exact absurd (Finset.mem_univ g) h
      · intro S' _ hS'
        simp [Ne.symm hS']
      · intro h; exact absurd (Finset.mem_univ S) h
    rw [basicPubProtocol, pubAcceptProb_map_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ U
    · have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      let g₀ : BitString k := fun i => x (equivOfCardEq S hScard (Fin.castLE hks i)).1
      have h2k : ((PMF.uniformOfFintype (BitString k)) g₀).toReal = (1 / 2 : ℝ) ^ k := by
        simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div, inv_pow]
      have hsum_single :
          ∑ g : BitString k,
            (if (if hS' : S.card = s then interpSampleProtocol S hS' hks g
              else Protocol.output false).run x y = true then
              (((PMF.uniformOfFinset U hne).bind fun S' =>
                (PMF.uniformOfFintype (BitString k)).map (S', ·)) (S, g)).toReal
            else 0) =
          if (subsetDisjProtocol S hScard).run x y = true then
            ((PMF.uniformOfFinset U hne) S).toReal * (1 / 2 : ℝ) ^ k
          else 0 := by
        rw [Finset.sum_eq_single g₀]
        · simp only [hScard, ↓reduceDIte, run_interpSampleProtocol, g₀, true_and, hpair, h2k]
        · intro g _ hg
          simp [hScard, run_interpSampleProtocol, hg, g₀]
        · intro h; exact absurd (Finset.mem_univ g₀) h
      rw [hsum_single]
      simp only [hScard, ↓reduceDIte]
      split_ifs <;> ring
    · have h0 : ((PMF.uniformOfFinset U hne) S).toReal = 0 := by
        simp [PMF.uniformOfFinset_apply, hS]
      have hsum0 :
          ∑ g : BitString k,
            (if (if hS' : S.card = s then interpSampleProtocol S hS' hks g
              else Protocol.output false).run x y = true then
              (((PMF.uniformOfFinset U hne).bind fun S' =>
                (PMF.uniformOfFintype (BitString k)).map (S', ·)) (S, g)).toReal
            else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => by rw [hpair S g, h0, zero_mul]; simp
      rw [hsum0, h0]
      simp
  have hbasic := basicPubProtocol_solves hn hs
  constructor <;> intro x y hf <;> rw [hprob]
  · calc (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ k * pubAcceptProb (basicPubProtocol n s hs) x y :=
          mul_le_mul_of_nonneg_left (hbasic.1 x y hf) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hbasic.2 x y hf) (by positivity)

/-- **High-regime 2-bit public-coin upper bound** (Theorem 1.5, second branch):
for `n ≥ 1`, `0 < α ≤ 1`, `0 ≤ β < α`, if `⌈n * (1 - β / α)⌉₊ ≤ log₂(1 / α)`, then
`R^{pub}_{α, β}(DISJ_n) ≤ 2`. -/
theorem pubGapComplexity_disjointness_le_two {n : ℕ} (hn : 0 < n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α)
    (hhigh : (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) ≤ Real.logb 2 (1 / α)) :
    pubGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≤ 2 := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  set s := min n ⌈(n : ℝ) * (1 - β / α)⌉₊
  have hs_le_n : s ≤ n := min_le_left _ _
  have hs_le_ceil : (s : ℝ) ≤ (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) := by
    exact_mod_cast min_le_right n ⌈(n : ℝ) * (1 - β / α)⌉₊
  have hratio : 1 - (s : ℝ) / n ≤ β / α := by
    by_cases h : n ≤ ⌈(n : ℝ) * (1 - β / α)⌉₊
    · have hsn : s = n := min_eq_left h
      rw [hsn, div_self (by exact_mod_cast hn.ne'), sub_self]
      positivity
    · have hsc : s = ⌈(n : ℝ) * (1 - β / α)⌉₊ := min_eq_right (le_of_not_ge h)
      rw [hsc]
      have hge : (n : ℝ) * (1 - β / α) ≤ (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) := Nat.le_ceil _
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hdiv : 1 - β / α ≤ (⌈(n : ℝ) * (1 - β / α)⌉₊ : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]; linarith
      linarith
  have hα_le_pow : α ≤ (1 / 2 : ℝ) ^ s := by
    have hlog : (s : ℝ) ≤ Real.logb 2 (1 / α) := hs_le_ceil.trans hhigh
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
    rw [Real.rpow_natCast, Real.rpow_logb two_pos one_lt_two.ne' (by positivity)] at hpow
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hα0).mp hpow
    linarith
  set p : ℝ := α * (2 : ℝ) ^ s
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [one_div, inv_pow] at hα_le_pow
    have := mul_le_mul_of_nonneg_right hα_le_pow (by positivity : (0 : ℝ) ≤ 2 ^ s)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hguess := (pubInterpolateProtocol_solves hn hs_le_n le_rfl).mono le_rfl
    (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hscaled := hguess.scale hp0 hp1
  have hpa : p * (1 / 2 : ℝ) ^ s = α := by
    dsimp only [p]; rw [one_div, inv_pow]; field_simp
  have hpb : p * ((1 / 2 : ℝ) ^ s * (β / α)) = β := by
    rw [← mul_assoc, hpa, mul_div_cancel₀ β hα0.ne']
  rw [hpa, hpb] at hscaled
  refine (pubGapComplexity_le_depth hscaled).trans ?_
  refine (depth_pubScale_le _ _ _).trans ?_
  simpa using depth_pubInterpolateProtocol_le n s s hs_le_n le_rfl

/-! ### Section 2.1: Private-coin upper bound via Hoeffding sparsification -/

/-- For `0 ≤ Δ ≤ 1 / 4`, `Real.exp (-4 * Δ) ≤ 1 - 2 * Δ`. -/
private theorem exp_neg_four_mul_le {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 4) :
    Real.exp (-4 * Δ) ≤ 1 - 2 * Δ := by
  have hexp : 1 + 4 * Δ ≤ Real.exp (4 * Δ) := by linarith [Real.add_one_le_exp (4 * Δ)]
  have hpos : 0 < 1 + 4 * Δ := by linarith
  have hinv : Real.exp (-4 * Δ) ≤ (1 + 4 * Δ)⁻¹ := by
    rw [show -4 * Δ = -(4 * Δ) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hexp
  have halg : (1 + 4 * Δ)⁻¹ ≤ 1 - 2 * Δ := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  exact hinv.trans halg

/-- Helper: `4 ^ n * exp (-4 * n) < 1` for `0 < n`. -/
private theorem four_pow_mul_exp_neg_four_lt_one {n : ℕ} (hn : 0 < n) :
    (4 : ℝ) ^ n * Real.exp (-(4 * (n : ℝ))) < 1 := by
  have h4 : (4 : ℝ) < Real.exp 4 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4e : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h2gt : (4 : ℝ) < Real.exp 2 := by nlinarith
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h4 (by norm_num) hn.ne'

/-- **Section 2.1 private-coin upper bound**: for all `n ≥ 2` and `0 ≤ β < α ≤ 1`,
`R^{priv}_{α, β}(DISJ_n) ≤ 4 * n * (1 - β / α) + 4 * log₂ n + 12`. -/
theorem privGapComplexity_disjointness_le {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α ≤ 1) :
    ((privGapComplexity α β (disjointness : BitString n → BitString n → Bool)).toNat : ℝ) ≤
      4 * (n : ℝ) * (1 - β / α) + 4 * Real.logb 2 n + 12 := by
  classical
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by linarith)
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  set Δ : ℝ := 1 - β / α with hΔdef
  have hΔ_pos : 0 < Δ := by
    rw [hΔdef, sub_pos, div_lt_one hα0]; exact hβα
  have hΔ_le1 : Δ ≤ 1 := by
    rw [hΔdef]; linarith [div_nonneg hβ0 hα0.le]
  have hne_top : privGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1))
      ((privGapComplexity_le_protocol hα1 hβ0).trans (Protocol.ecomplexityFun_le_succ _))
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hu, ENat.toNat_natCast]
  -- Helper to transfer a depth bound `d` on a valid protocol to `(u : ℝ) ≤ d`.
  have hle_of_proto : ∀ {a b : ℕ} (P : PrivateCoin a b (BitString n) (BitString n) Bool),
      PrivSolvesGap P α β disjointness → (u : ℝ) ≤ (P.depth : ℝ) := fun P hP => by
    have h1 := privGapComplexity_le_depth hP
    rw [← hu] at h1
    exact_mod_cast Nat.cast_le.mp h1
  -- Case 1: `1 / 4 ≤ Δ` — deterministic send-all protocol has depth `≤ n + 1`.
  by_cases hcase1 : 1 / 4 ≤ Δ
  · have hdet : privGapComplexity α β (disjointness : BitString n → BitString n → Bool) ≤ n + 1 :=
      (privGapComplexity_le_protocol hα1 hβ0).trans (Protocol.ecomplexityFun_le_succ _)
    rw [← hu] at hdet
    have hu_le : (u : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.cast_le.mp hdet
    nlinarith
  push Not at hcase1
  -- Case 2: `Δ ≤ 1 / (2 * n)` — single random index in `Fin (2^k)` (`k = ⌈log₂ n⌉`).
  by_cases hcase2 : Δ ≤ 1 / (2 * (n : ℝ))
  · set k := Nat.clog 2 n
    have hnk : n ≤ 2 ^ k := Nat.le_pow_clog one_lt_two n
    have hk_pos : 0 < k := Nat.clog_pos one_lt_two (by omega)
    have h2k_lt : (2 : ℝ) ^ k < 2 * (n : ℝ) := by
      have hpred : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases hk' : k with
        | zero => omega
        | succ k' => simp [pow_succ, mul_comm]
      exact_mod_cast (by omega : 2 ^ k < 2 * n)
    let eK : BitString k ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq BitString.card
    let P : PrivateCoin k 0 (BitString n) (BitString n) Bool :=
      Protocol.aliceSend k Prod.snd fun r =>
        Protocol.alice
          (fun xw => if h : (eK r).val < n then xw.1 ⟨(eK r).val, h⟩ else false)
          (Protocol.output true)
          (Protocol.bob
            (fun yw => if h : (eK r).val < n then !yw.1 ⟨(eK r).val, h⟩ else true)
            (Protocol.output false) (Protocol.output true))
    have hP_depth : P.depth ≤ k + 2 :=
      Protocol.depth_aliceSend_le fun _ => by simp
    have hP_solves : PrivSolvesGap P 1 (1 - 1 / (2 : ℝ) ^ k) disjointness := by
      have hprob (x y : BitString n) :
          privAcceptProb P x y =
            ((Finset.univ.filter fun r : BitString k =>
                ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false).card : ℝ) /
              (2 : ℝ) ^ k := by
        rw [privAcceptProb_eq_card, pow_zero, mul_one]
        congr 1
        refine congrArg Nat.cast (Finset.card_bij (fun rw _ => rw.1) ?_ ?_ ?_)
        · intro rw hrw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrw ⊢
          intro hlt
          simp only [P, Protocol.run_aliceSend, Protocol.run_alice, Protocol.run_bob,
            Protocol.run_output, hlt, ↓reduceDIte] at hrw
          cases hx : x ⟨(eK rw.1).val, hlt⟩ <;> cases hy : y ⟨(eK rw.1).val, hlt⟩ <;>
            simp [hx, hy] at hrw ⊢
        · intro rw₁ _ rw₂ _ h; exact Prod.ext h (Subsingleton.elim _ _)
        · intro r hr
          refine ⟨(r, fun i => Fin.elim0 i), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          simp only [P, Protocol.run_aliceSend, Protocol.run_alice, Protocol.run_bob,
            Protocol.run_output]
          split_ifs with hlt
          · have := hr hlt
            cases hx : x ⟨(eK r).val, hlt⟩ <;> cases hy : y ⟨(eK r).val, hlt⟩ <;>
              simp [hx, hy] at this ⊢
          · rfl
      constructor
      · intro x y hxy
        rw [hprob]
        simp only [disjointness, decide_eq_true_eq] at hxy
        have hall : (Finset.univ.filter fun r : BitString k =>
            ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false) =
            Finset.univ := by
          ext r; simp [hxy]
        rw [hall, Finset.card_univ, BitString.card]
        push_cast; rw [div_self (by positivity)]
      · intro x y hxy
        rw [hprob]
        simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
        obtain ⟨i₀, hi₀⟩ := hxy
        let r₀ : BitString k := eK.symm ⟨i₀.val, lt_of_lt_of_le i₀.isLt hnk⟩
        have hr0_not : r₀ ∉ Finset.univ.filter fun r : BitString k =>
            ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀, Equiv.apply_symm_apply]
          intro h
          exact hi₀ (h i₀.isLt)
        have hcard_le : (Finset.univ.filter fun r : BitString k =>
            ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false).card ≤
            2 ^ k - 1 := by
          have hsub : (Finset.univ.filter fun r : BitString k =>
              ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false) ⊆
              Finset.univ.erase r₀ := by
            intro r hr
            exact Finset.mem_erase.mpr ⟨fun heq => hr0_not (heq ▸ hr), Finset.mem_univ r⟩
          exact (Finset.card_le_card hsub).trans (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, BitString.card])
        have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
        have hR : ((Finset.univ.filter fun r : BitString k =>
            ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false).card : ℝ) ≤
            (2 : ℝ) ^ k - 1 := by
          have hcast : (((2 ^ k - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ k - 1 := by
            rw [Nat.cast_sub h1le]; push_cast; rfl
          exact (Nat.cast_le.mpr hcard_le).trans_eq hcast
        calc ((Finset.univ.filter fun r : BitString k =>
              ∀ h : (eK r).val < n, (x ⟨(eK r).val, h⟩ && y ⟨(eK r).val, h⟩) = false).card : ℝ) /
            (2 : ℝ) ^ k
            ≤ ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hR (by positivity)
          _ = 1 - 1 / (2 : ℝ) ^ k := by field_simp
    have hγ_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 two_pos
      have : 1 / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr this
      linarith
    have hγ_lt : 1 - 1 / (2 : ℝ) ^ k < β / α := by
      have hinv : 1 / (2 * (n : ℝ)) < 1 / (2 : ℝ) ^ k := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        exact h2k_lt
      linarith
    obtain ⟨a', b', Q, hQ, hQd⟩ :=
      exists_privSolvesGap_of_strict_ratio hβ0 hβα hα1 hγ_nn hγ_lt hP_solves
    have huQ := hle_of_proto Q hQ
    have hk_bound : (k : ℝ) ≤ Real.logb 2 n + 1 := by
      have hpred : (2 : ℝ) ^ (k - 1) < (n : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hpred.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Nat.cast_sub hk_pos, Nat.cast_one] at hlog
      linarith
    have hQdR : (Q.depth : ℝ) ≤ (k : ℝ) + 3 := by
      exact_mod_cast hQd.trans (Nat.add_le_add_right hP_depth 1)
    nlinarith
  -- Case 3: `1 / (2 * n) < Δ < 1 / 4` — sample `s = ⌈4 n Δ⌉` indices with replacement and
  -- sparsify via Hoeffding's inequality (`PMF.pi_sum_ge_mean_add_card_mul`).
  push Not at hcase2
  set s := ⌈4 * (n : ℝ) * Δ⌉₊
  have hs_ge : 4 * (n : ℝ) * Δ ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 4 * (n : ℝ) * Δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set δ : ℝ := Δ / 2
  have hδ_pos : 0 < δ := by positivity
  set m := ⌈2 * (n : ℝ) / δ ^ 2⌉₊
  set k := Nat.clog 2 m
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_pow_clog one_lt_two m
  have h2k_ge : 2 * (n : ℝ) / δ ^ 2 ≤ (2 : ℝ) ^ k := (Nat.le_ceil _).trans hm_le_pow
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- Distribution `ν` over `s`-tuples of indices `Fin s → Fin n`.
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let ν : PMF (Fin s → Fin n) := PMF.uniformOfFintype (Fin s → Fin n)
  let S_pmf : PMF (BitString k → Fin s → Fin n) := PMF.pi fun _ : BitString k => ν
  let okTuple (x y : BitString n) (f : Fin s → Fin n) : Bool :=
    decide (∀ l : Fin s, (x (f l) && y (f l)) = false)
  -- For any `0`-input `(x, y)`, `E_{f ~ ν}[okTuple x y f] ≤ 1 - 2 * Δ`.
  have hmean_zero (x y : BitString n) (hxy : disjointness x y = false) :
      ∑ f : Fin s → Fin n, (ν f).toReal * (if okTuple x y f = true then (1 : ℝ) else 0) ≤
        1 - 2 * Δ := by
    simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
    obtain ⟨i₀, hi₀⟩ := hxy
    have hcard_le : (Finset.univ.filter fun f : Fin s → Fin n => okTuple x y f = true).card ≤
        (n - 1) ^ s := by
      let good := Finset.univ.filter fun f : Fin s → Fin n => ∀ l : Fin s, f l ≠ i₀
      have hsub : (Finset.univ.filter fun f : Fin s → Fin n => okTuple x y f = true) ⊆ good := by
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, okTuple, decide_eq_true_eq,
          good] at hf ⊢
        intro l hfl
        exact hi₀ (hfl ▸ hf l)
      have hgood_card : good.card = (n - 1) ^ s := by
        have hpi : good = Fintype.piFinset fun _ : Fin s => Finset.univ.erase i₀ := by
          ext f; simp [good]
        rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hsub).trans_eq hgood_card
    have hsum_eq :
        ∑ f : Fin s → Fin n, (ν f).toReal * (if okTuple x y f = true then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun f : Fin s → Fin n => okTuple x y f = true).card : ℝ) /
            (n : ℝ) ^ s := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hν : (ν f).toReal = 1 / (n : ℝ) ^ s := by
        simp [ν, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      rw [hν]
      split_ifs <;> ring
    rw [hsum_eq]
    have hcast : (((n - 1) ^ s : ℕ) : ℝ) = ((n : ℝ) - 1) ^ s := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hratio_le : ((n : ℝ) - 1) / n ≤ Real.exp (-(1 / (n : ℝ))) := by
      have : ((n : ℝ) - 1) / n = 1 + (-(1 / (n : ℝ))) := by field_simp [hnR_pos.ne']; ring
      rw [this]
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    have hfrac_nn : 0 ≤ ((n : ℝ) - 1) / n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact div_nonneg (by linarith) hnR_pos.le
    calc ((Finset.univ.filter fun f : Fin s → Fin n => okTuple x y f = true).card : ℝ) /
          (n : ℝ) ^ s
        ≤ (((n - 1) ^ s : ℕ) : ℝ) / (n : ℝ) ^ s :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = (((n : ℝ) - 1) / n) ^ s := by rw [hcast, div_pow]
      _ ≤ (Real.exp (-(1 / (n : ℝ)))) ^ s := pow_le_pow_left₀ hfrac_nn hratio_le s
      _ = Real.exp (-((s : ℝ) / n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-4 * Δ) := Real.exp_le_exp.mpr (by
            have : 4 * Δ ≤ (s : ℝ) / n := by rw [le_div_iff₀ hnR_pos]; linarith
            linarith)
      _ ≤ 1 - 2 * Δ := exp_neg_four_mul_le hΔ_pos.le hcase1.le
  -- Hoeffding union bound over all `0`-inputs `(x, y)`.
  let bad (xy : BitString n × BitString n) : Set (BitString k → Fin s → Fin n) :=
    if disjointness xy.1 xy.2 = false then
      {F | (1 - 2 * Δ + δ) * (2 : ℝ) ^ k ≤
        ∑ j : BitString k, if okTuple xy.1 xy.2 (F j) = true then (1 : ℝ) else 0}
    else ∅
  have hbad_le (xy : BitString n × BitString n) :
      (S_pmf.toOuterMeasure (bad xy)).toReal ≤ Real.exp (-(4 * (n : ℝ))) := by
    by_cases hxy : disjointness xy.1 xy.2 = false
    · simp only [bad, hxy, ↓reduceIte]
      have hscore : ∀ (_ : BitString k) (f : Fin s → Fin n), f ∈ ν.support →
          (if okTuple xy.1 xy.2 f = true then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := fun _ f _ => by
        split_ifs <;> norm_num
      have hhoef := PMF.pi_sum_ge_mean_add_card_mul (fun _ : BitString k => ν)
        (fun _ f => if okTuple xy.1 xy.2 f = true then (1 : ℝ) else 0) hscore hδ_pos.le
      have hsub_set :
          {F : BitString k → Fin s → Fin n |
            (1 - 2 * Δ + δ) * (2 : ℝ) ^ k ≤
              ∑ j : BitString k, if okTuple xy.1 xy.2 (F j) = true then (1 : ℝ) else 0} ⊆
          {F : BitString k → Fin s → Fin n |
            (∑ _j : BitString k, ∑ f : Fin s → Fin n,
              (ν f).toReal * (if okTuple xy.1 xy.2 f = true then (1 : ℝ) else 0)) +
              (Fintype.card (BitString k) : ℝ) * δ ≤
              ∑ j : BitString k, if okTuple xy.1 xy.2 (F j) = true then (1 : ℝ) else 0} := by
        intro F hF
        simp only [Set.mem_ofPred_eq] at hF ⊢
        have hm := hmean_zero xy.1 xy.2 hxy
        have hsum_m : (∑ _j : BitString k, ∑ f : Fin s → Fin n,
            (ν f).toReal * (if okTuple xy.1 xy.2 f = true then (1 : ℝ) else 0)) ≤
            (2 : ℝ) ^ k * (1 - 2 * Δ) := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hm h2k_pos.le
        have hcardk : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by
          rw [BitString.card]; push_cast; rfl
        rw [hcardk]
        linarith
      have hmeas_le : (S_pmf.toOuterMeasure _).toReal ≤
          (S_pmf.toOuterMeasure {F : BitString k → Fin s → Fin n |
            (∑ _j : BitString k, ∑ f : Fin s → Fin n,
              (ν f).toReal * (if okTuple xy.1 xy.2 f = true then (1 : ℝ) else 0)) +
              (Fintype.card (BitString k) : ℝ) * δ ≤
              ∑ j : BitString k, if okTuple xy.1 xy.2 (F j) = true then (1 : ℝ) else 0}).toReal :=
        ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (S_pmf.toOuterMeasure.mono hsub_set)
      refine hmeas_le.trans (hhoef.trans (Real.exp_le_exp.mpr ?_))
      have hcardk : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by
        rw [BitString.card]; push_cast; rfl
      rw [hcardk]
      have hmul := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp h2k_ge
      nlinarith
    · have hempty : S_pmf.toOuterMeasure ∅ = 0 := S_pmf.toOuterMeasure.empty
      simp only [bad, hxy, Bool.true_eq_false, ↓reduceIte, hempty, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  have hunion_le :
      (S_pmf.toOuterMeasure (⋃ xy ∈ (Finset.univ : Finset (BitString n × BitString n)),
        bad xy)).toReal ≤
      ∑ xy : BitString n × BitString n, (S_pmf.toOuterMeasure (bad xy)).toReal := by
    rw [← ENNReal.toReal_sum fun xy _ => PMF.toOuterMeasure_ne_top S_pmf (bad xy)]
    exact ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun xy _ => PMF.toOuterMeasure_ne_top S_pmf (bad xy))
      (MeasureTheory.measure_biUnion_finset_le Finset.univ bad)
  have hunion :
      (S_pmf.toOuterMeasure (⋃ xy ∈ (Finset.univ : Finset (BitString n × BitString n)),
        bad xy)).toReal < 1 :=
    calc (S_pmf.toOuterMeasure (⋃ xy ∈ (Finset.univ : Finset (BitString n × BitString n)),
          bad xy)).toReal
        ≤ ∑ xy : BitString n × BitString n, (S_pmf.toOuterMeasure (bad xy)).toReal := hunion_le
      _ ≤ ∑ _xy : BitString n × BitString n, Real.exp (-(4 * (n : ℝ))) :=
          Finset.sum_le_sum fun xy _ => hbad_le xy
      _ = (4 : ℝ) ^ n * Real.exp (-(4 * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, BitString.card, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
          norm_num
      _ < 1 := four_pow_mul_exp_neg_four_lt_one hn_pos
  obtain ⟨F, -, hFgood⟩ :
      ∃ F ∈ S_pmf.support, F ∉ ⋃ xy ∈ (Finset.univ : Finset (BitString n × BitString n)),
        bad xy := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S_pmf _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  -- Build the sparsified private-coin protocol `P` of depth `≤ k + s + 1`.
  let P : PrivateCoin k 0 (BitString n) (BitString n) Bool :=
    Protocol.aliceSend k Prod.snd fun j =>
      Protocol.aliceSend s (fun xw l => xw.1 (F j l)) fun bits =>
        Protocol.bob
          (fun yw => decide (∀ l : Fin s, (bits l && yw.1 (F j l)) = false))
          (Protocol.output false) (Protocol.output true)
  have hP_depth : P.depth ≤ k + s + 1 := by
    have h1 : P.depth ≤ k + (s + 1) := Protocol.depth_aliceSend_le fun j =>
      Protocol.depth_aliceSend_le fun _ => by simp
    omega
  have hP_prob (x y : BitString n) :
      privAcceptProb P x y =
        ((∑ j : BitString k, if okTuple x y (F j) = true then (1 : ℝ) else 0) / (2 : ℝ) ^ k) := by
    rw [privAcceptProb_eq_card, pow_zero, mul_one, Finset.card_filter, Nat.cast_sum,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrun (rB : BitString 0) : P.run (x, j) (y, rB) = okTuple x y (F j) := by
      simp only [P, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, okTuple]
      cases decide (∀ l : Fin s, (x (F j l) && y (F j l)) = false) <;> rfl
    rw [hrun]
    split_ifs <;> simp
  have hP_solves : PrivSolvesGap P 1 (1 - 2 * Δ + δ) disjointness := by
    constructor
    · intro x y hxy
      rw [hP_prob]
      simp only [disjointness, decide_eq_true_eq] at hxy
      have hall : ∀ j : BitString k, okTuple x y (F j) = true := fun j =>
        decide_eq_true fun l => hxy (F j l)
      simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat, div_self h2k_pos.ne', le_refl]
    · intro x y hxy
      have hnb : F ∉ bad (x, y) := fun h => hFgood (Set.mem_biUnion (Finset.mem_univ (x, y)) h)
      simp only [bad, hxy, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnb
      rw [hP_prob, div_le_iff₀ h2k_pos]
      exact hnb.le
  have hγ_nn : 0 ≤ 1 - 2 * Δ + δ := by dsimp only [δ]; linarith
  have hγ_lt : 1 - 2 * Δ + δ < β / α := by dsimp only [δ]; linarith [hΔdef, hΔ_pos]
  obtain ⟨a', b', Q, hQ, hQd⟩ :=
    exists_privSolvesGap_of_strict_ratio hβ0 hβα hα1 hγ_nn hγ_lt hP_solves
  have huQ := hle_of_proto Q hQ
  -- Bound `k ≤ 3 * log₂ n + 7`.
  have hk_bound : (k : ℝ) ≤ 3 * Real.logb 2 n + 7 := by
    have hm_le : (m : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
      have h1 : (m : ℝ) ≤ 2 * (n : ℝ) / δ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hδ_gt : 1 / (4 * (n : ℝ)) < δ := by
        have hhalf : 1 / (4 * (n : ℝ)) = (1 / (2 * (n : ℝ))) / 2 := by ring
        dsimp only [δ]
        linarith
      have hδsq : 1 / (16 * (n : ℝ) ^ 2) < δ ^ 2 := by
        have hsq := pow_lt_pow_left₀ hδ_gt (by positivity) two_ne_zero
        have : (1 / (4 * (n : ℝ))) ^ 2 = 1 / (16 * (n : ℝ) ^ 2) := by ring
        linarith
      have hdiv_le : 2 * (n : ℝ) / δ ^ 2 ≤ 32 * (n : ℝ) ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have h := mul_le_mul_of_nonneg_left hδsq.le (by positivity : 0 ≤ 32 * (n : ℝ) ^ 3)
        have hsimp : 32 * (n : ℝ) ^ 3 * (1 / (16 * (n : ℝ) ^ 2)) = 2 * (n : ℝ) := by
          field_simp [hnR_pos.ne']; ring
        linarith
      have h1_le : (1 : ℝ) ≤ 32 * (n : ℝ) ^ 3 := by nlinarith
      linarith
    have hm1 : 1 < m := by
      have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
      have hδsq : δ ^ 2 < 1 := by nlinarith
      have h1_lt : (1 : ℝ) < 2 * (n : ℝ) / δ ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have hm_gt : (1 : ℝ) < (m : ℝ) := h1_lt.trans_le (Nat.le_ceil _)
      exact_mod_cast hm_gt
    have hkpos : 0 < k := Nat.clog_pos one_lt_two hm1
    have hpred : (2 : ℝ) ^ (k - 1) < (m : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm1
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) (hpred.le.trans hm_le)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_mul (by norm_num) (by positivity),
      show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow,
      Nat.cast_sub hkpos, Nat.cast_one] at hlog
    push_cast at hlog
    linarith
  have hQdR : (Q.depth : ℝ) ≤ (k : ℝ) + (s : ℝ) + 2 := by
    exact_mod_cast hQd.trans (Nat.add_le_add_right hP_depth 1)
  nlinarith

end Papers.toc_v012a009
